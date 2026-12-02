(*
  hol2panTransLib: Certifying Zero-GC HOL4 -> Pancake (panLang) LCF Translator (v2).

  Synthesizes Pancake ASTs and kernel-checked HOL4 semantics/WCET certificates
  automatically from pure HOL4 definitions via forward LCF inference, with
  zero hand-written Pancake ASTs and zero hand-written *_pan_semantics proofs.

  Supported bounded zero-GC fragment:
    - Types: word8, word16, word32, word64, bool, arena_status, btable, bvec,
      nullary finite algebraic enums, nested pairs, and flat single-constructor
      Datatype records.
    - Pure ops: arithmetic (+, -, *, unary -), bitwise (&&, ||, ??, ~),
      shifts/rotates (<<, >>>, >>, word_ror), signed/unsigned comparisons,
      w2w casts, word_extract, enum equality & case-switch dispatch, record
      constructors/accessors/updates, pair constructors/FST/SND.
    - Control & loops: let (with pair destructuring), if-then-else, enum case,
      FUNPOW k, tailrec_while fuel gcond stepf init, fuel-indexed tail-recursive
      definitions (auto-lowered to Pancake While loops), helper function calls.
    - Static bounded arenas (`hol2panArena`): flat zero-GC 16-word `btable`
      (8 `(tx_id, val)` slots) and `bvec` translated automatically as pure
      HOL4 records with explicit `ArenaOk | ArenaDuplicate | CapacityFull`.

  Strictly rejects unbounded recursion, dynamic lists, options, closures,
  polymorphic type variables, non-nullary sum datatypes, or runtime :num
  values via Hol2PanReject.
*)
structure hol2panTransLib =
struct

open HolKernel Parse boolLib bossLib;
open panLangTheory panSemTheory hol2panCoreTheory hol2panLoopTheory
     hol2panV2CoreTheory hol2panArenaTheory;

exception Hol2PanReject = hol2panCheck.Hol2PanReject;

val word64_ty = wordsSyntax.mk_int_word_type 64;
val word32_ty = wordsSyntax.mk_int_word_type 32;
val word16_ty = wordsSyntax.mk_int_word_type 16;
val word8_ty  = wordsSyntax.mk_int_word_type 8;
val pan_v_ty  = ``:64 panSem$v``;
val shape_ty  = ``:panLang$shape``;
val state_ty  = ``:(64,'ffi) panSem$state``;
val arena_status_ty = ``:hol2panArena$arena_status``;
val max_shape_words = 32;

fun ty_str ty = PP.pp_to_string 100 Parse.pp_type ty;
fun tm_str tm = PP.pp_to_string 100 Parse.pp_term tm;
fun reject msg = raise Hol2PanReject ("hol2panTransLib rejected input: " ^ msg);

fun is_thy_const thy nm tm =
  is_const tm andalso
  let val {Thy, Name, ...} = dest_thy_const tm
  in Thy = thy andalso Name = nm end;

val strlit_c = rator ``«»``;
fun mk_mlstr s = mk_comb (strlit_c, stringSyntax.fromMLstring s);

val fresh_counter = ref 0;
fun reset_fresh () = (fresh_counter := 0);
fun fresh_name pfx =
  let val n = !fresh_counter in
    fresh_counter := n + 1;
    pfx ^ Int.toString n
  end;

fun prove_str_neq s1 s2 =
  EVAL (mk_neg (mk_eq (mk_mlstr s1, mk_mlstr s2))) |> EQT_ELIM;

fun prove_num_lt n m =
  EVAL (numSyntax.mk_less (numSyntax.term_of_int n, numSyntax.term_of_int m)) |> EQT_ELIM;

fun prove_k_lt_dim64 k =
  EVAL (numSyntax.mk_less (numSyntax.term_of_int k, ``words$dimword (:64)``)) |> EQT_ELIM;

fun prove_no_named sh_tm =
  EVAL (mk_icomb (``hol2panCore$no_named``, sh_tm)) |> EQT_ELIM;

fun prove_size_le32 sh_tm =
  EVAL (numSyntax.mk_leq (mk_icomb (``panLang$size_of_shape``, sh_tm),
                          numSyntax.term_of_int 32)) |> EQT_ELIM;

(* ---- 1. Type Classification & Value Encoder Synthesis ---- *)

type rec_info = {
  ctor         : term,
  fields       : (string * hol_type) list,
  accessors    : term list,
  acc_defs     : thm list,
  acc_thms     : thm list,
  ctor_thm     : thm
};

type enum_info = {
  ctors     : (term * int * thm) list,   (* (C_i, i, |- !s. exp_evals s (Const (&i)) (to_val C_i)) *)
  case_c    : term,
  eq_thm    : thm                        (* |- !s e1 e2 x y. exp_evals s e1 (to_val x) /\ exp_evals s e2 (to_val y) ==> exp_evals s (Cmp Equal e1 e2) (bool_v (x = y)) *)
};

type ty_info = {
  hol_ty       : hol_type,
  shape_tm     : term,
  to_val_tm    : term,
  shape_of_thm : thm,
  no_named_thm : thm,
  size_le_thm  : thm,
  word_size    : int,
  rec_data     : rec_info option,
  enum_data    : enum_info option
};

fun is_nullary_enum_ty ty =
  if ty = bool orelse ty = word8_ty orelse ty = word16_ty orelse ty = word32_ty orelse ty = word64_ty
     orelse is_vartype ty orelse can pairSyntax.dest_prod ty
  then false
  else
    let
      val {Args, ...} = dest_thy_type ty
      val ctors = TypeBase.constructors_of ty
    in
      null Args andalso length ctors >= 2 andalso List.all (fn c => type_of c = ty) ctors
    end handle HOL_ERR _ => false;

fun is_enum_ctor c =
  let val ty = type_of c in
    is_nullary_enum_ty ty andalso
    List.exists (fn ct => same_const ct c) (TypeBase.constructors_of ty)
  end handle HOL_ERR _ => false;

fun is_enum_case_const c =
  let
    val (arg_tys, _) = strip_fun (type_of c)
  in
    not (null arg_tys) andalso
    let val ety = hd arg_tys in
      is_nullary_enum_ty ety andalso
      (same_const c (TypeBase.case_const_of ety) handle HOL_ERR _ => false)
    end
  end handle HOL_ERR _ => false;

val ty_cache : (hol_type * ty_info) list ref = ref [];

fun lookup_ty_cache ty =
  Option.map snd (List.find (fn (t, _) => t = ty) (!ty_cache));

fun get_ty_info_v2 ty : ty_info =
  case lookup_ty_cache ty of
    SOME info => info
  | NONE =>
    let
      val sh_one = ``panLang$One``
      val nn_one = prove_no_named sh_one
      val sz_one = prove_size_le32 sh_one
      val info =
        if ty = word64_ty then {
          hol_ty = ty, shape_tm = sh_one, to_val_tm = ``hol2panCore$w64_v``,
          shape_of_thm = cj 1 hol2panCoreTheory.shape_of_simps,
          no_named_thm = nn_one, size_le_thm = sz_one, word_size = 1,
          rec_data = NONE, enum_data = NONE
        } else if ty = word32_ty then {
          hol_ty = ty, shape_tm = sh_one, to_val_tm = ``hol2panV2Core$w32_v``,
          shape_of_thm = cj 2 hol2panV2CoreTheory.shape_of_v2_simps,
          no_named_thm = nn_one, size_le_thm = sz_one, word_size = 1,
          rec_data = NONE, enum_data = NONE
        } else if ty = word16_ty then {
          hol_ty = ty, shape_tm = sh_one, to_val_tm = ``hol2panV2Core$w16_v``,
          shape_of_thm = cj 1 hol2panV2CoreTheory.shape_of_v2_simps,
          no_named_thm = nn_one, size_le_thm = sz_one, word_size = 1,
          rec_data = NONE, enum_data = NONE
        } else if ty = word8_ty then {
          hol_ty = ty, shape_tm = sh_one, to_val_tm = ``hol2panCore$w8_v``,
          shape_of_thm = cj 2 hol2panCoreTheory.shape_of_simps,
          no_named_thm = nn_one, size_le_thm = sz_one, word_size = 1,
          rec_data = NONE, enum_data = NONE
        } else if ty = bool then {
          hol_ty = ty, shape_tm = sh_one, to_val_tm = ``hol2panCore$bool_v``,
          shape_of_thm = cj 3 hol2panCoreTheory.shape_of_simps,
          no_named_thm = nn_one, size_le_thm = sz_one, word_size = 1,
          rec_data = NONE, enum_data = NONE
        } else if ty = arena_status_ty then
          build_arena_status_info ()
        else if can pairSyntax.dest_prod ty then
          let
            val (t1, t2) = pairSyntax.dest_prod ty
            val i1 = get_ty_info_v2 t1
            val i2 = get_ty_info_v2 t2
            val sh = mk_comb (``panLang$Comb``, listSyntax.mk_list ([#shape_tm i1, #shape_tm i2], shape_ty))
            val tv = list_mk_icomb (``hol2panCore$pair_v``, [#to_val_tm i1, #to_val_tm i2])
            val p_var = mk_var ("p", ty)
            val sh_thm = prove (
              mk_forall (p_var, mk_eq (mk_icomb (``panSem$shape_of``, mk_comb (tv, p_var)), sh)),
              Cases_on `p`
              \\ simp [hol2panCoreTheory.pair_v_def, panSemTheory.shape_of_def,
                       #shape_of_thm i1, #shape_of_thm i2])
            val sz = #word_size i1 + #word_size i2
          in {
            hol_ty = ty, shape_tm = sh, to_val_tm = tv,
            shape_of_thm = sh_thm, no_named_thm = prove_no_named sh,
            size_le_thm = if sz <= 32 then prove_size_le32 sh else TRUTH,
            word_size = sz, rec_data = NONE, enum_data = NONE
          } end
        else if is_nullary_enum_ty ty then
          build_enum_info ty
        else
          build_record_info ty
    in
      ty_cache := (ty, info) :: (!ty_cache);
      info
    end

and build_arena_status_info () : ty_info =
  let
    val sh_one = ``panLang$One``
    val tv = ``hol2panArena$arena_status_v``
    val s_var = mk_var ("s", state_ty)
    val e1 = mk_var ("e1", ``:panLang$exp``)
    val e2 = mk_var ("e2", ``:panLang$exp``)
    val x_var = mk_var ("x", arena_status_ty)
    val y_var = mk_var ("y", arena_status_ty)
    val ctors_raw = [(``hol2panArena$ArenaOk``, 0),
                     (``hol2panArena$ArenaDuplicate``, 1),
                     (``hol2panArena$CapacityFull``, 2)]
    val ctors = map (fn (c, idx) =>
      let
        val g = mk_forall (s_var,
          list_mk_icomb (``hol2panCore$exp_evals``,
            [s_var, mk_comb (``panLang$Const``, intSyntax.term_of_int (Arbint.fromInt idx)),
             mk_comb (tv, c)]))
        val th = prove (g,
          simp [hol2panCoreTheory.exp_evals_def, hol2panArenaTheory.arena_status_v_def,
                hol2panCoreTheory.w64_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos])
      in (c, idx, th) end) ctors_raw
    val eq_g = list_mk_forall ([s_var, e1, e2, x_var, y_var],
      mk_imp (mk_conj (list_mk_icomb (``hol2panCore$exp_evals``, [s_var, e1, mk_comb (tv, x_var)]),
                       list_mk_icomb (``hol2panCore$exp_evals``, [s_var, e2, mk_comb (tv, y_var)])),
              list_mk_icomb (``hol2panCore$exp_evals``,
                [s_var, list_mk_comb (``panLang$Cmp``, [``asm$Equal``, e1, e2]),
                 mk_comb (``hol2panCore$bool_v``, mk_eq (x_var, y_var))])))
    val eq_th = prove (eq_g,
      rpt strip_tac \\ Cases_on `x` \\ Cases_on `y`
      \\ fs [hol2panCoreTheory.exp_evals_def, hol2panArenaTheory.arena_status_v_def,
             hol2panCoreTheory.w64_v_def, hol2panCoreTheory.bool_v_def,
             panSemTheory.eval_def, asmTheory.word_cmp_def])
  in {
    hol_ty = arena_status_ty, shape_tm = sh_one, to_val_tm = tv,
    shape_of_thm = hol2panArenaTheory.shape_of_arena_status_v,
    no_named_thm = prove_no_named sh_one, size_le_thm = prove_size_le32 sh_one,
    word_size = 1, rec_data = NONE,
    enum_data = SOME {
      ctors = ctors,
      case_c = TypeBase.case_const_of arena_status_ty,
      eq_thm = eq_th
    }
  } end

and build_enum_info ty : ty_info =
  let
    val sh_one = ``panLang$One``
    val ctors_raw = TypeBase.constructors_of ty
    val case_c = TypeBase.case_const_of ty
    val case_def = TypeBase.case_def_of ty
    val distinct_th = TypeBase.distinct_of ty
    val e_var = mk_var ("e", ty)
    val tag_w64s = List.tabulate (length ctors_raw, fn i =>
      wordsSyntax.mk_wordii (i, 64))
    val case_app = list_mk_icomb (case_c, e_var :: tag_w64s)
    val to_val_body = mk_icomb (``panSem$Val``, mk_icomb (``panSem$Word``, case_app))
    val to_val_tm = mk_abs (e_var, to_val_body)
    val sh_thm = prove (
      mk_forall (e_var, mk_eq (mk_icomb (``panSem$shape_of``, mk_comb (to_val_tm, e_var)), sh_one)),
      gen_tac \\ simp [panSemTheory.shape_of_def])
    val s_var = mk_var ("s", state_ty)
    val ctors = List.tabulate (length ctors_raw, fn idx =>
      let
        val c = List.nth (ctors_raw, idx)
        val g = mk_forall (s_var,
          list_mk_icomb (``hol2panCore$exp_evals``,
            [s_var, mk_comb (``panLang$Const``, intSyntax.term_of_int (Arbint.fromInt idx)),
             mk_comb (to_val_tm, c)]))
        val th = prove (g,
          simp [hol2panCoreTheory.exp_evals_def, panSemTheory.eval_def,
                integer_wordTheory.i2w_pos, case_def])
      in (c, idx, th) end)
    val e1 = mk_var ("e1", ``:panLang$exp``)
    val e2 = mk_var ("e2", ``:panLang$exp``)
    val x_var = mk_var ("x", ty)
    val y_var = mk_var ("y", ty)
    val nchot = TypeBase.nchotomy_of ty
    val eq_g = list_mk_forall ([s_var, e1, e2, x_var, y_var],
      mk_imp (mk_conj (list_mk_icomb (``hol2panCore$exp_evals``, [s_var, e1, mk_comb (to_val_tm, x_var)]),
                       list_mk_icomb (``hol2panCore$exp_evals``, [s_var, e2, mk_comb (to_val_tm, y_var)])),
              list_mk_icomb (``hol2panCore$exp_evals``,
                [s_var, list_mk_comb (``panLang$Cmp``, [``asm$Equal``, e1, e2]),
                 mk_comb (``hol2panCore$bool_v``, mk_eq (x_var, y_var))])))
    val eq_th = prove (eq_g,
      rpt strip_tac
      \\ mp_tac (SPEC x_var nchot) \\ strip_tac
      \\ mp_tac (SPEC y_var nchot) \\ strip_tac
      \\ fs [hol2panCoreTheory.exp_evals_def, hol2panCoreTheory.bool_v_def,
             panSemTheory.eval_def, asmTheory.word_cmp_def, case_def, distinct_th])
  in {
    hol_ty = ty, shape_tm = sh_one, to_val_tm = to_val_tm,
    shape_of_thm = sh_thm, no_named_thm = prove_no_named sh_one,
    size_le_thm = prove_size_le32 sh_one, word_size = 1,
    rec_data = NONE,
    enum_data = SOME { ctors = ctors, case_c = case_c, eq_thm = eq_th }
  } end

and build_record_info ty : ty_info =
  let
    val flds = TypeBase.fields_of ty
    val ctor = hd (TypeBase.constructors_of ty)
    val acc_defs = TypeBase.accessors_of ty
    val fld_infos = map (fn (nm, fi : TypeBase.rcd_fieldinfo) => (nm, #ty fi, get_ty_info_v2 (#ty fi))) flds
    val acc_consts = map (fn th => rator (lhs (snd (strip_forall (concl th))))) acc_defs
    val r_var = mk_var ("r", ty)
    val fld_vals = ListPair.map (fn (acc, (_, _, fi)) =>
                     mk_comb (#to_val_tm fi, mk_comb (acc, r_var)))
                   (acc_consts, fld_infos)
    val to_val_body = mk_comb (``panSem$RStruct : 64 panSem$v list -> 64 panSem$v``,
                               listSyntax.mk_list (fld_vals, pan_v_ty))
    val to_val_tm = mk_abs (r_var, to_val_body)
    val sh = mk_comb (``panLang$Comb``,
                      listSyntax.mk_list (map (fn (_, _, fi) => #shape_tm fi) fld_infos, shape_ty))
    val sz = List.foldl (fn ((_, _, fi), a) => a + #word_size fi) 0 fld_infos
    val sh_thm = prove (
      mk_forall (r_var, mk_eq (mk_icomb (``panSem$shape_of``, mk_comb (to_val_tm, r_var)), sh)),
      gen_tac \\ simp [panSemTheory.shape_of_def]
      \\ simp (map (fn (_, _, fi) => #shape_of_thm fi) fld_infos))
    val s_var = mk_var ("s", state_ty)
    val e_var = mk_var ("e", ``:panLang$exp``)
    val acc_thms =
      List.tabulate (length fld_infos, fn idx =>
        let
          val acc = List.nth (acc_consts, idx)
          val (_, _, fi) = List.nth (fld_infos, idx)
          val hyp = list_mk_icomb (``hol2panCore$exp_evals``, [s_var, e_var, mk_comb (to_val_tm, r_var)])
          val rfield = list_mk_comb (``panLang$RField``, [numSyntax.term_of_int idx, e_var])
          val conc = list_mk_icomb (``hol2panCore$exp_evals``, [s_var, rfield, mk_comb (#to_val_tm fi, mk_comb (acc, r_var))])
          val goal = list_mk_forall ([s_var, e_var, r_var], mk_imp (hyp, conc))
        in
          prove (goal,
            rpt strip_tac \\ fs []
            \\ drule hol2panCoreTheory.exp_rfield
            \\ disch_then (mp_tac o SPEC (numSyntax.term_of_int idx))
            \\ fs [])
        end)
    val x_vars = List.tabulate (length fld_infos, fn i =>
                   mk_var ("x" ^ Int.toString i, #2 (List.nth (fld_infos, i))))
    val e_vars = List.tabulate (length fld_infos, fn i =>
                   mk_var ("e" ^ Int.toString i, ``:panLang$exp``))
    val hyps = List.tabulate (length fld_infos, fn i =>
                 let val (_, _, fi) = List.nth (fld_infos, i)
                 in list_mk_icomb (``hol2panCore$exp_evals``,
                      [s_var, List.nth (e_vars, i), mk_comb (#to_val_tm fi, List.nth (x_vars, i))])
                 end)
    val ctor_app = list_mk_comb (ctor, x_vars)
    val rstruct_tm = mk_comb (``panLang$RStruct``, listSyntax.mk_list (e_vars, ``:panLang$exp``))
    val ctor_goal = list_mk_forall (s_var :: e_vars @ x_vars,
      mk_imp (list_mk_conj hyps,
              list_mk_icomb (``hol2panCore$exp_evals``, [s_var, rstruct_tm, mk_comb (to_val_tm, ctor_app)])))
    val ctor_thm = prove (ctor_goal,
      rpt strip_tac \\ simp acc_defs
      \\ irule hol2panCoreTheory.exp_rstruct_list \\ fs [])
  in {
    hol_ty = ty, shape_tm = sh, to_val_tm = to_val_tm,
    shape_of_thm = sh_thm, no_named_thm = prove_no_named sh,
    size_le_thm = if sz <= 32 then prove_size_le32 sh else TRUTH,
    word_size = sz,
    rec_data = SOME {
      ctor = ctor,
      fields = map (fn (nm, fty, _) => (nm, fty)) fld_infos,
      accessors = acc_consts,
      acc_defs = acc_defs,
      acc_thms = acc_thms,
      ctor_thm = ctor_thm
    },
    enum_data = NONE
  } end;

(* ---- 2. Helper & Tail-Recursive Registries ---- *)

type helper_entry = {
  hol_const   : term,
  pan_name    : string,
  params_tm   : term,
  body_tm     : term,
  decl_tm     : term,
  decl_def    : thm,
  body_def    : thm,
  ret_sh_tm   : term,
  param_infos : ty_info list,
  ret_info    : ty_info,
  wcet        : int,
  body_thm    : thm,
  code_deps   : (string * term) list
};

val helper_registry : helper_entry list ref = ref [];

fun register_helper (e : helper_entry) =
  helper_registry := e :: List.filter (fn x => not (same_const (#hol_const x) (#hol_const e))) (!helper_registry);

fun lookup_helper c =
  List.find (fn e => same_const (#hol_const e) c) (!helper_registry);

fun is_registered_helper c = Option.isSome (lookup_helper c);

type tailrec_entry = {
  hol_const  : term,
  eq_while   : thm     (* |- !fuel acc. f fuel acc = tailrec_while fuel gcond stepf acc *)
};

val tailrec_registry : tailrec_entry list ref = ref [];

fun lookup_tailrec c =
  List.find (fn e => same_const (#hol_const e) c) (!tailrec_registry);

fun is_registered_tailrec c = Option.isSome (lookup_tailrec c);

(* ---- 3. Strict Zero-GC Subset Pre-Checker ---- *)

fun is_word_ty ty =
  ty = word8_ty orelse ty = word16_ty orelse ty = word32_ty orelse ty = word64_ty;

fun check_v2_type seen ty =
  if is_word_ty ty orelse ty = bool orelse ty = arena_status_ty
  then 1
  else if can pairSyntax.dest_prod ty then
    let val (t1, t2) = pairSyntax.dest_prod ty
    in check_v2_type seen t1 + check_v2_type seen t2 end
  else if is_vartype ty then
    reject ("polymorphic type variable '" ^ dest_vartype ty ^ "' is forbidden; instantiate concrete word/record types")
  else if is_nullary_enum_ty ty then 1
  else
    let
      val {Thy, Tyop, Args} = dest_thy_type ty
      val key = Thy ^ "$" ^ Tyop
    in
      if Thy = "min" andalso Tyop = "fun" then
        reject ("higher-order function/closure type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake")
      else if Thy = "list" andalso Tyop = "list" then
        reject ("dynamic list type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake; pick fixed records or bounded arenas")
      else if Thy = "option" andalso Tyop = "option" then
        reject ("option type (" ^ ty_str ty ^ ") is not in the flat zero-GC fragment; pick (bool # val) pairs")
      else if Thy = "num" andalso Tyop = "num" then
        reject ("unbounded :num type is forbidden as a runtime value; pick :word8/:word16/:word32/:word64")
      else if Thy = "integer" orelse Thy = "realax" orelse Thy = "string" orelse Thy = "mlstring" then
        reject ("unbounded type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake")
      else if List.exists (fn k => k = key) seen then
        reject ("recursive datatype (" ^ key ^ ") is forbidden in zero-GC Pancake")
      else if not (null Args) then
        reject ("parameterized datatype (" ^ ty_str ty ^ ") is unsupported")
      else
        let
          val ctors = TypeBase.constructors_of ty
            handle HOL_ERR _ => reject ("unsupported type (" ^ ty_str ty ^ ")")
          val flds = TypeBase.fields_of ty handle HOL_ERR _ => []
        in
          if length ctors <> 1 orelse null flds then
            reject ("non-nullary sum datatype (" ^ ty_str ty ^ ") is unsupported; only nullary finite enums or single-constructor records are allowed")
          else
            let val seen' = key :: seen in
              List.foldl (fn ((_, fi : TypeBase.rcd_fieldinfo), acc) =>
                acc + check_v2_type seen' (#ty fi)) 0 flds
            end
        end
    end;

fun check_v2_return_type ty =
  let val sz = check_v2_type [] ty in
    if sz > max_shape_words then
      reject ("return type (" ^ ty_str ty ^ ") has " ^ Int.toString sz ^ " words (Pancake limit is 32)")
    else sz
  end;

fun check_v2_term allow_arena bound tm =
  if is_var tm then
    if List.exists (fn v => aconv v tm) bound then ignore (check_v2_type [] (type_of tm))
    else reject ("unbound free variable '" ^ fst (dest_var tm) ^ "'")
  else if wordsSyntax.is_word_literal tm then
    if is_word_ty (type_of tm) then ()
    else reject ("word literal of unsupported width (" ^ ty_str (type_of tm) ^ "): " ^ tm_str tm)
  else if aconv tm T orelse aconv tm F then ()
  else if is_const tm andalso is_enum_ctor tm then ()
  else if boolSyntax.is_let tm then
    let
      val (f, arg) = boolSyntax.dest_let tm
      val _ = check_v2_term allow_arena bound arg
    in
      if is_abs f then
        let val (v, b) = dest_abs f in
          ignore (check_v2_type [] (type_of v));
          check_v2_term allow_arena (v :: bound) b
        end
      else if pairSyntax.is_pabs f then
        let val (p, b) = pairSyntax.dest_pabs f
            val vs = free_vars p
        in
          List.app (fn v => ignore (check_v2_type [] (type_of v))) vs;
          check_v2_term allow_arena (vs @ bound) b
        end
      else reject ("unsupported let form: " ^ tm_str tm)
    end
  else if boolSyntax.is_cond tm then
    let val (c, t1, t2) = boolSyntax.dest_cond tm in
      check_v2_term allow_arena bound c;
      check_v2_term allow_arena bound t1;
      check_v2_term allow_arena bound t2;
      ignore (check_v2_type [] (type_of tm))
    end
  else if pairSyntax.is_pair tm then
    let val (a, b) = pairSyntax.dest_pair tm in
      check_v2_term allow_arena bound a;
      check_v2_term allow_arena bound b
    end
  else if pairSyntax.is_fst tm orelse pairSyntax.is_snd tm orelse boolSyntax.is_neg tm then
    check_v2_term allow_arena bound (rand tm)
  else if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm then
    let val (a, b) = if boolSyntax.is_conj tm then boolSyntax.dest_conj tm else boolSyntax.dest_disj tm in
      check_v2_term allow_arena bound a;
      check_v2_term allow_arena bound b
    end
  else if is_eq tm then
    let val (a, b) = dest_eq tm in
      ignore (check_v2_type [] (type_of a));
      check_v2_term allow_arena bound a;
      check_v2_term allow_arena bound b
    end
  else if is_comb tm then
    let val (f, args) = strip_comb tm in
      if is_const f then
        let val info as {Thy, Name, ...} = dest_thy_const f in
          if Thy = "arithmetic" andalso Name = "FUNPOW" then
            (case args of
               [step_tm, k_tm, init_tm] =>
                 (ignore (numSyntax.int_of_term k_tm)
                    handle HOL_ERR _ => reject ("FUNPOW count must be concrete numeral: " ^ tm_str k_tm);
                  ignore (check_v2_type [] (type_of init_tm));
                  check_v2_term false bound init_tm;
                  if is_abs step_tm then
                    let val (v, b) = dest_abs step_tm in
                      ignore (check_v2_type [] (type_of v));
                      check_v2_term false (v :: bound) b
                    end
                  else if pairSyntax.is_pabs step_tm then
                    let val (p, b) = pairSyntax.dest_pabs step_tm
                        val vs = free_vars p in
                      List.app (fn v => ignore (check_v2_type [] (type_of v))) vs;
                      check_v2_term false (vs @ bound) b
                    end
                  else if is_const step_tm andalso is_registered_helper step_tm then ()
                  else reject ("FUNPOW step must be a lambda or registered helper: " ^ tm_str step_tm))
             | _ => reject ("FUNPOW expects 3 arguments"))
          else if Thy = "hol2panV2Core" andalso Name = "tailrec_while" then
            (case args of
               [fuel_tm, gcond_tm, step_tm, init_tm] =>
                 (ignore (numSyntax.int_of_term fuel_tm)
                    handle HOL_ERR _ => reject ("tailrec_while fuel must be concrete numeral: " ^ tm_str fuel_tm);
                  ignore (check_v2_type [] (type_of init_tm));
                  check_v2_term false bound init_tm;
                  let
                    fun chk_fn fn_tm =
                      if is_abs fn_tm then
                        let val (v, b) = dest_abs fn_tm in
                          ignore (check_v2_type [] (type_of v));
                          check_v2_term false (v :: bound) b
                        end
                      else if pairSyntax.is_pabs fn_tm then
                        let val (p, b) = pairSyntax.dest_pabs fn_tm
                            val vs = free_vars p in
                          List.app (fn v => ignore (check_v2_type [] (type_of v))) vs;
                          check_v2_term false (vs @ bound) b
                        end
                      else if is_const fn_tm andalso is_registered_helper fn_tm then ()
                      else reject ("tailrec_while expects lambda or registered helper: " ^ tm_str fn_tm)
                  in chk_fn gcond_tm; chk_fn step_tm end)
             | _ => reject ("tailrec_while expects 4 arguments"))
          else if is_registered_tailrec f then
            (case args of
               [fuel_tm, init_tm] =>
                 (ignore (numSyntax.int_of_term fuel_tm)
                    handle HOL_ERR _ => reject ("tail-recursive call requires concrete fuel numeral: " ^ tm_str fuel_tm);
                  ignore (check_v2_type [] (type_of init_tm));
                  check_v2_term false bound init_tm)
             | _ => reject ("registered tail-recursive function expects (fuel, acc)"))
          else if is_enum_case_const f then
            (ignore (check_v2_type [] (type_of tm));
             List.app (check_v2_term allow_arena bound) args)
          else if Thy = "words" andalso (Name = "word_lsl" orelse Name = "word_lsr"
                                         orelse Name = "word_asr" orelse Name = "word_ror") then
            (case args of
               [w_tm, n_tm] =>
                 (ignore (check_v2_type [] (type_of w_tm));
                  check_v2_term allow_arena bound w_tm;
                  ignore (numSyntax.int_of_term n_tm)
                    handle HOL_ERR _ => reject ("shift/rotate count must be concrete numeral: " ^ tm_str n_tm))
             | _ => reject ("shift/rotate expects 2 arguments"))
          else if Thy = "words" andalso Name = "w2w" then
            (case args of
               [w_tm] =>
                 if is_word_ty (type_of w_tm) andalso is_word_ty (type_of tm) then
                   check_v2_term allow_arena bound w_tm
                 else reject ("w2w only supports conversions among word8/16/32/64: " ^ tm_str tm)
             | _ => reject ("w2w expects 1 argument"))
          else if Thy = "words" andalso Name = "word_extract" then
            (case args of
               [hi_tm, lo_tm, w_tm] =>
                 (ignore (numSyntax.int_of_term hi_tm);
                  ignore (numSyntax.int_of_term lo_tm);
                  if is_word_ty (type_of w_tm) andalso is_word_ty (type_of tm) then
                    check_v2_term allow_arena bound w_tm
                  else reject ("word_extract only supports word8/16/32/64: " ^ tm_str tm))
             | _ => reject ("word_extract expects 3 arguments"))
          else if hol2panCheck.mem_thy_name hol2panCheck.allowed_word_ops info then
            (ignore (check_v2_type [] (type_of tm));
             List.app (check_v2_term allow_arena bound) args)
          else if hol2panCheck.is_record_ctor f orelse hol2panCheck.is_record_accessor f then
            (ignore (check_v2_type [] (type_of tm));
             List.app (check_v2_term allow_arena bound) args)
          else if hol2panCheck.is_record_updater f then
            let
              val rty = type_of tm
              val _ = check_v2_type [] rty
              fun peel acc t =
                if is_comb t then
                  let val (hc, targs) = strip_comb t in
                    if is_const hc andalso hol2panCheck.is_record_updater hc then
                      (case targs of
                         [k_fn, r_tm] =>
                           if is_comb k_fn andalso same_const combinSyntax.K_tm (rator k_fn) then
                             peel ((hc, rand k_fn) :: acc) r_tm
                           else reject ("record update requires `with field := val`: " ^ tm_str t)
                       | _ => reject ("record update expects 2 arguments"))
                    else (rev acc, t)
                  end
                else (rev acc, t)
              val (upds, base_tm) = peel [] tm
              val _ = List.app (fn (_, v_tm) => check_v2_term allow_arena bound v_tm) upds
            in
              if is_const base_tm andalso is_thy_const "bool" "ARB" base_tm then
                let
                  val req_upds = map (fn th => rator (rator (lhs (snd (strip_forall (concl th))))))
                                     (TypeBase.updates_of rty)
                  val all_set = List.all (fn rc => List.exists (fn (uc, _) => same_const uc rc) upds) req_upds
                in
                  if all_set then ()
                  else reject ("incomplete record literal (missing fields left as ARB): " ^ tm_str tm)
                end
              else check_v2_term allow_arena bound base_tm
            end
          else if is_registered_helper f then
            (ignore (check_v2_type [] (type_of tm));
             List.app (check_v2_term allow_arena bound) args)
          else
            reject ("unsupported constant '" ^ Thy ^ "$" ^ Name ^ "' in: " ^ tm_str tm)
        end
      else if is_abs f then
        reject ("unapplied lambda/closure is forbidden in zero-GC Pancake: " ^ tm_str tm)
      else
        reject ("higher-order call is forbidden in zero-GC Pancake: " ^ tm_str tm)
    end
  else
    reject ("unsupported closure/lambda term: " ^ tm_str tm);

fun check_v2_def allow_arena def_thm =
  let
    val eq_tm = snd (strip_forall (concl def_thm))
    val (lhs_tm, rhs_tm) = dest_eq eq_tm
      handle HOL_ERR _ =>
        reject ("multi-clause or non-equational definition (for fuel-indexed tail recursion, call translate_tailrec_def): " ^
                tm_str (concl def_thm))
    val (f_const, params) = strip_comb lhs_tm
    val _ = if is_const f_const then () else reject ("LHS head is not a constant: " ^ tm_str lhs_tm)
    val _ = if List.all is_var params then ()
            else reject ("parameters must be plain variables (no pattern matching on LHS): " ^ tm_str lhs_tm)
    val _ = List.app (fn v => ignore (check_v2_type [] (type_of v))) params
    val _ = check_v2_return_type (type_of rhs_tm)
    val _ =
      if List.exists (fn c => same_const c f_const) (find_terms is_const rhs_tm) then
        reject ("unbounded recursive function '" ^ fst (dest_const f_const) ^
                "' is forbidden in zero-GC Pancake; formulate with concrete fuel via tailrec_while / translate_tailrec_def or FUNPOW")
      else ()
    val _ = check_v2_term allow_arena params rhs_tm
  in
    (f_const, params, rhs_tm)
  end;

(* ---- 4. Pure LCF Normalization (pair-let, record with, enum case -> if, tailrec unfold) ---- *)

fun normalize_pabs_fn fn_tm init_ty =
  if is_abs fn_tm then REFL fn_tm
  else if pairSyntax.is_pabs fn_tm then
    let
      val (pat, body) = pairSyntax.dest_pabs fn_tm
      val p_var = variant (free_vars fn_tm) (mk_var (fresh_name "_st", init_ty))
      fun bind_pat pat_tm src_tm b =
        if is_var pat_tm then boolSyntax.mk_let (mk_abs (pat_tm, b), src_tm)
        else if pairSyntax.is_pair pat_tm then
          let val (p1, p2) = pairSyntax.dest_pair pat_tm
              val b2 = bind_pat p2 (pairSyntax.mk_snd src_tm) b
          in bind_pat p1 (pairSyntax.mk_fst src_tm) b2 end
        else reject ("unsupported tuple pattern: " ^ tm_str pat_tm)
      val rhs_fn = mk_abs (p_var, bind_pat pat p_var body)
    in
      prove (mk_eq (fn_tm, rhs_fn), rw [FUN_EQ_THM, pairTheory.FORALL_PROD, LET_THM])
    end
  else REFL fn_tm;

fun norm_term_v2 tm =
  let
    fun step t =
      if boolSyntax.is_let t then
        let val (f, arg) = boolSyntax.dest_let t in
          if not (is_abs f) andalso pairSyntax.is_pabs f then
            let
              val (pat, body) = pairSyntax.dest_pabs f
              val p_var = variant (free_vars t) (mk_var (fresh_name "_p", type_of arg))
              fun bind_pat pat_tm src_tm b =
                if is_var pat_tm then boolSyntax.mk_let (mk_abs (pat_tm, b), src_tm)
                else if pairSyntax.is_pair pat_tm then
                  let val (p1, p2) = pairSyntax.dest_pair pat_tm
                      val b2 = bind_pat p2 (pairSyntax.mk_snd src_tm) b
                  in bind_pat p1 (pairSyntax.mk_fst src_tm) b2 end
                else reject ("unsupported pattern in let: " ^ tm_str pat_tm)
              val rhs_t = boolSyntax.mk_let (mk_abs (p_var, bind_pat pat p_var body), arg)
              val eq_th = prove (mk_eq (t, rhs_t),
                simp [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND])
            in TRANS eq_th (step rhs_t) end
          else
            let
              val (v, body) = dest_abs f
              val arg_th = step arg
              val body_th = step body
              val f_th = ABS v body_th
            in MK_COMB (AP_TERM (rator (rator t)) f_th, arg_th) end
        end
      else if is_comb t then
        let val (hd_c, args) = strip_comb t in
          if is_const hd_c andalso is_registered_tailrec hd_c andalso length args = 2 then
            let
              val entry = Option.valOf (lookup_tailrec hd_c)
              val rw_th = ISPECL args (#eq_while entry)
            in TRANS rw_th (step (rhs (concl rw_th))) end
          else if is_const hd_c andalso is_enum_case_const hd_c then
            let
              val scrut = hd args
              val branches = tl args
              val ety = type_of scrut
              val ctors = TypeBase.constructors_of ety
              val case_def = TypeBase.case_def_of ety
              val distinct_th = TypeBase.distinct_of ety
              val nchot = TypeBase.nchotomy_of ety
              val ev = variant (free_vars t) (mk_var (fresh_name "_ev", ety))
              fun build_chain [(_, b)] = b
                | build_chain ((c, b) :: rest) =
                    boolSyntax.mk_cond (mk_eq (ev, c), b, build_chain rest)
                | build_chain [] = reject "empty enum case"
              val chain_body = build_chain (ListPair.zip (ctors, branches))
              val lifted_rhs =
                if is_var scrut then subst [ev |-> scrut] chain_body
                else boolSyntax.mk_let (mk_abs (ev, chain_body), scrut)
              val eq_th = prove (mk_eq (t, lifted_rhs),
                simp [LET_THM]
                \\ mp_tac (SPEC scrut nchot) \\ strip_tac
                \\ pop_assum SUBST1_TAC
                \\ simp [case_def, distinct_th])
            in TRANS eq_th (step lifted_rhs) end
          else if is_const hd_c andalso hol2panCheck.is_record_updater hd_c andalso length args = 2 then
            let
              val ty = type_of t
              val info = get_ty_info_v2 ty
              val rdata = Option.valOf (#rec_data info)
              fun peel acc u =
                if is_comb u then
                  let val (uc, uargs) = strip_comb u in
                    if is_const uc andalso hol2panCheck.is_record_updater uc andalso length uargs = 2 then
                      peel ((uc, rand (hd uargs)) :: acc) (List.nth (uargs, 1))
                    else (rev acc, u)
                  end
                else (rev acc, u)
              val (upds, base_tm) = peel [] t
              val upd_defs = TypeBase.updates_of ty
              val acc_defs = TypeBase.accessors_of ty
              val nchot = TypeBase.nchotomy_of ty
              val upd_consts = map (fn th => rator (rator (lhs (snd (strip_forall (concl th)))))) upd_defs
              val ctor_args = ListPair.map (fn (uc, acc_c) =>
                case List.find (fn (c, _) => same_const c uc) upds of
                  SOME (_, v_tm) => v_tm
                | NONE => mk_comb (acc_c, base_tm)) (upd_consts, #accessors rdata)
              val target_tm = list_mk_comb (#ctor rdata, ctor_args)
              val rw_th = prove (mk_eq (t, target_tm),
                mp_tac (ISPEC base_tm nchot) \\ strip_tac
                \\ pop_assum SUBST1_TAC
                \\ REWRITE_TAC (acc_defs @ upd_defs @ [combinTheory.K_THM]))
            in TRANS rw_th (step (rhs (concl rw_th))) end
          else if is_const hd_c andalso is_thy_const "arithmetic" "FUNPOW" hd_c andalso length args = 3 then
            let
              val [step_fn, k_tm, init_tm] = args
              val init_th = step init_tm
              val fn_eq = normalize_pabs_fn step_fn (type_of init_tm)
              val fn' = rhs (concl fn_eq)
              val step_th =
                if is_abs fn' then
                  let val (v, b) = dest_abs fn' in TRANS fn_eq (ABS v (step b)) end
                else fn_eq
            in MK_COMB (AP_THM (AP_TERM hd_c step_th) k_tm, init_th) end
          else if is_const hd_c andalso is_thy_const "hol2panV2Core" "tailrec_while" hd_c andalso length args = 4 then
            let
              val [fuel_tm, gcond_fn, step_fn, init_tm] = args
              val init_th = step init_tm
              val gc_eq = normalize_pabs_fn gcond_fn (type_of init_tm)
              val gc' = rhs (concl gc_eq)
              val gc_th =
                if is_abs gc' then
                  let val (v, b) = dest_abs gc' in TRANS gc_eq (ABS v (step b)) end
                else gc_eq
              val st_eq = normalize_pabs_fn step_fn (type_of init_tm)
              val st' = rhs (concl st_eq)
              val st_th =
                if is_abs st' then
                  let val (v, b) = dest_abs st' in TRANS st_eq (ABS v (step b)) end
                else st_eq
            in MK_COMB (MK_COMB (MK_COMB (AP_TERM hd_c (REFL fuel_tm), gc_th), st_th), init_th) end
          else
            let val (f, x) = dest_comb t in MK_COMB (step f, step x) end
        end
      else if is_abs t then
        let val (v, b) = dest_abs t in ABS v (step b) end
      else REFL t
  in step tm end;

(* ---- 5. Pure Expression Classification & Translation ---- *)

fun is_pure_exp_v2 tm =
  if is_var tm orelse wordsSyntax.is_word_literal tm orelse aconv tm T orelse aconv tm F then true
  else if is_const tm andalso is_enum_ctor tm then true
  else if boolSyntax.is_let tm orelse boolSyntax.is_cond tm then false
  else if pairSyntax.is_pair tm then
    let val (a, b) = pairSyntax.dest_pair tm in is_pure_exp_v2 a andalso is_pure_exp_v2 b end
  else if pairSyntax.is_fst tm orelse pairSyntax.is_snd tm orelse boolSyntax.is_neg tm then
    is_pure_exp_v2 (rand tm)
  else if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm then
    let val (a, b) = if boolSyntax.is_conj tm then boolSyntax.dest_conj tm else boolSyntax.dest_disj tm
    in is_pure_exp_v2 a andalso is_pure_exp_v2 b end
  else if is_eq tm then
    let val (a, b) = dest_eq tm in is_pure_exp_v2 a andalso is_pure_exp_v2 b end
  else if is_comb tm then
    let val (f, args) = strip_comb tm in
      if is_const f then
        let val {Thy, Name, ...} = dest_thy_const f in
          if (Thy = "arithmetic" andalso Name = "FUNPOW") orelse
             (Thy = "hol2panV2Core" andalso Name = "tailrec_while") orelse
             is_registered_helper f orelse is_registered_tailrec f
          then false
          else if Thy = "words" andalso (Name = "word_lsl" orelse Name = "word_lsr"
                                         orelse Name = "word_asr" orelse Name = "word_ror") then
            is_pure_exp_v2 (hd args)
          else if Thy = "words" andalso Name = "word_extract" then
            is_pure_exp_v2 (List.nth (args, 2))
          else
            List.all is_pure_exp_v2 args
        end
      else false
    end
  else false;

fun mk_flookup_local s_tm nm_str val_tm =
  ``finite_map$FLOOKUP ^(s_tm).locals ^(mk_mlstr nm_str) = SOME ^(val_tm)``;

fun mk_flookup_code s_tm (e : helper_entry) =
  let val tuple_tm = pairSyntax.list_mk_pair [#params_tm e, #body_tm e, #ret_sh_tm e]
  in ``finite_map$FLOOKUP ^(s_tm).code ^(mk_mlstr (#pan_name e)) = SOME ^(tuple_tm)`` end;

fun trans_pure_v2 s_tm env tm : term * thm =
  if is_var tm then
    (case List.find (fn (v, _, _) => aconv v tm) env of
       SOME (_, nm, info) =>
         let
           val v_tm = mk_comb (#to_val_tm info, tm)
           val h = ASSUME (mk_flookup_local s_tm nm v_tm)
           val th = MATCH_MP hol2panCoreTheory.exp_var_local h
           val e = list_mk_comb (``panLang$Var``, [``panLang$Local``, mk_mlstr nm])
         in (e, th) end
     | NONE => reject ("unbound variable " ^ fst (dest_var tm)))
  else if wordsSyntax.is_word_literal tm then
    let
      val ty = type_of tm
      val base_rule =
        if ty = word64_ty then hol2panCoreTheory.exp_const_w64
        else if ty = word32_ty then hol2panV2CoreTheory.exp_const_w32
        else if ty = word16_ty then hol2panV2CoreTheory.exp_const_w16
        else if ty = word8_ty then hol2panCoreTheory.exp_const_w8
        else reject ("unsupported word literal width: " ^ ty_str ty)
      val th0 = ISPECL [s_tm, tm] base_rule
      val th = CONV_RULE (RATOR_CONV (RAND_CONV (RAND_CONV (RAND_CONV EVAL)))) th0
    in (rand (rator (concl th)), th) end
  else if aconv tm T then
    (``panLang$Const 1``, ISPEC s_tm (cj 1 hol2panCoreTheory.exp_const_bool))
  else if aconv tm F then
    (``panLang$Const 0``, ISPEC s_tm (cj 2 hol2panCoreTheory.exp_const_bool))
  else if is_const tm andalso is_enum_ctor tm then
    let
      val info = get_ty_info_v2 (type_of tm)
      val edata = Option.valOf (#enum_data info)
      val (_, _, c_th) = Option.valOf (List.find (fn (c, _, _) => same_const c tm) (#ctors edata))
      val th = ISPEC s_tm c_th
    in (rand (rator (concl th)), th) end
  else if pairSyntax.is_pair tm then
    let
      val (a, b) = pairSyntax.dest_pair tm
      val (_, th1) = trans_pure_v2 s_tm env a
      val (_, th2) = trans_pure_v2 s_tm env b
      val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_pair_fst_snd) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if pairSyntax.is_fst tm then
    let
      val (_, th1) = trans_pure_v2 s_tm env (rand tm)
      val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_pair_fst_snd) th1
    in (rand (rator (concl th)), th) end
  else if pairSyntax.is_snd tm then
    let
      val (_, th1) = trans_pure_v2 s_tm env (rand tm)
      val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_pair_fst_snd) th1
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_neg tm then
    let
      val (_, th1) = trans_pure_v2 s_tm env (boolSyntax.dest_neg tm)
      val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_bool_ops) th1
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_conj tm then
    let
      val (a, b) = boolSyntax.dest_conj tm
      val (_, th1) = trans_pure_v2 s_tm env a
      val (_, th2) = trans_pure_v2 s_tm env b
      val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_bool_ops) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_disj tm then
    let
      val (a, b) = boolSyntax.dest_disj tm
      val (_, th1) = trans_pure_v2 s_tm env a
      val (_, th2) = trans_pure_v2 s_tm env b
      val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_bool_ops) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if is_eq tm then
    let
      val (a, b) = dest_eq tm
      val ty = type_of a
      val (_, th1) = trans_pure_v2 s_tm env a
      val (_, th2) = trans_pure_v2 s_tm env b
      val rule =
        if ty = word64_ty then cj 1 hol2panCoreTheory.exp_cmp_w64
        else if ty = word32_ty then cj 15 hol2panV2CoreTheory.exp_w32_ops
        else if ty = word16_ty then cj 13 hol2panV2CoreTheory.exp_w16_ops
        else if ty = word8_ty then cj 9 hol2panCoreTheory.exp_w8_ops
        else if ty = bool then cj 4 hol2panCoreTheory.exp_bool_ops
        else if is_nullary_enum_ty ty then #eq_thm (Option.valOf (#enum_data (get_ty_info_v2 ty)))
        else reject ("equality unsupported on type " ^ ty_str ty)
      val th = MATCH_MP rule (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if is_comb tm then
    let
      val (f, args) = strip_comb tm
      val {Thy, Name, ...} = dest_thy_const f
      val ty = type_of tm
    in
      if Thy = "words" andalso Name = "w2w" then
        let
          val [a] = args
          val src_ty = type_of a
          val (_, t1) = trans_pure_v2 s_tm env a
        in
          if src_ty = ty then
            let val th = PURE_REWRITE_RULE [wordsTheory.w2w_id] t1
                val th' = prove (
                  list_mk_icomb (``hol2panCore$exp_evals``, [s_tm, rand (rator (concl t1)), mk_comb (#to_val_tm (get_ty_info_v2 ty), tm)]),
                  simp [wordsTheory.w2w_id, t1])
            in (rand (rator (concl th')), th') end
          else
            let
              val rule =
                if src_ty = word8_ty andalso ty = word64_ty then cj 1 hol2panCoreTheory.exp_w8_ops
                else if src_ty = word64_ty andalso ty = word8_ty then cj 2 hol2panCoreTheory.exp_w8_ops
                else if src_ty = word16_ty andalso ty = word64_ty then cj 1 hol2panV2CoreTheory.exp_w16_ops
                else if src_ty = word64_ty andalso ty = word16_ty then cj 2 hol2panV2CoreTheory.exp_w16_ops
                else if src_ty = word8_ty andalso ty = word16_ty then cj 3 hol2panV2CoreTheory.exp_w16_ops
                else if src_ty = word16_ty andalso ty = word8_ty then cj 4 hol2panV2CoreTheory.exp_w16_ops
                else if src_ty = word32_ty andalso ty = word64_ty then cj 1 hol2panV2CoreTheory.exp_w32_ops
                else if src_ty = word64_ty andalso ty = word32_ty then cj 2 hol2panV2CoreTheory.exp_w32_ops
                else if src_ty = word8_ty andalso ty = word32_ty then cj 3 hol2panV2CoreTheory.exp_w32_ops
                else if src_ty = word16_ty andalso ty = word32_ty then cj 4 hol2panV2CoreTheory.exp_w32_ops
                else if src_ty = word32_ty andalso ty = word8_ty then cj 5 hol2panV2CoreTheory.exp_w32_ops
                else if src_ty = word32_ty andalso ty = word16_ty then cj 6 hol2panV2CoreTheory.exp_w32_ops
                else reject ("unsupported w2w cast: " ^ ty_str src_ty ^ " -> " ^ ty_str ty)
              val th = MATCH_MP rule t1
            in (rand (rator (concl th)), th) end
        end
      else if Thy = "words" andalso Name = "word_extract" then
        let
          val [hi_tm, lo_tm, a] = args
          val hi = numSyntax.int_of_term hi_tm
          val lo = numSyntax.int_of_term lo_tm
          val src_ty = type_of a
          val (_, t1) = trans_pure_v2 s_tm env a
          fun apply_ext rule max_lo width =
            let
              val _ = if hi = lo + width - 1 andalso lo < max_lo then ()
                      else reject ("word_extract expects hi = lo + " ^ Int.toString (width - 1) ^ ": " ^ tm_str tm)
              val lt_th = prove_num_lt lo max_lo
              val th0 = MATCH_MP (ISPECL [s_tm, rand (rator (concl t1)), a, lo_tm] rule) (CONJ lt_th t1)
              val th = CONV_RULE (RAND_CONV (RAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))) th0
            in (rand (rator (concl th)), th) end
        in
          if src_ty = word64_ty andalso ty = word8_ty then
            apply_ext hol2panCoreTheory.exp_extract_w64_w8 64 8
          else if src_ty = word64_ty andalso ty = word16_ty then
            apply_ext (cj 1 hol2panV2CoreTheory.exp_extract_v2) 64 16
          else if src_ty = word64_ty andalso ty = word32_ty then
            apply_ext (cj 2 hol2panV2CoreTheory.exp_extract_v2) 64 32
          else if src_ty = word32_ty andalso ty = word8_ty then
            apply_ext (cj 3 hol2panV2CoreTheory.exp_extract_v2) 32 8
          else if src_ty = word32_ty andalso ty = word16_ty then
            apply_ext (cj 4 hol2panV2CoreTheory.exp_extract_v2) 32 16
          else if src_ty = word16_ty andalso ty = word8_ty then
            apply_ext (cj 5 hol2panV2CoreTheory.exp_extract_v2) 16 8
          else reject ("unsupported word_extract: " ^ tm_str tm)
        end
      else if Thy = "words" andalso ty = word64_ty then
        (case (Name, args) of
           ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_add_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_sub_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_2comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP hol2panCoreTheory.exp_neg_w64 t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_mul_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_and_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_or_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_xor_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP hol2panCoreTheory.exp_not_w64 t1
             in (rand (rator (concl th)), th) end
         | ("word_lsl", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_shift_w64) (CONJ (prove_num_lt n 64) t1)
             in (rand (rator (concl th)), th) end
         | ("word_lsr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_shift_w64) (CONJ (prove_num_lt n 64) t1)
             in (rand (rator (concl th)), th) end
         | ("word_asr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_shift_w64) (CONJ (prove_num_lt n 64) t1)
             in (rand (rator (concl th)), th) end
         | ("word_ror", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 4 hol2panCoreTheory.exp_shift_w64) (CONJ (prove_num_lt n 64) t1)
             in (rand (rator (concl th)), th) end
         | _ => reject ("unsupported word64 op: " ^ Name))
      else if Thy = "words" andalso ty = word32_ty then
        (case (Name, args) of
           ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 7 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 8 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_2comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 9 hol2panV2CoreTheory.exp_w32_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 10 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 11 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 12 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 13 hol2panV2CoreTheory.exp_w32_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 14 hol2panV2CoreTheory.exp_w32_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_lsl", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 1 hol2panV2CoreTheory.exp_shift_w32) (CONJ (prove_num_lt n 32) t1)
             in (rand (rator (concl th)), th) end
         | ("word_lsr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 2 hol2panV2CoreTheory.exp_shift_w32) (CONJ (prove_num_lt n 32) t1)
             in (rand (rator (concl th)), th) end
         | ("word_asr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th0 = MATCH_MP (cj 3 hol2panV2CoreTheory.exp_shift_w32) (CONJ (prove_num_lt n 32) t1)
                 val th = CONV_RULE (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV)) th0
             in (rand (rator (concl th)), th) end
         | ("word_ror", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th0 = MATCH_MP (cj 4 hol2panV2CoreTheory.exp_shift_w32)
                             (LIST_CONJ [prove_num_lt 0 n, prove_num_lt n 32, t1])
                 val th = CONV_RULE (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV)) th0
             in (rand (rator (concl th)), th) end
         | _ => reject ("unsupported word32 op: " ^ Name))
      else if Thy = "words" andalso ty = word16_ty then
        (case (Name, args) of
           ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 5 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 6 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_2comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 7 hol2panV2CoreTheory.exp_w16_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 8 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 9 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 10 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 11 hol2panV2CoreTheory.exp_w16_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 12 hol2panV2CoreTheory.exp_w16_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_lsl", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 1 hol2panV2CoreTheory.exp_shift_w16) (CONJ (prove_num_lt n 16) t1)
             in (rand (rator (concl th)), th) end
         | ("word_lsr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 2 hol2panV2CoreTheory.exp_shift_w16) (CONJ (prove_num_lt n 16) t1)
             in (rand (rator (concl th)), th) end
         | ("word_asr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure_v2 s_tm env a
                 val th0 = MATCH_MP (cj 3 hol2panV2CoreTheory.exp_shift_w16) (CONJ (prove_num_lt n 16) t1)
                 val th = CONV_RULE (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV)) th0
             in (rand (rator (concl th)), th) end
         | _ => reject ("unsupported word16 op: " ^ Name))
      else if Thy = "words" andalso ty = word8_ty then
        (case (Name, args) of
           ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 4 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 5 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 6 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 7 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val th = MATCH_MP (cj 8 hol2panCoreTheory.exp_w8_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure_v2 s_tm env a
                 val (_, t2) = trans_pure_v2 s_tm env b
                 val th = MATCH_MP (cj 15 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | _ => reject ("unsupported word8 op: " ^ Name))
      else if Thy = "words" andalso ty = bool then
        let
          val [a, b] = args
          val aty = type_of a
          val (_, t1) = trans_pure_v2 s_tm env a
          val (_, t2) = trans_pure_v2 s_tm env b
          val rule =
            if aty = word64_ty then
              (case Name of
                 "word_lo" => cj 3 hol2panCoreTheory.exp_cmp_w64
               | "word_ls" => cj 4 hol2panCoreTheory.exp_cmp_w64
               | "word_hi" => cj 5 hol2panCoreTheory.exp_cmp_w64
               | "word_hs" => cj 6 hol2panCoreTheory.exp_cmp_w64
               | "word_lt" => cj 7 hol2panCoreTheory.exp_cmp_w64
               | "word_le" => cj 8 hol2panCoreTheory.exp_cmp_w64
               | "word_gt" => cj 9 hol2panCoreTheory.exp_cmp_w64
               | "word_ge" => cj 10 hol2panCoreTheory.exp_cmp_w64
               | _ => reject ("unsupported word64 cmp: " ^ Name))
            else if aty = word32_ty then
              (case Name of
                 "word_lo" => cj 17 hol2panV2CoreTheory.exp_w32_ops
               | "word_ls" => cj 18 hol2panV2CoreTheory.exp_w32_ops
               | "word_hi" => cj 19 hol2panV2CoreTheory.exp_w32_ops
               | "word_hs" => cj 20 hol2panV2CoreTheory.exp_w32_ops
               | "word_lt" => cj 21 hol2panV2CoreTheory.exp_w32_ops
               | "word_le" => cj 22 hol2panV2CoreTheory.exp_w32_ops
               | "word_gt" => cj 23 hol2panV2CoreTheory.exp_w32_ops
               | "word_ge" => cj 24 hol2panV2CoreTheory.exp_w32_ops
               | _ => reject ("unsupported word32 cmp: " ^ Name))
            else if aty = word16_ty then
              (case Name of
                 "word_lo" => cj 15 hol2panV2CoreTheory.exp_w16_ops
               | "word_ls" => cj 16 hol2panV2CoreTheory.exp_w16_ops
               | "word_hi" => cj 17 hol2panV2CoreTheory.exp_w16_ops
               | "word_hs" => cj 18 hol2panV2CoreTheory.exp_w16_ops
               | "word_lt" => cj 19 hol2panV2CoreTheory.exp_w16_ops
               | "word_le" => cj 20 hol2panV2CoreTheory.exp_w16_ops
               | "word_gt" => cj 21 hol2panV2CoreTheory.exp_w16_ops
               | "word_ge" => cj 22 hol2panV2CoreTheory.exp_w16_ops
               | _ => reject ("unsupported word16 cmp: " ^ Name))
            else if aty = word8_ty then
              (case Name of
                 "word_lo" => cj 10 hol2panCoreTheory.exp_w8_ops
               | "word_ls" => cj 11 hol2panCoreTheory.exp_w8_ops
               | "word_hi" => cj 13 hol2panCoreTheory.exp_w8_ops
               | "word_hs" => cj 14 hol2panCoreTheory.exp_w8_ops
               | _ => reject ("unsupported word8 cmp: " ^ Name))
            else reject ("unsupported comparison width: " ^ ty_str aty)
          val th = MATCH_MP rule (CONJ t1 t2)
        in (rand (rator (concl th)), th) end
      else if hol2panCheck.is_record_ctor f then
        let
          val info = get_ty_info_v2 ty
          val rdata = Option.valOf (#rec_data info)
          val arg_ths = map (snd o trans_pure_v2 s_tm env) args
          val th = MATCH_MP (#ctor_thm rdata) (LIST_CONJ arg_ths)
        in (rand (rator (concl th)), th) end
      else if hol2panCheck.is_record_accessor f then
        let
          val r_tm = hd args
          val r_info = get_ty_info_v2 (type_of r_tm)
          val rdata = Option.valOf (#rec_data r_info)
          val (_, r_th) = trans_pure_v2 s_tm env r_tm
          fun find_idx i [] = reject "accessor not found"
            | find_idx i (a::rest) = if same_const a f then i else find_idx (i + 1) rest
          val idx = find_idx 0 (#accessors rdata)
          val th = MATCH_MP (List.nth (#acc_thms rdata, idx)) r_th
        in (rand (rator (concl th)), th) end
      else reject ("unsupported pure expression: " ^ tm_str tm)
    end
  else reject ("cannot translate pure expression: " ^ tm_str tm);

(* ---- 6. Hypothesis Frame-Discharge Utilities ---- *)

fun discharge_updated_local s_orig_tm upd_var_str upd_val_tm (v_tm, nm_str, info : ty_info) th =
  let
    val val_tm = mk_comb (#to_val_tm info, v_tm)
    val old_h = mk_flookup_local s_orig_tm nm_str val_tm
    val s_upd_tm = ``^(s_orig_tm) with locals := ^(s_orig_tm).locals |+ (^(mk_mlstr upd_var_str), ^(upd_val_tm))``
    val new_h = mk_flookup_local s_upd_tm nm_str val_tm
  in
    if List.exists (aconv new_h) (hyp th) then
      if nm_str = upd_var_str then th
      else
        let
          val neq_th = prove_str_neq nm_str upd_var_str
          val eq_th = prove (mk_imp (old_h, new_h), simp [finite_mapTheory.FLOOKUP_UPDATE, neq_th])
        in PROVE_HYP (UNDISCH eq_th) th end
    else th
  end;

fun discharge_frame_local s_orig_tm s1_tm frame_h_tm excl_strs (v_tm, nm_str, info : ty_info) th =
  let
    val val_tm = mk_comb (#to_val_tm info, v_tm)
    val old_h = mk_flookup_local s_orig_tm nm_str val_tm
    val new_h = mk_flookup_local s1_tm nm_str val_tm
  in
    if List.exists (aconv new_h) (hyp th) then
      let
        val neq_ths = map (prove_str_neq nm_str) excl_strs
        val imp_th = prove (mk_imp (list_mk_conj [frame_h_tm, old_h], new_h),
          rpt strip_tac \\ first_x_assum (mp_tac o SPEC (mk_mlstr nm_str)) \\ simp neq_ths)
        val derived = MP imp_th (CONJ (ASSUME frame_h_tm) (ASSUME old_h))
      in PROVE_HYP derived th end
    else th
  end;

fun discharge_frame_code_with s_orig_tm s1_tm same_h_tm same_def_th th =
  let
    val flookup_code_c =
      ``finite_map$FLOOKUP : (panLang$funname |-> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape)) -> panLang$funname -> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape) option``
    val code_hyps = List.filter (fn h =>
      is_eq h andalso
      (let val l = lhs h in
         is_comb l andalso is_comb (rator l) andalso
         same_const (rator (rator l)) flookup_code_c andalso
         aconv (rand (rator l)) ``^(s1_tm).code``
       end handle HOL_ERR _ => false)) (hyp th)
    fun one_code h t =
      let
        val h_orig = subst [s1_tm |-> s_orig_tm] h
        val eq_th = prove (mk_imp (list_mk_conj [same_h_tm, h_orig], h), rw [same_def_th])
      in PROVE_HYP (MP eq_th (CONJ (ASSUME same_h_tm) (ASSUME h_orig))) t end
  in
    List.foldl (fn (h, t) => one_code h t) th code_hyps
  end;

fun discharge_frame_code s_orig_tm s1_tm same_h_tm th =
  discharge_frame_code_with s_orig_tm s1_tm same_h_tm hol2panCoreTheory.same_non_locals_def th;

fun find_nonpure_sub is_pure t =
  if is_pure t then NONE
  else if pairSyntax.is_pair t then
    let val (a, b) = pairSyntax.dest_pair t in
      if not (is_pure a) then SOME a else SOME b
    end
  else if pairSyntax.is_fst t orelse pairSyntax.is_snd t orelse boolSyntax.is_neg t then
    SOME (rand t)
  else if boolSyntax.is_conj t orelse boolSyntax.is_disj t then
    let val (a, b) = if boolSyntax.is_conj t then boolSyntax.dest_conj t else boolSyntax.dest_disj t in
      if not (is_pure a) then SOME a else SOME b
    end
  else if is_eq t then
    let val (a, b) = dest_eq t in
      if not (is_pure a) then SOME a else SOME b
    end
  else if is_comb t then
    let val (f, args) = strip_comb t in
      if is_const f then
        let val {Thy, Name, ...} = dest_thy_const f in
          if Thy = "words" andalso (Name = "word_lsl" orelse Name = "word_lsr"
                                    orelse Name = "word_asr" orelse Name = "word_ror") then
            SOME (hd args)
          else if Thy = "words" andalso Name = "word_extract" then
            SOME (List.nth (args, 2))
          else List.find (not o is_pure) args
        end
      else NONE
    end
  else NONE;

fun replace_one_sub sub_tm repl_tm t =
  if aconv t sub_tm then repl_tm
  else if is_comb t then
    let val (f, x) = dest_comb t in
      if aconv x sub_tm then mk_comb (f, repl_tm)
      else
        let val f' = replace_one_sub sub_tm repl_tm f in
          if aconv f' f then mk_comb (f, replace_one_sub sub_tm repl_tm x)
          else mk_comb (f', x)
        end
    end
  else t;

(* ---- 7. Pure Statement & Exact WCET Translator (trans_prog_v2) ---- *)

fun trans_prog_v2 s_tm env out_str tm : int * term * thm =
  if is_pure_exp_v2 tm then
    let
      val (e_tm, exp_th) = trans_pure_v2 s_tm env tm
      val th = ISPEC (mk_mlstr out_str) (MATCH_MP hol2panCoreTheory.prog_assign_exp exp_th)
      val p_tm = list_mk_comb (``panLang$Assign``, [``panLang$Local``, mk_mlstr out_str, e_tm])
    in (0, p_tm, th) end
  else if boolSyntax.is_let tm then
    let
      val (f, rhs1) = boolSyntax.dest_let tm
      val (x_var, body) = dest_abs f
      val info1 = get_ty_info_v2 (type_of x_var)
      val tmp_str = fresh_name "_t"
      val env' = (x_var, tmp_str, info1) :: env
      val let_eq_th = SYM (BETA_RULE (ISPECL [f, rhs1] boolTheory.LET_THM))
    in
      if is_pure_exp_v2 rhs1 then
        let
          val (e1_tm, th1) = trans_pure_v2 s_tm env rhs1
          val s1_var = mk_var (fresh_name "_s_let", state_ty)
          val (k2, p2_tm, th2_raw) = trans_prog_v2 s1_var env' out_str body
          val v1_tm = mk_comb (#to_val_tm info1, rhs1)
          val s_upd_tm = ``^(s_tm) with locals := ^(s_tm).locals |+ (^(mk_mlstr tmp_str), ^(v1_tm))``
          val th2_inst = INST [x_var |-> rhs1, s1_var |-> s_upd_tm] th2_raw
          val tmp_h = mk_flookup_local s_upd_tm tmp_str v1_tm
          val th2_a =
            if List.exists (aconv tmp_h) (hyp th2_inst) then
              PROVE_HYP (prove (tmp_h, simp [finite_mapTheory.FLOOKUP_UPDATE])) th2_inst
            else th2_inst
          val th2_b = List.foldl (fn (entry, t) =>
            discharge_updated_local s_tm tmp_str v1_tm entry t) th2_a env
          val same_upd = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_upd_tm, s_tm]),
            simp [hol2panCoreTheory.same_non_locals_def])
          val th2_c = PROVE_HYP same_upd (discharge_frame_code s_tm s_upd_tm (concl same_upd) th2_b)
          val neq_th = prove_str_neq tmp_str out_str
          val sh1_th = ISPEC rhs1 (#shape_of_thm info1)
          val combined = MATCH_MP hol2panCoreTheory.prog_let_exp_rule
                           (LIST_CONJ [neq_th, th1, sh1_th, th2_c])
          val final_th = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [let_eq_th])) combined
          val p_tm = list_mk_comb (``panLang$Dec``, [mk_mlstr tmp_str, #shape_tm info1, e1_tm, p2_tm])
        in (k2, p_tm, final_th) end
      else
        let
          val d1_var = mk_var (fresh_name "_d1", pan_v_ty)
          val s_d1 = ``^(s_tm) with locals := ^(s_tm).locals |+ (^(mk_mlstr tmp_str), ^(d1_var))``
          val s1_init_var = mk_var (fresh_name "_s_rhs", state_ty)
          val (k1, _, th1_raw) = trans_prog_v2 s1_init_var env tmp_str rhs1
          val th1_inst = INST [s1_init_var |-> s_d1] th1_raw
          val th1_a = List.foldl (fn (entry, t) =>
            discharge_updated_local s_tm tmp_str d1_var entry t) th1_inst env
          val same_d1 = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_d1, s_tm]),
            simp [hol2panCoreTheory.same_non_locals_def])
          val th1_b = PROVE_HYP same_d1 (discharge_frame_code s_tm s_d1 (concl same_d1) th1_a)
          val th1_gen = GEN d1_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d1_var), #shape_tm info1)) th1_b)

          val s1_var = mk_var (fresh_name "_s_body", state_ty)
          val (k2, _, th2_raw) = trans_prog_v2 s1_var env' out_str body
          val th2_inst = INST [x_var |-> rhs1] th2_raw
          val v1_tm = mk_comb (#to_val_tm info1, rhs1)
          val frame_h = ``∀u. u ≠ ^(mk_mlstr tmp_str) ⇒ finite_map$FLOOKUP ^(s1_var).locals u = finite_map$FLOOKUP ^(s_tm).locals u``
          val same_h = list_mk_icomb (``hol2panCore$same_non_locals``, [s1_var, s_tm])
          val tmp_h = mk_flookup_local s1_var tmp_str v1_tm
          val clk_h = ``^(s1_var).clock >= ^(numSyntax.term_of_int k2)``
          val th2_a = List.foldl (fn (entry, t) =>
            discharge_frame_local s_tm s1_var frame_h [tmp_str] entry t) th2_inst env
          val th2_b = discharge_frame_code s_tm s1_var same_h th2_a
          val conj_h = list_mk_conj [tmp_h, frame_h, same_h, clk_h]
          val cs = CONJUNCTS (ASSUME conj_h)
          val th2_clean = GEN s1_var (DISCH conj_h
            (List.foldl (fn (c_th, acc) =>
              if List.exists (aconv (concl c_th)) (hyp acc) then PROVE_HYP c_th acc else acc)
              th2_b cs))
          val neq_th = prove_str_neq tmp_str out_str
          val sh1_th = ISPEC rhs1 (#shape_of_thm info1)
          val combined = MATCH_MP hol2panCoreTheory.prog_let_prog_rule
                           (LIST_CONJ [neq_th, #no_named_thm info1, sh1_th, th1_gen, th2_clean])
          val k_total = k1 + k2
          val combined_k = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))) combined
          val final_th = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [let_eq_th])) combined_k
          val p_tm = rand (rator (rator (concl final_th)))
        in (k_total, p_tm, final_th) end
    end
  else if boolSyntax.is_cond tm then
    let val (c_tm, t1_tm, t2_tm) = boolSyntax.dest_cond tm in
      if not (is_pure_exp_v2 c_tm) then
        let
          val cv = variant (free_vars tm) (mk_var (fresh_name "_cnd", bool))
          val lifted = boolSyntax.mk_let (mk_abs (cv, boolSyntax.mk_cond (cv, t1_tm, t2_tm)), c_tm)
          val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (cv, boolSyntax.mk_cond (cv, t1_tm, t2_tm)), c_tm] boolTheory.LET_THM))
          val (k, p_tm, th) = trans_prog_v2 s_tm env out_str lifted
        in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
      else
        let
          val (ce_tm, c_th) = trans_pure_v2 s_tm env c_tm
          val (k1, p1_tm, th1) = trans_prog_v2 s_tm env out_str t1_tm
          val (k2, p2_tm, th2) = trans_prog_v2 s_tm env out_str t2_tm
          val th0 = MATCH_MP hol2panCoreTheory.prog_if_rule
                      (LIST_CONJ [c_th, DISCH c_tm th1, DISCH (mk_neg c_tm) th2])
          val k_max = Int.max (k1, k2)
          val th1' = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))) th0
          val info_r = get_ty_info_v2 (type_of tm)
          val th_final = CONV_RULE (RAND_CONV (REWR_CONV (SYM (ISPECL [#to_val_tm info_r, c_tm, t1_tm, t2_tm] boolTheory.COND_RAND)))) th1'
          val p_tm = list_mk_comb (``panLang$If``, [ce_tm, p1_tm, p2_tm])
        in (k_max, p_tm, th_final) end
    end
  else if is_comb tm andalso is_thy_const "arithmetic" "FUNPOW" (fst (strip_comb tm)) then
    let
      val (_, [step_tm, k_tm, init_tm]) = strip_comb tm
      val k = numSyntax.int_of_term k_tm
      val acc_ty = type_of init_tm
      val info_acc = get_ty_info_v2 acc_ty
      val cvar = fresh_name "_cnt"
      val avar = fresh_name "_acc"
      val k_w64 = wordsSyntax.mk_n2w (k_tm, ``:64``)
      val k_val = mk_comb (``hol2panCore$w64_v``, k_w64)

      val d1_var = mk_var (fresh_name "_d_acc", pan_v_ty)
      val s_ca = ``^(s_tm) with locals := (^(s_tm).locals |+ (^(mk_mlstr cvar), ^(k_val))) |+ (^(mk_mlstr avar), ^(d1_var))``
      val s_init_var = mk_var (fresh_name "_s_init", state_ty)
      val (k_init, _, th_init_raw) = trans_prog_v2 s_init_var env avar init_tm
      val th_init_inst = INST [s_init_var |-> s_ca] th_init_raw
      fun discharge_ca (v_tm, nm_str, info : ty_info) t =
        let
          val val_tm = mk_comb (#to_val_tm info, v_tm)
          val old_h = mk_flookup_local s_tm nm_str val_tm
          val new_h = mk_flookup_local s_ca nm_str val_tm
        in
          if List.exists (aconv new_h) (hyp t) then
            let
              val n1 = prove_str_neq nm_str avar
              val n2 = prove_str_neq nm_str cvar
              val eq_th = prove (mk_imp (old_h, new_h), simp [finite_mapTheory.FLOOKUP_UPDATE, n1, n2])
            in PROVE_HYP (UNDISCH eq_th) t end
          else t
        end
      val th_init_a = List.foldl (fn (e, t) => discharge_ca e t) th_init_inst env
      val same_ca = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_ca, s_tm]),
        simp [hol2panCoreTheory.same_non_locals_def])
      val th_init_b = PROVE_HYP same_ca (discharge_frame_code s_tm s_ca (concl same_ca) th_init_a)
      val th_init_gen = GEN d1_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d1_var), #shape_tm info_acc)) th_init_b)

      val (y_var, step_body, step_app_eq) =
        if is_abs step_tm then
          let val (v, b) = dest_abs step_tm
          in (v, b, SYM (BETA_CONV (mk_comb (step_tm, v)))) end
        else
          let val v = variant (free_vars tm) (mk_var ("_y", acc_ty))
          in (v, mk_comb (step_tm, v), REFL (mk_comb (step_tm, v))) end
      val st_var = mk_var (fresh_name "_st_loop", state_ty)
      val env_step = (y_var, avar, info_acc) :: env
      val (k_step, _, th_step_raw) = trans_prog_v2 st_var env_step avar step_body
      val th_step_eq = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [step_app_eq])) th_step_raw
      val frame_h = ``∀u. u ≠ ^(mk_mlstr cvar) ∧ u ≠ ^(mk_mlstr avar) ⇒ finite_map$FLOOKUP ^(st_var).locals u = finite_map$FLOOKUP ^(s_tm).locals u``
      val same_h = list_mk_icomb (``hol2panCore$same_non_locals``, [st_var, s_tm])
      val avar_h = mk_flookup_local st_var avar (mk_comb (#to_val_tm info_acc, y_var))
      val th_step_a = List.foldl (fn (e, t) =>
        discharge_frame_local s_tm st_var frame_h [cvar, avar] e t) th_step_eq env
      val th_step_b = discharge_frame_code s_tm st_var same_h th_step_a
      val conj_h = list_mk_conj [avar_h, frame_h, same_h]
      val cs = CONJUNCTS (ASSUME conj_h)
      val th_step_clean = GENL [y_var, st_var] (DISCH conj_h
        (List.foldl (fn (c_th, acc) =>
          if List.exists (aconv (concl c_th)) (hyp acc) then PROVE_HYP c_th acc else acc)
          th_step_b cs))
      val th_comb = MATCH_MP hol2panLoopTheory.prog_while_funpow
        (LIST_CONJ [
          prove_str_neq cvar avar,
          prove_str_neq cvar out_str,
          prove_str_neq avar out_str,
          prove_k_lt_dim64 k,
          #no_named_thm info_acc,
          #shape_of_thm info_acc,
          th_init_gen,
          th_step_clean
        ])
      val k_total = k_init + k * (1 + k_step)
      val th_final = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))) th_comb
      val p_tm = rand (rator (rator (concl th_final)))
    in (k_total, p_tm, th_final) end
  else if is_comb tm andalso is_thy_const "hol2panV2Core" "tailrec_while" (fst (strip_comb tm)) then
    let
      val (_, [fuel_tm, gcond_tm, step_tm, init_tm]) = strip_comb tm
      val fuel = numSyntax.int_of_term fuel_tm
      val acc_ty = type_of init_tm
      val info_acc = get_ty_info_v2 acc_ty
      val cvar = fresh_name "_tw_cnt"
      val bvar = fresh_name "_tw_cnd"
      val avar = out_str

      val (k_init, _, th_init) = trans_prog_v2 s_tm env avar init_tm

      fun prep_fn fn_tm =
        if is_abs fn_tm then
          let val (v, b) = dest_abs fn_tm in (v, b, SYM (BETA_CONV (mk_comb (fn_tm, v)))) end
        else
          let val v = variant (free_vars tm) (mk_var ("_twy", acc_ty))
          in (v, mk_comb (fn_tm, v), REFL (mk_comb (fn_tm, v))) end

      fun build_loop_body fn_tm target_var =
        let
          val (y_v, body_t, app_eq) = prep_fn fn_tm
          val st_v = mk_var (fresh_name "_tw_st", state_ty)
          val env_b = (y_v, avar, info_acc) :: env
          val (k_b, _, th_raw) = trans_prog_v2 st_v env_b target_var body_t
          val th_eq = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [app_eq])) th_raw
          val frame_h = ``∀u. u ≠ ^(mk_mlstr cvar) ∧ u ≠ ^(mk_mlstr bvar) ∧ u ≠ ^(mk_mlstr avar) ⇒ finite_map$FLOOKUP ^(st_v).locals u = finite_map$FLOOKUP ^(s_tm).locals u``
          val same_h = list_mk_icomb (``hol2panCore$same_non_locals``, [st_v, s_tm])
          val avar_h = mk_flookup_local st_v avar (mk_comb (#to_val_tm info_acc, y_v))
          val th_a = List.foldl (fn (e, t) =>
            discharge_frame_local s_tm st_v frame_h [cvar, bvar, avar] e t) th_eq env
          val th_b = discharge_frame_code s_tm st_v same_h th_a
          val conj_h = list_mk_conj [avar_h, frame_h, same_h]
          val cs = CONJUNCTS (ASSUME conj_h)
          val th_clean = GENL [y_v, st_v] (DISCH conj_h
            (List.foldl (fn (c_th, acc) =>
              if List.exists (aconv (concl c_th)) (hyp acc) then PROVE_HYP c_th acc else acc)
              th_b cs))
        in (k_b, th_clean) end

      val (k_cond, th_cond_clean) = build_loop_body gcond_tm bvar
      val (k_step, th_step_clean) = build_loop_body step_tm avar

      val th_comb = MATCH_MP hol2panV2CoreTheory.prog_tailrec_while_rule
        (LIST_CONJ [
          prove_str_neq cvar avar,
          prove_str_neq cvar bvar,
          prove_str_neq bvar avar,
          prove_k_lt_dim64 fuel,
          #shape_of_thm info_acc,
          th_init,
          th_cond_clean,
          th_step_clean
        ])
      val k_total = k_init + k_cond + fuel * (1 + k_step + k_cond)
      val th_final = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))) th_comb
      val p_tm = rand (rator (rator (concl th_final)))
    in (k_total, p_tm, th_final) end
  else if is_comb tm andalso is_const (fst (strip_comb tm))
          andalso is_registered_helper (fst (strip_comb tm)) then
    let
      val (f, args) = strip_comb tm
      val entry = Option.valOf (lookup_helper f)
    in
      case List.find (not o is_pure_exp_v2) args of
        SOME bad_arg =>
          let
            val tv = variant (free_vars tm) (mk_var (fresh_name "_arg", type_of bad_arg))
            fun repl [] = []
              | repl (a::rest) = if aconv a bad_arg then tv :: rest else a :: repl rest
            val body_tm = list_mk_comb (f, repl args)
            val lifted = boolSyntax.mk_let (mk_abs (tv, body_tm), bad_arg)
            val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (tv, body_tm), bad_arg] boolTheory.LET_THM))
            val (k, p_tm, th) = trans_prog_v2 s_tm env out_str lifted
          in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
      | NONE =>
          let
            val arg_res = map (trans_pure_v2 s_tm env) args
            val arg_exps = map fst arg_res
            val arg_ths = map snd arg_res
            val arg_vals = ListPair.map (fn (a, pi : ty_info) =>
                             mk_comb (#to_val_tm pi, a)) (args, #param_infos entry)
            val exp_list = listSyntax.mk_list (arg_exps, ``:panLang$exp``)
            val val_list = listSyntax.mk_list (arg_vals, pan_v_ty)
            val list_rel_exp = prove (
              list_mk_icomb (``list$LIST_REL``, [mk_icomb (``hol2panCore$exp_evals``, s_tm), exp_list, val_list]),
              simp arg_ths)
            val list_rel_sh = prove (
              list_mk_icomb (``list$LIST_REL``, [
                ``λ(vp:panLang$varname # panLang$shape) (a:64 panSem$v). SND vp = panSem$shape_of a``,
                #params_tm entry, val_list]),
              simp (map #shape_of_thm (#param_infos entry)))
            val distinct_th = EVAL (mk_icomb (``list$ALL_DISTINCT``,
              mk_icomb (``list$MAP (pair$FST : panLang$varname # panLang$shape -> panLang$varname)``,
                        #params_tm entry))) |> EQT_ELIM
            val ret_sh_th = ISPEC tm (#shape_of_thm (#ret_info entry))
            val code_h = mk_flookup_code s_tm entry
            val st_var = mk_var (fresh_name "_st_call", state_ty)
            val body_inst = ISPECL (args @ [st_var]) (#body_thm entry)
            val st_clk_h = ``^(st_var).clock >= ^(numSyntax.term_of_int (#wcet entry))``
            val st_loc_h = ``^(st_var).locals = finite_map$FEMPTY |++ list$ZIP (list$MAP pair$FST ^(#params_tm entry), ^(val_list))``
            val st_same_h = list_mk_icomb (``hol2panCore$same_non_locals``, [st_var, s_tm])
            val dep_code_hyps = map (fn (pnm, val_t) =>
              ``finite_map$FLOOKUP ^(s_tm).code ^(mk_mlstr pnm) = ^(val_t)``) (#code_deps entry)
            val body_step = prove (
              mk_forall (st_var, mk_imp (list_mk_conj [st_clk_h, st_loc_h, st_same_h],
                rand (concl body_inst))),
              rpt strip_tac
              \\ irule body_inst
              \\ fs [hol2panCoreTheory.same_non_locals_def, finite_mapTheory.FUPDATE_LIST_THM,
                     finite_mapTheory.FLOOKUP_UPDATE, listTheory.ZIP]
              \\ simp (map ASSUME dep_code_hyps))
            val th0 = MATCH_MP hol2panLoopTheory.prog_call_rule
              (LIST_CONJ [ASSUME code_h, distinct_th, list_rel_exp, list_rel_sh, ret_sh_th, body_step])
            val k_total = 1 + #wcet entry
            val th1 = ISPEC (mk_mlstr out_str) th0
            val th_final = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))) th1
            val p_tm = rand (rator (rator (concl th_final)))
          in (k_total, p_tm, th_final) end
    end
  else
    (case find_nonpure_sub is_pure_exp_v2 tm of
       SOME bad =>
         let
           val tv = variant (free_vars tm) (mk_var (fresh_name "_anf", type_of bad))
           val body_tm = replace_one_sub bad tv tm
           val lifted = boolSyntax.mk_let (mk_abs (tv, body_tm), bad)
           val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (tv, body_tm), bad] boolTheory.LET_THM))
           val (k, p_tm, th) = trans_prog_v2 s_tm env out_str lifted
         in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
     | NONE => reject ("cannot translate statement: " ^ tm_str tm));

(* ---- 9. Top-Level Certifying Translation APIs ---- *)

type trans_result = {
  name        : string,
  hol_const   : term,
  body_const  : term,
  decl_const  : term,
  body_def    : thm,
  decl_def    : thm,
  wcet        : int,
  wcet_thm    : thm,
  param_names : string list,
  param_types : hol_type list,
  param_infos : ty_info list,
  ret_type    : hol_type,
  ret_info    : ty_info,
  code_deps   : (string * term) list
};

fun collect_code_deps s_tm hyps =
  let
    val flookup_code_c =
      ``finite_map$FLOOKUP : (panLang$funname |-> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape)) -> panLang$funname -> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape) option``
    fun extract h =
      if is_eq h then
        let val l = lhs h in
          if is_comb l andalso is_comb (rator l) andalso
             same_const (rator (rator l)) flookup_code_c andalso
             aconv (rand (rator l)) ``^(s_tm).code``
          then SOME (stringSyntax.fromHOLstring (rand (rand l)), rhs h, h)
          else NONE
        end
      else NONE
  in List.mapPartial extract hyps end;

fun fresh_typed_var used_names base ty =
  let fun go n =
        let val nm = if n = 0 then base else base ^ Int.toString n in
          if List.exists (fn u => u = nm) used_names then go (n + 1)
          else mk_var (nm, ty)
        end
  in go 0 end;

fun translate_def (def_thm : thm) : trans_result =
  let
    val (f_const, params, rhs_tm) = check_v2_def false def_thm
    val fn_name = fst (dest_const f_const)
    val _ = reset_fresh ()
    val norm_eq = norm_term_v2 rhs_tm
    val norm_rhs = rhs (concl norm_eq)

    val param_infos = map (get_ty_info_v2 o type_of) params
    val ret_info = get_ty_info_v2 (type_of rhs_tm)
    val param_names =
      List.tabulate (length params, fn i =>
        "p" ^ Int.toString i ^ "_" ^ fst (dest_var (List.nth (params, i))))
    val env =
      List.tabulate (length params, fn i =>
        (List.nth (params, i), List.nth (param_names, i), List.nth (param_infos, i)))

    val out_str = "_ret"
    val used_names = map (fst o dest_var) (params @ all_vars norm_rhs)
    val s_var = fresh_typed_var used_names "s" state_ty
    val d_var = fresh_typed_var used_names "_d_ret" pan_v_ty
    val s_dec_out =
      ``^(s_var) with <| clock := ^(s_var).clock - 1; locals := ^(s_var).locals |+ (^(mk_mlstr out_str), ^(d_var)) |>``
    val s0_var = fresh_typed_var used_names "_s0" state_ty

    val (k_body, _, th_body_raw) = trans_prog_v2 s0_var env out_str norm_rhs
    val th_body_inst = INST [s0_var |-> s_dec_out] th_body_raw

    fun discharge_param (v_tm, nm_str, info : ty_info) t =
      let
        val val_tm = mk_comb (#to_val_tm info, v_tm)
        val old_h = mk_flookup_local s_var nm_str val_tm
        val new_h = mk_flookup_local s_dec_out nm_str val_tm
      in
        if List.exists (aconv new_h) (hyp t) then
          let
            val neq_th = prove_str_neq nm_str out_str
            val eq_th = prove (mk_imp (old_h, new_h), simp [finite_mapTheory.FLOOKUP_UPDATE, neq_th])
          in PROVE_HYP (UNDISCH eq_th) t end
        else t
      end

    val th_body_a = List.foldl (fn (e, t) => discharge_param e t) th_body_inst env
    val same_dec = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_dec_out, s_var]),
      simp [hol2panCoreTheory.same_non_locals_def])
    val th_body_b = PROVE_HYP same_dec (discharge_frame_code s_var s_dec_out (concl same_dec) th_body_a)
    val th_body_gen = GEN d_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d_var), #shape_tm ret_info)) th_body_b)

    val k_total = k_body + 1
    val clk_hyp = ``^(s_var).clock >= ^(numSyntax.term_of_int k_body) + 1``
    val ret_sh_th = ISPEC norm_rhs (#shape_of_thm ret_info)
    val th_ret0 = MATCH_MP hol2panCoreTheory.prog_return_body
      (LIST_CONJ [#no_named_thm ret_info, ret_sh_th, #size_le_thm ret_info, th_body_gen, ASSUME clk_hyp])

    val app_eq = TRANS (SYM norm_eq) (SYM (ISPECL params def_thm))
    val th_ret1 = PURE_ONCE_REWRITE_RULE [app_eq] th_ret0

    val k_plus_1_eq = numLib.REDUCE_CONV ``^(numSyntax.term_of_int k_body) + 1``
    val th_ret2 = PURE_REWRITE_RULE [k_plus_1_eq] th_ret1
    val clk_hyp_num = ``^(s_var).clock >= ^(numSyntax.term_of_int k_total)``
    val th_ret3 = PROVE_HYP (PURE_ONCE_REWRITE_RULE [SYM k_plus_1_eq] (ASSUME clk_hyp_num)) th_ret2

    val raw_body_tm =
      let val (_, ex_body) = dest_exists (concl th_ret3)
          val eval_eq = hd (strip_conj ex_body)
      in fst (pairSyntax.dest_pair (rand (lhs eval_eq))) end

    val body_name = fn_name ^ "_pan_body"
    val decl_name = fn_name ^ "_pan_decl"
    val body_def = Definition.new_definition (body_name ^ "_def",
      mk_eq (mk_var (body_name, ``:panLang$prog``), raw_body_tm))
    val body_const = lhs (concl body_def)

    val params_list_tm =
      listSyntax.mk_list (
        ListPair.map (fn (nm, info : ty_info) =>
          pairSyntax.mk_pair (mk_mlstr nm, #shape_tm info))
          (param_names, param_infos),
        ``:panLang$varname # panLang$shape``)

    val fun_decl_tm =
      ``panLang$Function <|
          name   := ^(mk_mlstr fn_name);
          inline := F;
          export := F;
          params := ^(params_list_tm);
          body   := ^(body_const);
          return := ^(#shape_tm ret_info)
        |>``
    val decl_def = Definition.new_definition (decl_name ^ "_def",
      mk_eq (mk_var (decl_name, ``:panLang$decl``), fun_decl_tm))
    val decl_const = lhs (concl decl_def)

    val th_with_const = REWRITE_RULE [SYM body_def] th_ret3

    val param_hyps =
      List.tabulate (length params, fn i =>
        let val v = List.nth (params, i)
            val nm = List.nth (param_names, i)
            val info = List.nth (param_infos, i)
        in mk_flookup_local s_var nm (mk_comb (#to_val_tm info, v)) end)
    val code_dep_triples = collect_code_deps s_var (hyp th_with_const)
    val code_hyps = map #3 code_dep_triples
    val all_ants = clk_hyp_num :: param_hyps @ code_hyps
    val ant_conj = list_mk_conj all_ants
    val ant_cs = CONJUNCTS (ASSUME ant_conj)
    val th_discharged =
      DISCH ant_conj
        (List.foldl (fn (c_th, acc) =>
           if List.exists (aconv (concl c_th)) (hyp acc) then PROVE_HYP c_th acc else acc)
           th_with_const ant_cs)
    val wcet_thm = GENL (params @ [s_var]) th_discharged
    val _ =
      if null (hyp wcet_thm) then ()
      else reject ("unexpected undischarged hypotheses in " ^ fn_name ^ ": " ^
                   String.concatWith "; " (map tm_str (hyp wcet_thm)))
    val saved_thm = save_thm (fn_name ^ "_pan_wcet", wcet_thm)

    val code_deps = map (fn (n, v, _) => (n, v)) code_dep_triples
    val _ = register_helper {
      hol_const = f_const, pan_name = fn_name,
      params_tm = params_list_tm, body_tm = body_const,
      decl_tm = decl_const, decl_def = decl_def, body_def = body_def,
      ret_sh_tm = #shape_tm ret_info,
      param_infos = param_infos, ret_info = ret_info,
      wcet = k_total, body_thm = saved_thm, code_deps = code_deps
    }
  in {
    name = fn_name, hol_const = f_const, body_const = body_const,
    decl_const = decl_const, body_def = body_def, decl_def = decl_def,
    wcet = k_total, wcet_thm = saved_thm,
    param_names = param_names, param_types = map type_of params,
    param_infos = param_infos, ret_type = type_of rhs_tm,
    ret_info = ret_info, code_deps = code_deps
  } end;

(* Register & prove equivalence of a fuel-indexed tail-recursive HOL4 definition
     (f 0 acc = acc) /\ (f (SUC fuel) acc = if gcond acc then f fuel (stepf acc) else acc)
   to `tailrec_while`, enabling automatic Pancake While-loop lowering with exact WCET! *)
fun register_tailrec_def (def_thm : thm) : thm =
  let
    val clauses = CONJUNCTS def_thm
    val _ = if length clauses = 2 then ()
            else reject ("tail-recursive definition must have 2 clauses (0 and SUC fuel): " ^ tm_str (concl def_thm))
    val c0 = snd (strip_forall (concl (el 1 clauses)))
    val c1 = snd (strip_forall (concl (el 2 clauses)))
    val (l0, r0) = dest_eq c0
    val (l1, r1) = dest_eq c1
    val (f0, args0) = strip_comb l0
    val (f1, args1) = strip_comb l1
    val _ = if is_const f0 andalso same_const f0 f1 andalso length args0 = 2 andalso length args1 = 2
            then ()
            else reject ("tail-recursive definition must have signature f (fuel:num) (acc:'a) : 'a")
    val acc_v = el 2 args1
    val fuel_v = rand (el 1 args1)
    val _ = if is_var acc_v andalso is_var fuel_v andalso aconv (el 2 args0) r0
            then ()
            else reject ("base clause of tail-recursive function must return acc unchanged")
    val (gcond_body, t_branch, f_branch) = boolSyntax.dest_cond r1
      handle HOL_ERR _ => reject ("SUC clause of tail-recursive function must be `if cond then f fuel (step acc) else acc`")
    val _ = if aconv f_branch acc_v then ()
            else reject ("else branch of tail-recursive function must return acc")
    val (tf, targs) = strip_comb t_branch
    val _ = if same_const tf f1 andalso length targs = 2 andalso aconv (el 1 targs) fuel_v then ()
            else reject ("then branch of tail-recursive function must be tail call `f fuel (step acc)`")
    val step_body = el 2 targs
    val acc_ty = type_of acc_v
    val _ = check_v2_type [] acc_ty
    val _ = check_v2_term false [acc_v] gcond_body
    val _ = check_v2_term false [acc_v] step_body
    val gcond_fn = mk_abs (acc_v, gcond_body)
    val step_fn = mk_abs (acc_v, step_body)
    val fv = mk_var ("fuel", numSyntax.num)
    val av = mk_var ("acc", acc_ty)
    val goal = list_mk_forall ([fv, av],
      mk_eq (list_mk_comb (f0, [fv, av]),
             list_mk_icomb (``hol2panV2Core$tailrec_while``, [fv, gcond_fn, step_fn, av])))
    val eq_th = prove (goal,
      Induct_on `fuel` \\ rw [def_thm, hol2panV2CoreTheory.tailrec_while_def])
    val fn_nm = fst (dest_const f0)
    val saved = save_thm (fn_nm ^ "_eq_tailrec_while", eq_th)
    val _ = tailrec_registry := { hol_const = f0, eq_while = saved } ::
              List.filter (fn e => not (same_const (#hol_const e) f0)) (!tailrec_registry)
  in saved end;

(* Translate a fuel-indexed tail-recursive definition directly at a fixed concrete fuel bound *)
fun translate_tailrec_def (def_thm : thm) (fuel : int) : trans_result =
  let
    val eq_th = register_tailrec_def def_thm
    val f_const = fst (strip_comb (lhs (snd (strip_forall (concl eq_th)))))
    val fn_name = fst (dest_const f_const)
    val acc_ty = type_of (el 2 (snd (strip_comb (lhs (snd (strip_forall (concl eq_th)))))))
    val acc_var = mk_var ("acc", acc_ty)
    val w_name = fn_name ^ "_f" ^ Int.toString fuel
    val wrap_def = Definition.new_definition (w_name ^ "_def",
      mk_eq (mk_comb (mk_var (w_name, acc_ty --> acc_ty), acc_var),
             list_mk_comb (f_const, [numSyntax.term_of_int fuel, acc_var])))
  in
    translate_def wrap_def
  end;

(* ---- 10. Constant Initial-State Pancake Expression Synthesis ---- *)

fun collect_rec_thms ty : thm list =
  let
    fun go t =
      let val inf = get_ty_info_v2 t in
        if can pairSyntax.dest_prod t then
          let val (t1, t2) = pairSyntax.dest_prod t in go t1 @ go t2 end
        else
          case #rec_data inf of
            SOME rd =>
              #acc_defs rd @ (TypeBase.updates_of t handle HOL_ERR _ => []) @
              List.concat (map (fn (_, fty) => go fty) (#fields rd))
          | NONE => []
      end
  in go ty end;

fun synth_const_exp tm : term * thm =
  let
    val ty = type_of tm
    val info = get_ty_info_v2 ty
    val s_var = mk_var ("st", ``:(64, panFrameSpec$frame_io) panSem$state``)
    fun build t =
      let val tty = type_of t in
        if wordsSyntax.is_word_literal t then
          let
            val n_tm = wordsSyntax.dest_word_literal t
            val c_tm = mk_comb (``panLang$Const``, intSyntax.term_of_int (Arbint.fromNat n_tm))
          in c_tm end
        else if aconv t T then ``panLang$Const 1``
        else if aconv t F then ``panLang$Const 0``
        else if is_thy_const "hol2panArena" "btab_empty" t then
          build (rhs (concl hol2panArenaTheory.btab_empty_def))
        else if is_thy_const "hol2panArena" "bvec_empty" t then
          build (rhs (concl hol2panArenaTheory.bvec_empty_def))
        else if is_const t andalso is_enum_ctor t then
          let
            val ed = Option.valOf (#enum_data (get_ty_info_v2 tty))
            val (_, idx, _) = Option.valOf (List.find (fn (c, _, _) => same_const c t) (#ctors ed))
          in mk_comb (``panLang$Const``, intSyntax.term_of_int (Arbint.fromInt idx)) end
        else if pairSyntax.is_pair t then
          let val (a, b) = pairSyntax.dest_pair t in
            mk_comb (``panLang$RStruct``, listSyntax.mk_list ([build a, build b], ``:panLang$exp``))
          end
        else if is_comb t andalso hol2panCheck.is_record_ctor (fst (strip_comb t)) then
          let val (_, args) = strip_comb t in
            mk_comb (``panLang$RStruct``, listSyntax.mk_list (map build args, ``:panLang$exp``))
          end
        else if is_comb t andalso hol2panCheck.is_record_updater (fst (strip_comb t)) then
          let
            val eq = norm_term_v2 t
          in build (rhs (concl eq)) end
        else reject ("cannot synthesize constant Pancake init_exp for: " ^ tm_str t)
      end
    val e_tm = build tm
    val rec_thms = collect_rec_thms ty
    val enum_defs =
      List.mapPartial (fn c =>
        let val ct = type_of c in
          if is_nullary_enum_ty ct then SOME (TypeBase.case_def_of ct) else NONE
        end handle HOL_ERR _ => NONE) (find_terms is_const tm)
    val eval_thm = prove (
      mk_forall (s_var, mk_eq (list_mk_icomb (``panSem$eval``, [s_var, e_tm]),
                               optionSyntax.mk_some (mk_comb (#to_val_tm info, tm)))),
      gen_tac
      \\ simp ([panSemTheory.eval_def, listTheory.OPT_MMAP_def, integer_wordTheory.i2w_pos,
                hol2panCoreTheory.w64_v_def, hol2panCoreTheory.w8_v_def,
                hol2panCoreTheory.bool_v_def, hol2panCoreTheory.pair_v_def,
                hol2panV2CoreTheory.w16_v_def, hol2panV2CoreTheory.w32_v_def,
                hol2panArenaTheory.arena_status_v_def, hol2panArenaTheory.btab_empty_def,
                hol2panArenaTheory.bvec_empty_def, combinTheory.K_THM]
               @ rec_thms @ enum_defs))
  in (e_tm, eval_thm) end;

(* ---- 11. Whole-Module Certifying Reactive Kernel Synthesizer ---- *)

type kernel_spec = {
  prefix    : string,
  helpers   : thm list,
  tailrecs  : (thm * int) list,
  step_def  : thm,
  init_def  : thm,
  baremetal : bool
};

type kernel_result = {
  step_res     : trans_result,
  pan_code_def : thm,
  pan_code_wf  : thm,
  pan_sem_thm  : thm,
  bm_sem_opt   : thm option
};

fun auto_arena_helpers (defs : thm list) : thm list =
  let
    val all_consts = List.concat (map (fn d => find_terms is_const (concl d)) defs)
    val already = map (fn d => fst (strip_comb (lhs (snd (strip_forall (concl d)))))) defs
    val candidates = [
      ("btab_lookup", hol2panArenaTheory.btab_lookup_def),
      ("btab_mem",    hol2panArenaTheory.btab_mem_def),
      ("btab_insert", hol2panArenaTheory.btab_insert_def),
      ("bvec_get",    hol2panArenaTheory.bvec_get_def),
      ("bvec_push",   hol2panArenaTheory.bvec_push_def)
    ]
    fun needed (nm, d) =
      List.exists (is_thy_const "hol2panArena" nm) all_consts andalso
      not (List.exists (is_thy_const "hol2panArena" nm) already)
  in
    map snd (List.filter needed candidates)
  end;

fun translate_kernel_module (cfg : kernel_spec) : kernel_result =
  let
    val pfx = #prefix cfg
    val _ = List.app (fn (tr_def, _) => ignore (register_tailrec_def tr_def)) (#tailrecs cfg)
    val arena_hs = auto_arena_helpers (#step_def cfg :: #helpers cfg)
    val helper_results = map translate_def (arena_hs @ #helpers cfg)
    val step_res = translate_def (#step_def cfg)

    val init_def = #init_def cfg
    val init_const = lhs (concl init_def)
    val init_rhs = rhs (concl init_def)
    val st_ty = type_of init_const
    val st_info = get_ty_info_v2 st_ty

    val st_sh_def = Definition.new_definition (pfx ^ "st_sh_def",
      mk_eq (mk_var (pfx ^ "st_sh", shape_ty), #shape_tm st_info))
    val st_sh_c = lhs (concl st_sh_def)

    val (init_exp_raw, init_eval_th) = synth_const_exp init_rhs
    val init_exp_def = Definition.new_definition (pfx ^ "init_exp_def",
      mk_eq (mk_var (pfx ^ "init_exp", ``:panLang$exp``), init_exp_raw))
    val init_exp_c = lhs (concl init_exp_def)

    val step_nm_ml = mk_mlstr (#name step_res)
    val main_decl_tm = list_mk_comb (``panFrameRunner$pan_frame64_main_decl``,
                         [step_nm_ml, st_sh_c, init_exp_c])
    val all_decls = main_decl_tm :: (#decl_const step_res) :: map #decl_const helper_results
    val pan_code_def = Definition.new_definition (pfx ^ "pan_code_def",
      mk_eq (mk_var (pfx ^ "pan_code", ``:panLang$decl list``),
             listSyntax.mk_list (all_decls, ``:panLang$decl``)))
    val pan_code_c = lhs (concl pan_code_def)

    val all_decl_defs = (#decl_def step_res) :: map #decl_def helper_results
    val all_body_defs = (#body_def step_res) :: map #body_def helper_results

    (* 1. Prove <prefix>pan_code_wf *)
    val wf_goal =
      ``pan_to_targetProof$pancake_good_code ^(pan_code_c) ∧
        pan_to_wordProof$distinct_params (panLang$functions ^(pan_code_c)) ∧
        list$ALL_DISTINCT (list$MAP pair$FST (panLang$functions ^(pan_code_c))) ∧
        panLang$size_of_eids ^(pan_code_c) < words$dimword (:64) ∧
        pan_globals$dec_shapes ^(pan_code_c) = [] ∧
        panSem$decs_stcnames [] ^(pan_code_c) = SOME []``
    val wf_thm = save_thm (pfx ^ "pan_code_wf",
      prove (wf_goal,
        PURE_REWRITE_TAC ([pan_code_def, panFrameRunnerTheory.pan_frame64_main_decl_def,
                           st_sh_def, init_exp_def,
                           panFrameRunnerTheory.pan_frame64_body_def,
                           panFrame64RunnerTheory.pan_frame64_while_def,
                           panFrame64RunnerTheory.pan_frame64_while_body_def,
                           panFrame64RunnerTheory.pan_frame64_sh_def,
                           panFrameRunnerTheory.pan_load_le64_exp_def,
                           panFrameRunnerTheory.pan_store_le64_prog_def,
                           pan_to_targetProofTheory.pancake_good_code_def,
                           panLangTheory.functions_def, panLangTheory.size_of_eids_def,
                           pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
                          @ all_decl_defs @ all_body_defs)
        \\ EVAL_TAC \\ simp []))

    (* Prove target-independent reactive semantics over any valid initial state s0 *)
    val s0_v   = mk_var ("s0", ``:(64, panFrameSpec$frame_io) panSem$state``)
    val io_v   = mk_var ("io", ``:panFrameSpec$frame_io``)
    val evs_v  = mk_var ("evs", ``:ffi$io_event list``)
    val p0_ml = mk_mlstr (el 1 (#param_names step_res))
    val p1_ml = mk_mlstr (el 2 (#param_names step_res))
    val wcet_tm = numSyntax.term_of_int (#wcet step_res)
    val to_st_tm = #to_val_tm st_info
    val pan_f64_v_eq = prove (
      mk_eq (#to_val_tm (el 2 (#param_infos step_res)), ``panFrame64Runner$pan_frame64_v``),
      simp [FUN_EQ_THM, panFrame64RunnerTheory.pan_frame64_v_def, hol2panCoreTheory.w64_v_def])

    (* Build s_init code fmap dynamically from main + step + helpers *)
    val main_code_entry =
      pairSyntax.mk_pair (``«main»``,
        pairSyntax.list_mk_pair [
          ``[]:(panLang$varname # panLang$shape) list``,
          list_mk_comb (``panFrameRunner$pan_frame64_body``, [step_nm_ml, st_sh_c, init_exp_c]),
          ``panLang$One``])
    val step_code_entry =
      pairSyntax.mk_pair (step_nm_ml,
        pairSyntax.list_mk_pair [
          listSyntax.mk_list ([
            pairSyntax.mk_pair (p0_ml, st_sh_c),
            pairSyntax.mk_pair (p1_ml, ``panFrame64Runner$pan_frame64_sh``)],
            ``:panLang$varname # panLang$shape``),
          #body_const step_res,
          ``panLang$Comb [^(st_sh_c); panFrame64Runner$pan_frame64_sh]``])
    val helper_code_entries = map (fn (hr : trans_result) =>
      let
        val h_ps = listSyntax.mk_list (
          ListPair.map (fn (nm, inf : ty_info) => pairSyntax.mk_pair (mk_mlstr nm, #shape_tm inf))
            (#param_names hr, #param_infos hr),
          ``:panLang$varname # panLang$shape``)
      in
        pairSyntax.mk_pair (mk_mlstr (#name hr),
          pairSyntax.list_mk_pair [h_ps, #body_const hr, #shape_tm (#ret_info hr)])
      end) helper_results
    val code_fmap =
      List.foldl (fn (entry, fm) => ``finite_map$FUPDATE ^(fm) ^(entry)``)
        ``finite_map$FEMPTY : panLang$funname |-> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape)``
        (main_code_entry :: step_code_entry :: helper_code_entries)

    val any_conjs = [
      ``panSem$semantics_decls ^(s0_v) «main» ^(pan_code_c) = ffi$Terminate ffi$Success ^(evs_v)``,
      ``panFrameSpec$stop_after_err 64 ^(evs_v)``,
      ``panFrameSpec$sent_frames_of 64 «send64» ^(evs_v) =
          panFrameSpec$limit_frames ^(io_v).write_limit
            (pair$SND (panFrameSpec$frame64_run ^(#hol_const step_res) ^(init_const) ^(io_v).inputs))``,
      ``^(io_v).write_limit = NONE ⇒ ∃e. MEM e ^(evs_v) ∧ panFrameSpec$event_is_err 64 e``
    ]
    val any_pre = list_mk_conj [
      ``^(s0_v).be = F``,
      ``^(s0_v).code = finite_map$FEMPTY``,
      ``^(s0_v).ffi = panFrameSpec$frame64_ffi ^(io_v)``,
      ``panFrameRunner$buf_mem_ok (^(s0_v).base_addr + 64w) ^(s0_v).memaddrs 65``,
      ``^(io_v).outputs = []``,
      ``list$EVERY (λf:word8 list. list$LENGTH f = 64) ^(io_v).inputs``
    ]
    val any_goal = list_mk_forall ([s0_v, io_v], mk_imp (any_pre, mk_exists (evs_v, list_mk_conj any_conjs)))

    val any_tac =
      rpt strip_tac
      \\ qabbrev_tac `s_init = s0 with <| structs := []; code := ^(code_fmap) |>`
      \\ `panSem$evaluate_decls (s0 with structs := []) ^(pan_code_c) = SOME s_init` by (
           simp ([pan_code_def, panFrameRunnerTheory.pan_frame64_main_decl_def,
                  st_sh_def, panFrame64RunnerTheory.pan_frame64_sh_def,
                  panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def,
                  Abbr `s_init`, panSemTheory.state_component_equality] @ all_decl_defs))
      \\ qspecl_then [`io`, `^(init_const)`, `^(#hol_const step_res)`, `^(to_st_tm)`, `^(st_sh_c)`,
                      `^(init_exp_c)`, `^(step_nm_ml)`, `^(p0_ml)`, `^(p1_ml)`,
                      `^(#body_const step_res)`, `^(wcet_tm)`, `^(pan_code_c)`, `s0`, `s_init`]
           mp_tac panFrame64RunnerTheory.pan_frame64_semantics_decls
      \\ impl_tac
      >- (
        simp [wf_thm, st_sh_def, init_exp_def, init_def, init_eval_th,
              #no_named_thm st_info, #shape_of_thm st_info,
              Abbr `s_init`, finite_mapTheory.FLOOKUP_UPDATE]
        \\ rpt strip_tac
        \\ qspecl_then [`x`, `f`, `st`] mp_tac (#wcet_thm step_res)
        \\ fs [pan_f64_v_eq, panFrame64RunnerTheory.pan_frame64_v_def,
               hol2panCoreTheory.w64_v_def, hol2panCoreTheory.pair_v_def,
               finite_mapTheory.FLOOKUP_UPDATE, st_sh_def,
               panFrame64RunnerTheory.pan_frame64_sh_def])
      \\ strip_tac \\ qexists_tac `evs` \\ simp []

    val pan_sem_any_thm = save_thm (pfx ^ "pan_semantics_any", prove (any_goal, any_tac))

    (* Instantiate target-specific reactive semantics (Linux or Bare-metal) in 4 lines *)
    fun prove_reactive_sem is_bm thm_name =
      let
        val memf_v = mk_var ("memf", ``:word64 -> word8``)
        val init_state_c =
          if is_bm then prim_mk_const {Thy = "panBaremetalCompose", Name = "bm_pan_init_state"}
          else ``panCompileLift$pan_init_state``
        val init_state_def =
          if is_bm then DB.fetch "panBaremetalCompose" "bm_pan_init_state_def"
          else panCompileLiftTheory.pan_init_state_def
        val buf_ok_th =
          if is_bm then DB.fetch "panBaremetalCompose" "bm_slot_buf_mem_ok"
          else panSlotUtilTheory.pan_slot_buf_mem_ok
        val s0_app = list_mk_icomb (init_state_c, [memf_v, mk_comb (``panFrameSpec$frame64_ffi``, io_v)])
        val base_conjs = [
          ``panSem$semantics_decls ^(s0_app) «main» ^(pan_code_c) = ffi$Terminate ffi$Success ^(evs_v)``,
          ``panFrameSpec$stop_after_err 64 ^(evs_v)``,
          ``panFrameSpec$sent_frames_of 64 «send64» ^(evs_v) =
              panFrameSpec$limit_frames ^(io_v).write_limit
                (pair$SND (panFrameSpec$frame64_run ^(#hol_const step_res) ^(init_const) ^(io_v).inputs))``
        ]
        val full_conjs =
          if is_bm then
            base_conjs @ [``^(io_v).write_limit = NONE ⇒ ∃e. MEM e ^(evs_v) ∧ panFrameSpec$event_is_err 64 e``]
          else base_conjs
        val goal = list_mk_forall ([memf_v, io_v],
          mk_imp (``^(io_v).outputs = [] ∧ list$EVERY (λf:word8 list. list$LENGTH f = 64) ^(io_v).inputs``,
                  mk_exists (evs_v, list_mk_conj full_conjs)))
        val inst_tac =
          rpt strip_tac
          \\ qspecl_then [`^(s0_app)`, `io`] mp_tac pan_sem_any_thm
          \\ impl_tac >- simp [init_state_def, buf_ok_th]
          \\ strip_tac \\ qexists_tac `evs` \\ simp []
      in
        save_thm (thm_name, prove (goal, inst_tac))
      end

    val pan_sem_thm = prove_reactive_sem false (pfx ^ "pan_semantics")
    val bm_sem_opt =
      if #baremetal cfg then SOME (prove_reactive_sem true (pfx ^ "bm_pan_semantics"))
      else NONE
  in {
    step_res = step_res,
    pan_code_def = pan_code_def,
    pan_code_wf = wf_thm,
    pan_sem_thm = pan_sem_thm,
    bm_sem_opt = bm_sem_opt
  } end;

end;
