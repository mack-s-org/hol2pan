(*
  hol2panType: Certifying Type -> Pancake Shape & Value Encoder Synthesis.

  Maps :word64, :word8, :bool, nested pairs, and arbitrary flat single-constructor
  Datatype records to:
    - Pancake shape (One / Comb [...]) with proved `no_named` and `size_of_shape <= 32`
    - Value encoder `to_val : ty -> 64 panSem$v`
    - Proved `shape_of_thm : |- !x. shape_of (to_val x) = shape`
    - For flat records: proved constructor/accessor/updater LCF lemmas on the fly.
*)
structure hol2panType =
struct

open HolKernel Parse boolLib bossLib;
open panLangTheory panSemTheory hol2panCoreTheory;

val word64_ty = wordsSyntax.mk_int_word_type 64;
val word8_ty  = wordsSyntax.mk_int_word_type 8;
val pan_v_ty  = ``:64 panSem$v``;
val shape_ty  = ``:panLang$shape``;

type rec_info = {
  ctor         : term,
  fields       : (string * hol_type) list,
  accessors    : term list,
  acc_thms     : thm list,   (* |- exp_evals s e (to_val r) ==> exp_evals s (RField i e) (to_val_i (acc_i r)) *)
  ctor_thm     : thm,        (* |- exp_evals s e0 (to_val_0 x0) /\ ... ==> exp_evals s (RStruct [...]) (to_val (Ctor x0 ...)) *)
  upd_rewrites : thm list    (* |- fupd (K v) r = Ctor (acc0 r) ... v ... *)
};

type ty_info = {
  hol_ty       : hol_type,
  shape_tm     : term,
  to_val_tm    : term,        (* : hol_ty -> 64 panSem$v *)
  shape_of_thm : thm,         (* |- !x. shape_of (to_val x) = shape_tm *)
  no_named_thm : thm,         (* |- no_named shape_tm *)
  size_le_thm  : thm,         (* |- size_of_shape shape_tm <= 32 *)
  word_size    : int,
  rec_data     : rec_info option
};

val cache : (hol_type * ty_info) list ref = ref [];

fun lookup_cache ty =
  Option.map snd (List.find (fn (t, _) => t = ty) (!cache));

fun prove_no_named sh_tm =
  EVAL (mk_icomb (``hol2panCore$no_named``, sh_tm))
  |> EQT_ELIM;

fun prove_size_le32 sh_tm =
  let
    val goal = numSyntax.mk_leq (mk_icomb (``panLang$size_of_shape``, sh_tm),
                                 numSyntax.term_of_int 32)
  in
    EVAL goal |> EQT_ELIM
  end;

fun get_ty_info ty : ty_info =
  case lookup_cache ty of
    SOME info => info
  | NONE =>
    let
      val info =
        if ty = word64_ty then
          let
            val sh = ``panLang$One``
          in {
            hol_ty = ty,
            shape_tm = sh,
            to_val_tm = ``hol2panCore$w64_v``,
            shape_of_thm = cj 1 hol2panCoreTheory.shape_of_simps,
            no_named_thm = prove_no_named sh,
            size_le_thm = prove_size_le32 sh,
            word_size = 1,
            rec_data = NONE
          } end
        else if ty = word8_ty then
          let
            val sh = ``panLang$One``
          in {
            hol_ty = ty,
            shape_tm = sh,
            to_val_tm = ``hol2panCore$w8_v``,
            shape_of_thm = cj 2 hol2panCoreTheory.shape_of_simps,
            no_named_thm = prove_no_named sh,
            size_le_thm = prove_size_le32 sh,
            word_size = 1,
            rec_data = NONE
          } end
        else if ty = bool then
          let
            val sh = ``panLang$One``
          in {
            hol_ty = ty,
            shape_tm = sh,
            to_val_tm = ``hol2panCore$bool_v``,
            shape_of_thm = cj 3 hol2panCoreTheory.shape_of_simps,
            no_named_thm = prove_no_named sh,
            size_le_thm = prove_size_le32 sh,
            word_size = 1,
            rec_data = NONE
          } end
        else if can pairSyntax.dest_prod ty then
          let
            val (t1, t2) = pairSyntax.dest_prod ty
            val i1 = get_ty_info t1
            val i2 = get_ty_info t2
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
            hol_ty = ty,
            shape_tm = sh,
            to_val_tm = tv,
            shape_of_thm = sh_thm,
            no_named_thm = prove_no_named sh,
            size_le_thm = if sz <= 32 then prove_size_le32 sh else TRUTH,
            word_size = sz,
            rec_data = NONE
          } end
        else
          build_record_info ty
    in
      cache := (ty, info) :: (!cache);
      info
    end

and build_record_info ty : ty_info =
  let
    val flds = TypeBase.fields_of ty
    val ctor = hd (TypeBase.constructors_of ty)
    val acc_defs = TypeBase.accessors_of ty
    val upd_defs = TypeBase.updates_of ty
    val nchot = TypeBase.nchotomy_of ty
    val fld_infos = map (fn (nm, fi : TypeBase.rcd_fieldinfo) => (nm, #ty fi, get_ty_info (#ty fi))) flds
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
      gen_tac
      \\ simp [panSemTheory.shape_of_def]
      \\ simp (map (fn (_, _, fi) => #shape_of_thm fi) fld_infos))

    val s_var = mk_var ("s", ``:(64,'ffi) panSem$state``)
    val e_var = mk_var ("e", ``:panLang$exp``)

    (* Accessor projection theorems: |- !s e r. exp_evals s e (to_val r) ==> exp_evals s (RField i e) (to_val_i (acc_i r)) *)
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
            rpt strip_tac
            \\ fs []
            \\ drule hol2panCoreTheory.exp_rfield
            \\ disch_then (mp_tac o SPEC (numSyntax.term_of_int idx))
            \\ simp [])
        end)

    (* Constructor theorem: |- !s e0.. x0... exp_evals s e0 (tv0 x0) /\ ... ==> exp_evals s (RStruct [e0;...]) (to_val (Ctor x0 ...)) *)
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
      rpt strip_tac
      \\ simp acc_defs
      \\ irule hol2panCoreTheory.exp_rstruct_list
      \\ simp [])

    (* Record update rewrite theorems: |- !v r. field_fupd (K v) r = Ctor (acc0 r) ... v ... *)
    val upd_rewrites =
      List.tabulate (length upd_defs, fn idx =>
        let
          val upd_th = List.nth (upd_defs, idx)
          val upd_c = rator (rator (lhs (snd (strip_forall (concl upd_th)))))
          val (_, fty, _) = List.nth (fld_infos, idx)
          val v_var = mk_var ("v", fty)
          val lhs_u = list_mk_comb (upd_c, [combinSyntax.mk_K_1 (v_var, fty), r_var])
          val rhs_args = List.tabulate (length acc_consts, fn j =>
                           if j = idx then v_var else mk_comb (List.nth (acc_consts, j), r_var))
          val rhs_u = list_mk_comb (ctor, rhs_args)
          val goal = list_mk_forall ([v_var, r_var], mk_eq (lhs_u, rhs_u))
        in
          prove (goal,
            rpt gen_tac
            \\ mp_tac (SPEC r_var nchot) \\ strip_tac
            \\ simp (acc_defs @ upd_defs))
        end)
  in {
    hol_ty = ty,
    shape_tm = sh,
    to_val_tm = to_val_tm,
    shape_of_thm = sh_thm,
    no_named_thm = prove_no_named sh,
    size_le_thm = if sz <= 32 then prove_size_le32 sh else TRUTH,
    word_size = sz,
    rec_data = SOME {
      ctor = ctor,
      fields = map (fn (nm, fty, _) => (nm, fty)) fld_infos,
      accessors = acc_consts,
      acc_thms = acc_thms,
      ctor_thm = ctor_thm,
      upd_rewrites = upd_rewrites
    }
  } end;

end;
