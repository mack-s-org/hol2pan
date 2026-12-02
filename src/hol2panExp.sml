(*
  hol2panExp: Certifying LCF Expression & Statement Translator (HOL4 -> panLang).

  Synthesizes Pancake ASTs and exact WCET/correctness theorems via pure forward
  LCF inference over hol2panCoreTheory and hol2panLoopTheory rules.
*)
structure hol2panExp =
struct

open HolKernel Parse boolLib bossLib;
open panLangTheory panSemTheory hol2panCoreTheory hol2panLoopTheory;

val word64_ty = hol2panType.word64_ty;
val word8_ty  = hol2panType.word8_ty;
val state_ty  = ``:(64,'ffi) panSem$state``;

type helper_entry = {
  hol_const   : term,
  pan_name    : string,
  params_tm   : term,      (* (varname # shape) list *)
  body_tm     : term,      (* panLang$prog *)
  ret_sh_tm   : term,      (* panLang$shape *)
  param_infos : hol2panType.ty_info list,
  ret_info    : hol2panType.ty_info,
  wcet        : int,
  body_thm    : thm,       (* |- !x1..xn s. s.clock >= K /\ FLOOKUP s.locals ... /\ code_hyps ==> ?s'. evaluate (body, s) = (SOME (Return (to_val (f x1..xn))), s') /\ s'.clock >= s.clock - K /\ same_non_locals s' s *)
  code_deps   : (string * term) list (* (pan_name, SOME (params, body, rsh)) *)
};

val helper_registry : helper_entry list ref = ref [];

fun register_helper (e : helper_entry) =
  helper_registry := e :: List.filter (fn x => not (same_const (#hol_const x) (#hol_const e))) (!helper_registry);

fun lookup_helper c =
  List.find (fn e => same_const (#hol_const e) c) (!helper_registry);

fun is_registered_helper c = Option.isSome (lookup_helper c);

val strlit_c = rator ``«»``;
fun mk_mlstr s = mk_comb (strlit_c, stringSyntax.fromMLstring s);

val fresh_counter = ref 0;
fun reset_fresh () = (fresh_counter := 0);
fun fresh_name pfx =
  let val n = !fresh_counter in
    fresh_counter := n + 1;
    pfx ^ Int.toString n
  end;

(* Normalize let-pair patterns and record `with field := v` updates via pure LCF CONV. *)
fun norm_term_conv tm =
  let
    fun step t =
      if boolSyntax.is_let t then
        let
          val (f, arg) = boolSyntax.dest_let t
        in
          if not (is_abs f) andalso pairSyntax.is_pabs f then
            let
              val (pat, body) = pairSyntax.dest_pabs f
              val p_var = variant (free_vars t) (mk_var ("_p", type_of arg))
              fun bind_pat pat_tm src_tm b =
                if is_var pat_tm then
                  boolSyntax.mk_let (mk_abs (pat_tm, b), src_tm)
                else if pairSyntax.is_pair pat_tm then
                  let
                    val (p1, p2) = pairSyntax.dest_pair pat_tm
                    val b2 = bind_pat p2 (pairSyntax.mk_snd src_tm) b
                  in bind_pat p1 (pairSyntax.mk_fst src_tm) b2 end
                else failwith "unsupported pattern in let"
              val rhs_t = boolSyntax.mk_let (mk_abs (p_var, bind_pat pat p_var body), arg)
              val eq_th = prove (mk_eq (t, rhs_t),
                simp [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND])
            in
              TRANS eq_th (step rhs_t)
            end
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
          if is_const hd_c andalso hol2panCheck.is_record_updater hd_c andalso length args = 2 then
            let
              val ty = type_of t
              val info = hol2panType.get_ty_info ty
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
              val is_arb = is_const base_tm andalso
                           let val {Thy = bt, Name = bn, ...} = dest_thy_const base_tm
                           in bt = "bool" andalso bn = "ARB" end
              val ctor_args = ListPair.map (fn (uc, acc_c) =>
                case List.find (fn (c, _) => same_const c uc) upds of
                  SOME (_, v_tm) => v_tm
                | NONE => mk_comb (acc_c, base_tm)) (upd_consts, #accessors rdata)
              val target_tm = list_mk_comb (#ctor rdata, ctor_args)
              val rw_th = prove (mk_eq (t, target_tm),
                mp_tac (ISPEC base_tm nchot) \\ strip_tac
                \\ pop_assum SUBST1_TAC
                \\ REWRITE_TAC (acc_defs @ upd_defs @ [combinTheory.K_THM]))
              val t' = rhs (concl rw_th)
            in TRANS rw_th (step t') end
          else if is_const hd_c andalso #Thy (dest_thy_const hd_c) = "arithmetic"
                  andalso #Name (dest_thy_const hd_c) = "FUNPOW" andalso length args = 3 then
            let
              val [step_fn, k_tm, init_tm] = args
              val init_th = step init_tm
              val step_th =
                if is_abs step_fn then
                  let val (v, b) = dest_abs step_fn in ABS v (step b) end
                else if pairSyntax.is_pabs step_fn then
                  let
                    val (pat, body) = pairSyntax.dest_pabs step_fn
                    val p_var = variant (free_vars step_fn) (mk_var ("_st", type_of init_tm))
                    fun bind_pat pat_tm src_tm b =
                      if is_var pat_tm then
                        boolSyntax.mk_let (mk_abs (pat_tm, b), src_tm)
                      else if pairSyntax.is_pair pat_tm then
                        let
                          val (p1, p2) = pairSyntax.dest_pair pat_tm
                          val b2 = bind_pat p2 (pairSyntax.mk_snd src_tm) b
                        in bind_pat p1 (pairSyntax.mk_fst src_tm) b2 end
                      else failwith "unsupported pattern in FUNPOW"
                    val rhs_fn = mk_abs (p_var, bind_pat pat p_var body)
                    val fn_eq = prove (mk_eq (step_fn, rhs_fn),
                      rw [FUN_EQ_THM, pairTheory.FORALL_PROD, LET_THM])
                  in TRANS fn_eq (let val (v, b) = dest_abs rhs_fn in ABS v (step b) end) end
                else REFL step_fn
              val t1 = MK_COMB (AP_THM (AP_TERM hd_c step_th) k_tm, init_th)
            in t1 end
          else
            let
              val (f, x) = dest_comb t
            in MK_COMB (step f, step x) end
        end
      else if is_abs t then
        let val (v, b) = dest_abs t in ABS v (step b) end
      else REFL t
  in
    step tm
  end;

(* Fast syntactic check for pure expressions (no control flow, let, FUNPOW, or helper calls) *)
fun is_pure_exp tm =
  if is_var tm orelse wordsSyntax.is_word_literal tm orelse aconv tm T orelse aconv tm F then true
  else if boolSyntax.is_let tm orelse boolSyntax.is_cond tm then false
  else if pairSyntax.is_pair tm then
    let val (a, b) = pairSyntax.dest_pair tm in is_pure_exp a andalso is_pure_exp b end
  else if pairSyntax.is_fst tm orelse pairSyntax.is_snd tm then is_pure_exp (rand tm)
  else if boolSyntax.is_neg tm then is_pure_exp (boolSyntax.dest_neg tm)
  else if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm then
    let val (a, b) = if boolSyntax.is_conj tm then boolSyntax.dest_conj tm else boolSyntax.dest_disj tm
    in is_pure_exp a andalso is_pure_exp b end
  else if is_eq tm then
    let val (a, b) = dest_eq tm in is_pure_exp a andalso is_pure_exp b end
  else if is_comb tm then
    let val (f, args) = strip_comb tm in
      if is_const f then
        let val {Thy, Name, ...} = dest_thy_const f in
          if Thy = "arithmetic" andalso Name = "FUNPOW" then false
          else if is_registered_helper f then false
          else if Thy = "words" andalso (Name = "word_lsl" orelse Name = "word_lsr"
                                         orelse Name = "word_asr" orelse Name = "word_ror") then
            is_pure_exp (hd args)
          else if Thy = "words" andalso Name = "word_extract" then
            is_pure_exp (List.nth (args, 2))
          else
            List.all is_pure_exp args
        end
      else false
    end
  else false;

fun prove_str_neq s1 s2 =
  EVAL (mk_neg (mk_eq (mk_mlstr s1, mk_mlstr s2))) |> EQT_ELIM;

fun prove_num_lt n m =
  EVAL (numSyntax.mk_less (numSyntax.term_of_int n, numSyntax.term_of_int m)) |> EQT_ELIM;

fun prove_k_lt_dim64 k =
  EVAL (numSyntax.mk_less (numSyntax.term_of_int k, ``dimword (:64)``)) |> EQT_ELIM;

fun mk_flookup_local s_tm nm_str val_tm =
  ``finite_map$FLOOKUP ^(s_tm).locals ^(mk_mlstr nm_str) = SOME ^(val_tm)``;

fun mk_flookup_code s_tm (e : helper_entry) =
  let
    val tuple_tm = pairSyntax.list_mk_pair [#params_tm e, #body_tm e, #ret_sh_tm e]
  in
    ``finite_map$FLOOKUP ^(s_tm).code ^(mk_mlstr (#pan_name e)) = SOME ^(tuple_tm)``
  end;

(* ---- Pure Expression Translator ---- *)
fun trans_pure s_tm env tm : term * thm =
  if is_var tm then
    (case List.find (fn (v, _, _) => aconv v tm) env of
       SOME (_, nm, info) =>
         let
           val v_tm = mk_comb (#to_val_tm info, tm)
           val h = ASSUME (mk_flookup_local s_tm nm v_tm)
           val th = MATCH_MP hol2panCoreTheory.exp_var_local h
           val e = list_mk_comb (``panLang$Var``, [``panLang$Local``, mk_mlstr nm])
         in (e, th) end
     | NONE => failwith ("hol2panExp: unbound variable " ^ fst (dest_var tm)))
  else if wordsSyntax.is_word_literal tm then
    let
      val ty = type_of tm
    in
      if ty = word64_ty then
        let
          val th0 = ISPECL [s_tm, tm] hol2panCoreTheory.exp_const_w64
          val th = CONV_RULE (RATOR_CONV (RAND_CONV (RAND_CONV (RAND_CONV EVAL)))) th0
          val e = rand (rator (concl th))
        in (e, th) end
      else if ty = word8_ty then
        let
          val th0 = ISPECL [s_tm, tm] hol2panCoreTheory.exp_const_w8
          val th = CONV_RULE (RATOR_CONV (RAND_CONV (RAND_CONV (RAND_CONV EVAL)))) th0
          val e = rand (rator (concl th))
        in (e, th) end
      else failwith "hol2panExp: unsupported word literal width"
    end
  else if aconv tm T then
    (``panLang$Const 1``, ISPEC s_tm (cj 1 hol2panCoreTheory.exp_const_bool))
  else if aconv tm F then
    (``panLang$Const 0``, ISPEC s_tm (cj 2 hol2panCoreTheory.exp_const_bool))
  else if pairSyntax.is_pair tm then
    let
      val (a, b) = pairSyntax.dest_pair tm
      val (_, th1) = trans_pure s_tm env a
      val (_, th2) = trans_pure s_tm env b
      val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_pair_fst_snd) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if pairSyntax.is_fst tm then
    let
      val (_, th1) = trans_pure s_tm env (rand tm)
      val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_pair_fst_snd) th1
    in (rand (rator (concl th)), th) end
  else if pairSyntax.is_snd tm then
    let
      val (_, th1) = trans_pure s_tm env (rand tm)
      val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_pair_fst_snd) th1
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_neg tm then
    let
      val (_, th1) = trans_pure s_tm env (boolSyntax.dest_neg tm)
      val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_bool_ops) th1
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_conj tm then
    let
      val (a, b) = boolSyntax.dest_conj tm
      val (_, th1) = trans_pure s_tm env a
      val (_, th2) = trans_pure s_tm env b
      val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_bool_ops) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if boolSyntax.is_disj tm then
    let
      val (a, b) = boolSyntax.dest_disj tm
      val (_, th1) = trans_pure s_tm env a
      val (_, th2) = trans_pure s_tm env b
      val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_bool_ops) (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if is_eq tm then
    let
      val (a, b) = dest_eq tm
      val ty = type_of a
      val (_, th1) = trans_pure s_tm env a
      val (_, th2) = trans_pure s_tm env b
      val rule =
        if ty = word64_ty then cj 1 hol2panCoreTheory.exp_cmp_w64
        else if ty = word8_ty then cj 9 hol2panCoreTheory.exp_w8_ops
        else if ty = bool then cj 4 hol2panCoreTheory.exp_bool_ops
        else failwith ("hol2panExp: equality only supported on word64/word8/bool, not " ^ hol2panCheck.ty_str ty)
      val th = MATCH_MP rule (CONJ th1 th2)
    in (rand (rator (concl th)), th) end
  else if is_comb tm then
    let
      val (f, args) = strip_comb tm
      val {Thy, Name, ...} = dest_thy_const f
      val ty = type_of tm
    in
      if Thy = "words" andalso ty = word64_ty then
        (case (Name, args) of
           ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_add_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_sub_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_2comp", [a]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val th = MATCH_MP hol2panCoreTheory.exp_neg_w64 t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_mul_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_and_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_or_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP hol2panCoreTheory.exp_xor_w64 (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val th = MATCH_MP hol2panCoreTheory.exp_not_w64 t1
             in (rand (rator (concl th)), th) end
         | ("word_lsl", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure s_tm env a
                 val lt_th = prove_num_lt n 64
                 val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_shift_w64) (CONJ lt_th t1)
             in (rand (rator (concl th)), th) end
         | ("word_lsr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure s_tm env a
                 val lt_th = prove_num_lt n 64
                 val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_shift_w64) (CONJ lt_th t1)
             in (rand (rator (concl th)), th) end
         | ("word_asr", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure s_tm env a
                 val lt_th = prove_num_lt n 64
                 val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_shift_w64) (CONJ lt_th t1)
             in (rand (rator (concl th)), th) end
         | ("word_ror", [a, n_tm]) =>
             let val n = numSyntax.int_of_term n_tm
                 val (_, t1) = trans_pure s_tm env a
                 val lt_th = prove_num_lt n 64
                 val th = MATCH_MP (cj 4 hol2panCoreTheory.exp_shift_w64) (CONJ lt_th t1)
             in (rand (rator (concl th)), th) end
         | ("w2w", [a]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val th = MATCH_MP (cj 1 hol2panCoreTheory.exp_w8_ops) t1
             in (rand (rator (concl th)), th) end
         | _ => failwith ("hol2panExp: unsupported word64 op " ^ Name))
      else if Thy = "words" andalso ty = word8_ty then
        (case (Name, args) of
           ("w2w", [a]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val th = MATCH_MP (cj 2 hol2panCoreTheory.exp_w8_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_add", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 3 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_sub", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 4 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_and", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 5 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_or", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 6 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_xor", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 7 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_1comp", [a]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val th = MATCH_MP (cj 8 hol2panCoreTheory.exp_w8_ops) t1
             in (rand (rator (concl th)), th) end
         | ("word_mul", [a, b]) =>
             let val (_, t1) = trans_pure s_tm env a
                 val (_, t2) = trans_pure s_tm env b
                 val th = MATCH_MP (cj 15 hol2panCoreTheory.exp_w8_ops) (CONJ t1 t2)
             in (rand (rator (concl th)), th) end
         | ("word_extract", [hi_tm, lo_tm, a]) =>
             let val hi = numSyntax.int_of_term hi_tm
                 val lo = numSyntax.int_of_term lo_tm
                 val _ = if hi = lo + 7 andalso lo < 64 then ()
                         else failwith "hol2panExp: word_extract to word8 requires hi = lo + 7 and lo < 64"
                 val (_, t1) = trans_pure s_tm env a
                 val lt_th = prove_num_lt lo 64
                 val th0 = MATCH_MP (SPECL [s_tm, rand (rator (concl t1)), a, lo_tm]
                             hol2panCoreTheory.exp_extract_w64_w8) (CONJ lt_th t1)
                 val th = CONV_RULE (RAND_CONV (RAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))) th0
             in (rand (rator (concl th)), th) end
         | _ => failwith ("hol2panExp: unsupported word8 op " ^ Name))
      else if Thy = "words" andalso ty = bool then
        let
          val [a, b] = args
          val aty = type_of a
          val (_, t1) = trans_pure s_tm env a
          val (_, t2) = trans_pure s_tm env b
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
               | _ => failwith ("hol2panExp: unsupported word64 cmp " ^ Name))
            else if aty = word8_ty then
              (case Name of
                 "word_lo" => cj 10 hol2panCoreTheory.exp_w8_ops
               | "word_ls" => cj 11 hol2panCoreTheory.exp_w8_ops
               | "word_hi" => cj 13 hol2panCoreTheory.exp_w8_ops
               | "word_hs" => cj 14 hol2panCoreTheory.exp_w8_ops
               | _ => failwith ("hol2panExp: unsupported word8 cmp " ^ Name))
            else failwith ("hol2panExp: unsupported cmp arg type " ^ hol2panCheck.ty_str aty)
          val th = MATCH_MP rule (CONJ t1 t2)
        in (rand (rator (concl th)), th) end
      else if hol2panCheck.is_record_ctor f then
        let
          val info = hol2panType.get_ty_info ty
          val rdata = Option.valOf (#rec_data info)
          val arg_ths = map (snd o trans_pure s_tm env) args
          val th = MATCH_MP (#ctor_thm rdata) (LIST_CONJ arg_ths)
        in (rand (rator (concl th)), th) end
      else if hol2panCheck.is_record_accessor f then
        let
          val r_tm = hd args
          val r_info = hol2panType.get_ty_info (type_of r_tm)
          val rdata = Option.valOf (#rec_data r_info)
          val (_, r_th) = trans_pure s_tm env r_tm
          fun find_idx i [] = failwith "hol2panExp: accessor not found"
            | find_idx i (a::rest) = if same_const a f then i else find_idx (i + 1) rest
          val idx = find_idx 0 (#accessors rdata)
          val acc_th = List.nth (#acc_thms rdata, idx)
          val th = MATCH_MP acc_th r_th
        in (rand (rator (concl th)), th) end
      else
        failwith ("hol2panExp: unsupported pure expression " ^ hol2panCheck.tm_str tm)
    end
  else failwith ("hol2panExp: cannot translate pure expression " ^ hol2panCheck.tm_str tm);

(* Discharge outer FLOOKUP s_updated.locals «nm» = SOME v using FLOOKUP s.locals «nm» = SOME v *)
fun discharge_updated_local s_orig_tm upd_var_str upd_val_tm (v_tm, nm_str, info : hol2panType.ty_info) th =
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
          val eq_th = prove (mk_imp (old_h, new_h),
            simp [finite_mapTheory.FLOOKUP_UPDATE, neq_th])
        in PROVE_HYP (UNDISCH eq_th) th end
    else th
  end;

(* Discharge outer FLOOKUP s1.locals «nm» = SOME v from `!u. u <> tmp ==> FLOOKUP s1.locals u = FLOOKUP s.locals u` *)
fun discharge_frame_local s_orig_tm s1_tm frame_h_tm excl_strs (v_tm, nm_str, info : hol2panType.ty_info) th =
  let
    val val_tm = mk_comb (#to_val_tm info, v_tm)
    val old_h = mk_flookup_local s_orig_tm nm_str val_tm
    val new_h = mk_flookup_local s1_tm nm_str val_tm
  in
    if List.exists (aconv new_h) (hyp th) then
      let
        val neq_ths = map (prove_str_neq nm_str) excl_strs
        val imp_th = prove (mk_imp (list_mk_conj [frame_h_tm, old_h], new_h),
          rpt strip_tac
          \\ first_x_assum (mp_tac o SPEC (mk_mlstr nm_str))
          \\ simp neq_ths)
        val derived = MP imp_th (CONJ (ASSUME frame_h_tm) (ASSUME old_h))
      in PROVE_HYP derived th end
    else th
  end;

fun discharge_frame_code s_orig_tm s1_tm same_h_tm th =
  let
    val code_hyps = List.filter (fn h =>
      is_eq h andalso
      (let val l = lhs h in
         is_comb l andalso is_comb (rator l) andalso
         same_const (rator (rator l)) ``finite_map$FLOOKUP : (panLang$funname |-> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape)) -> panLang$funname -> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape) option`` andalso
         aconv (rand (rator l)) ``^(s1_tm).code``
       end handle HOL_ERR _ => false)) (hyp th)
    fun one_code h t =
      let
        val h_orig = subst [s1_tm |-> s_orig_tm] h
        val eq_th = prove (mk_imp (list_mk_conj [same_h_tm, h_orig], h),
          rw [hol2panCoreTheory.same_non_locals_def])
      in PROVE_HYP (MP eq_th (CONJ (ASSUME same_h_tm) (ASSUME h_orig))) t end
  in
    List.foldl (fn (h, t) => one_code h t) th code_hyps
  end;

(* ---- General Statement & Exact WCET Translator ---- *)
fun trans_prog s_tm env out_str tm : int * term * thm =
  if is_pure_exp tm then
    let
      val (e_tm, exp_th) = trans_pure s_tm env tm
      val th = ISPEC (mk_mlstr out_str) (MATCH_MP hol2panCoreTheory.prog_assign_exp exp_th)
      val p_tm = list_mk_comb (``panLang$Assign``, [``panLang$Local``, mk_mlstr out_str, e_tm])
    in (0, p_tm, th) end
  else if boolSyntax.is_let tm then
    let
      val (f, rhs1) = boolSyntax.dest_let tm
      val (x_var, body) = dest_abs f
      val info1 = hol2panType.get_ty_info (type_of x_var)
      val tmp_str = fresh_name "_t"
      val env' = (x_var, tmp_str, info1) :: env
      val let_eq_th = SYM (BETA_RULE (ISPECL [f, rhs1] boolTheory.LET_THM))
    in
      if is_pure_exp rhs1 then
        let
          val (e1_tm, th1) = trans_pure s_tm env rhs1
          val s1_var = mk_var (fresh_name "_s_let", state_ty)
          val (k2, p2_tm, th2_raw) = trans_prog s1_var env' out_str body
          val v1_tm = mk_comb (#to_val_tm info1, rhs1)
          val s_upd_tm = ``^(s_tm) with locals := ^(s_tm).locals |+ (^(mk_mlstr tmp_str), ^(v1_tm))``
          val th2_inst = INST [x_var |-> rhs1, s1_var |-> s_upd_tm] th2_raw
          (* Discharge tmp lookup *)
          val tmp_h = mk_flookup_local s_upd_tm tmp_str v1_tm
          val th2_a =
            if List.exists (aconv tmp_h) (hyp th2_inst) then
              PROVE_HYP (prove (tmp_h, simp [finite_mapTheory.FLOOKUP_UPDATE])) th2_inst
            else th2_inst
          (* Discharge outer locals *)
          val th2_b = List.foldl (fn (entry, t) =>
            discharge_updated_local s_tm tmp_str v1_tm entry t) th2_a env
          (* Discharge code lookups on s_upd_tm *)
          val same_upd = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_upd_tm, s_tm]),
            simp [hol2panCoreTheory.same_non_locals_def])
          val th2_c =
            let
              val same_tm = concl same_upd
              val t' = discharge_frame_code s_tm s_upd_tm same_tm th2_b
            in PROVE_HYP same_upd t' end
          val neq_th = prove_str_neq tmp_str out_str
          val sh1_th = ISPEC rhs1 (#shape_of_thm info1)
          val combined = MATCH_MP hol2panCoreTheory.prog_let_exp_rule
                           (LIST_CONJ [neq_th, th1, sh1_th, th2_c])
          val final_th = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [let_eq_th])) combined
          val p_tm = list_mk_comb (``panLang$Dec``, [mk_mlstr tmp_str, #shape_tm info1, e1_tm, p2_tm])
        in (k2, p_tm, final_th) end
      else
        let
          val d1_var = mk_var (fresh_name "_d1", ``:64 panSem$v``)
          val s_d1 = ``^(s_tm) with locals := ^(s_tm).locals |+ (^(mk_mlstr tmp_str), ^(d1_var))``
          val s1_init_var = mk_var (fresh_name "_s_rhs", state_ty)
          val (k1, p1_tm, th1_raw) = trans_prog s1_init_var env tmp_str rhs1
          val th1_inst = INST [s1_init_var |-> s_d1] th1_raw
          val th1_a = List.foldl (fn (entry, t) =>
            discharge_updated_local s_tm tmp_str d1_var entry t) th1_inst env
          val same_d1 = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_d1, s_tm]),
            simp [hol2panCoreTheory.same_non_locals_def])
          val th1_b = PROVE_HYP same_d1 (discharge_frame_code s_tm s_d1 (concl same_d1) th1_a)
          val th1_gen = GEN d1_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d1_var), #shape_tm info1)) th1_b)

          val s1_var = mk_var (fresh_name "_s_body", state_ty)
          val (k2, p2_tm, th2_raw) = trans_prog s1_var env' out_str body
          val th2_inst = INST [x_var |-> rhs1] th2_raw
          val v1_tm = mk_comb (#to_val_tm info1, rhs1)
          val u_var = mk_var ("u", ``:panLang$varname``)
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
    let
      val (c_tm, t1_tm, t2_tm) = boolSyntax.dest_cond tm
    in
      if not (is_pure_exp c_tm) then
        (* ANF-lift condition via let *)
        let
          val cv = variant (free_vars tm) (mk_var ("_cnd", bool))
          val lifted = boolSyntax.mk_let (mk_abs (cv, boolSyntax.mk_cond (cv, t1_tm, t2_tm)), c_tm)
          val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (cv, boolSyntax.mk_cond (cv, t1_tm, t2_tm)), c_tm] boolTheory.LET_THM))
          val (k, p_tm, th) = trans_prog s_tm env out_str lifted
        in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
      else
        let
          val (ce_tm, c_th) = trans_pure s_tm env c_tm
          val (k1, p1_tm, th1) = trans_prog s_tm env out_str t1_tm
          val (k2, p2_tm, th2) = trans_prog s_tm env out_str t2_tm
          val th0 = MATCH_MP hol2panCoreTheory.prog_if_rule
                      (LIST_CONJ [c_th, DISCH c_tm th1, DISCH (mk_neg c_tm) th2])
          val k_max = Int.max (k1, k2)
          val th1' = CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))) th0
          val info_r = hol2panType.get_ty_info (type_of tm)
          val th_final = CONV_RULE (RAND_CONV (REWR_CONV (SYM (ISPECL [#to_val_tm info_r, c_tm, t1_tm, t2_tm] boolTheory.COND_RAND)))) th1'
          val p_tm = list_mk_comb (``panLang$If``, [ce_tm, p1_tm, p2_tm])
        in (k_max, p_tm, th_final) end
    end
  else if is_comb tm andalso is_const (fst (strip_comb tm))
          andalso #Thy (dest_thy_const (fst (strip_comb tm))) = "arithmetic"
          andalso #Name (dest_thy_const (fst (strip_comb tm))) = "FUNPOW" then
    let
      val (_, [step_tm, k_tm, init_tm]) = strip_comb tm
      val k = numSyntax.int_of_term k_tm
      val acc_ty = type_of init_tm
      val info_acc = hol2panType.get_ty_info acc_ty
      val cvar = fresh_name "_cnt"
      val avar = fresh_name "_acc"
      val k_w64 = wordsSyntax.mk_n2w (k_tm, ``:64``)
      val k_val = mk_comb (``hol2panCore$w64_v``, k_w64)

      (* Translate init into avar on state with cvar = k and avar = d1 *)
      val d1_var = mk_var (fresh_name "_d_acc", ``:64 panSem$v``)
      val s_ca = ``^(s_tm) with locals := (^(s_tm).locals |+ (^(mk_mlstr cvar), ^(k_val))) |+ (^(mk_mlstr avar), ^(d1_var))``
      val s_init_var = mk_var (fresh_name "_s_init", state_ty)
      val (k_init, p_init, th_init_raw) = trans_prog s_init_var env avar init_tm
      val th_init_inst = INST [s_init_var |-> s_ca] th_init_raw
      fun discharge_ca (v_tm, nm_str, info : hol2panType.ty_info) t =
        let
          val val_tm = mk_comb (#to_val_tm info, v_tm)
          val old_h = mk_flookup_local s_tm nm_str val_tm
          val new_h = mk_flookup_local s_ca nm_str val_tm
        in
          if List.exists (aconv new_h) (hyp t) then
            let
              val n1 = prove_str_neq nm_str avar
              val n2 = prove_str_neq nm_str cvar
              val eq_th = prove (mk_imp (old_h, new_h),
                simp [finite_mapTheory.FLOOKUP_UPDATE, n1, n2])
            in PROVE_HYP (UNDISCH eq_th) t end
          else t
        end
      val th_init_a = List.foldl (fn (e, t) => discharge_ca e t) th_init_inst env
      val same_ca = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_ca, s_tm]),
        simp [hol2panCoreTheory.same_non_locals_def])
      val th_init_b = PROVE_HYP same_ca (discharge_frame_code s_tm s_ca (concl same_ca) th_init_a)
      val th_init_gen = GEN d1_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d1_var), #shape_tm info_acc)) th_init_b)

      (* Translate step body: either (\y. body) or helper constant g *)
      val (y_var, step_body, step_app_eq) =
        if is_abs step_tm then
          let val (v, b) = dest_abs step_tm
          in (v, b, SYM (BETA_CONV (mk_comb (step_tm, v)))) end
        else
          let val v = variant (free_vars tm) (mk_var ("_y", acc_ty))
          in (v, mk_comb (step_tm, v), REFL (mk_comb (step_tm, v))) end
      val st_var = mk_var (fresh_name "_st_loop", state_ty)
      val env_step = (y_var, avar, info_acc) :: env
      val (k_step, p_step, th_step_raw) = trans_prog st_var env_step avar step_body
      val th_step_eq = CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [step_app_eq])) th_step_raw
      val u_var = mk_var ("u", ``:panLang$varname``)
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
  else if is_comb tm andalso is_const (fst (strip_comb tm))
          andalso is_registered_helper (fst (strip_comb tm)) then
    let
      val (f, args) = strip_comb tm
      val entry = Option.valOf (lookup_helper f)
    in
      (* ANF-lift any non-pure argument first *)
      case List.find (not o is_pure_exp) args of
        SOME bad_arg =>
          let
            val tv = variant (free_vars tm) (mk_var ("_arg", type_of bad_arg))
            fun repl [] = []
              | repl (a::rest) = if aconv a bad_arg then tv :: rest else a :: repl rest
            val body_tm = list_mk_comb (f, repl args)
            val lifted = boolSyntax.mk_let (mk_abs (tv, body_tm), bad_arg)
            val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (tv, body_tm), bad_arg] boolTheory.LET_THM))
            val (k, p_tm, th) = trans_prog s_tm env out_str lifted
          in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
      | NONE =>
          let
            val arg_res = map (trans_pure s_tm env) args
            val arg_exps = map fst arg_res
            val arg_ths = map snd arg_res
            val arg_vals = ListPair.map (fn (a, pi : hol2panType.ty_info) =>
                             mk_comb (#to_val_tm pi, a)) (args, #param_infos entry)
            val exp_list = listSyntax.mk_list (arg_exps, ``:panLang$exp``)
            val val_list = listSyntax.mk_list (arg_vals, ``:64 panSem$v``)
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
    (* General ANF-lifting: find first non-pure immediate subexpression of a pure operator/constructor *)
    let
      fun find_nonpure t =
        if is_pure_exp t then NONE
        else if pairSyntax.is_pair t then
          let val (a, b) = pairSyntax.dest_pair t in
            if not (is_pure_exp a) then SOME a else SOME b
          end
        else if pairSyntax.is_fst t orelse pairSyntax.is_snd t orelse boolSyntax.is_neg t then
          SOME (rand t)
        else if boolSyntax.is_conj t orelse boolSyntax.is_disj t orelse is_eq t then
          let val (a, b) = if is_eq t then dest_eq t else if boolSyntax.is_conj t then boolSyntax.dest_conj t else boolSyntax.dest_disj t in
            if not (is_pure_exp a) then SOME a else SOME b
          end
        else if is_comb t then
          let val (_, args) = strip_comb t in List.find (not o is_pure_exp) args end
        else NONE
    in
      case find_nonpure tm of
        SOME sub =>
          let
            val tv = variant (free_vars tm) (mk_var ("_anf", type_of sub))
            val body_tm = subst [sub |-> tv] tm
            val lifted = boolSyntax.mk_let (mk_abs (tv, body_tm), sub)
            val eq_th = SYM (BETA_RULE (ISPECL [mk_abs (tv, body_tm), sub] boolTheory.LET_THM))
            val (k, p_tm, th) = trans_prog s_tm env out_str lifted
          in (k, p_tm, CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM eq_th])) th) end
      | NONE =>
          failwith ("hol2panExp: unsupported term form " ^ hol2panCheck.tm_str tm)
    end;

end;
