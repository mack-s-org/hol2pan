(*
  hol2panLoop: Bounded FUNPOW Loops, Helper Function Calls, and Static BaseAddr
  64-Byte Frame Codec Lemmas for hol2pan.
*)
Theory hol2panLoop
Ancestors
  hol2panCore panLang panSem panProps asm wordSem words integer_word
  alignment arithmetic list finite_map mlstring
Libs
  preamble blastLib wordsLib

(* ---- 1. Bounded FUNPOW k Loop Rule (O(1) Code Size, Exact WCET) ---- *)

Theorem while_funpow_aux:
  ∀(k:num) (K_step:num) (step:'a -> 'a) (to_val:'a -> 64 panSem$v) (sh_acc:shape)
   (cvar:varname) (avar:varname) (p_step:panLang$prog)
   (x:'a) (s:(64,'ffi) panSem$state).
    cvar ≠ avar ∧
    k < dimword (:64) ∧
    (∀y. shape_of (to_val y) = sh_acc) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_step avar p_step st (to_val (step y))) ∧
    FLOOKUP s.locals cvar = SOME (w64_v (n2w k)) ∧
    FLOOKUP s.locals avar = SOME (to_val x) ∧
    s.clock ≥ k * (1 + K_step) ⇒
    ∃s'.
      panSem$evaluate
        (While (Cmp NotEqual (Var Local cvar) (Const 0))
           (Seq p_step (Assign Local cvar (Op Sub [Var Local cvar; Const 1]))),
         s) = (NONE, s') ∧
      s'.clock ≥ s.clock - k * (1 + K_step) ∧
      FLOOKUP s'.locals cvar = SOME (w64_v 0w) ∧
      FLOOKUP s'.locals avar = SOME (to_val (FUNPOW step k x)) ∧
      (∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP s'.locals u = FLOOKUP s.locals u) ∧
      same_non_locals s' s
Proof
  Induct_on `k`
  >- (
    rw [FUNPOW]
    \\ simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
             w64_v_def, integer_wordTheory.i2w_pos, asmTheory.word_cmp_def])
  \\ rpt strip_tac
  \\ `SUC k ≠ 0 ∧ n2w (SUC k) ≠ (0w:word64)` by fs [dimword_64, wordsTheory.n2w_11]
  \\ `s.clock ≠ 0` by fs [arithmeticTheory.MULT]
  \\ qabbrev_tac `s0 = s with clock := s.clock - 1`
  \\ `same_non_locals s0 s` by simp [Abbr `s0`, same_non_locals_def]
  \\ `FLOOKUP s0.locals avar = SOME (to_val x)` by simp [Abbr `s0`]
  \\ qpat_x_assum `∀y st. _` (fn th => assume_tac th \\ mp_tac (Q.SPECL [`x`, `s0`] th))
  \\ impl_tac >- simp [Abbr `s0`]
  \\ simp [prog_evals_def]
  \\ impl_tac >- (fs [Abbr `s0`, arithmeticTheory.MULT] \\ qexists_tac `to_val x` \\ simp [])
  \\ strip_tac
  \\ `FLOOKUP s'.locals cvar = SOME (w64_v (n2w (SUC k)))` by (
       qpat_assum `∀u. u ≠ avar ⇒ _` (qspec_then `cvar` mp_tac) \\ simp [Abbr `s0`])
  \\ `panSem$eval s' (Op Sub [Var Local cvar; Const 1]) = SOME (w64_v (n2w k))` by (
       `n2w (SUC k) - 1w = (n2w k : word64)` by
            simp [arithmeticTheory.ADD1, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_SUB]
       \\ `exp_evals s' (Op Sub [Var Local cvar; Const 1]) (w64_v (n2w (SUC k) - 1w))` by (
            irule exp_sub_w64 \\ simp [exp_evals_def, panSemTheory.eval_def, w64_v_def, integer_wordTheory.i2w_pos])
       \\ fs [exp_evals_def])
  \\ `is_valid_value s' Local cvar (w64_v (n2w k))` by (
       simp [panSemTheory.is_valid_value_def, w64_v_def, panSemTheory.shape_of_def])
  \\ qabbrev_tac `s1 = s' with locals := s'.locals |+ (cvar, w64_v (n2w k))`
  \\ `panSem$evaluate (Seq p_step (Assign Local cvar (Op Sub [Var Local cvar; Const 1])), s0) = (NONE, s1)` by (
       simp [panSemTheory.evaluate_def, panSemTheory.set_kvar_def, panSemTheory.set_var_def, Abbr `s1`])
  \\ `same_non_locals s1 s` by fs [Abbr `s1`, Abbr `s0`, same_non_locals_def]
  \\ `∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP s1.locals u = FLOOKUP s.locals u` by (
       rw [Abbr `s1`, FLOOKUP_UPDATE]
       \\ `FLOOKUP s'.locals u = FLOOKUP s0.locals u` by simp []
       \\ simp [Abbr `s0`])
  \\ first_x_assum (qspecl_then
       [`K_step`, `step`, `to_val`, `sh_acc`, `cvar`, `avar`, `p_step`, `step x`, `s1`] mp_tac)
  \\ impl_tac
  >- (
    rpt conj_tac
    >- simp []
    >- fs []
    >- simp []
    >- (rpt strip_tac \\ first_x_assum irule \\ simp []
        \\ metis_tac [same_non_locals_trans])
    >- simp [Abbr `s1`, FLOOKUP_UPDATE]
    >- simp [Abbr `s1`, FLOOKUP_UPDATE]
    >- (fs [Abbr `s1`, Abbr `s0`, arithmeticTheory.MULT]))
  \\ strip_tac
  \\ simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
           w64_v_def, integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
           panSemTheory.fix_clock_evaluate, panSemTheory.dec_clock_def]
  \\ simp [arithmeticTheory.FUNPOW]
  \\ fs [Abbr `s1`, Abbr `s0`, arithmeticTheory.MULT]
  \\ metis_tac [same_non_locals_trans]
QED

Theorem prog_while_funpow:
  ∀(k:num) (K_init:num) (K_step:num) (step:'a -> 'a) (to_val:'a -> 64 panSem$v) (sh_acc:shape)
   (out:varname) (cvar:varname) (avar:varname) (p_init:panLang$prog) (p_step:panLang$prog)
   (init:'a) (s:(64,'ffi) panSem$state).
    cvar ≠ avar ∧ cvar ≠ out ∧ avar ≠ out ∧
    k < dimword (:64) ∧
    no_named sh_acc ∧
    (∀y. shape_of (to_val y) = sh_acc) ∧
    (∀d1. shape_of d1 = sh_acc ⇒
       prog_evals K_init avar p_init
         (s with locals := (s.locals |+ (cvar, w64_v (n2w k))) |+ (avar, d1))
         (to_val init)) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_step avar p_step st (to_val (step y))) ⇒
    prog_evals (K_init + k * (1 + K_step)) out
      (Dec cvar One (Const (&k))
        (Dec avar sh_acc (shape_val sh_acc)
          (Seq p_init
            (Seq (While (Cmp NotEqual (Var Local cvar) (Const 0))
                   (Seq p_step (Assign Local cvar (Op Sub [Var Local cvar; Const 1]))))
                 (Assign Local out (Var Local avar))))))
      s (to_val (FUNPOW step k init))
Proof
  rpt gen_tac \\ strip_tac \\ simp [prog_evals_def] \\ rpt strip_tac
  \\ qabbrev_tac `sc = s with locals := s.locals |+ (cvar, w64_v (n2w k))`
  \\ qspecl_then [`sh_acc`, `sc`] mp_tac eval_shape_val
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ qpat_x_assum `∀d1. _` (qspec_then `v` mp_tac)
  \\ simp [prog_evals_def, FLOOKUP_UPDATE]
  \\ strip_tac
  \\ `same_non_locals s' s` by fs [same_non_locals_def]
  \\ `FLOOKUP s'.locals cvar = SOME (w64_v (n2w k))` by (
       qpat_assum `∀u. u ≠ avar ⇒ _` (qspec_then `cvar` mp_tac)
       \\ simp [FLOOKUP_UPDATE, w64_v_def])
  \\ `∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP s'.locals u = FLOOKUP s.locals u` by (
       rpt strip_tac
       \\ qpat_assum `∀u. u ≠ avar ⇒ _` (qspec_then `u` mp_tac)
       \\ rw [FLOOKUP_UPDATE])
  \\ qspecl_then [`k`, `K_step`, `step`, `to_val`, `sh_acc`, `cvar`, `avar`, `p_step`, `init`, `s'`]
       mp_tac while_funpow_aux
  \\ impl_tac
  >- (
    rpt conj_tac
    >- simp []
    >- simp []
    >- simp []
    >- (rpt strip_tac \\ qpat_assum `∀y st. _` irule \\ simp [] \\ metis_tac [same_non_locals_trans])
    >- simp []
    >- simp []
    >- fs [])
  \\ strip_tac
  \\ `FLOOKUP s''.locals out = SOME w` by (
       qpat_assum `∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP s''.locals _ = _` (qspec_then `out` mp_tac) \\ simp [])
  \\ `is_valid_value s'' Local out (to_val (FUNPOW step k init))` by (
       simp [panSemTheory.is_valid_value_def])
  \\ `panSem$evaluate (Assign Local out (Var Local avar), s'') =
        (NONE, s'' with locals := s''.locals |+ (out, to_val (FUNPOW step k init)))` by (
       simp [panSemTheory.evaluate_def, panSemTheory.eval_def, panSemTheory.set_kvar_def, panSemTheory.set_var_def])
  \\ simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos,
           panSemTheory.shape_of_def]
  \\ simp [Once panSemTheory.evaluate_def]
  \\ simp [Once panSemTheory.evaluate_def]
  \\ simp [Once panSemTheory.evaluate_def]
  \\ fs [Abbr `sc`, w64_v_def, same_non_locals_def, FLOOKUP_UPDATE]
  \\ rw [FLOOKUP_UPDATE]
  \\ qpat_assum `∀u. u ≠ cvar ∧ u ≠ avar ⇒ FLOOKUP s''.locals _ = _` (qspec_then `u` mp_tac)
  \\ simp []
QED

(* ---- 2. Helper Function Call Rule (Exact WCET = 1 + K_fn) ---- *)

Theorem prog_call_rule:
  ∀K_fn out fname params body rsh arg_exps arg_vals ret_val s.
    FLOOKUP s.code fname = SOME (params, body, rsh) ∧
    ALL_DISTINCT (MAP FST params) ∧
    LIST_REL (exp_evals s) arg_exps arg_vals ∧
    LIST_REL (λvp a. SND vp = shape_of a) params arg_vals ∧
    shape_of ret_val = rsh ∧
    (∀st.
       st.clock ≥ K_fn ∧
       st.locals = FEMPTY |++ ZIP (MAP FST params, arg_vals) ∧
       same_non_locals st s ⇒
       ∃st'. panSem$evaluate (body, st) = (SOME (Return ret_val), st') ∧
             st'.clock ≥ st.clock - K_fn ∧
             same_non_locals st' st) ⇒
    prog_evals (1 + K_fn) out (Call (SOME (SOME (Local, out), NONE)) fname arg_exps) s ret_val
Proof
  rpt gen_tac \\ strip_tac \\ simp [prog_evals_def, panSemTheory.evaluate_def] \\ rpt strip_tac
  \\ `OPT_MMAP (panSem$eval s) arg_exps = SOME arg_vals` by (
       qpat_x_assum `LIST_REL (exp_evals s) _ _` mp_tac
       \\ qid_spec_tac `arg_vals` \\ qid_spec_tac `arg_exps`
       \\ Induct \\ Cases_on `arg_vals` \\ rw [OPT_MMAP_def, exp_evals_def])
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp []
  \\ `panSem$lookup_code s.code fname arg_vals =
        SOME (body, FEMPTY |++ ZIP (MAP FST params, arg_vals), rsh)` by (
       simp [panSemTheory.lookup_code_def]
       \\ drule listTheory.LIST_REL_LENGTH \\ simp []
       \\ rpt (qpat_x_assum `LIST_REL (λvp a. _) _ _` mp_tac)
       \\ simp [listTheory.EVERY2_MAP])
  \\ simp [panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
  \\ qabbrev_tac `st0 = (s with clock := s.clock - 1) with locals := FEMPTY |++ ZIP (MAP FST params, arg_vals)`
  \\ `same_non_locals st0 s` by simp [Abbr `st0`, same_non_locals_def]
  \\ qpat_x_assum `∀st. _` (qspec_then `st0` mp_tac)
  \\ impl_tac >- simp [Abbr `st0`]
  \\ strip_tac
  \\ simp [panSemTheory.is_valid_value_def, panSemTheory.set_kvar_def, panSemTheory.set_var_def,
           same_non_locals_def]
  \\ fs [Abbr `st0`, same_non_locals_def, FLOOKUP_UPDATE]
  \\ rw [FLOOKUP_UPDATE]
QED

(* ---- 3. Static 64-Byte Little-Endian Frame Codec & Bijection ---- *)

Definition w64_to_le8_def:
  w64_to_le8 (w:word64) : word8 list =
    [ (7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w;
      (39 >< 32) w; (47 >< 40) w; (55 >< 48) w; (63 >< 56) w ]
End

Definition le8_to_w64_def:
  le8_to_w64 (b0:word8) (b1:word8) (b2:word8) (b3:word8)
             (b4:word8) (b5:word8) (b6:word8) (b7:word8) : word64 =
    (w2w b0) ‖ ((w2w b1) ≪ 8) ‖ ((w2w b2) ≪ 16) ‖ ((w2w b3) ≪ 24) ‖
    ((w2w b4) ≪ 32) ‖ ((w2w b5) ≪ 40) ‖ ((w2w b6) ≪ 48) ‖ ((w2w b7) ≪ 56)
End

Theorem le8_w64_roundtrip:
  ∀w:word64.
    le8_to_w64 ((7 >< 0) w) ((15 >< 8) w) ((23 >< 16) w) ((31 >< 24) w)
               ((39 >< 32) w) ((47 >< 40) w) ((55 >< 48) w) ((63 >< 56) w) = w
Proof
  rw [le8_to_w64_def] \\ blastLib.BBLAST_TAC
QED

Theorem w64_le8_roundtrip:
  ∀b0 b1 b2 b3 b4 b5 b6 b7:word8.
    w64_to_le8 (le8_to_w64 b0 b1 b2 b3 b4 b5 b6 b7) =
    [b0; b1; b2; b3; b4; b5; b6; b7]
Proof
  rw [w64_to_le8_def, le8_to_w64_def] \\ rpt conj_tac \\ blastLib.BBLAST_TAC
QED

Definition frame64_encode_def:
  frame64_encode (w0:word64, w1:word64, w2:word64, w3:word64,
                  w4:word64, w5:word64, w6:word64, w7:word64) : word8 list =
    w64_to_le8 w0 ++ w64_to_le8 w1 ++ w64_to_le8 w2 ++ w64_to_le8 w3 ++
    w64_to_le8 w4 ++ w64_to_le8 w5 ++ w64_to_le8 w6 ++ w64_to_le8 w7
End

Definition frame64_decode_def:
  frame64_decode (bs:word8 list) =
    (le8_to_w64 (EL 0 bs)  (EL 1 bs)  (EL 2 bs)  (EL 3 bs)  (EL 4 bs)  (EL 5 bs)  (EL 6 bs)  (EL 7 bs),
     le8_to_w64 (EL 8 bs)  (EL 9 bs)  (EL 10 bs) (EL 11 bs) (EL 12 bs) (EL 13 bs) (EL 14 bs) (EL 15 bs),
     le8_to_w64 (EL 16 bs) (EL 17 bs) (EL 18 bs) (EL 19 bs) (EL 20 bs) (EL 21 bs) (EL 22 bs) (EL 23 bs),
     le8_to_w64 (EL 24 bs) (EL 25 bs) (EL 26 bs) (EL 27 bs) (EL 28 bs) (EL 29 bs) (EL 30 bs) (EL 31 bs),
     le8_to_w64 (EL 32 bs) (EL 33 bs) (EL 34 bs) (EL 35 bs) (EL 36 bs) (EL 37 bs) (EL 38 bs) (EL 39 bs),
     le8_to_w64 (EL 40 bs) (EL 41 bs) (EL 42 bs) (EL 43 bs) (EL 44 bs) (EL 45 bs) (EL 46 bs) (EL 47 bs),
     le8_to_w64 (EL 48 bs) (EL 49 bs) (EL 50 bs) (EL 51 bs) (EL 52 bs) (EL 53 bs) (EL 54 bs) (EL 55 bs),
     le8_to_w64 (EL 56 bs) (EL 57 bs) (EL 58 bs) (EL 59 bs) (EL 60 bs) (EL 61 bs) (EL 62 bs) (EL 63 bs))
End

Theorem LENGTH_frame64_encode[simp]:
  ∀f. LENGTH (frame64_encode f) = 64
Proof
  PairCases \\ simp [frame64_encode_def, w64_to_le8_def]
QED

Theorem frame64_decode_encode:
  ∀f. frame64_decode (frame64_encode f) = f
Proof
  PairCases \\ simp [frame64_encode_def, frame64_decode_def, w64_to_le8_def, le8_w64_roundtrip]
QED

Theorem frame64_encode_decode:
  ∀bs. LENGTH bs = 64 ⇒ frame64_encode (frame64_decode bs) = bs
Proof
  rpt strip_tac
  \\ `bs = GENLIST (λi. EL i bs) 64` by rw [listTheory.LIST_EQ_REWRITE]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ CONV_TAC (RAND_CONV EVAL)
  \\ simp [frame64_encode_def, frame64_decode_def, w64_le8_roundtrip]
QED
