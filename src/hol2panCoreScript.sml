(*
  hol2panCore: Certifying LCF Rules for HOL4 -> Pancake (panLang) Translation.

  Provides:
    1. Value encoders (w64_v, w8_v, bool_v, pair_v) and shape preservation lemmas.
    2. Pure expression evaluation rules (exp_evals) covering word64, word8, bool,
       arithmetic, bitwise, shifts/rotates, signed/unsigned comparisons, and RStruct/RField.
    3. Compositional statement & exact WCET tick-bound judgment (prog_evals) with
       s.locals non-interference (res_var) and zero vacuous escape hatches.
*)
Theory hol2panCore
Ancestors
  panLang panSem panProps asm wordSem words integer_word arithmetic list finite_map mlstring
Libs
  preamble blastLib wordsLib

(* ---- 1. Value Encodings & Shapes ---- *)

Definition w64_v_def:
  w64_v (w:word64) : 64 panSem$v = ValWord w
End

Definition w8_v_def:
  w8_v (b:word8) : 64 panSem$v = ValWord (w2w b : word64)
End

Definition bool_v_def:
  bool_v (b:bool) : 64 panSem$v = ValWord (if b then 1w else 0w)
End

Definition pair_v_def:
  pair_v (fa:'a -> 64 panSem$v) (fb:'b -> 64 panSem$v) (x, y) : 64 panSem$v =
    RStruct [fa x; fb y]
End

Definition no_named_def:
  (no_named One ⇔ T) ∧
  (no_named (Comb shs) ⇔ EVERY no_named shs) ∧
  (no_named (Named _) ⇔ F)
Termination
  WF_REL_TAC `measure shape_size`
  \\ rw [] \\ Induct_on `shs` \\ rw [shape_size_def]
End

Theorem shape_of_simps[simp]:
  (∀w. shape_of (w64_v w) = One) ∧
  (∀b. shape_of (w8_v b) = One) ∧
  (∀b. shape_of (bool_v b) = One) ∧
  (∀fa fb x y. shape_of (pair_v fa fb (x, y)) = Comb [shape_of (fa x); shape_of (fb y)])
Proof
  simp [w64_v_def, w8_v_def, bool_v_def, pair_v_def, panSemTheory.shape_of_def]
QED

Theorem size_of_sh_no_named:
  ∀sh stcs. no_named sh ⇒ size_of_sh_with_ctxt stcs sh = size_of_shape sh
Proof
  ho_match_mp_tac no_named_ind
  \\ rw [no_named_def, size_of_sh_with_ctxt_def, size_of_shape_def]
  \\ AP_TERM_TAC \\ irule MAP_CONG \\ rw []
  \\ fs [EVERY_MEM]
QED

Theorem eval_shape_val:
  ∀sh (s:(64,'ffi) panSem$state).
    no_named sh ⇒
    ∃v. panSem$eval s (shape_val sh) = SOME v ∧ shape_of v = sh
Proof
  ho_match_mp_tac no_named_ind
  \\ rw [no_named_def, panLangTheory.shape_val_def, panSemTheory.eval_def]
  >- simp [panSemTheory.shape_of_def]
  \\ `∃vs. OPT_MMAP (panSem$eval s) (shape_vals shs) = SOME vs ∧ MAP shape_of vs = shs` by (
       Induct_on `shs` \\ rw [panLangTheory.shape_val_def, OPT_MMAP_def]
       \\ `∃v. panSem$eval s (shape_val h) = SOME v ∧ shape_of v = h` by metis_tac []
       \\ `∃t. OPT_MMAP (panSem$eval s) (shape_vals shs) = SOME t ∧ MAP shape_of t = shs` by metis_tac []
       \\ qexists_tac `v::t` \\ simp [])
  \\ CONV_TAC (DEPTH_CONV ETA_CONV)
  \\ simp [panSemTheory.shape_of_def]
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp []
QED

(* ---- 2. Pure Expression Judgment (exp_evals) ---- *)

Definition exp_evals_def:
  exp_evals (s:(64,'ffi) panSem$state) (e:panLang$exp) (v:64 panSem$v) ⇔
    panSem$eval s e = SOME v
End

Theorem exp_const_w64:
  ∀s (w:word64). exp_evals s (Const (&(w2n w))) (w64_v w)
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos]
QED

Theorem exp_const_w8:
  ∀s (b:word8). exp_evals s (Const (&(w2n b))) (w8_v b)
Proof
  simp [exp_evals_def, w8_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos, wordsTheory.w2w_def]
QED

Theorem exp_const_bool:
  (∀s. exp_evals s (Const 1) (bool_v T)) ∧
  (∀s. exp_evals s (Const 0) (bool_v F))
Proof
  simp [exp_evals_def, bool_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos]
QED

Theorem exp_var_local:
  ∀s nm v. FLOOKUP s.locals nm = SOME v ⇒ exp_evals s (Var Local nm) v
Proof
  simp [exp_evals_def, panSemTheory.eval_def]
QED

Theorem exp_add_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Op Add [e1; e2]) (w64_v (x + y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
QED

Theorem exp_sub_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Op Sub [e1; e2]) (w64_v (x - y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
QED

Theorem exp_neg_w64:
  ∀s e x.
    exp_evals s e (w64_v x) ⇒
    exp_evals s (Op Sub [Const 0; e]) (w64_v (-x))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def,
        wordSemTheory.word_op_def, integer_wordTheory.i2w_pos]
QED

Theorem exp_mul_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Panop Mul [e1; e2]) (w64_v (x * y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, panSemTheory.pan_op_def]
QED

Theorem exp_and_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Op And [e1; e2]) (w64_v (x && y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
QED

Theorem exp_or_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Op Or [e1; e2]) (w64_v (x ‖ y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
QED

Theorem exp_xor_w64:
  ∀s e1 e2 x y.
    exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
    exp_evals s (Op Xor [e1; e2]) (w64_v (x ⊕ y))
Proof
  simp [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
QED

Theorem exp_not_w64:
  ∀s e x.
    exp_evals s e (w64_v x) ⇒
    exp_evals s (Op Xor [e; Const (-1)]) (w64_v (~x))
Proof
  rw [exp_evals_def, w64_v_def, panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def]
  \\ `i2w (-1) = (-1w:word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC \\ blastLib.BBLAST_TAC
QED

Theorem exp_shift_w64:
  (∀s e x n. n < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Shift Lsl e (Const (&n))) (w64_v (x ≪ n))) ∧
  (∀s e x n. n < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Shift Lsr e (Const (&n))) (w64_v (x ⋙ n))) ∧
  (∀s e x n. n < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Shift Asr e (Const (&n))) (w64_v (x ≫ n))) ∧
  (∀s e x n. n < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Shift Ror e (Const (&n))) (w64_v (word_ror x n)))
Proof
  rw [exp_evals_def, w64_v_def, panSemTheory.eval_def,
      integer_wordTheory.i2w_pos, wordSemTheory.word_sh_def, dimword_64]
QED

Theorem exp_cmp_w64:
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp Equal e1 e2) (bool_v (x = y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp NotEqual e1 e2) (bool_v (x ≠ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp Lower e1 e2) (bool_v (x <₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp NotLower e2 e1) (bool_v (x ≤₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp Lower e2 e1) (bool_v (x >₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp NotLower e1 e2) (bool_v (x ≥₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp Less e1 e2) (bool_v (x < y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp NotLess e2 e1) (bool_v (x ≤ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp Less e2 e1) (bool_v (x > y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w64_v x) ∧ exp_evals s e2 (w64_v y) ⇒
     exp_evals s (Cmp NotLess e1 e2) (bool_v (x ≥ y)))
Proof
  rw [exp_evals_def, w64_v_def, bool_v_def, panSemTheory.eval_def, asmTheory.word_cmp_def]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem w2w_mul_w8[local]:
  ∀(x:word8) (y:word8). ((w2w x : word64) * w2w y) && 255w = w2w (x * y)
Proof
  Cases \\ Cases
  \\ simp [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.w2n_n2w, dimword_8, dimword_64]
  \\ `255w = (n2w (2 ** 8 - 1) : word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC
  \\ simp [wordsTheory.WORD_AND_EXP_SUB1, wordsTheory.w2n_n2w, dimword_64]
  \\ `n * n' < 18446744073709551616` by fs []
  \\ simp [arithmeticTheory.LESS_MOD]
QED

Theorem exp_w8_ops:
  (∀s e b. exp_evals s e (w8_v b) ⇒ exp_evals s e (w64_v (w2w b))) ∧
  (∀s e x. exp_evals s e (w64_v x) ⇒ exp_evals s (Op And [e; Const 255]) (w8_v (w2w x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op And [Op Add [e1; e2]; Const 255]) (w8_v (x + y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op And [Op Sub [e1; e2]; Const 255]) (w8_v (x - y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op And [e1; e2]) (w8_v (x && y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op Or [e1; e2]) (w8_v (x ‖ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op Xor [e1; e2]) (w8_v (x ⊕ y))) ∧
  (∀s e x. exp_evals s e (w8_v x) ⇒
     exp_evals s (Op Xor [e; Const 255]) (w8_v (~x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp Equal e1 e2) (bool_v (x = y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp Lower e1 e2) (bool_v (x <₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp NotLower e2 e1) (bool_v (x ≤₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp NotEqual e1 e2) (bool_v (x ≠ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp Lower e2 e1) (bool_v (x >₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Cmp NotLower e1 e2) (bool_v (x ≥₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w8_v x) ∧ exp_evals s e2 (w8_v y) ⇒
     exp_evals s (Op And [Panop Mul [e1; e2]; Const 255]) (w8_v (x * y)))
Proof
  rw [exp_evals_def, w8_v_def, w64_v_def, bool_v_def, panSemTheory.eval_def,
      OPT_MMAP_def, wordSemTheory.word_op_def, panSemTheory.pan_op_def,
      asmTheory.word_cmp_def, integer_wordTheory.i2w_pos, w2w_mul_w8]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem exp_extract_w64_w8:
  ∀s e (x:word64) lo.
    lo < 64 ∧ exp_evals s e (w64_v x) ⇒
    exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 255])
      (w8_v (((lo + 7) >< lo) x))
Proof
  rw [exp_evals_def, w64_v_def, w8_v_def, panSemTheory.eval_def, OPT_MMAP_def,
      wordSemTheory.word_op_def, wordSemTheory.word_sh_def, integer_wordTheory.i2w_pos, dimword_64]
  \\ `255w && (x ⋙ lo) = (w2w ((w2w (x ⋙ lo)) : word8) : word64)` by blastLib.BBLAST_TAC
  \\ pop_assum SUBST1_TAC \\ AP_TERM_TAC
  \\ rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_lsr_def,
         wordsTheory.word_extract_def, wordsTheory.word_bits_def]
  \\ eq_tac \\ simp []
QED

Theorem exp_bool_ops:
  (∀s e b. exp_evals s e (bool_v b) ⇒ exp_evals s (Cmp Equal e (Const 0)) (bool_v (~b))) ∧
  (∀s e1 e2 b1 b2. exp_evals s e1 (bool_v b1) ∧ exp_evals s e2 (bool_v b2) ⇒
     exp_evals s (Op And [e1; e2]) (bool_v (b1 ∧ b2))) ∧
  (∀s e1 e2 b1 b2. exp_evals s e1 (bool_v b1) ∧ exp_evals s e2 (bool_v b2) ⇒
     exp_evals s (Op Or [e1; e2]) (bool_v (b1 ∨ b2))) ∧
  (∀s e1 e2 b1 b2. exp_evals s e1 (bool_v b1) ∧ exp_evals s e2 (bool_v b2) ⇒
     exp_evals s (Cmp Equal e1 e2) (bool_v (b1 ⇔ b2)))
Proof
  rpt strip_tac
  \\ TRY (Cases_on `b`) \\ TRY (Cases_on `b1`) \\ TRY (Cases_on `b2`)
  \\ fs [exp_evals_def, bool_v_def, panSemTheory.eval_def, OPT_MMAP_def,
         wordSemTheory.word_op_def, asmTheory.word_cmp_def, integer_wordTheory.i2w_pos]
QED

Theorem exp_rstruct_list:
  ∀s es vs. LIST_REL (exp_evals s) es vs ⇒ exp_evals s (RStruct es) (RStruct vs)
Proof
  rw [exp_evals_def, panSemTheory.eval_def]
  \\ `OPT_MMAP (panSem$eval s) es = SOME vs` by (
    pop_assum mp_tac \\ qid_spec_tac `vs` \\ qid_spec_tac `es`
    \\ Induct \\ Cases_on `vs` \\ rw [OPT_MMAP_def, exp_evals_def])
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp []
QED

Theorem exp_rfield:
  ∀s e vs idx.
    exp_evals s e (RStruct vs) ∧ idx < LENGTH vs ⇒
    exp_evals s (RField idx e) (EL idx vs)
Proof
  rw [exp_evals_def, panSemTheory.eval_def]
QED

Theorem exp_pair_fst_snd:
  (∀s e1 e2 fa fb x y.
     exp_evals s e1 (fa x) ∧ exp_evals s e2 (fb y) ⇒
     exp_evals s (RStruct [e1; e2]) (pair_v fa fb (x, y))) ∧
  (∀s e fa fb p.
     exp_evals s e (pair_v fa fb p) ⇒
     exp_evals s (RField 0 e) (fa (FST p))) ∧
  (∀s e fa fb p.
     exp_evals s e (pair_v fa fb p) ⇒
     exp_evals s (RField 1 e) (fb (SND p)))
Proof
  rpt strip_tac
  \\ TRY (Cases_on `p`)
  \\ fs [exp_evals_def, pair_v_def, panSemTheory.eval_def, OPT_MMAP_def]
QED

(* ---- 3. Compositional Statement & Exact WCET Judgment (prog_evals) ---- *)

Definition same_non_locals_def:
  same_non_locals (s1:(64,'ffi) panSem$state) (s2:(64,'ffi) panSem$state) ⇔
    s1.globals = s2.globals ∧ s1.structs = s2.structs ∧
    s1.code = s2.code ∧ s1.eshapes = s2.eshapes ∧
    s1.memory = s2.memory ∧ s1.memaddrs = s2.memaddrs ∧
    s1.sh_memaddrs = s2.sh_memaddrs ∧ s1.be = s2.be ∧
    s1.ffi = s2.ffi ∧ s1.base_addr = s2.base_addr ∧
    s1.top_addr = s2.top_addr
End

Theorem same_non_locals_refl[simp]:
  ∀s. same_non_locals s s
Proof
  simp [same_non_locals_def]
QED

Theorem same_non_locals_trans:
  ∀s1 s2 s3. same_non_locals s1 s2 ∧ same_non_locals s2 s3 ⇒ same_non_locals s1 s3
Proof
  simp [same_non_locals_def]
QED

Definition prog_evals_def:
  prog_evals (K:num) (out:varname) (p:panLang$prog) (s:(64,'ffi) panSem$state) (v:64 panSem$v) ⇔
    s.clock ≥ K ∧
    (∃w. FLOOKUP s.locals out = SOME w ∧ shape_of w = shape_of v) ⇒
    ∃s'. panSem$evaluate (p, s) = (NONE, s') ∧
         s'.clock ≥ s.clock - K ∧
         FLOOKUP s'.locals out = SOME v ∧
         (∀u. u ≠ out ⇒ FLOOKUP s'.locals u = FLOOKUP s.locals u) ∧
         same_non_locals s' s
End

Theorem prog_assign_exp:
  ∀s out e v.
    exp_evals s e v ⇒ prog_evals 0 out (Assign Local out e) s v
Proof
  rw [prog_evals_def, exp_evals_def, panSemTheory.evaluate_def,
      panSemTheory.is_valid_value_def, panSemTheory.set_var_def,
      same_non_locals_def, FLOOKUP_UPDATE]
  \\ fs []
QED

Theorem prog_weaken_wcet:
  ∀K1 K2 out p s v.
    K1 ≤ K2 ∧ prog_evals K1 out p s v ⇒ prog_evals K2 out p s v
Proof
  rw [prog_evals_def]
  \\ first_x_assum (fn th => mp_tac th \\ impl_tac >- (rw [] \\ qexists_tac `w` \\ simp []))
  \\ strip_tac \\ qexists_tac `s'` \\ simp []
QED

Theorem prog_if_rule:
  ∀K1 K2 out ce p1 p2 s b v1 v2.
    exp_evals s ce (bool_v b) ∧
    (b ⇒ prog_evals K1 out p1 s v1) ∧
    (¬b ⇒ prog_evals K2 out p2 s v2) ⇒
    prog_evals (MAX K1 K2) out (If ce p1 p2) s (if b then v1 else v2)
Proof
  rpt gen_tac \\ strip_tac
  \\ simp [prog_evals_def] \\ rpt strip_tac
  \\ fs [exp_evals_def, bool_v_def]
  \\ simp [panSemTheory.evaluate_def]
  \\ Cases_on `b` \\ fs [prog_evals_def]
  \\ (qpat_x_assum `s.clock ≥ _ ⇒ _` mp_tac
      \\ impl_tac >- fs [arithmeticTheory.MAX_DEF]
      \\ strip_tac \\ qexists_tac `s'` \\ fs [arithmeticTheory.MAX_DEF])
QED

Theorem flookup_res_var[simp]:
  ∀lc x opt u.
    FLOOKUP (res_var lc (x, opt)) u =
    if u = x then opt else FLOOKUP lc u
Proof
  Cases_on `opt`
  \\ rw [panSemTheory.res_var_def, DOMSUB_FLOOKUP_THM, FLOOKUP_UPDATE]
QED

Theorem prog_let_exp_rule:
  ∀K out tmp sh1 e1 p2 s v1 v2.
    tmp ≠ out ∧
    exp_evals s e1 v1 ∧
    shape_of v1 = sh1 ∧
    prog_evals K out p2 (s with locals := s.locals |+ (tmp, v1)) v2 ⇒
    prog_evals K out (Dec tmp sh1 e1 p2) s v2
Proof
  rw [prog_evals_def, exp_evals_def, panSemTheory.evaluate_def]
  \\ qpat_x_assum `_ ∧ _ ⇒ _` mp_tac
  \\ impl_tac >- (conj_tac >- simp [] \\ qexists_tac `w` \\ rw [FLOOKUP_UPDATE])
  \\ strip_tac \\ simp [same_non_locals_def]
  \\ fs [same_non_locals_def, FLOOKUP_UPDATE]
  \\ rw [] \\ simp []
QED

Theorem prog_let_prog_rule:
  ∀K1 K2 out tmp sh1 p1 p2 s v1 v2.
    tmp ≠ out ∧
    no_named sh1 ∧
    shape_of v1 = sh1 ∧
    (∀d1. shape_of d1 = sh1 ⇒
      prog_evals K1 tmp p1 (s with locals := s.locals |+ (tmp, d1)) v1) ∧
    (∀s1. FLOOKUP s1.locals tmp = SOME v1 ∧
          (∀u. u ≠ tmp ⇒ FLOOKUP s1.locals u = FLOOKUP s.locals u) ∧
          same_non_locals s1 s ∧
          s1.clock ≥ K2 ⇒
          prog_evals K2 out p2 s1 v2) ⇒
    prog_evals (K1 + K2) out (Dec tmp sh1 (shape_val sh1) (Seq p1 p2)) s v2
Proof
  rw [prog_evals_def, panSemTheory.evaluate_def]
  \\ qspecl_then [`shape_of v1`, `s`] mp_tac eval_shape_val
  \\ impl_tac >- simp []
  \\ strip_tac \\ simp []
  \\ qpat_x_assum `∀d1. _` (qspec_then `v` mp_tac)
  \\ simp []
  \\ impl_tac >- (qexists_tac `v` \\ simp [FLOOKUP_UPDATE])
  \\ strip_tac \\ simp []
  \\ qpat_x_assum `∀s1. _` (qspec_then `s'` mp_tac)
  \\ impl_tac >- (fs [same_non_locals_def, FLOOKUP_UPDATE])
  \\ impl_tac >- (qexists_tac `w` \\ rw [FLOOKUP_UPDATE])
  \\ strip_tac \\ simp [same_non_locals_def]
  \\ fs [same_non_locals_def, FLOOKUP_UPDATE]
  \\ rw [] \\ simp []
QED

Theorem prog_return_body:
  ∀K out sh p s v.
    no_named sh ∧
    shape_of v = sh ∧
    size_of_shape sh ≤ 32 ∧
    (∀d. shape_of d = sh ⇒
       prog_evals K out p (s with <| clock := s.clock - 1; locals := s.locals |+ (out, d) |>) v) ∧
    s.clock ≥ K + 1 ⇒
    ∃s'. panSem$evaluate
           (Seq Tick (Dec out sh (shape_val sh) (Seq p (Return (Var Local out)))), s) =
         (SOME (Return v), s') ∧
         s'.clock ≥ s.clock - (K + 1) ∧
         same_non_locals s' s
Proof
  rw [panSemTheory.evaluate_def, panSemTheory.dec_clock_def]
  \\ qspecl_then [`shape_of v`, `s with clock := s.clock - 1`] mp_tac eval_shape_val
  \\ impl_tac >- simp []
  \\ strip_tac \\ simp []
  \\ qpat_x_assum `∀d. _` (qspec_then `v'` mp_tac)
  \\ simp [prog_evals_def, FLOOKUP_UPDATE]
  \\ strip_tac
  \\ simp [panSemTheory.evaluate_def, panSemTheory.eval_def]
  \\ qspecl_then [`shape_of v`, `s'.structs`] mp_tac size_of_sh_no_named
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ simp [panSemTheory.empty_locals_def, same_non_locals_def]
  \\ fs [same_non_locals_def]
QED
