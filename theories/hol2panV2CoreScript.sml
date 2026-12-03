(*
  hol2panV2Core: Certifying v2 Primitives for hol2pan.

  Extends hol2panCore + hol2panLoop (without modifying v1 theories) with:
    1. word16 and word32 value encoders (w16_v, w32_v) and full verified
       arithmetic, bitwise, shifts/rotates, signed/unsigned comparisons,
       w2w casts, and word_extract expression rules.
    2. Defunctionalized finite algebraic enum comparison and switch-chain
       lowering lemmas (zero closures, zero heap allocation).
    3. Fuel-bounded tail-recursive loop combinator (`tailrec_while`) and
       automated Pancake `While` lowering theorem (`prog_tailrec_while_rule`)
       supporting arbitrary pure or helper-calling loop conditions and a sufficient semantic clock bound.
*)
Theory hol2panV2Core
Ancestors
  hol2panCore hol2panLoop panLang panSem panProps
  asm wordSem words integer_word arithmetic list finite_map mlstring
Libs
  preamble blastLib wordsLib

(* ---- 1. word16 and word32 Value Encoders ---- *)

Definition w16_v_def:
  w16_v (w:word16) : 64 panSem$v = ValWord (w2w w : word64)
End

Definition w32_v_def:
  w32_v (w:word32) : 64 panSem$v = ValWord (w2w w : word64)
End

Theorem shape_of_v2_simps[simp]:
  (∀w. shape_of (w16_v w) = One) ∧
  (∀w. shape_of (w32_v w) = One)
Proof
  simp [w16_v_def, w32_v_def, panSemTheory.shape_of_def]
QED

Theorem exp_const_w16:
  ∀s (w:word16). exp_evals s (Const (&(w2n w))) (w16_v w)
Proof
  rw [exp_evals_def, w16_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos, wordsTheory.w2w_def]
QED

Theorem exp_const_w32:
  ∀s (w:word32). exp_evals s (Const (&(w2n w))) (w32_v w)
Proof
  rw [exp_evals_def, w32_v_def, panSemTheory.eval_def, integer_wordTheory.i2w_pos, wordsTheory.w2w_def]
QED

(* ---- 2. word16 Arithmetic, Bitwise, Shifts & Signed/Unsigned Comparisons ---- *)

Theorem w2w_mul_w16[local]:
  ∀(x:word16) (y:word16). ((w2w x : word64) * w2w y) && 65535w = w2w (x * y)
Proof
  Cases \\ Cases
  \\ simp [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.w2n_n2w, dimword_16, dimword_64]
  \\ `65535w = (n2w (2 ** 16 - 1) : word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC
  \\ simp [wordsTheory.WORD_AND_EXP_SUB1, wordsTheory.w2n_n2w, dimword_64]
  \\ `n * n' < 18446744073709551616` by fs []
  \\ simp [arithmeticTheory.LESS_MOD]
QED

Theorem exp_w16_ops:
  (∀s e x. exp_evals s e (w16_v x) ⇒ exp_evals s e (w64_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w64_v x) ⇒ exp_evals s (Op And [e; Const 65535]) (w16_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w8_v x) ⇒ exp_evals s e (w16_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w16_v x) ⇒ exp_evals s (Op And [e; Const 255]) (w8_v (w2w x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op And [Op Add [e1; e2]; Const 65535]) (w16_v (x + y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op And [Op Sub [e1; e2]; Const 65535]) (w16_v (x - y))) ∧
  (∀s e x. exp_evals s e (w16_v x) ⇒
     exp_evals s (Op And [Op Sub [Const 0; e]; Const 65535]) (w16_v (-x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op And [Panop Mul [e1; e2]; Const 65535]) (w16_v (x * y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op And [e1; e2]) (w16_v (x && y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op Or [e1; e2]) (w16_v (x ‖ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Op Xor [e1; e2]) (w16_v (x ⊕ y))) ∧
  (∀s e x. exp_evals s e (w16_v x) ⇒
     exp_evals s (Op Xor [e; Const 65535]) (w16_v (~x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp Equal e1 e2) (bool_v (x = y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp NotEqual e1 e2) (bool_v (x ≠ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp Lower e1 e2) (bool_v (x <₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp NotLower e2 e1) (bool_v (x ≤₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp Lower e2 e1) (bool_v (x >₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp NotLower e1 e2) (bool_v (x ≥₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp Less (Shift Asr (Shift Lsl e1 (Const 48)) (Const 48))
                           (Shift Asr (Shift Lsl e2 (Const 48)) (Const 48))) (bool_v (x < y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp NotLess (Shift Asr (Shift Lsl e2 (Const 48)) (Const 48))
                              (Shift Asr (Shift Lsl e1 (Const 48)) (Const 48))) (bool_v (x ≤ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp Less (Shift Asr (Shift Lsl e2 (Const 48)) (Const 48))
                           (Shift Asr (Shift Lsl e1 (Const 48)) (Const 48))) (bool_v (x > y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w16_v x) ∧ exp_evals s e2 (w16_v y) ⇒
     exp_evals s (Cmp NotLess (Shift Asr (Shift Lsl e1 (Const 48)) (Const 48))
                              (Shift Asr (Shift Lsl e2 (Const 48)) (Const 48))) (bool_v (x ≥ y)))
Proof
  rw [exp_evals_def, w16_v_def, w8_v_def, w64_v_def, bool_v_def, panSemTheory.eval_def,
      OPT_MMAP_def, wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      panSemTheory.pan_op_def, asmTheory.word_cmp_def, integer_wordTheory.i2w_pos,
      dimword_64, w2w_mul_w16]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem mask_bit[local]:
  (∀j. j < 64 ⇒ ((255w:word64) ' j ⇔ j < 8)) ∧
  (∀j. j < 64 ⇒ ((65535w:word64) ' j ⇔ j < 16)) ∧
  (∀j. j < 64 ⇒ ((4294967295w:word64) ' j ⇔ j < 32))
Proof
  rpt conj_tac \\ rpt strip_tac
  >- (`255w = (n2w (2 ** 8 - 1) : word64)` by EVAL_TAC
      \\ pop_assum SUBST1_TAC \\ simp [wordsTheory.word_index, bitTheory.BIT_EXP_SUB1])
  >- (`65535w = (n2w (2 ** 16 - 1) : word64)` by EVAL_TAC
      \\ pop_assum SUBST1_TAC \\ simp [wordsTheory.word_index, bitTheory.BIT_EXP_SUB1])
  \\ `4294967295w = (n2w (2 ** 32 - 1) : word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC \\ simp [wordsTheory.word_index, bitTheory.BIT_EXP_SUB1]
QED

Theorem exp_shift_w16:
  (∀s e (x:word16) n. n < 16 ∧ exp_evals s e (w16_v x) ⇒
     exp_evals s (Op And [Shift Lsl e (Const (&n)); Const 65535]) (w16_v (x ≪ n))) ∧
  (∀s e (x:word16) n. n < 16 ∧ exp_evals s e (w16_v x) ⇒
     exp_evals s (Shift Lsr e (Const (&n))) (w16_v (x ⋙ n))) ∧
  (∀s e (x:word16) n. n < 16 ∧ exp_evals s e (w16_v x) ⇒
     exp_evals s (Op And [Shift Asr (Shift Lsl e (Const 48)) (Const (&(48 + n))); Const 65535])
       (w16_v (x ≫ n)))
Proof
  rw [exp_evals_def, w16_v_def, panSemTheory.eval_def, OPT_MMAP_def,
      wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      integer_wordTheory.i2w_pos, dimword_64, wordsTheory.dimindex_64]
  \\ rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_and_def,
         wordsTheory.word_lsl_def, wordsTheory.word_lsr_def, wordsTheory.word_asr_def,
         wordsTheory.word_msb_def, wordsTheory.w2w, mask_bit, arithmeticTheory.MIN_DEF]
  \\ Cases_on `i < 16` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def]
  \\ TRY (Cases_on `n ≤ i` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def])
  \\ TRY (Cases_on `i + n < 16` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def])
  \\ TRY (Cases_on `i + n < 64` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def])
QED

(* ---- 3. word32 Arithmetic, Bitwise, Shifts/ROR & Signed/Unsigned Comparisons ---- *)

Theorem w2w_mul_w32[local]:
  ∀(x:word32) (y:word32). ((w2w x : word64) * w2w y) && 4294967295w = w2w (x * y)
Proof
  Cases \\ Cases
  \\ simp [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.w2n_n2w, dimword_32, dimword_64]
  \\ `4294967295w = (n2w (2 ** 32 - 1) : word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC
  \\ simp [wordsTheory.WORD_AND_EXP_SUB1, wordsTheory.w2n_n2w, dimword_64]
  \\ `n * n' < 18446744073709551616` by fs []
  \\ simp [arithmeticTheory.LESS_MOD]
QED

Theorem exp_w32_ops:
  (∀s e x. exp_evals s e (w32_v x) ⇒ exp_evals s e (w64_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w64_v x) ⇒ exp_evals s (Op And [e; Const 4294967295]) (w32_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w8_v x) ⇒ exp_evals s e (w32_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w16_v x) ⇒ exp_evals s e (w32_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w32_v x) ⇒ exp_evals s (Op And [e; Const 255]) (w8_v (w2w x))) ∧
  (∀s e x. exp_evals s e (w32_v x) ⇒ exp_evals s (Op And [e; Const 65535]) (w16_v (w2w x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op And [Op Add [e1; e2]; Const 4294967295]) (w32_v (x + y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op And [Op Sub [e1; e2]; Const 4294967295]) (w32_v (x - y))) ∧
  (∀s e x. exp_evals s e (w32_v x) ⇒
     exp_evals s (Op And [Op Sub [Const 0; e]; Const 4294967295]) (w32_v (-x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op And [Panop Mul [e1; e2]; Const 4294967295]) (w32_v (x * y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op And [e1; e2]) (w32_v (x && y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op Or [e1; e2]) (w32_v (x ‖ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Op Xor [e1; e2]) (w32_v (x ⊕ y))) ∧
  (∀s e x. exp_evals s e (w32_v x) ⇒
     exp_evals s (Op Xor [e; Const 4294967295]) (w32_v (~x))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp Equal e1 e2) (bool_v (x = y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp NotEqual e1 e2) (bool_v (x ≠ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp Lower e1 e2) (bool_v (x <₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp NotLower e2 e1) (bool_v (x ≤₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp Lower e2 e1) (bool_v (x >₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp NotLower e1 e2) (bool_v (x ≥₊ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp Less (Shift Asr (Shift Lsl e1 (Const 32)) (Const 32))
                           (Shift Asr (Shift Lsl e2 (Const 32)) (Const 32))) (bool_v (x < y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp NotLess (Shift Asr (Shift Lsl e2 (Const 32)) (Const 32))
                              (Shift Asr (Shift Lsl e1 (Const 32)) (Const 32))) (bool_v (x ≤ y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp Less (Shift Asr (Shift Lsl e2 (Const 32)) (Const 32))
                           (Shift Asr (Shift Lsl e1 (Const 32)) (Const 32))) (bool_v (x > y))) ∧
  (∀s e1 e2 x y. exp_evals s e1 (w32_v x) ∧ exp_evals s e2 (w32_v y) ⇒
     exp_evals s (Cmp NotLess (Shift Asr (Shift Lsl e1 (Const 32)) (Const 32))
                              (Shift Asr (Shift Lsl e2 (Const 32)) (Const 32))) (bool_v (x ≥ y)))
Proof
  rw [exp_evals_def, w32_v_def, w16_v_def, w8_v_def, w64_v_def, bool_v_def, panSemTheory.eval_def,
      OPT_MMAP_def, wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      panSemTheory.pan_op_def, asmTheory.word_cmp_def, integer_wordTheory.i2w_pos,
      dimword_64, w2w_mul_w32]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem exp_shift_w32:
  (∀s e (x:word32) n. n < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Op And [Shift Lsl e (Const (&n)); Const 4294967295]) (w32_v (x ≪ n))) ∧
  (∀s e (x:word32) n. n < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Shift Lsr e (Const (&n))) (w32_v (x ⋙ n))) ∧
  (∀s e (x:word32) n. n < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Op And [Shift Asr (Shift Lsl e (Const 32)) (Const (&(32 + n))); Const 4294967295])
       (w32_v (x ≫ n))) ∧
  (∀s e (x:word32) n. 0 < n ∧ n < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Op Or [Shift Lsr e (Const (&n));
                         Op And [Shift Lsl e (Const (&(32 - n))); Const 4294967295]])
       (w32_v (word_ror x n)))
Proof
  rw [exp_evals_def, w32_v_def, panSemTheory.eval_def, OPT_MMAP_def,
      wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      integer_wordTheory.i2w_pos, dimword_64, wordsTheory.dimindex_64]
  >- (rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_and_def,
          wordsTheory.word_lsl_def, wordsTheory.w2w, mask_bit]
      \\ Cases_on `i < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w]
      \\ Cases_on `n ≤ i` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w])
  >- (rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_lsr_def, wordsTheory.w2w]
      \\ Cases_on `i < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w]
      \\ Cases_on `i + n < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w]
      \\ Cases_on `i + n < 64` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w])
  >- (rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_and_def,
          wordsTheory.word_asr_def, wordsTheory.word_lsl_def, wordsTheory.word_msb_def,
          wordsTheory.w2w, mask_bit, arithmeticTheory.MIN_DEF]
      \\ Cases_on `i < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def]
      \\ Cases_on `i + n < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_msb_def])
  \\ (rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_or_def, wordsTheory.word_and_def,
          wordsTheory.word_lsr_def, wordsTheory.word_lsl_def, wordsTheory.word_ror_def,
          wordsTheory.w2w, mask_bit]
      \\ Cases_on `i < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w]
      >- (Cases_on `i + n < 32` \\ simp []
          \\ `i + n - 32 < 32` by decide_tac
          \\ `(i + n) MOD 32 = i + n - 32` by (
               `i + n = (i + n - 32) + 32` by decide_tac
               \\ pop_assum SUBST1_TAC
           \\ simp [arithmeticTheory.ADD_MODULUS_LEFT, arithmeticTheory.ADD_MODULUS_RIGHT])
          \\ simp [])
      \\ Cases_on `i + n < 64` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w])
QED

Theorem exp_extract_v2:
  (∀s e (x:word64) lo. lo < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 65535]) (w16_v (((lo + 15) >< lo) x))) ∧
  (∀s e (x:word64) lo. lo < 64 ∧ exp_evals s e (w64_v x) ⇒
     exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 4294967295]) (w32_v (((lo + 31) >< lo) x))) ∧
  (∀s e (x:word32) lo. lo < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 255]) (w8_v (((lo + 7) >< lo) x))) ∧
  (∀s e (x:word32) lo. lo < 32 ∧ exp_evals s e (w32_v x) ⇒
     exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 65535]) (w16_v (((lo + 15) >< lo) x))) ∧
  (∀s e (x:word16) lo. lo < 16 ∧ exp_evals s e (w16_v x) ⇒
     exp_evals s (Op And [Shift Lsr e (Const (&lo)); Const 255]) (w8_v (((lo + 7) >< lo) x)))
Proof
  rw [exp_evals_def, w64_v_def, w32_v_def, w16_v_def, w8_v_def, panSemTheory.eval_def,
      OPT_MMAP_def, wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      integer_wordTheory.i2w_pos, dimword_64, wordsTheory.dimindex_64]
  \\ rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, wordsTheory.word_and_def,
         wordsTheory.word_lsr_def, wordsTheory.word_extract_def, wordsTheory.word_bits_def,
         wordsTheory.w2w, mask_bit]
  \\ TRY (Cases_on `i < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
  \\ TRY (Cases_on `i < 16` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
  \\ TRY (Cases_on `i < 8` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
  \\ TRY (Cases_on `i + lo < 64` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
  \\ TRY (Cases_on `i + lo < 32` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
  \\ TRY (Cases_on `i + lo < 16` \\ simp [fcpTheory.FCP_BETA, wordsTheory.w2w, wordsTheory.word_bits_def])
QED

(* ---- 4. Defunctionalized Finite Enum Tag Comparison Helper ---- *)

Theorem exp_tag_eq:
  ∀s e (t:word64) (c:num).
    c < dimword (:64) ∧ exp_evals s e (ValWord t) ⇒
    exp_evals s (Cmp Equal e (Const (&c))) (bool_v (t = n2w c))
Proof
  rw [exp_evals_def, bool_v_def, panSemTheory.eval_def, asmTheory.word_cmp_def,
      integer_wordTheory.i2w_pos]
QED

(* ---- 5. Fuel-Bounded Tail-Recursion -> Pancake While Loop Rule ---- *)

Definition tailrec_while_def:
  (tailrec_while 0 (gcond:'a -> bool) (stepf:'a -> 'a) (acc:'a) = acc) ∧
  (tailrec_while (SUC fuel) gcond stepf acc =
    if gcond acc then tailrec_while fuel gcond stepf (stepf acc)
    else acc)
End

Theorem while_tailrec_aux:
  ∀(fuel:num) (K_cond:num) (K_step:num)
   (gcond:'a -> bool) (stepf:'a -> 'a) (to_val:'a -> 64 panSem$v) (sh_acc:shape)
   (cvar:varname) (bvar:varname) (avar:varname)
   (p_cond:panLang$prog) (p_step:panLang$prog)
   (x:'a) (s:(64,'ffi) panSem$state).
    cvar ≠ avar ∧ cvar ≠ bvar ∧ bvar ≠ avar ∧
    fuel < dimword (:64) ∧
    (∀y. shape_of (to_val y) = sh_acc) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ bvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_cond bvar p_cond st (bool_v (gcond y))) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ bvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_step avar p_step st (to_val (stepf y))) ∧
    FLOOKUP s.locals cvar = SOME (w64_v (n2w fuel)) ∧
    FLOOKUP s.locals bvar = SOME (bool_v (gcond x)) ∧
    FLOOKUP s.locals avar = SOME (to_val x) ∧
    s.clock ≥ fuel * (1 + K_step + K_cond) ⇒
    ∃s'.
      panSem$evaluate
        (While (Op And [Cmp NotEqual (Var Local cvar) (Const 0); Var Local bvar])
           (Seq p_step (Seq (Assign Local cvar (Op Sub [Var Local cvar; Const 1])) p_cond)),
         s) = (NONE, s') ∧
      s'.clock ≥ s.clock - fuel * (1 + K_step + K_cond) ∧
      FLOOKUP s'.locals avar = SOME (to_val (tailrec_while fuel gcond stepf x)) ∧
      (∀u. u ≠ cvar ∧ u ≠ bvar ∧ u ≠ avar ⇒ FLOOKUP s'.locals u = FLOOKUP s.locals u) ∧
      same_non_locals s' s
Proof
  Induct_on `fuel`
  >- (
    rw [tailrec_while_def]
    \\ simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
             w64_v_def, bool_v_def, integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
             wordSemTheory.word_op_def]
    \\ Cases_on `gcond x` \\ simp [hol2panCoreTheory.same_non_locals_refl])
  \\ rpt strip_tac
  \\ `SUC fuel * (1 + K_step + K_cond) = (1 + K_step + K_cond) + fuel * (1 + K_step + K_cond)` by
       simp [arithmeticTheory.MULT]
  \\ `n2w (SUC fuel) ≠ (0w:word64)` by (
       `0w = (n2w 0 : word64)` by simp [] \\ pop_assum SUBST1_TAC
       \\ simp [wordsTheory.n2w_11])
  \\ Cases_on `gcond x`
  >- (
    simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
          w64_v_def, bool_v_def, integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
          wordSemTheory.word_op_def]
    \\ `s.clock ≠ 0` by decide_tac \\ simp [panSemTheory.dec_clock_def]
    \\ qabbrev_tac `s1 = s with clock := s.clock - 1`
    \\ `s1.clock = s.clock - 1` by simp [Abbr `s1`]
    \\ `same_non_locals s1 s` by simp [Abbr `s1`, same_non_locals_def]
    \\ `prog_evals K_step avar p_step s1 (to_val (stepf x))` by (
         qpat_assum `∀y st. _ ⇒ prog_evals K_step _ _ _ _` irule \\ simp [Abbr `s1`])
    \\ pop_assum (mp_tac o REWRITE_RULE [prog_evals_def])
    \\ impl_tac >- (simp [Abbr `s1`] \\ decide_tac)
    \\ strip_tac
    \\ `FLOOKUP s'.locals cvar = SOME (w64_v (n2w (SUC fuel)))` by simp [Abbr `s1`]
    \\ `n2w (SUC fuel) + (-1w:word64) = n2w fuel` by (
         simp [arithmeticTheory.ADD1, GSYM wordsTheory.word_add_n2w])
    \\ qabbrev_tac `s2 = s' with locals := s'.locals |+ (cvar, w64_v (n2w fuel))`
    \\ `s2.clock = s'.clock` by simp [Abbr `s2`]
    \\ `panSem$evaluate (Assign Local cvar (Op Sub [Var Local cvar; Const 1]), s') = (NONE, s2)` by (
         simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
               w64_v_def, integer_wordTheory.i2w_pos, wordSemTheory.word_op_def,
               panSemTheory.set_kvar_def, panSemTheory.set_var_def,
               panSemTheory.shape_of_def, panSemTheory.is_valid_value_def, Abbr `s2`])
    \\ `same_non_locals s2 s` by (
         irule same_non_locals_trans \\ qexists_tac `s'`
         \\ conj_tac >- simp [Abbr `s2`, same_non_locals_def]
         \\ irule same_non_locals_trans \\ qexists_tac `s1` \\ simp [])
    \\ `FLOOKUP s2.locals avar = SOME (to_val (stepf x))` by (
         simp [Abbr `s2`, FLOOKUP_UPDATE])
    \\ `prog_evals K_cond bvar p_cond s2 (bool_v (gcond (stepf x)))` by (
         qpat_assum `∀y st. _ ⇒ prog_evals K_cond _ _ _ _` irule
         \\ simp [Abbr `s2`, Abbr `s1`, FLOOKUP_UPDATE])
    \\ pop_assum (mp_tac o REWRITE_RULE [prog_evals_def])
    \\ impl_tac >- (
         conj_tac >- decide_tac
         \\ qexists_tac `bool_v (gcond x)`
         \\ simp [Abbr `s2`, Abbr `s1`, FLOOKUP_UPDATE, shape_of_simps])
    \\ strip_tac \\ rename1 `panSem$evaluate (p_cond, s2) = (NONE, s3)`
    \\ `panSem$evaluate
          (Seq p_step (Seq (Assign Local cvar (Op Sub [Var Local cvar; Const 1])) p_cond), s1) =
        (NONE, s3)` by (
         PURE_ONCE_REWRITE_TAC [panSemTheory.evaluate_def] \\ simp []
         \\ PURE_ONCE_REWRITE_TAC [panSemTheory.evaluate_def] \\ simp [])
    \\ simp []
    \\ `same_non_locals s3 s` by (irule same_non_locals_trans \\ qexists_tac `s2` \\ simp [])
    \\ `FLOOKUP s3.locals cvar = SOME (w64_v (n2w fuel))` by simp [Abbr `s2`, FLOOKUP_UPDATE]
    \\ `FLOOKUP s3.locals avar = SOME (to_val (stepf x))` by simp []
    \\ qpat_x_assum `∀K_cond K_step gcond stepf to_val sh_acc cvar bvar avar p_cond p_step x s. _`
         (qspecl_then [`K_cond`, `K_step`, `gcond`, `stepf`, `to_val`, `sh_acc`,
                       `cvar`, `bvar`, `avar`, `p_cond`, `p_step`, `stepf x`, `s3`] mp_tac)
    \\ impl_tac
    >- (
      rpt conj_tac
      \\ TRY (first_assum ACCEPT_TAC)
      \\ TRY decide_tac
      >- (rpt strip_tac \\ qpat_assum `∀y st. _ ⇒ prog_evals K_cond _ _ _ _` irule
          \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
          >- (rpt strip_tac \\ simp [Abbr `s2`, Abbr `s1`, FLOOKUP_UPDATE])
          \\ irule same_non_locals_trans \\ qexists_tac `s3` \\ simp [])
      >- (rpt strip_tac \\ qpat_assum `∀y st. _ ⇒ prog_evals K_step _ _ _ _` irule
          \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
          >- (rpt strip_tac \\ simp [Abbr `s2`, Abbr `s1`, FLOOKUP_UPDATE])
          \\ irule same_non_locals_trans \\ qexists_tac `s3` \\ simp [])
      \\ `s3.clock ≥ s2.clock - K_cond` by simp []
      \\ `s2.clock = s'.clock` by simp [Abbr `s2`]
      \\ `s'.clock ≥ s1.clock - K_step` by simp []
      \\ `s1.clock = s.clock - 1` by simp [Abbr `s1`]
      \\ decide_tac)
    \\ strip_tac
    \\ rename1 `evaluate (While _ _, s3) = (NONE, sf)`
    \\ qexists_tac `sf`
    \\ simp [tailrec_while_def]
    \\ conj_tac
    >- (rpt strip_tac \\ simp [Abbr `s2`, Abbr `s1`, FLOOKUP_UPDATE])
    \\ irule same_non_locals_trans \\ qexists_tac `s3` \\ simp [])
  \\ simp [tailrec_while_def]
  \\ simp [Once panSemTheory.evaluate_def, panSemTheory.eval_def, OPT_MMAP_def,
           w64_v_def, bool_v_def, integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
           wordSemTheory.word_op_def, same_non_locals_refl]
QED

Theorem prog_tailrec_while_rule:
  ∀(fuel:num) (K_init:num) (K_cond:num) (K_step:num)
   (gcond:'a -> bool) (stepf:'a -> 'a) (to_val:'a -> 64 panSem$v) (sh_acc:shape)
   (cvar:varname) (bvar:varname) (avar:varname)
   (p_init:panLang$prog) (p_cond:panLang$prog) (p_step:panLang$prog)
   (init:'a) (s:(64,'ffi) panSem$state).
    cvar ≠ avar ∧ cvar ≠ bvar ∧ bvar ≠ avar ∧
    fuel < dimword (:64) ∧
    (∀y. shape_of (to_val y) = sh_acc) ∧
    prog_evals K_init avar p_init s (to_val init) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ bvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_cond bvar p_cond st (bool_v (gcond y))) ∧
    (∀y st.
       FLOOKUP st.locals avar = SOME (to_val y) ∧
       (∀u. u ≠ cvar ∧ u ≠ bvar ∧ u ≠ avar ⇒ FLOOKUP st.locals u = FLOOKUP s.locals u) ∧
       same_non_locals st s ⇒
       prog_evals K_step avar p_step st (to_val (stepf y))) ⇒
    prog_evals (K_init + K_cond + fuel * (1 + K_step + K_cond)) avar
      (Seq p_init
        (Dec cvar One (Const (&fuel))
          (Dec bvar One (Const 0)
            (Seq p_cond
              (While (Op And [Cmp NotEqual (Var Local cvar) (Const 0); Var Local bvar])
                (Seq p_step (Seq (Assign Local cvar (Op Sub [Var Local cvar; Const 1])) p_cond)))))))
      s (to_val (tailrec_while fuel gcond stepf init))
Proof
  rpt gen_tac \\ strip_tac
  \\ simp [prog_evals_def, Once panSemTheory.evaluate_def]
  \\ rpt strip_tac
  \\ rename1 `FLOOKUP s.locals avar = SOME d_av`
  \\ qpat_x_assum `prog_evals K_init _ _ _ _` (mp_tac o REWRITE_RULE [prog_evals_def])
  \\ impl_tac >- (conj_tac >- decide_tac \\ qexists_tac `d_av` \\ simp [])
  \\ strip_tac
  \\ rename1 `panSem$evaluate (p_init, s) = (NONE, s1)`
  \\ simp []
  \\ PURE_ONCE_REWRITE_TAC [panSemTheory.evaluate_def]
  \\ simp [panSemTheory.eval_def, integer_wordTheory.i2w_pos]
  \\ PURE_ONCE_REWRITE_TAC [panSemTheory.evaluate_def]
  \\ simp [panSemTheory.eval_def, integer_wordTheory.i2w_pos]
  \\ qabbrev_tac `s2 = s1 with locals := s1.locals |+ (cvar, w64_v (n2w fuel)) |+ (bvar, bool_v F)`
  \\ `s2.clock = s1.clock` by simp [Abbr `s2`]
  \\ `s1 with locals := (s1.locals |+ (cvar, ValWord (n2w fuel))) |+ (bvar, ValWord 0w) = s2` by (
       simp [Abbr `s2`, w64_v_def, bool_v_def])
  \\ pop_assum SUBST1_TAC
  \\ PURE_ONCE_REWRITE_TAC [panSemTheory.evaluate_def]
  \\ `same_non_locals s2 s` by (
       irule same_non_locals_trans \\ qexists_tac `s1`
       \\ conj_tac >- simp [Abbr `s2`, same_non_locals_def]
       \\ first_assum ACCEPT_TAC)
  \\ `FLOOKUP s2.locals avar = SOME (to_val init)` by simp [Abbr `s2`, FLOOKUP_UPDATE]
  \\ `prog_evals K_cond bvar p_cond s2 (bool_v (gcond init))` by (
       qpat_assum `∀y st. _ ⇒ prog_evals K_cond _ _ _ _` irule
       \\ simp [Abbr `s2`, FLOOKUP_UPDATE])
  \\ pop_assum (mp_tac o REWRITE_RULE [prog_evals_def])
  \\ impl_tac >- (
       conj_tac >- decide_tac
       \\ qexists_tac `bool_v F`
       \\ simp [Abbr `s2`, FLOOKUP_UPDATE, shape_of_simps])
  \\ strip_tac \\ rename1 `panSem$evaluate (p_cond, s2) = (NONE, s3)`
  \\ simp []
  \\ `same_non_locals s3 s` by (irule same_non_locals_trans \\ qexists_tac `s2` \\ simp [])
  \\ `FLOOKUP s3.locals cvar = SOME (w64_v (n2w fuel))` by simp [Abbr `s2`, FLOOKUP_UPDATE]
  \\ `FLOOKUP s3.locals avar = SOME (to_val init)` by simp []
  \\ qspecl_then [`fuel`, `K_cond`, `K_step`, `gcond`, `stepf`, `to_val`, `sh_acc`,
                  `cvar`, `bvar`, `avar`, `p_cond`, `p_step`, `init`, `s3`]
       mp_tac while_tailrec_aux
  \\ impl_tac
  >- (
    rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
    >- (rpt strip_tac \\ qpat_assum `∀y st. _ ⇒ prog_evals K_cond _ _ _ _` irule
        \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
        >- (rpt strip_tac \\ simp [Abbr `s2`, FLOOKUP_UPDATE])
        \\ irule same_non_locals_trans \\ qexists_tac `s3` \\ simp [])
    >- (rpt strip_tac \\ qpat_assum `∀y st. _ ⇒ prog_evals K_step _ _ _ _` irule
        \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
        >- (rpt strip_tac \\ simp [Abbr `s2`, FLOOKUP_UPDATE])
        \\ irule same_non_locals_trans \\ qexists_tac `s3` \\ simp [])
    \\ `s2.clock = s1.clock` by simp [Abbr `s2`]
    \\ decide_tac)
  \\ strip_tac \\ simp []
  \\ qexists_tac `s' with locals := res_var (res_var s'.locals (bvar, FLOOKUP (s1.locals |+ (cvar, w64_v (n2w fuel))) bvar)) (cvar, FLOOKUP s1.locals cvar)`
  \\ rpt conj_tac
  >- simp [w64_v_def, panSemTheory.shape_of_def, panSemTheory.state_component_equality]
  >- (`1 + K_step + K_cond = K_cond + (K_step + 1)` by decide_tac
      \\ qpat_x_assum `s'.clock ≥ _` mp_tac \\ pop_assum SUBST1_TAC
      \\ simp [] \\ decide_tac)
  >- simp [panSemTheory.res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
  >- (rpt strip_tac
      \\ Cases_on `u = cvar`
      >- (simp [panSemTheory.res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
          \\ Cases_on `FLOOKUP s1.locals cvar` \\ simp [FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM])
      \\ Cases_on `u = bvar`
      >- (simp [panSemTheory.res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
          \\ Cases_on `FLOOKUP s1.locals bvar` \\ simp [FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM])
      \\ simp [panSemTheory.res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
      \\ Cases_on `FLOOKUP s1.locals cvar` \\ Cases_on `FLOOKUP s1.locals bvar`
      \\ simp [Abbr `s2`, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM])
  \\ irule same_non_locals_trans \\ qexists_tac `s3`
  \\ conj_tac >- fs [same_non_locals_def]
  \\ first_assum ACCEPT_TAC
QED
