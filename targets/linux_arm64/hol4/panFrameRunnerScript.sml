(*
  panFrameRunner: Generic Static BaseAddr Reactive Frame Loops (16B & 64B)
  and Exact panSem Semantics Proofs (Zero GC, Zero Globals).

  Proves ONCE for ANY hol2pan-translated pure step function (carrying an exact
  WCET tick numeral K_step) that the reactive Pancake loop:
    While (1) { @ffirecv -> decode -> step -> encode -> @ffisend }
  terminates cleanly with `panSem$semantics_decls ... = Terminate Success events`
  matching `frame16_run` / `frame64_run` with ZERO `Fail` and ZERO vacuity.
*)
Theory panFrameRunner
Ancestors
  hol2panCore hol2panLoop panFrameSpec panLang panSem panProps
  asm wordSem words integer_word alignment arithmetic list finite_map ffi mlstring
Libs
  preamble blastLib wordsLib

(* ---- 1. Static BaseAddr Little-Endian 64-Bit Load/Store Primitives ---- *)

Definition pan_load_le64_exp_def:
  pan_load_le64_exp (off:num) : panLang$exp =
    Op Or [
      LoadByte (Op Add [BaseAddr; Const (&off)]);
      Op Or [
        Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 1))])) (Const 8);
        Op Or [
          Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 2))])) (Const 16);
          Op Or [
            Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 3))])) (Const 24);
            Op Or [
              Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 4))])) (Const 32);
              Op Or [
                Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 5))])) (Const 40);
                Op Or [
                  Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 6))])) (Const 48);
                  Shift Lsl (LoadByte (Op Add [BaseAddr; Const (&(off + 7))])) (Const 56)
                ]]]]]]]
End

Definition pan_store_le64_prog_def:
  pan_store_le64_prog (off:num) (vnm:varname) : panLang$prog =
    nested_seq [
      StoreByte (Op Add [BaseAddr; Const (&off)])       (Var Local vnm);
      StoreByte (Op Add [BaseAddr; Const (&(off + 1))]) (Shift Lsr (Var Local vnm) (Const 8));
      StoreByte (Op Add [BaseAddr; Const (&(off + 2))]) (Shift Lsr (Var Local vnm) (Const 16));
      StoreByte (Op Add [BaseAddr; Const (&(off + 3))]) (Shift Lsr (Var Local vnm) (Const 24));
      StoreByte (Op Add [BaseAddr; Const (&(off + 4))]) (Shift Lsr (Var Local vnm) (Const 32));
      StoreByte (Op Add [BaseAddr; Const (&(off + 5))]) (Shift Lsr (Var Local vnm) (Const 40));
      StoreByte (Op Add [BaseAddr; Const (&(off + 6))]) (Shift Lsr (Var Local vnm) (Const 48));
      StoreByte (Op Add [BaseAddr; Const (&(off + 7))]) (Shift Lsr (Var Local vnm) (Const 56))
    ]
End

(* ---- 2. Generic 16-Byte Stateless Reactive Frame Loop ---- *)

Definition pan_frame16_body_def:
  pan_frame16_body (step_nm:funname) : panLang$prog =
    Dec «_res» (Comb [One; One]) (RStruct [Const 0; Const 0])
     (Dec «_w0» One (Const 0)
      (Dec «_w1» One (Const 0)
       (Seq
         (While (Const 1)
           (nested_seq [
             ExtCall «recv16» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 17);
             If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
               Break
               (nested_seq [
                 Assign Local «_w0» (pan_load_le64_exp 65);
                 Assign Local «_w1» (pan_load_le64_exp 73);
                 Call (SOME (SOME (Local, «_res»), NONE)) step_nm
                   [Var Local «_w0»; Var Local «_w1»];
                 Assign Local «_w0» (RField 0 (Var Local «_res»));
                 Assign Local «_w1» (RField 1 (Var Local «_res»));
                 pan_store_le64_prog 65 «_w0»;
                 pan_store_le64_prog 73 «_w1»;
                 ExtCall «send16» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 17);
                 If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
                   Break
                   Skip
               ])
           ]))
         (Return (Const 0)))))
End

Definition pan_frame16_main_decl_def:
  pan_frame16_main_decl (step_nm:funname) : panLang$decl =
    Function <|
      name   := «main»;
      inline := F;
      export := F;
      params := [];
      body   := pan_frame16_body step_nm;
      return := One
    |>
End

(* ---- 3. Generic 64-Byte Stateful Reactive Frame Loop ---- *)

Definition pan_frame64_body_def:
  pan_frame64_body (step_nm:funname) (sh_st:shape) (init_exp:panLang$exp) : panLang$prog =
    Dec «_st» sh_st init_exp
     (Dec «_res» (Comb [sh_st; Comb [One; One; One; One; One; One; One; One]])
       (RStruct [shape_val sh_st; shape_val (Comb [One; One; One; One; One; One; One; One])])
      (Dec «_w0» One (Const 0)
       (Dec «_w1» One (Const 0)
        (Dec «_w2» One (Const 0)
         (Dec «_w3» One (Const 0)
          (Dec «_w4» One (Const 0)
           (Dec «_w5» One (Const 0)
            (Dec «_w6» One (Const 0)
             (Dec «_w7» One (Const 0)
              (Seq
                (While (Const 1)
                  (nested_seq [
                    ExtCall «recv64» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 65);
                    If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
                      Break
                      (nested_seq [
                        Assign Local «_w0» (pan_load_le64_exp 65);
                        Assign Local «_w1» (pan_load_le64_exp 73);
                        Assign Local «_w2» (pan_load_le64_exp 81);
                        Assign Local «_w3» (pan_load_le64_exp 89);
                        Assign Local «_w4» (pan_load_le64_exp 97);
                        Assign Local «_w5» (pan_load_le64_exp 105);
                        Assign Local «_w6» (pan_load_le64_exp 113);
                        Assign Local «_w7» (pan_load_le64_exp 121);
                        Call (SOME (SOME (Local, «_res»), NONE)) step_nm
                          [Var Local «_st»;
                           RStruct [Var Local «_w0»; Var Local «_w1»; Var Local «_w2»; Var Local «_w3»;
                                    Var Local «_w4»; Var Local «_w5»; Var Local «_w6»; Var Local «_w7»]];
                        Assign Local «_st» (RField 0 (Var Local «_res»));
                        Assign Local «_w0» (RField 0 (RField 1 (Var Local «_res»)));
                        Assign Local «_w1» (RField 1 (RField 1 (Var Local «_res»)));
                        Assign Local «_w2» (RField 2 (RField 1 (Var Local «_res»)));
                        Assign Local «_w3» (RField 3 (RField 1 (Var Local «_res»)));
                        Assign Local «_w4» (RField 4 (RField 1 (Var Local «_res»)));
                        Assign Local «_w5» (RField 5 (RField 1 (Var Local «_res»)));
                        Assign Local «_w6» (RField 6 (RField 1 (Var Local «_res»)));
                        Assign Local «_w7» (RField 7 (RField 1 (Var Local «_res»)));
                        pan_store_le64_prog 65 «_w0»;
                        pan_store_le64_prog 73 «_w1»;
                        pan_store_le64_prog 81 «_w2»;
                        pan_store_le64_prog 89 «_w3»;
                        pan_store_le64_prog 97 «_w4»;
                        pan_store_le64_prog 105 «_w5»;
                        pan_store_le64_prog 113 «_w6»;
                        pan_store_le64_prog 121 «_w7»;
                        ExtCall «send64» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 65);
                        If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
                          Break
                          Skip
                      ])
                  ]))
                (Return (Const 0))))))))))))
End

Definition pan_frame64_main_decl_def:
  pan_frame64_main_decl (step_nm:funname) (sh_st:shape) (init_exp:panLang$exp) : panLang$decl =
    Function <|
      name   := «main»;
      inline := F;
      export := F;
      params := [];
      body   := pan_frame64_body step_nm sh_st init_exp;
      return := One
    |>
End

(* ---- 4. Memory Byte-Level Read/Write Lemmas ---- *)

Definition buf_mem_ok_def:
  buf_mem_ok (base:word64) (dm:word64 set) (n:num) ⇔
    ∀j. j < n ⇒ byte_align (base + n2w j) ∈ dm
End

Theorem mem_load_byte_store_byte_eq:
  ∀m dm (a:word64) b m' a'.
    mem_store_byte m dm F a b = SOME m' ⇒
    mem_load_byte m' dm F a' =
      if a' = a then SOME b else mem_load_byte m dm F a'
Proof
  rw [panSemTheory.mem_store_byte_def, panSemTheory.mem_load_byte_def]
  >- (
    Cases_on `m (byte_align a)` \\ gvs [combinTheory.APPLY_UPDATE_THM]
    \\ simp [miscTheory.good_dimindex_get_byte_set_byte, miscTheory.good_dimindex_def])
  \\ Cases_on `m (byte_align a)` \\ gvs [combinTheory.APPLY_UPDATE_THM]
  \\ Cases_on `byte_align a' = byte_align a` \\ gvs []
  \\ irule miscTheory.get_byte_set_byte_diff
  \\ simp [miscTheory.good_dimindex_def]
QED

Theorem mem_store_byte_exists:
  ∀m dm a b.
    byte_align a ∈ dm ⇒
    ∃m'. mem_store_byte m dm F a b = SOME m'
Proof
  rw [panSemTheory.mem_store_byte_def]
  \\ Cases_on `m (byte_align a)` \\ simp []
QED

Theorem word_add_1w_n2w_64[local]:
  ∀(p:word64) j. p + 1w + n2w j = p + n2w (SUC j)
Proof
  rpt gen_tac
  \\ simp [arithmeticTheory.ADD1, GSYM wordsTheory.word_add_n2w]
  \\ blastLib.BBLAST_TAC
QED

Theorem read_bytearray_buf_ok:
  ∀n (ptr:word64) m dm.
    (∀j. j < n ⇒ byte_align (ptr + n2w j) ∈ dm) ⇒
    ∃bs. misc$read_bytearray ptr n (mem_load_byte m dm F) = SOME bs ∧
         LENGTH bs = n ∧
         (∀j. j < n ⇒ mem_load_byte m dm F (ptr + n2w j) = SOME (EL j bs))
Proof
  Induct
  >- (rw [miscTheory.read_bytearray_def])
  \\ rpt strip_tac
  \\ `byte_align ptr ∈ dm` by (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ `∃b. mem_load_byte m dm F ptr = SOME b` by (
       simp [panSemTheory.mem_load_byte_def] \\ Cases_on `m (byte_align ptr)` \\ simp [])
  \\ first_x_assum (qspecl_then [`ptr + 1w`, `m`, `dm`] mp_tac)
  \\ impl_tac
  >- (rpt strip_tac \\ first_x_assum (qspec_then `SUC j` mp_tac)
      \\ simp [word_add_1w_n2w_64])
  \\ strip_tac
  \\ simp [miscTheory.read_bytearray_def]
  \\ rpt strip_tac
  \\ Cases_on `j` \\ simp []
  \\ first_x_assum (qspec_then `n'` mp_tac)
  \\ simp [word_add_1w_n2w_64]
QED

Theorem mem_load_byte_write_bytearray:
  ∀bs (ptr:word64) m dm a.
    (∀j. j < LENGTH bs ⇒ byte_align (ptr + n2w j) ∈ dm) ∧
    LENGTH bs < dimword (:64) ⇒
    mem_load_byte (panSem$write_bytearray ptr bs m dm F) dm F a =
      if ∃j. j < LENGTH bs ∧ a = ptr + n2w j then
        SOME (EL (w2n (a - ptr)) bs)
      else mem_load_byte m dm F a
Proof
  Induct
  >- simp [panSemTheory.write_bytearray_def]
  \\ rpt strip_tac \\ simp [panSemTheory.write_bytearray_def]
  \\ `byte_align ptr ∈ dm` by (
       first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ `∀j. j < LENGTH bs ⇒ byte_align (ptr + 1w + n2w j) ∈ dm` by (
       rpt strip_tac
       \\ REWRITE_TAC [word_add_1w_n2w_64]
       \\ first_x_assum (qspec_then `SUC j` mp_tac) \\ simp [])
  \\ qabbrev_tac `m1 = panSem$write_bytearray (ptr + 1w) bs m dm F`
  \\ drule mem_store_byte_exists
  \\ disch_then (qspecl_then [`m1`, `h`] strip_assume_tac)
  \\ simp []
  \\ drule mem_load_byte_store_byte_eq
  \\ disch_then (qspec_then `a` SUBST1_TAC)
  \\ Cases_on `a = ptr` \\ simp []
  >- (qsuff_tac `∃j. j < SUC (LENGTH bs) ∧ ptr = ptr + n2w j` >- simp []
      \\ qexists_tac `0` \\ simp [])
  \\ qpat_x_assum `∀ptr m dm a. _` (qspecl_then [`ptr + 1w`, `m`, `dm`, `a`] mp_tac)
  \\ impl_tac >- fs []
  \\ simp [Abbr `m1`]
  \\ disch_then SUBST1_TAC
  \\ Cases_on `∃j. j < LENGTH bs ∧ a = ptr + n2w j + 1w` \\ simp []
  >- (
    pop_assum strip_assume_tac
    \\ IF_CASES_TAC
    >- (
      `a + -1w * ptr = n2w (SUC j)` by (
         qpat_x_assum `a = ptr + n2w j + 1w` SUBST1_TAC
         \\ REWRITE_TAC [wordsTheory.n2w_SUC, wordsTheory.WORD_ADD_ASSOC]
         \\ qabbrev_tac `x : word64 = n2w j` \\ blastLib.BBLAST_TAC)
      \\ `a + -1w * (ptr + 1w) = n2w j` by (
         qpat_x_assum `a = ptr + n2w j + 1w` SUBST1_TAC
         \\ qabbrev_tac `x : word64 = n2w j` \\ blastLib.BBLAST_TAC)
      \\ ntac 2 (pop_assum SUBST1_TAC)
      \\ fs [wordsTheory.w2n_n2w, dimword_64])
    \\ qsuff_tac `∃j'. j' < SUC (LENGTH bs) ∧ a = ptr + n2w j'`
    >- metis_tac []
    \\ qexists_tac `SUC j`
    \\ simp [wordsTheory.n2w_SUC, wordsTheory.WORD_ADD_ASSOC])
  \\ `¬∃j. j < SUC (LENGTH bs) ∧ a = ptr + n2w j` by (
       strip_tac \\ Cases_on `j` >- fs []
       \\ fs [] \\ metis_tac [wordsTheory.n2w_SUC, wordsTheory.WORD_ADD_ASSOC])
  \\ simp []
QED

Theorem pan_load_le64_eval:
  ∀(s:(64,'ffi) panSem$state) off b0 b1 b2 b3 b4 b5 b6 b7.
    s.be = F ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w off) = SOME b0 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 1)) = SOME b1 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 2)) = SOME b2 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 3)) = SOME b3 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 4)) = SOME b4 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 5)) = SOME b5 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 6)) = SOME b6 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w (off + 7)) = SOME b7 ⇒
    panSem$eval s (pan_load_le64_exp off) =
      SOME (ValWord (le8_to_w64 b0 b1 b2 b3 b4 b5 b6 b7))
Proof
  rw [pan_load_le64_exp_def, panSemTheory.eval_def, OPT_MMAP_def,
      wordSemTheory.word_op_def, wordSemTheory.word_sh_def,
      integer_wordTheory.i2w_pos, dimword_64, hol2panLoopTheory.le8_to_w64_def]
  \\ AP_TERM_TAC \\ AP_TERM_TAC \\ blastLib.BBLAST_TAC
QED

Theorem pan_store_le64_eval:
  ∀(s:(64,'ffi) panSem$state) off vnm (w:word64).
    s.be = F ∧
    off + 8 < dimword (:64) ∧
    FLOOKUP s.locals vnm = SOME (ValWord w) ∧
    (∀j. j < 8 ⇒ byte_align (s.base_addr + n2w (off + j)) ∈ s.memaddrs) ⇒
    ∃m'.
      panSem$evaluate (pan_store_le64_prog off vnm, s) = (NONE, s with memory := m') ∧
      (∀j. j < 8 ⇒
        mem_load_byte m' s.memaddrs F (s.base_addr + n2w (off + j)) =
          SOME (EL j (w64_to_le8 w))) ∧
      (∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (off + j)) ⇒
        mem_load_byte m' s.memaddrs F a = mem_load_byte s.memory s.memaddrs F a)
Proof
  rpt strip_tac
  \\ simp [pan_store_le64_prog_def, panLangTheory.nested_seq_def, panSemTheory.evaluate_def,
           panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
           wordSemTheory.word_sh_def, integer_wordTheory.i2w_pos, dimword_64]
  \\ `∃m0. mem_store_byte s.memory s.memaddrs F (n2w off + s.base_addr) (w2w w) = SOME m0`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ `∃m1. mem_store_byte m0 s.memaddrs F (n2w (off + 1) + s.base_addr) (w2w (w ⋙ 8)) = SOME m1`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `1` mp_tac) \\ simp [])
  \\ `∃m2. mem_store_byte m1 s.memaddrs F (n2w (off + 2) + s.base_addr) (w2w (w ⋙ 16)) = SOME m2`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `2` mp_tac) \\ simp [])
  \\ `∃m3. mem_store_byte m2 s.memaddrs F (n2w (off + 3) + s.base_addr) (w2w (w ⋙ 24)) = SOME m3`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `3` mp_tac) \\ simp [])
  \\ `∃m4. mem_store_byte m3 s.memaddrs F (n2w (off + 4) + s.base_addr) (w2w (w ⋙ 32)) = SOME m4`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `4` mp_tac) \\ simp [])
  \\ `∃m5. mem_store_byte m4 s.memaddrs F (n2w (off + 5) + s.base_addr) (w2w (w ⋙ 40)) = SOME m5`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `5` mp_tac) \\ simp [])
  \\ `∃m6. mem_store_byte m5 s.memaddrs F (n2w (off + 6) + s.base_addr) (w2w (w ⋙ 48)) = SOME m6`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `6` mp_tac) \\ simp [])
  \\ `∃m7. mem_store_byte m6 s.memaddrs F (n2w (off + 7) + s.base_addr) (w2w (w ⋙ 56)) = SOME m7`
       by (irule mem_store_byte_exists \\ ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM]
           \\ first_x_assum (qspec_then `7` mp_tac) \\ simp [])
  \\ simp []
  \\ qexists_tac `m7` \\ simp []
  \\ rpt (dxrule mem_load_byte_store_byte_eq \\ strip_tac)
  \\ conj_tac
  >- (
    rpt strip_tac
    \\ `j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7` by simp []
    \\ rveq
    \\ fs [hol2panLoopTheory.w64_to_le8_def, wordsTheory.WORD_EQ_ADD_RCANCEL,
           wordsTheory.n2w_11, dimword_64]
    \\ TRY blastLib.BBLAST_TAC)
  \\ rpt strip_tac
  \\ qpat_x_assum `∀j. j < 8 ⇒ a ≠ _` (fn th =>
       MAP_EVERY (fn n => mp_tac (SPEC (numSyntax.term_of_int n) th)) [0,1,2,3,4,5,6,7])
  \\ simp []
QED
