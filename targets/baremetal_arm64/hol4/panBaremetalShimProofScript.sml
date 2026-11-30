(*
  hol2pan Bare-Metal ARM64 EL1h Reset & PL011 UART0 MMIO Shim Proof
  (ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC).

  Proves real L3 ARMv8 EL1h instruction semantics (via arm8_stepLib + panBaremetalErasure)
  for ANY zero-GC Pancake ARM64 kernel inside [0x400000B0..0x40010000) with
  bitmaps in [0x40030018..0x40040000) and reset entry _start = 0x40020000:
    1. 49-step EL1h CPU reset proof (_start -> PL011 UARTCR=0x0301 -> cml_main -> cake_main),
       setting SP_EL1 = 0x400D0000 (16-byte aligned) and initializing CakeML heap/stack headers.
    2. Universal safety + constructive liveness proofs for PL011 UART0 MMIO `ffirecv64`
       and `ffisend64` (arbitrary UARTFR busy polling + zero SVC #0).
    3. Universal TX-silence proofs for bare-metal `cml_exit` / `cml_install` halt spins.
    4. Parameterized `ffi_interfer_ok`, `install_interfer_ok`, `start_pc_ok`, `lo55`,
       and `bm_interfer_ok_slot_imp_erase_ok` for `bm_mc_slot` / `erase_el1_mc`.
*)
Theory panBaremetalShimProof
Ancestors
  words arithmetic list combin pred_set relation
  arm8 arm8_step arm8_target arm8_config arm8_configProof
  asmProps targetSem misc
  panShimSpec panArm8Erasure panShimProof panBaremetalSpec panBaremetalErasure
Libs
  preamble blastLib wordsLib arm8_stepLib

(* ---- 1. Bare-Metal Regions, Disjointness & Memory Congruence ---- *)

Definition bm_shim_code_region_def:
  bm_shim_code_region : word64 set =
    { a | BM_VENEERS_BASE ≤₊ a ∧ a <₊ BM_CAKE_MAIN } ∪
    { a | BM_SHIM_BASE ≤₊ a ∧ a <₊ BM_SHIM_END }
End

Definition bm_cml_ptrs_region_def:
  bm_cml_ptrs_region : word64 set =
    { a | BM_CML_HEAP ≤₊ a ∧ a <₊ BM_CAKE_BITMAPS }
End

Definition bm_heap_hdr_region_def:
  bm_heap_hdr_region : word64 set =
    { a | BM_HEAP ≤₊ a ∧ a <₊ BM_HEAP + 40w }
End

Theorem bm_shim_loaded_cong:
  ∀cb_begin cb_end bm_buf_end m1 m2.
    (∀a. a ∈ bm_shim_code_region ⇒ m1 a = m2 a) ⇒
    (bm_shim_loaded cb_begin cb_end bm_buf_end m1 ⇔
     bm_shim_loaded cb_begin cb_end bm_buf_end m2)
Proof
  rpt strip_tac
  \\ simp [bm_shim_loaded_def]
  \\ `LENGTH (bm_slot_veneers cb_begin cb_end bm_buf_end) = 44` by simp [bm_slot_veneers_def]
  \\ `LENGTH pan_baremetal_shim_words = 85` by simp [pan_baremetal_shim_words_def]
  \\ `words32_in_mem BM_VENEERS_BASE (bm_slot_veneers cb_begin cb_end bm_buf_end) m1 ⇔
      words32_in_mem BM_VENEERS_BASE (bm_slot_veneers cb_begin cb_end bm_buf_end) m2` by
     (irule words32_in_mem_cong
      \\ simp [BM_VENEERS_BASE_def, dimword_64]
      \\ rpt strip_tac \\ first_x_assum irule
      \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def])
  \\ `words32_in_mem BM_SHIM_BASE pan_baremetal_shim_words m1 ⇔
      words32_in_mem BM_SHIM_BASE pan_baremetal_shim_words m2` by
     (irule words32_in_mem_cong
      \\ simp [BM_SHIM_BASE_def, dimword_64]
      \\ rpt strip_tac \\ first_x_assum irule
      \\ fs [bm_shim_code_region_def, BM_SHIM_BASE_def, BM_SHIM_END_def])
  \\ simp []
QED

Theorem bm_shim_loaded_update[local]:
  ∀cb_begin cb_end bm_buf_end m a b.
    a ∉ bm_shim_code_region ⇒
    (bm_shim_loaded cb_begin cb_end bm_buf_end (m⦇a ↦ b⦈) ⇔
     bm_shim_loaded cb_begin cb_end bm_buf_end m)
Proof
  rpt strip_tac \\ irule bm_shim_loaded_cong
  \\ simp [combinTheory.APPLY_UPDATE_THM] \\ rpt strip_tac \\ rw [] \\ fs []
QED

Theorem untagged_lt_2g[local]:
  ∀a:word64. a <₊ 0x80000000w ⇒ untagged a
Proof
  simp [untagged_def] \\ blastLib.BBLAST_TAC
QED

Theorem bm_regions_disjoint_slot:
  ∀cb_begin cb_end bm_buf_end.
    bm_layout_ok cb_begin cb_end bm_buf_end ⇒
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒ a ∉ bm_shim_code_region) ∧
    (∀a. a ∈ bm_cml_ptrs_region ⇒
         a ∉ bm_prog_addresses cb_end bm_buf_end ∧ a ∉ bm_shim_code_region) ∧
    (∀a. a ∈ bm_heap_hdr_region ⇒
         a ∉ bm_cml_ptrs_region ∧ a ∉ bm_shim_code_region) ∧
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒ untagged a ∧ ¬is_uart_mmio_pc a) ∧
    (∀a. a ∈ bm_shim_code_region ⇒ untagged a)
Proof
  rpt gen_tac \\ strip_tac
  \\ fs [bm_layout_ok_def, bm_prog_addresses_def, bm_code_region_def,
         bm_bitmaps_region_def, bm_heap_stack_region_def,
         bm_shim_code_region_def, bm_cml_ptrs_region_def, bm_heap_hdr_region_def,
         is_uart_mmio_pc_def,
         BM_VENEERS_BASE_def, BM_CAKE_MAIN_def, BM_SLOT_END_def,
         BM_SHIM_BASE_def, BM_SHIM_END_def, BM_CML_HEAP_def,
         BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
         BM_HEAP_def, BM_STACKEND_def]
  \\ rpt conj_tac \\ rpt strip_tac
  \\ TRY (irule untagged_lt_2g)
  \\ fs [wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac
QED

(* ---- 2. Deterministic UART Multi-Step Helper ---- *)

Theorem bm_det_run_add:
  ∀k1 k2 s s1 s2. bm_det_run k1 s s1 ∧ bm_det_run k2 s1 s2 ⇒ bm_det_run (k1 + k2) s s2
Proof
  Induct_on `k1` \\ simp [bm_det_run_def, arithmeticTheory.ADD_CLAUSES]
  \\ metis_tac []
QED

Theorem bm_det_run_imp_nrc:
  ∀k s s' inp out.
    bm_det_run k s s' ⇒
    NRC uart_step_rel k (inp, out, s) (inp, out, s')
Proof
  Induct_on `k` \\ simp [bm_det_run_def, arithmeticTheory.NRC]
  \\ rpt strip_tac
  \\ qexists_tac `(inp, out, s1)`
  \\ simp []
QED

Theorem bm_det_run_imp_rtc:
  ∀k s s' inp out.
    bm_det_run k s s' ⇒
    RTC uart_step_rel (inp, out, s) (inp, out, s')
Proof
  rpt strip_tac \\ drule bm_det_run_imp_nrc \\ metis_tac [arithmeticTheory.RTC_eq_NRC]
QED

Theorem bm_det_run_peel_nrc:
  ∀k s s' n inp out inp_f out_f ms_f.
    bm_det_run k s s' ∧
    NRC uart_step_rel n (inp, out, s) (inp_f, out_f, ms_f) ⇒
    (n < k ∧ out_f = out) ∨
    (k ≤ n ∧ NRC uart_step_rel (n - k) (inp, out, s') (inp_f, out_f, ms_f))
Proof
  Induct_on `k` \\ simp [bm_det_run_def]
  \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `n`
  >- (gvs [arithmeticTheory.NRC])
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ first_x_assum (qspecl_then [`s1`, `s'`, `n'`, `inp`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac)
  \\ simp []
QED

Theorem uart_step_arm8_det:
  ∀s s1.
    ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC ∧ NextStateARM8 s = SOME s1 ⇒
    (∀inp out inp' out' t.
       uart_step_rel (inp, out, s) (inp', out', t) ⇔
       inp' = inp ∧ out' = out ∧ t = s1)
Proof
  rpt strip_tac \\ simp [uart_step_rel_def]
  \\ fs [is_uart_mmio_pc_def] \\ metis_tac []
QED

Theorem uart_step_uartcr_det:
  ∀s.
    ¬is_svc0_at s ∧ s.PC = 0x40020014w ∧ s.REG 2w = PL011_UART_BASE ⇒
    (∀inp out inp' out' t.
       uart_step_rel (inp, out, s) (inp', out', t) ⇔
       inp' = inp ∧ out' = out ∧ t = s with PC := 0x40020018w)
Proof
  rpt strip_tac \\ simp [uart_step_rel_def, is_uart_mmio_pc_def] \\ metis_tac []
QED

(* ---- 3. EL1h Record-Update & Symbolic ADRP x2 / ADD x2 Step Theorems ---- *)

Theorem restore_el1_record_upds[local]:
  (∀s. el1_mode_ok s ⇒ restore_el1 (el1_bits_of s) (erase_el1 s) = s) ∧
  (∀b s pc. restore_el1 b (s with PC := pc) = restore_el1 b s with PC := pc) ∧
  (∀b s r. restore_el1 b (s with REG := r) = restore_el1 b s with REG := r) ∧
  (∀b s m. restore_el1 b (s with MEM := m) = restore_el1 b s with MEM := m) ∧
  (∀b s sp. restore_el1 b (s with SP_EL0 := sp) = restore_el1 b s with SP_EL1 := sp) ∧
  (∀b s bh. restore_el1 b (s with branch_hint := bh) = restore_el1 b s with branch_hint := bh) ∧
  (∀b s ps. restore_el1 b (s with PSTATE := ps) =
            restore_el1 b s with PSTATE := ps with <| EL := 1w; SPS := T |>)
Proof
  rpt conj_tac \\ rpt gen_tac \\ TRY (PairCases_on `b`)
  \\ TRY strip_tac
  \\ simp [restore_el1_erase_el1, restore_el1_def, erase_el1_def, el1_bits_of_def,
           arm8Theory.arm8_state_component_equality, arm8Theory.ProcState_component_equality,
           arm8Theory.TCR_EL1_component_equality, arm8Theory.SCTLRType_component_equality]
QED

Theorem erase_el1_pstate_cnvz[local]:
  ∀s c n v z.
    el1_mode_ok s ⇒
    (erase_el1 s).PSTATE with <| C := c; EL := 1w; N := n; SPS := T; V := v; Z := z |> =
    s.PSTATE with <| C := c; N := n; V := v; Z := z |>
Proof
  rpt strip_tac
  \\ fs [el1_mode_ok_def, erase_el1_def, arm8Theory.ProcState_component_equality]
QED

Theorem bm_cmp_carry_word[local]:
  ∀a b:word64.
    (((if w2n a + w2n (¬b) + 1 < 18446744073709551616
       then w2n a + w2n (¬b) + 1
       else (w2n a + w2n (¬b) + 1) MOD 18446744073709551616) ≠
      w2n a + w2n (¬b) + 1) ⇔ b ≤₊ a)
Proof
  rpt gen_tac
  \\ assume_tac (Q.ISPEC `a:word64` wordsTheory.w2n_lt)
  \\ assume_tac (Q.ISPEC `b:word64` wordsTheory.w2n_lt)
  \\ `w2n (¬b) = 18446744073709551615 - w2n b` by (
       `w2n b + w2n (¬b) = 18446744073709551615` by (
         `b + ¬b = 0xFFFFFFFFFFFFFFFFw` by blastLib.BBLAST_TAC
         \\ `w2n b + w2n (¬b) < 18446744073709551616` by (
              Cases_on `b` \\ fs [wordsTheory.word_1comp_n2w, dimword_64])
         \\ `w2n (b + ¬b) = w2n b + w2n (¬b)` by simp [wordsTheory.word_add_def, dimword_64]
         \\ fs [])
       \\ decide_tac)
  \\ fs [dimword_64, wordsTheory.WORD_LS]
  \\ Cases_on `w2n b ≤ w2n a` \\ simp []
  \\ `w2n a + (18446744073709551615 - w2n b) + 1 = 18446744073709551616 + (w2n a - w2n b)` by decide_tac
  \\ simp [arithmeticTheory.ADD_MODULUS_LEFT]
QED

Theorem bm_cmp_carry_176[local]:
  ∀w:word64.
    (((if w2n w + 18446744073709551439 + 1 < 18446744073709551616
       then w2n w + 18446744073709551439 + 1
       else (w2n w + 18446744073709551439 + 1) MOD 18446744073709551616) ≠
      w2n w + 18446744073709551439 + 1) ⇔ 176 ≤ w2n w)
Proof
  gen_tac \\ assume_tac (Q.ISPEC `w:word64` wordsTheory.w2n_lt)
  \\ fs [dimword_64]
  \\ Cases_on `176 ≤ w2n w` \\ simp []
  \\ `w2n w + 18446744073709551439 + 1 = 18446744073709551616 + (w2n w - 176)` by decide_tac
  \\ simp [arithmeticTheory.ADD_MODULUS_LEFT]
QED

Theorem bm_cmp_carry_512[local]:
  ∀w:word64.
    (((if w2n w + 18446744073709551103 + 1 < 18446744073709551616
       then w2n w + 18446744073709551103 + 1
       else (w2n w + 18446744073709551103 + 1) MOD 18446744073709551616) ≠
      w2n w + 18446744073709551103 + 1) ⇔ 512 ≤ w2n w)
Proof
  gen_tac \\ assume_tac (Q.ISPEC `w:word64` wordsTheory.w2n_lt)
  \\ fs [dimword_64]
  \\ Cases_on `512 ≤ w2n w` \\ simp []
  \\ `w2n w + 18446744073709551103 + 1 = 18446744073709551616 + (w2n w - 512)` by decide_tac
  \\ simp [arithmeticTheory.ADD_MODULUS_LEFT]
QED

Theorem bm_cmp_carry_65[local]:
  ∀w:word64.
    (((if w2n w + 18446744073709551550 + 1 < 18446744073709551616
       then w2n w + 18446744073709551550 + 1
       else (w2n w + 18446744073709551550 + 1) MOD 18446744073709551616) ≠
      w2n w + 18446744073709551550 + 1) ⇔ 65 ≤ w2n w)
Proof
  gen_tac \\ assume_tac (Q.ISPEC `w:word64` wordsTheory.w2n_lt)
  \\ fs [dimword_64]
  \\ Cases_on `65 ≤ w2n w` \\ simp []
  \\ `w2n w + 18446744073709551550 + 1 = 18446744073709551616 + (w2n w - 65)` by decide_tac
  \\ simp [arithmeticTheory.ADD_MODULUS_LEFT]
QED

Theorem bm_word_add_n2w_right[local]:
  ∀(w:word64) a b. w + n2w a + n2w b = w + n2w (a + b)
Proof
  rpt gen_tac \\ REWRITE_TAC [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

Theorem bm_extend_uxtx_0[local]:
  ∀w:word64. ExtendValue (w, ExtendType_UXTX, 0) = w
Proof
  gen_tac \\ simp [arm8Theory.ExtendValue_def, arm8Theory.ExtendWord_def,
                   arm8Theory.Extend_def, wordsTheory.w2w_id]
QED

Theorem bm_w2w_byte_extract[local]:
  ∀b:word8. (7 >< 0) (w2w b : word64) = b
Proof
  blastLib.BBLAST_TAC
QED

Theorem bm_w2w_32_64[local]:
  ∀b:word8. (w2w (w2w b : word32) : word64) = w2w b
Proof
  blastLib.BBLAST_TAC
QED

Theorem bm_mem_dword_write8[local]:
  ∀m (a:word64) (v:word64).
    mem_dword
      (m⦇a + 7w ↦ (63 >< 56) v; a + 6w ↦ (55 >< 48) v;
         a + 5w ↦ (47 >< 40) v; a + 4w ↦ (39 >< 32) v;
         a + 3w ↦ (31 >< 24) v; a + 2w ↦ (23 >< 16) v;
         a + 1w ↦ (15 >< 8) v;  a ↦ (7 >< 0) v⦈)
      a = v
Proof
  rpt strip_tac
  \\ simp [arm8_stepTheory.mem_dword_def, combinTheory.APPLY_UPDATE_THM]
  \\ blastLib.BBLAST_TAC
QED

Theorem bm_mem_dword_cong[local]:
  ∀m1 m2 (a:word64).
    (∀i:word64. i <₊ 8w ⇒ m1 (a + i) = m2 (a + i)) ⇒
    mem_dword m1 a = mem_dword m2 a
Proof
  rpt strip_tac
  \\ simp [arm8_stepTheory.mem_dword_def]
  \\ `m1 a = m2 a ∧ m1 (a + 1w) = m2 (a + 1w) ∧ m1 (a + 2w) = m2 (a + 2w) ∧
      m1 (a + 3w) = m2 (a + 3w) ∧ m1 (a + 4w) = m2 (a + 4w) ∧
      m1 (a + 5w) = m2 (a + 5w) ∧ m1 (a + 6w) = m2 (a + 6w) ∧
      m1 (a + 7w) = m2 (a + 7w)` by
     (rpt conj_tac
      >- (first_x_assum (qspec_then `0w` mp_tac) \\ simp [])
      \\ first_x_assum irule \\ EVAL_TAC)
  \\ simp []
QED

local
  fun mk_pat_idx s =
    let
      fun go _ [] = []
        | go i (#"T"::cs) = T :: go (i+1) cs
        | go i (#"F"::cs) = F :: go (i+1) cs
        | go i (_::cs) = mk_var ("b" ^ Int.toString i, bool) :: go (i+1) cs
    in listSyntax.mk_list (go 0 (String.explode s), bool) end

  val raw_adrp_th = hd (arm8_stepLib.arm8_step (mk_pat_idx "T__TFFFF___________________FFFTF"))
  val raw_add_th  = hd (arm8_stepLib.arm8_step (mk_pat_idx "TFFTFFFTFF____________FFFTFFFFTF"))

  val delta_tm = ``(((tgt:word64) && 0xFFFFFFFFFFFFF000w) - ((s:arm8_state).PC && 0xFFFFFFFFFFFFF000w)) ≫ 12``
  val adrp_inst =
    [mk_var ("b1", bool) |-> ``word_bit 1 ^delta_tm``,
     mk_var ("b2", bool) |-> ``word_bit 0 ^delta_tm``] @
    List.tabulate (19, fn j =>
      mk_var ("b" ^ Int.toString (8 + j), bool) |->
      ``word_bit ^(numSyntax.term_of_int (20 - j)) ^delta_tm``)
  val add_inst =
    List.tabulate (12, fn j =>
      mk_var ("b" ^ Int.toString (10 + j), bool) |->
      ``word_bit ^(numSyntax.term_of_int (11 - j)) (tgt:word64)``)

  val adrp_erased_th =
    raw_adrp_th
    |> Thm.INST ((``s:arm8_state`` |-> ``erase_el1 (s:arm8_state)``) :: adrp_inst)
    |> DISCH_ALL
    |> PURE_REWRITE_RULE [AND_IMP_INTRO]
  val add_erased_th =
    raw_add_th
    |> Thm.INST ((``s:arm8_state`` |-> ``erase_el1 (s:arm8_state)``) :: add_inst)
    |> DISCH_ALL
    |> PURE_REWRITE_RULE [AND_IMP_INTRO]
in

Theorem bm_step_adrp_x2:
  ∀s (tgt:word64).
    el1_state_ok s ∧
    s.PC && 0xFFFFFFFFFFFFF000w = 0x40000000w ∧ aligned 2 s.PC ∧
    0x40000000w ≤₊ tgt ∧ tgt ≤₊ 0x40050000w ∧
    words32_in_mem s.PC [arm8_enc_adrp_x2 s.PC tgt] s.MEM ⇒
    NextStateARM8 s = SOME (s with <| PC := s.PC + 4w;
                                      REG := s.REG⦇2w ↦ tgt && 0xFFFFFFFFFFFFF000w⦈;
                                      branch_hint := NONE |>) ∧
    ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC
Proof
  rpt strip_tac
  >- (
    `el1_sp_ok s ∧ el1_mode_ok s` by imp_res_tac el1_state_ok_imp_sp_ok
    \\ qabbrev_tac `s_er = erase_el1 s with <|
      PC := s.PC + 4w;
      REG := s.REG⦇2w ↦ tgt && 0xFFFFFFFFFFFFF000w⦈;
      branch_hint := NONE |>`
    \\ `NextStateARM8 (erase_el1 s) = SOME s_er` by (
      mp_tac adrp_erased_th
      \\ simp [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields,
               words32_in_mem_def, arm8_enc_adrp_x2_def, LET_THM]
      \\ fs [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields,
             words32_in_mem_def, arm8_enc_adrp_x2_def, LET_THM]
      \\ impl_tac
      >- (rpt conj_tac \\ TRY (EVAL_TAC \\ NO_TAC) \\ blastLib.FULL_BBLAST_TAC)
      \\ disch_then SUBST1_TAC
      \\ `v2w [F;F;F;T;F] = (2w:word5)` by EVAL_TAC
      \\ simp [Abbr `s_er`, arm8Theory.arm8_state_component_equality,
               combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM, erase_el1_fields]
      \\ gen_tac \\ rw [] \\ blastLib.FULL_BBLAST_TAC)
    \\ mp_tac (Q.SPECL [`s`, `s_er`] NextStateARM8_el1_restore)
    \\ impl_tac
    >- (simp [Abbr `s_er`, untagged_def, erase_el1_fields] \\ blastLib.FULL_BBLAST_TAC)
    \\ simp [Abbr `s_er`, restore_el1_record_upds, erase_el1_fields])
  >- (fs [words32_in_mem_def, arm8_enc_adrp_x2_def, LET_THM, is_svc0_at_def]
      \\ blastLib.FULL_BBLAST_TAC)
  \\ fs [is_uart_mmio_pc_def] \\ rveq \\ EVAL_TAC
QED

Theorem bm_step_add_x2:
  ∀s (tgt:word64).
    el1_state_ok s ∧
    s.PC && 0xFFFFFFFFFFFFF000w = 0x40000000w ∧ aligned 2 s.PC ∧
    s.REG 2w = tgt && 0xFFFFFFFFFFFFF000w ∧
    words32_in_mem s.PC [arm8_enc_add_x2 tgt] s.MEM ⇒
    NextStateARM8 s = SOME (s with <| PC := s.PC + 4w;
                                      REG := s.REG⦇2w ↦ tgt⦈;
                                      branch_hint := NONE |>) ∧
    ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC
Proof
  rpt strip_tac
  >- (
    `el1_sp_ok s ∧ el1_mode_ok s` by imp_res_tac el1_state_ok_imp_sp_ok
    \\ qabbrev_tac `s_er = erase_el1 s with <|
      PC := s.PC + 4w;
      REG := s.REG⦇2w ↦ tgt⦈;
      branch_hint := NONE |>`
    \\ `NextStateARM8 (erase_el1 s) = SOME s_er` by (
      mp_tac add_erased_th
      \\ simp [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields,
               words32_in_mem_def, arm8_enc_add_x2_def, LET_THM]
      \\ fs [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields,
             words32_in_mem_def, arm8_enc_add_x2_def, LET_THM]
      \\ impl_tac
      >- (rpt conj_tac \\ TRY (EVAL_TAC \\ NO_TAC) \\ blastLib.FULL_BBLAST_TAC)
      \\ disch_then SUBST1_TAC
      \\ `v2w [F;F;F;T;F] = (2w:word5)` by EVAL_TAC
      \\ simp [Abbr `s_er`, arm8Theory.arm8_state_component_equality,
               combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM, erase_el1_fields]
      \\ gen_tac \\ rw [] \\ blastLib.FULL_BBLAST_TAC)
    \\ mp_tac (Q.SPECL [`s`, `s_er`] NextStateARM8_el1_restore)
    \\ impl_tac
    >- (simp [Abbr `s_er`, untagged_def, erase_el1_fields] \\ blastLib.FULL_BBLAST_TAC)
    \\ simp [Abbr `s_er`, restore_el1_record_upds, erase_el1_fields])
  >- (fs [words32_in_mem_def, arm8_enc_add_x2_def, LET_THM, is_svc0_at_def]
      \\ blastLib.FULL_BBLAST_TAC)
  \\ fs [is_uart_mmio_pc_def] \\ rveq \\ EVAL_TAC
QED

end;

(* ---- 4. Automated EL1h Step Generator for Bare-Metal Veneer & Shim Words ---- *)

local
  val v_list =
    bm_slot_veneers_def |> SPEC_ALL |> concl |> rhs |> listSyntax.dest_list |> fst
  val s_list =
    pan_baremetal_shim_words_def |> concl |> rhs |> listSyntax.dest_list |> fst

  fun word32_hex t =
    let
      val n = wordsSyntax.dest_word_literal t
      val s = Arbnum.toHexString n
    in
      if size s < 8 then String.implode (List.tabulate (8 - size s, K #"0")) ^ s else s
    end

  val v_bytes_th =
    SIMP_RULE (srw_ss() ++ wordsLib.WORD_ss)
      [words32_in_mem_def, bm_slot_veneers_def, BM_VENEERS_BASE_def]
      (ASSUME ``words32_in_mem BM_VENEERS_BASE (bm_slot_veneers cb_begin cb_end bm_buf_end) (m:word64 -> word8)``)
  val s_bytes_th =
    SIMP_RULE (srw_ss() ++ wordsLib.WORD_ss)
      [words32_in_mem_def, pan_baremetal_shim_words_def, BM_SHIM_BASE_def]
      (ASSUME ``words32_in_mem BM_SHIM_BASE pan_baremetal_shim_words (m:word64 -> word8)``)

  val v_arr  = Vector.fromList (CONJUNCTS v_bytes_th)
  val s_arr  = Vector.fromList (CONJUNCTS s_bytes_th)
  val v_warr = Vector.fromList v_list
  val s_warr = Vector.fromList s_list

  val step_cache : (string * thm list) list ref = ref []
  fun cached_step h =
    case List.find (fn (k, _) => k = h) (!step_cache) of
      SOME (_, ths) => ths
    | NONE =>
        let val ths = arm8_stepLib.arm8_step_hex h
        in step_cache := (h, ths) :: !step_cache; ths end

  fun is_std_hyp t =
    let val s = term_to_string t in
      String.isSubstring "SCTLR_EL1" s orelse
      String.isSubstring "TCR_EL1" s orelse
      String.isSubstring ".EL =" s orelse
      String.isSubstring ".SPS" s orelse
      String.isSubstring ".exception =" s orelse
      String.isSubstring ".MEM " s orelse
      String.isSubstring "aligned 2 " s
    end

  fun get_bm_info kind idx =
    case kind of
      "veneer" =>
        (0x40000000 + 4 * idx,
         word32_hex (Vector.sub (v_warr, idx)),
         List.tabulate (4, fn j => Vector.sub (v_arr, 4 * idx + j)))
    | "shim" =>
        (0x40020000 + 4 * idx,
         word32_hex (Vector.sub (s_warr, idx)),
         List.tabulate (4, fn j => Vector.sub (s_arr, 4 * idx + j)))
    | _ => failwith ("unknown kind: " ^ kind)

  fun prove_bm_step_raw kind idx raw_th =
    let
      val (addr_n, hex, bths) = get_bm_info kind idx
      val addr_tm = wordsSyntax.mk_wordii (addr_n, 64)
      val erased_th = Thm.INST [``s:arm8_state`` |-> ``erase_el1 (s:arm8_state)``] raw_th
      val pc_eq = ``(s:arm8_state).PC = ^addr_tm``
      val mode_ok = ``el1_mode_ok (s:arm8_state)``
      val inst_bths = map (DISCH_ALL o Thm.INST [``m:word64 -> word8`` |-> ``(s:arm8_state).MEM``]) bths
      val raw_hyps = Thm.hyp erased_th
      val extra_hyps =
        raw_hyps
        |> List.filter (not o is_std_hyp)
        |> map (fn h => rhs (concl (SIMP_CONV (srw_ss() ++ wordsLib.WORD_ss)
                             [erase_el1_fields, ASSUME pc_eq] h)))
      val rhs_erased = erased_th |> concl |> rand |> rand
      val goal_rhs_th =
        SIMP_CONV (srw_ss() ++ wordsLib.WORD_ss)
          [restore_el1_record_upds, erase_el1_pstate_cnvz, erase_el1_fields,
           ASSUME pc_eq, ASSUME mode_ok]
          ``restore_el1 (el1_bits_of (s:arm8_state)) ^rhs_erased``
      val goal_rhs = rhs (concl goal_rhs_th)
      val need_untagged_lr = (hex = "D65F03C0")
      val extra_hyps' = if need_untagged_lr then ``untagged ((s:arm8_state).REG 30w)`` :: extra_hyps
                        else extra_hyps
      val all_hyps = [``el1_state_ok (s:arm8_state)``,
                      ``bm_shim_loaded cb_begin cb_end bm_buf_end (s:arm8_state).MEM``,
                      pc_eq] @ extra_hyps'
      val goal = mk_imp (list_mk_conj all_hyps,
                   ``NextStateARM8 (s:arm8_state) = SOME ^goal_rhs ∧
                     ¬is_svc0_at (s:arm8_state) ∧
                     ¬is_uart_mmio_pc (s:arm8_state).PC``)
    in
      prove (goal,
        rpt strip_tac
        >- (
          `el1_sp_ok s ∧ el1_mode_ok s` by imp_res_tac el1_state_ok_imp_sp_ok
          \\ fs [bm_shim_loaded_def]
          \\ EVERY (map (fn th => mp_tac th \\ impl_tac >- simp [] \\ strip_tac) inst_bths)
          \\ `NextStateARM8 (erase_el1 s) = SOME ^rhs_erased` by
            (mp_tac (DISCH_ALL erased_th)
             \\ simp [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields]
             \\ fs [el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields]
             \\ TRY (EVAL_TAC \\ NO_TAC))
          \\ (mp_tac (SPECL [``s:arm8_state``, rhs_erased] NextStateARM8_el1_restore)
              \\ impl_tac
              >- (simp [untagged_def] \\ fs [erase_el1_fields, untagged_def] \\ TRY (EVAL_TAC \\ NO_TAC)))
          \\ disch_then SUBST1_TAC
          \\ simp [restore_el1_record_upds, erase_el1_pstate_cnvz, erase_el1_fields])
        >- (gvs [bm_shim_loaded_def, is_svc0_at_def]
            \\ EVERY (map (fn th => mp_tac th \\ impl_tac >- simp [] \\ strip_tac) inst_bths)
            \\ gvs [])
        \\ simp [is_uart_mmio_pc_def] \\ EVAL_TAC)
    end

  fun prove_bm_step kind idx =
    let val (_, hex, _) = get_bm_info kind idx
    in prove_bm_step_raw kind idx (hd (cached_step hex)) end

  fun prove_bm_branch kind idx want_pc_n =
    let
      val (addr_n, hex, _) = get_bm_info kind idx
      val addr_tm = wordsSyntax.mk_wordii (addr_n, 64)
      val want_pc_tm = wordsSyntax.mk_wordii (want_pc_n, 64)
      val ths = cached_step hex
      fun pick [] = failwith ("no branch for " ^ hex ^ " -> " ^ Int.toString want_pc_n)
        | pick (th::rest) =
            let
              val erased_th = Thm.INST [``s:arm8_state`` |-> ``erase_el1 (s:arm8_state)``] th
              val rhs_er = erased_th |> concl |> rand |> rand
              val pc_ev = rhs (concl (SIMP_CONV (srw_ss() ++ wordsLib.WORD_ss)
                            [erase_el1_fields, ASSUME ``(s:arm8_state).PC = ^addr_tm``]
                            ``(^rhs_er).PC``))
            in
              if Term.aconv pc_ev want_pc_tm then th else pick rest
            end
    in
      prove_bm_step_raw kind idx (pick ths)
    end

  fun prove_bm_nosvc kind idx =
    let
      val (addr_n, _, bths) = get_bm_info kind idx
      val addr_tm = wordsSyntax.mk_wordii (addr_n, 64)
      val inst_bths = map (DISCH_ALL o Thm.INST [``m:word64 -> word8`` |-> ``(s:arm8_state).MEM``]) bths
    in
      GEN_ALL (prove (
        ``bm_shim_loaded cb_begin cb_end bm_buf_end (s:arm8_state).MEM ∧ s.PC = ^addr_tm ⇒
          ¬is_svc0_at s``,
        rpt strip_tac
        \\ gvs [bm_shim_loaded_def, is_svc0_at_def]
        \\ EVERY (map (fn th => mp_tac th \\ impl_tac >- simp [] \\ strip_tac) inst_bths)
        \\ gvs []))
    end

  fun fast_eval (g as (_, w)) =
    if can (find_term (fn t => is_const t andalso fst (dest_const t) = "bm_shim_loaded")) w
    then NO_TAC g else (EVAL_TAC \\ NO_TAC) g

  fun step_bm_det th (g as (asl, w)) =
    let
      val (_, args) = strip_comb w
      val s_tm = el 2 args
      val th_s = Thm.INST [``s:arm8_state`` |-> s_tm] th
    in
      (CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV)))
       \\ ONCE_REWRITE_TAC [bm_det_run_def]
       \\ mp_tac th_s
       \\ impl_tac
       >- (simp [el1_state_ok_def, combinTheory.APPLY_UPDATE_THM,
                 bm_shim_loaded_update, bm_shim_code_region_def,
                 BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                 BM_SHIM_BASE_def, BM_SHIM_END_def,
                 wordsTheory.word_lo_n2w, wordsTheory.word_ls_n2w, dimword_64,
                 bm_word_add_n2w_right, wordsTheory.word_add_n2w,
                 bm_cmp_carry_65, bm_cmp_carry_176, bm_cmp_carry_512, bm_cmp_carry_word,
                 bm_extend_uxtx_0, bm_w2w_byte_extract, bm_w2w_32_64]
           \\ TRY (fs [el1_state_ok_def] \\ fast_eval))
       \\ disch_then (fn th' =>
            let val next_tm = th' |> concl |> dest_conj |> fst |> rand |> rand in
              qexists_tac `^next_tm`
              \\ conj_tac
              >- (irule uart_step_arm8_det \\ ACCEPT_TAC th')
            end)
       \\ SIMP_TAC (srw_ss() ++ wordsLib.WORD_ss)
            [combinTheory.APPLY_UPDATE_THM, combinTheory.UPDATE_EQ,
             bm_extend_uxtx_0, bm_w2w_byte_extract, bm_w2w_32_64]) g
    end
in
  val prove_bm_step = prove_bm_step
  val prove_bm_branch = prove_bm_branch
  val prove_bm_nosvc = prove_bm_nosvc
  val step_bm_det = step_bm_det
  val v_arr = v_arr
end;

(* ---- 5. 49-Step Bare-Metal EL1h Startup Proof (_start -> PL011 UARTCR -> cml_main -> cake_main) ---- *)

local
  val start_pre_ths = List.tabulate (5, fn i => prove_bm_step "shim" i)
  val start_uartcr_nosvc = prove_bm_nosvc "shim" 5
  val start_b1_ths  = List.tabulate (5, fn i => prove_bm_step "shim" (6 + i))
  val start_b2_ths  = List.tabulate (5, fn i => prove_bm_step "shim" (11 + i))
  val start_b3_ths  = List.tabulate (6, fn i => prove_bm_step "shim" (16 + i))
  val cml_head_ths  = List.tabulate (5, fn i => prove_bm_step "veneer" i)
  val cml_hdr0_ths  = List.tabulate (3, fn i => prove_bm_step "veneer" (5 + i))
  val cml_str_ths   = [prove_bm_step "veneer" 10,
                       prove_bm_step "veneer" 13,
                       prove_bm_step "veneer" 16,
                       prove_bm_step "veneer" 19]
  val cml_tail_ths  = List.tabulate (7, fn i => prove_bm_step "veneer" (20 + i))
in

Theorem bm_start_pre_uart[local]:
  ∀cb_begin cb_end bm_buf_end s.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020000w ⇒
    ∃s1.
      bm_det_run 6 s s1 ∧
      s1.PC = 0x40020018w ∧
      s1.SP_EL1 = BM_STACKEND ∧
      s1.MEM = s.MEM ∧
      el1_state_ok s1 ∧ el1_bits_of s1 = el1_bits_of s
Proof
  rpt strip_tac
  \\ qabbrev_tac `s_tgt = s with <|
       PC := 0x40020018w;
       SP_EL1 := 0x400D0000w;
       REG := s.REG⦇0w ↦ 0x400D0000w; 2w ↦ 0x09000000w; 3w ↦ 0x0301w⦈;
       branch_hint := NONE |>`
  \\ qexists_tac `s_tgt`
  \\ conj_tac
  >- (
    EVERY (map step_bm_det start_pre_ths)
    \\ CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV)))
    \\ ONCE_REWRITE_TAC [bm_det_run_def]
    \\ qexists_tac `s_tgt`
    \\ conj_tac
    >- (
      `s_tgt = (s with <| PC := 0x40020014w; SP_EL1 := 0x400D0000w;
                          REG := s.REG⦇0w ↦ 0x400D0000w; 2w ↦ 0x09000000w; 3w ↦ 0x0301w⦈;
                          branch_hint := NONE |>) with PC := 0x40020018w` by
        simp [Abbr `s_tgt`, arm8Theory.arm8_state_component_equality]
      \\ pop_assum SUBST1_TAC
      \\ irule uart_step_uartcr_det
      \\ simp [PL011_UART_BASE_def, combinTheory.APPLY_UPDATE_THM]
      \\ irule start_uartcr_nosvc \\ simp [] \\ metis_tac [])
    \\ simp [bm_det_run_def])
  \\ simp [Abbr `s_tgt`, BM_STACKEND_def, el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def] \\ EVAL_TAC
QED

Theorem bm_start_ptrs[local]:
  ∀cb_begin cb_end bm_buf_end s.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020018w ⇒
    ∃s1.
      bm_det_run 16 s s1 ∧
      s1.PC = BM_VENEERS_BASE ∧
      mem_dword s1.MEM BM_CML_HEAP = BM_HEAP ∧
      mem_dword s1.MEM BM_CML_STACK = BM_STACK ∧
      mem_dword s1.MEM BM_CML_STACKEND = BM_STACKEND ∧
      (∀a. a ∉ bm_cml_ptrs_region ⇒ s1.MEM a = s.MEM a) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s1.MEM ∧
      el1_state_ok s1 ∧ el1_bits_of s1 = el1_bits_of s ∧ s1.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ qabbrev_tac `m1 = s.MEM⦇0x40030007w ↦ (63 >< 56) (0x40050000w:word64);
                              0x40030006w ↦ (55 >< 48) (0x40050000w:word64);
                              0x40030005w ↦ (47 >< 40) (0x40050000w:word64);
                              0x40030004w ↦ (39 >< 32) (0x40050000w:word64);
                              0x40030003w ↦ (31 >< 24) (0x40050000w:word64);
                              0x40030002w ↦ (23 >< 16) (0x40050000w:word64);
                              0x40030001w ↦ (15 >< 8) (0x40050000w:word64);
                              0x40030000w ↦ (7 >< 0) (0x40050000w:word64)⦈`
  \\ qabbrev_tac `s1 = s with <| MEM := m1; PC := 0x4002002Cw;
                                 REG := s.REG⦇0w ↦ 0x40050000w; 1w ↦ 0x40030000w⦈;
                                 branch_hint := NONE |>`
  \\ `bm_det_run 5 s s1` by (
       EVERY (map step_bm_det start_b1_ths)
       \\ simp [bm_det_run_def, Abbr `s1`, Abbr `m1`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
  \\ `bm_shim_loaded cb_begin cb_end bm_buf_end m1` by (
       irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `s.MEM` \\ simp [Abbr `m1`]
       \\ rpt strip_tac \\ simp [combinTheory.APPLY_UPDATE_THM]
       \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                                            BM_SHIM_BASE_def, BM_SHIM_END_def] \\ EVAL_TAC))
       \\ simp [])
  \\ `el1_state_ok s1` by (simp [Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `m2 = m1⦇0x4003000Fw ↦ (63 >< 56) (0x40090000w:word64);
                           0x4003000Ew ↦ (55 >< 48) (0x40090000w:word64);
                           0x4003000Dw ↦ (47 >< 40) (0x40090000w:word64);
                           0x4003000Cw ↦ (39 >< 32) (0x40090000w:word64);
                           0x4003000Bw ↦ (31 >< 24) (0x40090000w:word64);
                           0x4003000Aw ↦ (23 >< 16) (0x40090000w:word64);
                           0x40030009w ↦ (15 >< 8) (0x40090000w:word64);
                           0x40030008w ↦ (7 >< 0) (0x40090000w:word64)⦈`
  \\ qabbrev_tac `s2 = s1 with <| MEM := m2; PC := 0x40020040w;
                                  REG := s1.REG⦇0w ↦ 0x40090000w; 1w ↦ 0x40030008w⦈;
                                  branch_hint := NONE |>`
  \\ `bm_det_run 5 s1 s2` by (
       `s1.PC = 0x4002002Cw ∧ s1.MEM = m1` by simp [Abbr `s1`]
       \\ EVERY (map step_bm_det start_b2_ths)
       \\ simp [bm_det_run_def, Abbr `s2`, Abbr `m2`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
  \\ `bm_shim_loaded cb_begin cb_end bm_buf_end m2` by (
       irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `m1` \\ simp [Abbr `m2`]
       \\ rpt strip_tac \\ simp [combinTheory.APPLY_UPDATE_THM]
       \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                                            BM_SHIM_BASE_def, BM_SHIM_END_def] \\ EVAL_TAC))
       \\ simp [])
  \\ `el1_state_ok s2` by (simp [Abbr `s2`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `m3 = m2⦇0x40030017w ↦ (63 >< 56) (0x400D0000w:word64);
                           0x40030016w ↦ (55 >< 48) (0x400D0000w:word64);
                           0x40030015w ↦ (47 >< 40) (0x400D0000w:word64);
                           0x40030014w ↦ (39 >< 32) (0x400D0000w:word64);
                           0x40030013w ↦ (31 >< 24) (0x400D0000w:word64);
                           0x40030012w ↦ (23 >< 16) (0x400D0000w:word64);
                           0x40030011w ↦ (15 >< 8) (0x400D0000w:word64);
                           0x40030010w ↦ (7 >< 0) (0x400D0000w:word64)⦈`
  \\ qabbrev_tac `s3 = s2 with <| MEM := m3; PC := 0x40000000w;
                                  REG := s2.REG⦇0w ↦ 0x400D0000w; 1w ↦ 0x40030010w⦈;
                                  branch_hint := SOME BranchType_JMP |>`
  \\ `bm_det_run 6 s2 s3` by (
       `s2.PC = 0x40020040w ∧ s2.MEM = m2` by simp [Abbr `s2`]
       \\ EVERY (map step_bm_det start_b3_ths)
       \\ simp [bm_det_run_def, Abbr `s3`, Abbr `m3`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
  \\ qexists_tac `s3`
  \\ rpt conj_tac
  >- (
    `16 = 5 + (5 + 6)` by decide_tac \\ pop_assum SUBST1_TAC
    \\ irule bm_det_run_add \\ qexists_tac `s1` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s2` \\ simp [])
  >- simp [Abbr `s3`, BM_VENEERS_BASE_def]
  >- (simp [Abbr `s3`, Abbr `m3`, Abbr `m2`, Abbr `m1`, BM_CML_HEAP_def, BM_HEAP_def,
            arm8_stepTheory.mem_dword_def, combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  >- (simp [Abbr `s3`, Abbr `m3`, Abbr `m2`, BM_CML_STACK_def, BM_STACK_def,
            arm8_stepTheory.mem_dword_def, combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  >- (simp [Abbr `s3`, Abbr `m3`, BM_CML_STACKEND_def, BM_STACKEND_def,
            arm8_stepTheory.mem_dword_def, combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  >- (rpt strip_tac \\ simp [Abbr `s3`, Abbr `m3`, Abbr `m2`, Abbr `m1`, combinTheory.APPLY_UPDATE_THM]
      \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_cml_ptrs_region_def, BM_CML_HEAP_def, BM_CAKE_BITMAPS_def] \\ EVAL_TAC))
      \\ simp [])
  >- (simp [Abbr `s3`] \\ irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `m2` \\ simp [Abbr `m3`]
      \\ rpt strip_tac \\ simp [combinTheory.APPLY_UPDATE_THM]
      \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                                           BM_SHIM_BASE_def, BM_SHIM_END_def] \\ EVAL_TAC))
      \\ simp [])
  \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def] \\ EVAL_TAC
QED

Theorem bm_veneer_write_hdr_slot[local]:
  ∀cb_begin cb_end bm_buf_end s (idx:num) (off_w:word64) (tgt:word64) (pc0:word64).
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.REG 1w = BM_HEAP ∧
    ((pc0 = 0x40000020w ∧ off_w = 8w  ∧ tgt = bm_buf_end) ∨
     (pc0 = 0x4000002Cw ∧ off_w = 16w ∧ tgt = bm_buf_end) ∨
     (pc0 = 0x40000038w ∧ off_w = 24w ∧ tgt = cb_begin) ∨
     (pc0 = 0x40000044w ∧ off_w = 32w ∧ tgt = cb_end)) ∧
    s.PC = pc0 ⇒
    let m' = s.MEM⦇BM_HEAP + off_w + 7w ↦ (63 >< 56) tgt;
                    BM_HEAP + off_w + 6w ↦ (55 >< 48) tgt;
                    BM_HEAP + off_w + 5w ↦ (47 >< 40) tgt;
                    BM_HEAP + off_w + 4w ↦ (39 >< 32) tgt;
                    BM_HEAP + off_w + 3w ↦ (31 >< 24) tgt;
                    BM_HEAP + off_w + 2w ↦ (23 >< 16) tgt;
                    BM_HEAP + off_w + 1w ↦ (15 >< 8) tgt;
                    BM_HEAP + off_w ↦ (7 >< 0) tgt⦈ in
    let s1 = s with <| MEM := m'; PC := pc0 + 12w; REG := s.REG⦇2w ↦ tgt⦈; branch_hint := NONE |> in
      bm_det_run 3 s s1 ∧
      mem_dword s1.MEM (BM_HEAP + off_w) = tgt ∧
      (∀a. (a <₊ BM_HEAP + off_w ∨ BM_HEAP + off_w + 8w ≤₊ a) ⇒ s1.MEM a = s.MEM a) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s1.MEM ∧
      el1_state_ok s1 ∧ el1_bits_of s1 = el1_bits_of s ∧ s1.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ `0x40000000w ≤₊ tgt ∧ tgt ≤₊ 0x40050000w` by (
       fs [bm_layout_ok_def, BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
           wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  \\ qabbrev_tac `s_a = s with <| PC := pc0 + 4w; REG := s.REG⦇2w ↦ tgt && 0xFFFFFFFFFFFFF000w⦈; branch_hint := NONE |>`
  \\ qabbrev_tac `s_b = s_a with <| PC := pc0 + 8w; REG := s_a.REG⦇2w ↦ tgt⦈; branch_hint := NONE |>`
  \\ qabbrev_tac `m' = s.MEM⦇BM_HEAP + off_w + 7w ↦ (63 >< 56) tgt;
                              BM_HEAP + off_w + 6w ↦ (55 >< 48) tgt;
                              BM_HEAP + off_w + 5w ↦ (47 >< 40) tgt;
                              BM_HEAP + off_w + 4w ↦ (39 >< 32) tgt;
                              BM_HEAP + off_w + 3w ↦ (31 >< 24) tgt;
                              BM_HEAP + off_w + 2w ↦ (23 >< 16) tgt;
                              BM_HEAP + off_w + 1w ↦ (15 >< 8) tgt;
                              BM_HEAP + off_w ↦ (7 >< 0) tgt⦈`
  \\ qabbrev_tac `s1 = s with <| MEM := m'; PC := pc0 + 12w; REG := s.REG⦇2w ↦ tgt⦈; branch_hint := NONE |>`
  \\ `bm_det_run 3 s s1` by (
       `NextStateARM8 s = SOME s_a ∧ ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC` by (
         simp [Abbr `s_a`] \\ irule bm_step_adrp_x2 \\ simp []
         \\ fs [bm_shim_loaded_def, words32_in_mem_def, bm_slot_veneers_def, BM_VENEERS_BASE_def]
         \\ TRY (EVAL_TAC \\ NO_TAC))
       \\ `el1_state_ok s_a` by (simp [Abbr `s_a`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
       \\ `NextStateARM8 s_a = SOME s_b ∧ ¬is_svc0_at s_a ∧ ¬is_uart_mmio_pc s_a.PC` by (
            simp [Abbr `s_b`] \\ irule bm_step_add_x2 \\ simp [Abbr `s_a`, combinTheory.APPLY_UPDATE_THM]
            \\ fs [bm_shim_loaded_def, words32_in_mem_def, bm_slot_veneers_def, BM_VENEERS_BASE_def]
            \\ TRY (EVAL_TAC \\ NO_TAC))
       \\ `el1_state_ok s_b` by (simp [Abbr `s_b`, Abbr `s_a`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
       \\ `s_b.MEM = s.MEM ∧ s_b.REG 1w = BM_HEAP ∧ s_b.REG 2w = tgt ∧ s_b.PC = pc0 + 8w` by
            simp [Abbr `s_b`, Abbr `s_a`, combinTheory.APPLY_UPDATE_THM]
       \\ `bm_det_run 1 s_b s1` by (
            (FIRST (map (fn th => step_bm_det th) cml_str_ths))
            \\ simp [bm_det_run_def, Abbr `s1`, Abbr `s_b`, Abbr `s_a`, Abbr `m'`, BM_HEAP_def,
                     arm8Theory.arm8_state_component_equality, combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
            \\ rw [] \\ fs [])
       \\ `3 = 1 + (1 + 1)` by decide_tac \\ pop_assum SUBST1_TAC
       \\ CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM arithmeticTheory.ADD1)))))
       \\ simp [bm_det_run_def] \\ qexists_tac `s_a`
       \\ conj_tac >- (irule uart_step_arm8_det \\ simp [])
       \\ CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM arithmeticTheory.ADD1)))))
       \\ simp [bm_det_run_def] \\ qexists_tac `s_b`
       \\ conj_tac >- (irule uart_step_arm8_det \\ simp [])
       \\ simp [])
  \\ simp [] \\ rpt conj_tac
  >- simp [Abbr `s1`, Abbr `m'`, bm_mem_dword_write8]
  >- (rpt strip_tac \\ simp [Abbr `s1`, Abbr `m'`, BM_HEAP_def, combinTheory.APPLY_UPDATE_THM]
      \\ rpt (IF_CASES_TAC >- (rveq \\ fs [BM_HEAP_def, wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac))
      \\ simp [])
  >- (simp [Abbr `s1`] \\ irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `s.MEM` \\ simp [Abbr `m'`, BM_HEAP_def]
      \\ rpt strip_tac \\ simp [combinTheory.APPLY_UPDATE_THM]
      \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                                           BM_SHIM_BASE_def, BM_SHIM_END_def] \\ EVAL_TAC))
      \\ simp [])
  \\ simp [Abbr `s1`, el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def] \\ EVAL_TAC
QED

Theorem bm_startup_run_slot:
  ∀cb_begin cb_end bm_buf_end ms0.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok ms0 ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end ms0.MEM ∧
    ms0.PC = BM_SHIM_BASE ⇒
    ∃ms1.
      bm_det_run 49 ms0 ms1 ∧
      ms1.PC = BM_CAKE_MAIN ∧
      ms1.SP_EL1 = BM_STACKEND ∧
      ms1.REG 0w = BM_CAKE_MAIN ∧
      ms1.REG 1w = BM_HEAP ∧
      ms1.REG 2w = BM_STACK ∧
      ms1.REG 3w = BM_STACKEND ∧
      mem_dword ms1.MEM BM_HEAP = BM_CAKE_BITMAPS ∧
      mem_dword ms1.MEM (BM_HEAP + 8w) = bm_buf_end ∧
      mem_dword ms1.MEM (BM_HEAP + 16w) = bm_buf_end ∧
      mem_dword ms1.MEM (BM_HEAP + 24w) = cb_begin ∧
      mem_dword ms1.MEM (BM_HEAP + 32w) = cb_end ∧
      (∀a. a ∉ bm_cml_ptrs_region ∧ a ∉ bm_heap_hdr_region ⇒ ms1.MEM a = ms0.MEM a) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end ms1.MEM ∧
      el1_state_ok ms1 ∧
      el1_bits_of ms1 = el1_bits_of ms0
Proof
  rpt strip_tac
  \\ `ms0.PC = 0x40020000w` by fs [BM_SHIM_BASE_def]
  \\ drule_all bm_start_pre_uart \\ strip_tac
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s1`] mp_tac bm_start_ptrs
  \\ impl_tac >- simp [] \\ strip_tac
  \\ rename1 `bm_det_run 16 s1 s2`
  \\ qabbrev_tac `s3 = s2 with <| PC := 0x40000014w;
                                  REG := s2.REG⦇0w ↦ 0x400000B0w; 1w ↦ 0x40050000w⦈;
                                  branch_hint := NONE |>`
  \\ `bm_det_run 5 s2 s3` by (
       `s2.PC = 0x40000000w` by fs [BM_VENEERS_BASE_def]
       \\ `mem_dword s2.MEM 0x40030000w = 0x40050000w` by fs [BM_CML_HEAP_def, BM_HEAP_def]
       \\ EVERY (map step_bm_det cml_head_ths)
       \\ simp [bm_det_run_def, Abbr `s3`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
       \\ rw [] \\ fs [arm8_stepTheory.mem_dword_def])
  \\ `el1_state_ok s3` by (simp [Abbr `s3`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `mh0 = s2.MEM⦇0x40050007w ↦ (63 >< 56) (0x40030018w:word64);
                                0x40050006w ↦ (55 >< 48) (0x40030018w:word64);
                                0x40050005w ↦ (47 >< 40) (0x40030018w:word64);
                                0x40050004w ↦ (39 >< 32) (0x40030018w:word64);
                                0x40050003w ↦ (31 >< 24) (0x40030018w:word64);
                                0x40050002w ↦ (23 >< 16) (0x40030018w:word64);
                                0x40050001w ↦ (15 >< 8) (0x40030018w:word64);
                                0x40050000w ↦ (7 >< 0) (0x40030018w:word64)⦈`
  \\ qabbrev_tac `s4 = s3 with <| MEM := mh0; PC := 0x40000020w;
                                  REG := s3.REG⦇2w ↦ 0x40030018w⦈;
                                  branch_hint := NONE |>`
  \\ `bm_det_run 3 s3 s4` by (
       `s3.PC = 0x40000014w ∧ s3.MEM = s2.MEM ∧ s3.REG 1w = 0x40050000w` by
         simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM]
       \\ EVERY (map step_bm_det cml_hdr0_ths)
       \\ simp [bm_det_run_def, Abbr `s4`, Abbr `mh0`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
  \\ `bm_shim_loaded cb_begin cb_end bm_buf_end mh0` by (
       irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `s2.MEM` \\ simp [Abbr `mh0`]
       \\ rpt strip_tac \\ simp [combinTheory.APPLY_UPDATE_THM]
       \\ rpt (IF_CASES_TAC >- (rveq \\ fs [bm_shim_code_region_def, BM_VENEERS_BASE_def, BM_CAKE_MAIN_def,
                                            BM_SHIM_BASE_def, BM_SHIM_END_def] \\ EVAL_TAC))
       \\ simp [])
  \\ `el1_state_ok s4` by (simp [Abbr `s4`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ `s4.REG 1w = BM_HEAP` by simp [Abbr `s4`, Abbr `s3`, BM_HEAP_def, combinTheory.APPLY_UPDATE_THM]
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s4`, `0`, `8w`, `bm_buf_end`, `0x40000020w`]
       mp_tac bm_veneer_write_hdr_slot
  \\ impl_tac >- simp [Abbr `s4`] \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `s5 = s4 with <| MEM := s4.MEM⦇BM_HEAP + 8w + 7w ↦ (63 >< 56) bm_buf_end;
                                                 BM_HEAP + 8w + 6w ↦ (55 >< 48) bm_buf_end;
                                                 BM_HEAP + 8w + 5w ↦ (47 >< 40) bm_buf_end;
                                                 BM_HEAP + 8w + 4w ↦ (39 >< 32) bm_buf_end;
                                                 BM_HEAP + 8w + 3w ↦ (31 >< 24) bm_buf_end;
                                                 BM_HEAP + 8w + 2w ↦ (23 >< 16) bm_buf_end;
                                                 BM_HEAP + 8w + 1w ↦ (15 >< 8) bm_buf_end;
                                                 BM_HEAP + 8w ↦ (7 >< 0) bm_buf_end⦈;
                                  PC := 0x4000002Cw; REG := s4.REG⦇2w ↦ bm_buf_end⦈; branch_hint := NONE |>`
  \\ `s5.REG 1w = BM_HEAP` by simp [Abbr `s5`, combinTheory.APPLY_UPDATE_THM]
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s5`, `0`, `16w`, `bm_buf_end`, `0x4000002Cw`]
       mp_tac bm_veneer_write_hdr_slot
  \\ impl_tac >- simp [Abbr `s5`] \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `s6 = s5 with <| MEM := s5.MEM⦇BM_HEAP + 16w + 7w ↦ (63 >< 56) bm_buf_end;
                                                 BM_HEAP + 16w + 6w ↦ (55 >< 48) bm_buf_end;
                                                 BM_HEAP + 16w + 5w ↦ (47 >< 40) bm_buf_end;
                                                 BM_HEAP + 16w + 4w ↦ (39 >< 32) bm_buf_end;
                                                 BM_HEAP + 16w + 3w ↦ (31 >< 24) bm_buf_end;
                                                 BM_HEAP + 16w + 2w ↦ (23 >< 16) bm_buf_end;
                                                 BM_HEAP + 16w + 1w ↦ (15 >< 8) bm_buf_end;
                                                 BM_HEAP + 16w ↦ (7 >< 0) bm_buf_end⦈;
                                  PC := 0x40000038w; REG := s5.REG⦇2w ↦ bm_buf_end⦈; branch_hint := NONE |>`
  \\ `s6.REG 1w = BM_HEAP` by simp [Abbr `s6`, combinTheory.APPLY_UPDATE_THM]
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s6`, `0`, `24w`, `cb_begin`, `0x40000038w`]
       mp_tac bm_veneer_write_hdr_slot
  \\ impl_tac >- simp [Abbr `s6`] \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `s7 = s6 with <| MEM := s6.MEM⦇BM_HEAP + 24w + 7w ↦ (63 >< 56) cb_begin;
                                                 BM_HEAP + 24w + 6w ↦ (55 >< 48) cb_begin;
                                                 BM_HEAP + 24w + 5w ↦ (47 >< 40) cb_begin;
                                                 BM_HEAP + 24w + 4w ↦ (39 >< 32) cb_begin;
                                                 BM_HEAP + 24w + 3w ↦ (31 >< 24) cb_begin;
                                                 BM_HEAP + 24w + 2w ↦ (23 >< 16) cb_begin;
                                                 BM_HEAP + 24w + 1w ↦ (15 >< 8) cb_begin;
                                                 BM_HEAP + 24w ↦ (7 >< 0) cb_begin⦈;
                                  PC := 0x40000044w; REG := s6.REG⦇2w ↦ cb_begin⦈; branch_hint := NONE |>`
  \\ `s7.REG 1w = BM_HEAP` by simp [Abbr `s7`, combinTheory.APPLY_UPDATE_THM]
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s7`, `0`, `32w`, `cb_end`, `0x40000044w`]
       mp_tac bm_veneer_write_hdr_slot
  \\ impl_tac >- simp [Abbr `s7`] \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `s8 = s7 with <| MEM := s7.MEM⦇BM_HEAP + 32w + 7w ↦ (63 >< 56) cb_end;
                                                 BM_HEAP + 32w + 6w ↦ (55 >< 48) cb_end;
                                                 BM_HEAP + 32w + 5w ↦ (47 >< 40) cb_end;
                                                 BM_HEAP + 32w + 4w ↦ (39 >< 32) cb_end;
                                                 BM_HEAP + 32w + 3w ↦ (31 >< 24) cb_end;
                                                 BM_HEAP + 32w + 2w ↦ (23 >< 16) cb_end;
                                                 BM_HEAP + 32w + 1w ↦ (15 >< 8) cb_end;
                                                 BM_HEAP + 32w ↦ (7 >< 0) cb_end⦈;
                                  PC := 0x40000050w; REG := s7.REG⦇2w ↦ cb_end⦈; branch_hint := NONE |>`
  \\ `∀a. a <₊ BM_HEAP ⇒ s8.MEM a = s2.MEM a` by (
       rpt strip_tac
       \\ `a <₊ BM_HEAP + 32w ∧ a <₊ BM_HEAP + 24w ∧ a <₊ BM_HEAP + 16w ∧ a <₊ BM_HEAP + 8w` by
            (fs [BM_HEAP_def, wordsTheory.WORD_LO] \\ decide_tac)
       \\ `s8.MEM a = s7.MEM a ∧ s7.MEM a = s6.MEM a ∧ s6.MEM a = s5.MEM a ∧ s5.MEM a = s4.MEM a` by
            (rpt conj_tac \\ first_x_assum irule \\ simp [])
       \\ `s4.MEM a = s2.MEM a` by (
            simp [Abbr `s4`, Abbr `mh0`, combinTheory.APPLY_UPDATE_THM]
            \\ rpt (IF_CASES_TAC >- (rveq \\ fs [BM_HEAP_def, wordsTheory.WORD_LO] \\ decide_tac))
            \\ simp [])
       \\ simp [])
  \\ `mem_dword s8.MEM BM_CML_STACK = BM_STACK ∧ mem_dword s8.MEM BM_CML_STACKEND = BM_STACKEND` by (
       conj_tac \\ irule bm_mem_dword_cong \\ qexists_tac `s2.MEM`
       \\ simp [BM_CML_STACK_def, BM_CML_STACKEND_def, BM_HEAP_def]
       \\ rpt strip_tac \\ first_x_assum irule
       \\ fs [BM_HEAP_def, wordsTheory.WORD_LO] \\ blastLib.FULL_BBLAST_TAC)
  \\ qabbrev_tac `s9 = s8 with <| PC := 0x400000B0w;
                                  REG := s8.REG⦇2w ↦ 0x40090000w; 3w ↦ 0x400D0000w⦈;
                                  branch_hint := SOME BranchType_JMP |>`
  \\ `bm_det_run 7 s8 s9` by (
       `s8.PC = 0x40000050w` by simp [Abbr `s8`]
       \\ `mem_dword s8.MEM 0x40030008w = 0x40090000w ∧ mem_dword s8.MEM 0x40030010w = 0x400D0000w` by
            fs [BM_CML_STACK_def, BM_CML_STACKEND_def, BM_STACK_def, BM_STACKEND_def]
       \\ EVERY (map step_bm_det cml_tail_ths)
       \\ simp [bm_det_run_def, Abbr `s9`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
       \\ rw [] \\ fs [arm8_stepTheory.mem_dword_def])
  \\ qexists_tac `s9`
  \\ rpt conj_tac
  >- (
    `49 = 6 + (16 + (5 + (3 + (3 + (3 + (3 + (3 + 7)))))))` by decide_tac
    \\ pop_assum SUBST1_TAC
    \\ irule bm_det_run_add \\ qexists_tac `s1` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s2` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s3` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s4` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s5` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s6` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s7` \\ simp []
    \\ irule bm_det_run_add \\ qexists_tac `s8` \\ simp [])
  >- simp [Abbr `s9`, BM_CAKE_MAIN_def]
  >- simp [Abbr `s9`, Abbr `s8`, Abbr `s7`, Abbr `s6`, Abbr `s5`, Abbr `s4`, Abbr `s3`]
  >- simp [Abbr `s9`, Abbr `s8`, Abbr `s7`, Abbr `s6`, Abbr `s5`, Abbr `s4`, Abbr `s3`,
           BM_CAKE_MAIN_def, combinTheory.APPLY_UPDATE_THM]
  >- simp [Abbr `s9`, Abbr `s8`, Abbr `s7`, Abbr `s6`, Abbr `s5`, Abbr `s4`, Abbr `s3`,
           BM_HEAP_def, combinTheory.APPLY_UPDATE_THM]
  >- simp [Abbr `s9`, BM_STACK_def, combinTheory.APPLY_UPDATE_THM]
  >- simp [Abbr `s9`, BM_STACKEND_def, combinTheory.APPLY_UPDATE_THM]
  >- (simp [Abbr `s9`]
      \\ `mem_dword s8.MEM BM_HEAP = mem_dword s4.MEM BM_HEAP` by (
           irule bm_mem_dword_cong \\ rpt strip_tac
           \\ `BM_HEAP + i <₊ BM_HEAP + 8w ∧ BM_HEAP + i <₊ BM_HEAP + 16w ∧
               BM_HEAP + i <₊ BM_HEAP + 24w ∧ BM_HEAP + i <₊ BM_HEAP + 32w` by
                (fs [BM_HEAP_def] \\ blastLib.FULL_BBLAST_TAC)
           \\ `s8.MEM (BM_HEAP + i) = s7.MEM (BM_HEAP + i) ∧
               s7.MEM (BM_HEAP + i) = s6.MEM (BM_HEAP + i) ∧
               s6.MEM (BM_HEAP + i) = s5.MEM (BM_HEAP + i) ∧
               s5.MEM (BM_HEAP + i) = s4.MEM (BM_HEAP + i)` by
                (rpt conj_tac \\ first_x_assum irule \\ simp [])
           \\ simp [])
      \\ simp [Abbr `s4`, Abbr `mh0`, BM_HEAP_def, BM_CAKE_BITMAPS_def, bm_mem_dword_write8])
  >- (simp [Abbr `s9`]
      \\ `mem_dword s8.MEM (BM_HEAP + 8w) = mem_dword s5.MEM (BM_HEAP + 8w)` by (
           irule bm_mem_dword_cong \\ rpt strip_tac
           \\ `BM_HEAP + 8w + i <₊ BM_HEAP + 16w ∧
               BM_HEAP + 8w + i <₊ BM_HEAP + 24w ∧ BM_HEAP + 8w + i <₊ BM_HEAP + 32w` by
                (fs [BM_HEAP_def] \\ blastLib.FULL_BBLAST_TAC)
           \\ `s8.MEM (BM_HEAP + 8w + i) = s7.MEM (BM_HEAP + 8w + i) ∧
               s7.MEM (BM_HEAP + 8w + i) = s6.MEM (BM_HEAP + 8w + i) ∧
               s6.MEM (BM_HEAP + 8w + i) = s5.MEM (BM_HEAP + 8w + i)` by
                (rpt conj_tac \\ first_x_assum irule \\ simp [])
           \\ simp [])
      \\ simp [])
  >- (simp [Abbr `s9`]
      \\ `mem_dword s8.MEM (BM_HEAP + 16w) = mem_dword s6.MEM (BM_HEAP + 16w)` by (
           irule bm_mem_dword_cong \\ rpt strip_tac
           \\ `BM_HEAP + 16w + i <₊ BM_HEAP + 24w ∧ BM_HEAP + 16w + i <₊ BM_HEAP + 32w` by
                (fs [BM_HEAP_def] \\ blastLib.FULL_BBLAST_TAC)
           \\ `s8.MEM (BM_HEAP + 16w + i) = s7.MEM (BM_HEAP + 16w + i) ∧
               s7.MEM (BM_HEAP + 16w + i) = s6.MEM (BM_HEAP + 16w + i)` by
                (rpt conj_tac \\ first_x_assum irule \\ simp [])
           \\ simp [])
      \\ simp [])
  >- (simp [Abbr `s9`]
      \\ `mem_dword s8.MEM (BM_HEAP + 24w) = mem_dword s7.MEM (BM_HEAP + 24w)` by (
           irule bm_mem_dword_cong \\ rpt strip_tac
           \\ `BM_HEAP + 24w + i <₊ BM_HEAP + 32w` by (fs [BM_HEAP_def] \\ blastLib.FULL_BBLAST_TAC)
           \\ first_x_assum irule \\ simp [])
      \\ simp [])
  >- simp [Abbr `s9`]
  >- (rpt strip_tac \\ simp [Abbr `s9`]
      \\ `a <₊ BM_HEAP ∨ BM_HEAP + 40w ≤₊ a` by
           (fs [bm_heap_hdr_region_def, BM_HEAP_def, wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
      >- (first_x_assum drule \\ simp [])
      \\ `BM_HEAP + 32w + 8w ≤₊ a ∧ BM_HEAP + 24w + 8w ≤₊ a ∧
          BM_HEAP + 16w + 8w ≤₊ a ∧ BM_HEAP + 8w + 8w ≤₊ a` by
           (fs [BM_HEAP_def, wordsTheory.WORD_LS] \\ decide_tac)
      \\ `s8.MEM a = s7.MEM a ∧ s7.MEM a = s6.MEM a ∧ s6.MEM a = s5.MEM a ∧ s5.MEM a = s4.MEM a` by
           (rpt conj_tac \\ first_x_assum irule \\ simp [])
      \\ `s4.MEM a = s2.MEM a` by (
           simp [Abbr `s4`, Abbr `mh0`, combinTheory.APPLY_UPDATE_THM]
           \\ rpt (IF_CASES_TAC >- (rveq \\ fs [BM_HEAP_def, wordsTheory.WORD_LS] \\ decide_tac))
           \\ simp [])
      \\ simp [])
  >- simp [Abbr `s9`]
  >- (simp [Abbr `s9`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ simp [Abbr `s9`, Abbr `s8`, Abbr `s7`, Abbr `s6`, Abbr `s5`, Abbr `s4`, Abbr `s3`, el1_bits_of_def]
QED

end;

(* ---- 6. Bare-Metal Exit Halt Spin & Overlap-Safe Guarded cml_install (Zero SVC #0) ---- *)

Definition bm_guard_region_def:
  bm_guard_region : word64 set =
    { a | 0x40000000w ≤₊ a ∧ a <₊ 0x400000B0w } ∪
    { a | 0x40020000w ≤₊ a ∧ a <₊ 0x40020200w }
End

Theorem bm_guard_region_iff[local]:
  ∀a:word64. a ∈ bm_guard_region ⇔ (a - 0x40000000w) <₊ 0xB0w ∨ (a - 0x40020000w) <₊ 0x200w
Proof
  simp [bm_guard_region_def] \\ blastLib.BBLAST_TAC
QED

Theorem bm_shim_sub_guard[local]:
  ∀a:word64. a ∈ bm_shim_code_region ⇒ a ∈ bm_guard_region
Proof
  simp [bm_shim_code_region_def, bm_guard_region_def,
        BM_VENEERS_BASE_def, BM_CAKE_MAIN_def, BM_SHIM_BASE_def, BM_SHIM_END_def]
  \\ blastLib.BBLAST_TAC
QED

Theorem bm_prog_disjoint_guard[local]:
  ∀cb_begin cb_end bm_buf_end a.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧ a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
    a ∉ bm_guard_region
Proof
  rpt strip_tac
  \\ fs [bm_layout_ok_def, bm_prog_addresses_def, bm_code_region_def,
         bm_bitmaps_region_def, bm_heap_stack_region_def, bm_guard_region_def,
         BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
         BM_HEAP_def, BM_STACKEND_def, wordsTheory.WORD_LS, wordsTheory.WORD_LO]
  \\ decide_tac
QED

Theorem bm_read_bytearray_len_lt[local]:
  ∀cb_begin cb_end bm_buf_end src len m bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    read_bytearray src len (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (m a) else NONE) = SOME bs ⇒
    len < 0x100000
Proof
  rpt strip_tac
  \\ imp_res_tac read_bytearray_mem_eq
  \\ CCONTR_TAC
  \\ `¬(len < 0x100000)` by fs []
  \\ `0 < len` by decide_tac
  \\ `src ∈ bm_prog_addresses cb_end bm_buf_end` by (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ `0x400000B0w ≤₊ src ∧ src <₊ 0x400D0000w` by (
       fs [bm_layout_ok_def, bm_prog_addresses_def, bm_code_region_def,
           bm_bitmaps_region_def, bm_heap_stack_region_def,
           BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
           BM_HEAP_def, BM_STACKEND_def, wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  \\ `0x400D0000 - w2n src < len` by (fs [wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  \\ qpat_x_assum `∀i. i < len ⇒ _` (qspec_then `0x400D0000 - w2n src` mp_tac)
  \\ impl_tac >- simp []
  \\ `src + n2w (0x400D0000 - w2n src) = 0x400D0000w` by (
       `w2n src + (0x400D0000 - w2n src) = 0x400D0000` by (fs [wordsTheory.WORD_LO] \\ decide_tac)
       \\ Cases_on `src` \\ fs [wordsTheory.word_add_n2w, wordsTheory.w2n_n2w, dimword_64])
  \\ pop_assum SUBST1_TAC
  \\ fs [bm_layout_ok_def, bm_prog_addresses_def, bm_code_region_def,
         bm_bitmaps_region_def, bm_heap_stack_region_def,
         BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
         BM_HEAP_def, BM_STACKEND_def, wordsTheory.WORD_LS, wordsTheory.WORD_LO]
  \\ decide_tac
QED

Theorem bm_overlap_fwd_disj[local]:
  ∀(src:word64) (dst:word64) n k j.
    n < 0x100000 ∧ ¬((dst - src) <₊ n2w n) ∧ k < j ∧ j < n ⇒
    dst + n2w k ≠ src + n2w j
Proof
  rpt strip_tac
  \\ `dst - src = n2w (j - k)` by (
       `dst - src = (dst + n2w k) - src - n2w k` by blastLib.BBLAST_TAC
       \\ pop_assum SUBST1_TAC
       \\ qpat_x_assum `dst + _ = _` SUBST1_TAC
       \\ `src + n2w j - src - n2w k = (n2w j : word64) - n2w k` by blastLib.BBLAST_TAC
       \\ pop_assum SUBST1_TAC
       \\ simp [wordsTheory.word_sub_n2w])
  \\ `n2w (j - k) <₊ (n2w n : word64)` by simp [wordsTheory.WORD_LO, dimword_64]
  \\ fs []
QED

Theorem bm_overlap_bwd_disj[local]:
  ∀(src:word64) (dst:word64) n k j.
    n < 0x100000 ∧ (dst - src) <₊ n2w n ∧ j < k ∧ k < n ⇒
    dst + n2w k ≠ src + n2w j
Proof
  rpt strip_tac
  \\ `dst - src = -n2w (k - j)` by (
       `dst - src = (dst + n2w k) - src - n2w k` by blastLib.BBLAST_TAC
       \\ pop_assum SUBST1_TAC
       \\ qpat_x_assum `dst + _ = _` SUBST1_TAC
       \\ `src + n2w j - src - n2w k = -((n2w k : word64) - n2w j)` by blastLib.BBLAST_TAC
       \\ pop_assum SUBST1_TAC
       \\ simp [wordsTheory.word_sub_n2w])
  \\ `w2n (-n2w (k - j) : word64) = 18446744073709551616 - (k - j)` by (
       `0 < k - j ∧ k - j < 18446744073709551616` by decide_tac
       \\ simp [wordsTheory.word_2comp_n2w, wordsTheory.w2n_n2w, dimword_64])
  \\ fs [wordsTheory.WORD_LO, dimword_64] \\ decide_tac
QED

local
  val ven_exit_th       = prove_bm_step   "veneer" 40
  val ven_install_th    = prove_bm_step   "veneer" 36
  val exit_spin_th      = prove_bm_step   "shim"   50
  val inst_cbz_tk_th    = prove_bm_branch "shim"   51 0x4002014C
  val inst_cbz_nt_th    = prove_bm_branch "shim"   51 0x400200D0
  val inst_mov12_th     = prove_bm_step   "shim"   52
  val inst_mov13_th     = prove_bm_step   "shim"   53
  val inst_sub9_th      = prove_bm_step   "shim"   54
  val inst_cmp91_th     = prove_bm_step   "shim"   55
  val inst_blo_bwd_th   = prove_bm_branch "shim"   56 0x4002011C
  val inst_blo_fwd_th   = prove_bm_branch "shim"   56 0x400200E4
  val inst_fwd_mov9_th  = prove_bm_step   "shim"   57
  val inst_fwd_ldrb_th  = prove_bm_step   "shim"   58
  val inst_fwd_add11_th = prove_bm_step   "shim"   59
  val inst_fwd_sub1_th  = prove_bm_step   "shim"   60
  val inst_fwd_cmp1_th  = prove_bm_step   "shim"   61
  val inst_fwd_blo1_tk  = prove_bm_branch "shim"   62 0x4002010C
  val inst_fwd_blo1_nt  = prove_bm_branch "shim"   62 0x400200FC
  val inst_fwd_sub2_th  = prove_bm_step   "shim"   63
  val inst_fwd_cmp2_th  = prove_bm_step   "shim"   64
  val inst_fwd_blo2_tk  = prove_bm_branch "shim"   65 0x4002010C
  val inst_fwd_blo2_nt  = prove_bm_branch "shim"   65 0x40020108
  val inst_fwd_strb_th  = prove_bm_step   "shim"   66
  val inst_fwd_add9_th  = prove_bm_step   "shim"   67
  val inst_fwd_cmp9_th  = prove_bm_step   "shim"   68
  val inst_fwd_blo3_tk  = prove_bm_branch "shim"   69 0x400200E8
  val inst_fwd_blo3_nt  = prove_bm_branch "shim"   69 0x40020118
  val inst_fwd_bdone_th = prove_bm_step   "shim"   70
  val inst_bwd_mov9_th  = prove_bm_step   "shim"   71
  val inst_bwd_sub9_th  = prove_bm_step   "shim"   72
  val inst_bwd_ldrb_th  = prove_bm_step   "shim"   73
  val inst_bwd_add11_th = prove_bm_step   "shim"   74
  val inst_bwd_sub1_th  = prove_bm_step   "shim"   75
  val inst_bwd_cmp1_th  = prove_bm_step   "shim"   76
  val inst_bwd_blo1_tk  = prove_bm_branch "shim"   77 0x40020148
  val inst_bwd_blo1_nt  = prove_bm_branch "shim"   77 0x40020138
  val inst_bwd_sub2_th  = prove_bm_step   "shim"   78
  val inst_bwd_cmp2_th  = prove_bm_step   "shim"   79
  val inst_bwd_blo2_tk  = prove_bm_branch "shim"   80 0x40020148
  val inst_bwd_blo2_nt  = prove_bm_branch "shim"   80 0x40020144
  val inst_bwd_strb_th  = prove_bm_step   "shim"   81
  val inst_bwd_cbnz_tk  = prove_bm_branch "shim"   82 0x40020120
  val inst_bwd_cbnz_nt  = prove_bm_branch "shim"   82 0x4002014C
  val inst_done_mov0_th = prove_bm_step   "shim"   83
  val inst_done_ret_th  = prove_bm_step   "shim"   84
in

Theorem bm_halt_spin_silent[local]:
  ∀cb_begin cb_end bm_buf_end k s inp out inp_f out_f ms_f.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_CML_EXIT ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    out_f = out
Proof
  ntac 3 gen_tac \\ Induct_on `k`
  >- simp [arithmeticTheory.NRC]
  \\ rpt strip_tac
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ fs [BM_CML_EXIT_def]
  \\ `NextStateARM8 s = SOME (s with <| PC := 0x400200C8w; branch_hint := SOME BranchType_JMP |>) ∧
      ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC` by
       (mp_tac (Thm.INST [``s:arm8_state`` |-> ``s:arm8_state``] exit_spin_th) \\ simp [])
  \\ drule_all uart_step_arm8_det \\ strip_tac
  \\ fs [] \\ rveq
  \\ first_x_assum irule \\ simp [el1_state_ok_def]
  \\ fs [el1_state_ok_def] \\ metis_tac []
QED

Theorem bm_exit_universal:
  ∀cb_begin cb_end bm_buf_end k s inp out inp_f out_f ms_f.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_EXIT_VENEER ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    out_f = out
Proof
  rpt strip_tac
  \\ Cases_on `k` >- gvs [arithmeticTheory.NRC]
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ fs [BM_EXIT_VENEER_def]
  \\ `NextStateARM8 s = SOME (s with <| PC := 0x400200C8w; branch_hint := SOME BranchType_JMP |>) ∧
      ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC` by
       (mp_tac ven_exit_th \\ simp [])
  \\ drule_all uart_step_arm8_det \\ strip_tac
  \\ fs [] \\ rveq
  \\ irule bm_halt_spin_silent
  \\ simp [BM_CML_EXIT_def, el1_state_ok_def]
  \\ fs [el1_state_ok_def] \\ qexists_tac `cb_begin` \\ qexists_tac `cb_end` \\ qexists_tac `bm_buf_end`
  \\ simp [] \\ CONJ_TAC >- EVAL_TAC \\ metis_tac []
QED

Theorem bm_install_fwd_step[local]:
  ∀cb_begin cb_end bm_buf_end s src dst n i m0 bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200E8w ∧
    s.REG 0w = src ∧ s.REG 1w = n2w n ∧ s.REG 2w = dst ∧
    s.REG 9w = n2w i ∧ s.REG 12w = 0x40000000w ∧ s.REG 13w = 0x40020000w ∧
    n < 0x100000 ∧ i < n ∧ LENGTH bs = n ∧
    s.MEM (src + n2w i) = EL i bs ⇒
    ∃k s'.
      bm_det_run k s s' ∧
      s'.PC = (if i + 1 < n then 0x400200E8w else 0x4002014Cw) ∧
      s'.MEM = (if (dst + n2w i) ∈ bm_guard_region then s.MEM else (dst + n2w i =+ EL i bs) s.MEM) ∧
      s'.REG 0w = src ∧ s'.REG 1w = n2w n ∧ s'.REG 2w = dst ∧
      s'.REG 9w = n2w (i + 1) ∧ s'.REG 12w = 0x40000000w ∧ s'.REG 13w = 0x40020000w ∧
      s'.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ qabbrev_tac `ad = dst + n2w i`
  \\ qabbrev_tac `m1 = if ad ∈ bm_guard_region then s.MEM else (ad =+ EL i bs) s.MEM`
  \\ `bm_shim_loaded cb_begin cb_end bm_buf_end m1` by (
       simp [Abbr `m1`] \\ IF_CASES_TAC \\ simp []
       \\ irule (iffRL bm_shim_loaded_update) \\ metis_tac [bm_shim_sub_guard])
  \\ `∃k1 s_next.
        bm_det_run k1 s s_next ∧
        s_next.PC = 0x4002010Cw ∧ s_next.MEM = m1 ∧
        s_next.REG 0w = src ∧ s_next.REG 1w = n2w n ∧ s_next.REG 2w = dst ∧
        s_next.REG 9w = n2w i ∧ s_next.REG 12w = 0x40000000w ∧ s_next.REG 13w = 0x40020000w ∧
        s_next.REG 30w = s.REG 30w ∧
        (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s_next.REG r = s.REG r) ∧
        el1_state_ok s_next ∧ el1_bits_of s_next = el1_bits_of s ∧
        s_next.SCTLR_EL1 = s.SCTLR_EL1 ∧ s_next.TCR_EL1 = s.TCR_EL1 ∧ s_next.SP_EL1 = s.SP_EL1` by (
       Cases_on `(ad - 0x40000000w) <₊ 0xB0w`
       >- (
         `ad ∈ bm_guard_region` by fs [bm_guard_region_iff]
         \\ `m1 = s.MEM` by simp [Abbr `m1`]
         \\ `w2n (ad - 0x40000000w) < 176` by fs [wordsTheory.WORD_LO]
         \\ qexists_tac `5`
         \\ qmatch_goalsub_abbrev_tac `bm_det_run 5 s`
         \\ qexists_tac `s with <|
              PC := 0x4002010Cw;
              REG := s.REG⦇10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40000000w⦈;
              PSTATE := s.PSTATE with <|
                C := F;
                N := word_msb ((ad - 0x40000000w) + 0xFFFFFFFFFFFFFF50w);
                V := (word_msb (ad - 0x40000000w) ⇔ word_msb ((ad - 0x40000000w) + 0xFFFFFFFFFFFFFF50w) ≠ word_msb (ad - 0x40000000w)) ∧
                     (word_msb (ad - 0x40000000w) ⇔ F);
                Z := (ad - 0x40000000w = 0xB0w) |>;
              branch_hint := SOME BranchType_JMP |>`
         \\ conj_tac
         >- (step_bm_det inst_fwd_ldrb_th \\ step_bm_det inst_fwd_add11_th
             \\ step_bm_det inst_fwd_sub1_th \\ step_bm_det inst_fwd_cmp1_th \\ step_bm_det inst_fwd_blo1_tk
             \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                      arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                      FUN_EQ_THM, bm_cmp_carry_176] \\ rw [] \\ fs [el1_state_ok_def])
         \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
         \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
       \\ `176 ≤ w2n (ad - 0x40000000w)` by (fs [wordsTheory.WORD_LO] \\ decide_tac)
       \\ Cases_on `(ad - 0x40020000w) <₊ 0x200w`
       >- (
         `ad ∈ bm_guard_region` by fs [bm_guard_region_iff]
         \\ `m1 = s.MEM` by simp [Abbr `m1`]
         \\ `w2n (ad - 0x40020000w) < 512` by fs [wordsTheory.WORD_LO]
         \\ qexists_tac `8`
         \\ qexists_tac `s with <|
              PC := 0x4002010Cw;
              REG := s.REG⦇10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40020000w⦈;
              PSTATE := s.PSTATE with <|
                C := F;
                N := word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w);
                V := (word_msb (ad - 0x40020000w) ⇔ word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w) ≠ word_msb (ad - 0x40020000w)) ∧
                     (word_msb (ad - 0x40020000w) ⇔ F);
                Z := (ad - 0x40020000w = 0x200w) |>;
              branch_hint := SOME BranchType_JMP |>`
         \\ conj_tac
         >- (step_bm_det inst_fwd_ldrb_th \\ step_bm_det inst_fwd_add11_th
             \\ step_bm_det inst_fwd_sub1_th \\ step_bm_det inst_fwd_cmp1_th \\ step_bm_det inst_fwd_blo1_nt
             \\ step_bm_det inst_fwd_sub2_th \\ step_bm_det inst_fwd_cmp2_th \\ step_bm_det inst_fwd_blo2_tk
             \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                      arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                      FUN_EQ_THM, bm_cmp_carry_176, bm_cmp_carry_512] \\ rw [] \\ fs [el1_state_ok_def])
         \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
         \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
       \\ `512 ≤ w2n (ad - 0x40020000w)` by (fs [wordsTheory.WORD_LO] \\ decide_tac)
       \\ `ad ∉ bm_guard_region` by fs [bm_guard_region_iff]
       \\ `m1 = (ad =+ EL i bs) s.MEM` by simp [Abbr `m1`]
       \\ qexists_tac `9`
       \\ qexists_tac `s with <|
            MEM := (ad =+ EL i bs) s.MEM;
            PC := 0x4002010Cw;
            REG := s.REG⦇10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40020000w⦈;
            PSTATE := s.PSTATE with <|
              C := T;
              N := word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w);
              V := (word_msb (ad - 0x40020000w) ⇔ word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w) ≠ word_msb (ad - 0x40020000w)) ∧
                   (word_msb (ad - 0x40020000w) ⇔ F);
              Z := (ad - 0x40020000w = 0x200w) |>;
            branch_hint := NONE |>`
       \\ conj_tac
       >- (step_bm_det inst_fwd_ldrb_th \\ step_bm_det inst_fwd_add11_th
           \\ step_bm_det inst_fwd_sub1_th \\ step_bm_det inst_fwd_cmp1_th \\ step_bm_det inst_fwd_blo1_nt
           \\ step_bm_det inst_fwd_sub2_th \\ step_bm_det inst_fwd_cmp2_th \\ step_bm_det inst_fwd_blo2_nt
           \\ step_bm_det inst_fwd_strb_th
           \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                    arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                    FUN_EQ_THM, bm_cmp_carry_176, bm_cmp_carry_512] \\ rw [] \\ fs [el1_state_ok_def])
       \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
       \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
  \\ Cases_on `i + 1 < n`
  >- (
    `¬((n2w n : word64) ≤₊ n2w (i + 1))` by simp [wordsTheory.WORD_LS, dimword_64]
    \\ qexists_tac `k1 + 3`
    \\ qexists_tac `s_next with <|
         PC := 0x400200E8w;
         REG := s_next.REG⦇9w ↦ n2w (i + 1)⦈;
         PSTATE := s_next.PSTATE with <|
           C := F;
           N := word_msb ((n2w (i + 1) : word64) + ¬n2w n + 1w);
           V := (word_msb (n2w (i + 1) : word64) ⇔ word_msb ((n2w (i + 1) : word64) + ¬n2w n + 1w) ≠ word_msb (n2w (i + 1) : word64)) ∧
                (word_msb (n2w (i + 1) : word64) ⇔ word_msb (¬(n2w n : word64)));
           Z := ((n2w (i + 1) : word64) + ¬n2w n + 1w = 0w) |>;
         branch_hint := SOME BranchType_JMP |>`
    \\ conj_tac
    >- (irule bm_det_run_add \\ qexists_tac `s_next` \\ simp []
        \\ step_bm_det inst_fwd_add9_th \\ step_bm_det inst_fwd_cmp9_th \\ step_bm_det inst_fwd_blo3_tk
        \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
                 arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                 FUN_EQ_THM, bm_cmp_carry_word, wordsTheory.word_add_n2w] \\ rw [] \\ fs [el1_state_ok_def])
    \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
  \\ `i + 1 = n` by decide_tac
  \\ `(n2w n : word64) ≤₊ n2w (i + 1)` by simp [wordsTheory.WORD_LS, dimword_64]
  \\ qexists_tac `k1 + 4`
  \\ qexists_tac `s_next with <|
       PC := 0x4002014Cw;
       REG := s_next.REG⦇9w ↦ n2w (i + 1)⦈;
       PSTATE := s_next.PSTATE with <|
         C := T;
         N := word_msb ((n2w (i + 1) : word64) + ¬n2w n + 1w);
         V := (word_msb (n2w (i + 1) : word64) ⇔ word_msb ((n2w (i + 1) : word64) + ¬n2w n + 1w) ≠ word_msb (n2w (i + 1) : word64)) ∧
              (word_msb (n2w (i + 1) : word64) ⇔ word_msb (¬(n2w n : word64)));
         Z := ((n2w (i + 1) : word64) + ¬n2w n + 1w = 0w) |>;
       branch_hint := SOME BranchType_JMP |>`
  \\ conj_tac
  >- (irule bm_det_run_add \\ qexists_tac `s_next` \\ simp []
      \\ step_bm_det inst_fwd_add9_th \\ step_bm_det inst_fwd_cmp9_th
      \\ step_bm_det inst_fwd_blo3_nt \\ step_bm_det inst_fwd_bdone_th
      \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
               arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
               FUN_EQ_THM, bm_cmp_carry_word, wordsTheory.word_add_n2w] \\ rw [] \\ fs [el1_state_ok_def])
  \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC
QED

Theorem bm_install_fwd_loop[local]:
  ∀rem cb_begin cb_end bm_buf_end s src dst n i m0 bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200E8w ∧
    s.REG 0w = src ∧ s.REG 1w = n2w n ∧ s.REG 2w = dst ∧
    s.REG 9w = n2w i ∧ s.REG 12w = 0x40000000w ∧ s.REG 13w = 0x40020000w ∧
    n < 0x100000 ∧ 0 < rem ∧ i + rem = n ∧ LENGTH bs = n ∧
    ¬((dst - src) <₊ n2w n) ∧
    (∀j. i ≤ j ∧ j < n ⇒ s.MEM (src + n2w j) = EL j bs) ∧
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
         s.MEM a = if ∃k. k < i ∧ a = dst + n2w k then EL (@k. k < i ∧ a = dst + n2w k) bs else m0 a) ⇒
    ∃k s'.
      bm_det_run k s s' ∧
      s'.PC = 0x4002014Cw ∧
      s'.REG 2w = dst ∧ s'.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1 ∧
      (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
           s'.MEM a = asm_write_bytearray dst bs m0 a)
Proof
  Induct_on `rem` >- simp []
  \\ rpt strip_tac
  \\ `i < n` by decide_tac
  \\ `s.MEM (src + n2w i) = EL i bs` by simp []
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s`, `src`, `dst`, `n`, `i`, `m0`, `bs`]
       mp_tac bm_install_fwd_step
  \\ impl_tac >- simp [] \\ strip_tac
  \\ `∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
        s'.MEM a = if ∃k. k < i + 1 ∧ a = dst + n2w k
                   then EL (@k. k < i + 1 ∧ a = dst + n2w k) bs else m0 a` by (
       rpt strip_tac
       \\ `a ∉ bm_guard_region` by metis_tac [bm_prog_disjoint_guard]
       \\ Cases_on `a = dst + n2w i`
       >- (rveq \\ simp [combinTheory.APPLY_UPDATE_THM]
           \\ `∃k. k < i + 1 ∧ dst + n2w i = dst + n2w k` by (qexists_tac `i` \\ simp [])
           \\ simp []
           \\ SELECT_ELIM_TAC \\ conj_tac >- (qexists_tac `i` \\ simp [])
           \\ rpt strip_tac
           \\ `k = i` by (
                qpat_x_assum `dst + n2w i = dst + n2w k` (mp_tac o Q.AP_TERM `λx:word64. x - dst`)
                \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`) \\ simp [dimword_64])
           \\ simp [])
       \\ `s'.MEM a = s.MEM a` by simp [combinTheory.APPLY_UPDATE_THM]
       \\ pop_assum SUBST1_TAC \\ first_x_assum drule \\ disch_then SUBST1_TAC
       \\ `(∃k. k < i + 1 ∧ a = dst + n2w k) ⇔ (∃k. k < i ∧ a = dst + n2w k)` by (
            eq_tac \\ rpt strip_tac >- (`k < i` by (Cases_on `k = i` \\ fs []) \\ metis_tac [])
            \\ qexists_tac `k` \\ simp [])
       \\ IF_CASES_TAC \\ simp []
       \\ SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
       \\ rpt strip_tac
       \\ SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
       \\ rpt strip_tac
       \\ `k = k'` by (
            `dst + n2w k = dst + n2w k'` by simp []
            \\ pop_assum (mp_tac o Q.AP_TERM `λx:word64. x - dst`)
            \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`) \\ simp [dimword_64])
       \\ simp [])
  \\ Cases_on `rem = 0`
  >- (
    `i + 1 = n` by decide_tac \\ rveq \\ fs []
    \\ qexists_tac `k` \\ qexists_tac `s'` \\ simp []
    \\ rpt strip_tac \\ first_x_assum drule \\ disch_then SUBST1_TAC
    \\ IF_CASES_TAC
    >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
        \\ rpt strip_tac \\ rveq \\ irule (GSYM asm_write_bytearray_read_el) \\ simp [dimword_64])
    \\ irule (GSYM asm_write_bytearray_unchanged_lt) \\ metis_tac [])
  \\ `i + 1 < n` by decide_tac \\ fs []
  \\ `∀j. i + 1 ≤ j ∧ j < n ⇒ s'.MEM (src + n2w j) = EL j bs` by (
       rpt strip_tac
       \\ `dst + n2w i ≠ src + n2w j` by (irule bm_overlap_fwd_disj \\ qexists_tac `n` \\ simp [])
       \\ simp [combinTheory.APPLY_UPDATE_THM])
  \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `src`, `dst`, `n`, `i + 1`, `m0`, `bs`] mp_tac)
  \\ impl_tac >- simp [] \\ strip_tac
  \\ qexists_tac `k + k'` \\ qexists_tac `s''`
  \\ simp [] \\ conj_tac >- (irule bm_det_run_add \\ qexists_tac `s'` \\ simp [])
  \\ rpt strip_tac \\ first_x_assum drule \\ simp []
QED

Theorem bm_install_bwd_step[local]:
  ∀cb_begin cb_end bm_buf_end s src dst n r bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020120w ∧
    s.REG 0w = src ∧ s.REG 1w = n2w n ∧ s.REG 2w = dst ∧
    s.REG 9w = n2w r ∧ s.REG 12w = 0x40000000w ∧ s.REG 13w = 0x40020000w ∧
    n < 0x100000 ∧ 0 < r ∧ r ≤ n ∧ LENGTH bs = n ∧
    s.MEM (src + n2w (r - 1)) = EL (r - 1) bs ⇒
    ∃k s'.
      bm_det_run k s s' ∧
      s'.PC = (if 1 < r then 0x40020120w else 0x4002014Cw) ∧
      s'.MEM = (if (dst + n2w (r - 1)) ∈ bm_guard_region then s.MEM else (dst + n2w (r - 1) =+ EL (r - 1) bs) s.MEM) ∧
      s'.REG 0w = src ∧ s'.REG 1w = n2w n ∧ s'.REG 2w = dst ∧
      s'.REG 9w = n2w (r - 1) ∧ s'.REG 12w = 0x40000000w ∧ s'.REG 13w = 0x40020000w ∧
      s'.REG 30w = s.REG 30w ∧
      (∀r'. r' ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r' = s.REG r') ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ qabbrev_tac `i = r - 1`
  \\ `n2w r - 1w = (n2w i : word64)` by (simp [Abbr `i`, wordsTheory.word_sub_n2w])
  \\ qabbrev_tac `ad = dst + n2w i`
  \\ qabbrev_tac `m1 = if ad ∈ bm_guard_region then s.MEM else (ad =+ EL i bs) s.MEM`
  \\ `bm_shim_loaded cb_begin cb_end bm_buf_end m1` by (
       simp [Abbr `m1`] \\ IF_CASES_TAC \\ simp []
       \\ irule (iffRL bm_shim_loaded_update) \\ metis_tac [bm_shim_sub_guard])
  \\ `∃k1 s_next.
        bm_det_run k1 s s_next ∧
        s_next.PC = 0x40020148w ∧ s_next.MEM = m1 ∧
        s_next.REG 0w = src ∧ s_next.REG 1w = n2w n ∧ s_next.REG 2w = dst ∧
        s_next.REG 9w = n2w i ∧ s_next.REG 12w = 0x40000000w ∧ s_next.REG 13w = 0x40020000w ∧
        s_next.REG 30w = s.REG 30w ∧
        (∀r'. r' ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s_next.REG r' = s.REG r') ∧
        el1_state_ok s_next ∧ el1_bits_of s_next = el1_bits_of s ∧
        s_next.SCTLR_EL1 = s.SCTLR_EL1 ∧ s_next.TCR_EL1 = s.TCR_EL1 ∧ s_next.SP_EL1 = s.SP_EL1` by (
       Cases_on `(ad - 0x40000000w) <₊ 0xB0w`
       >- (
         `ad ∈ bm_guard_region` by fs [bm_guard_region_iff]
         \\ `m1 = s.MEM` by simp [Abbr `m1`]
         \\ `w2n (ad - 0x40000000w) < 176` by fs [wordsTheory.WORD_LO]
         \\ qexists_tac `6`
         \\ qexists_tac `s with <|
              PC := 0x40020148w;
              REG := s.REG⦇9w ↦ n2w i; 10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40000000w⦈;
              PSTATE := s.PSTATE with <|
                C := F;
                N := word_msb ((ad - 0x40000000w) + 0xFFFFFFFFFFFFFF50w);
                V := (word_msb (ad - 0x40000000w) ⇔ word_msb ((ad - 0x40000000w) + 0xFFFFFFFFFFFFFF50w) ≠ word_msb (ad - 0x40000000w)) ∧
                     (word_msb (ad - 0x40000000w) ⇔ F);
                Z := (ad - 0x40000000w = 0xB0w) |>;
              branch_hint := SOME BranchType_JMP |>`
         \\ conj_tac
         >- (step_bm_det inst_bwd_sub9_th \\ step_bm_det inst_bwd_ldrb_th \\ step_bm_det inst_bwd_add11_th
             \\ step_bm_det inst_bwd_sub1_th \\ step_bm_det inst_bwd_cmp1_th \\ step_bm_det inst_bwd_blo1_tk
             \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                      arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                      FUN_EQ_THM, bm_cmp_carry_176] \\ rw [] \\ fs [el1_state_ok_def])
         \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
         \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
       \\ `176 ≤ w2n (ad - 0x40000000w)` by (fs [wordsTheory.WORD_LO] \\ decide_tac)
       \\ Cases_on `(ad - 0x40020000w) <₊ 0x200w`
       >- (
         `ad ∈ bm_guard_region` by fs [bm_guard_region_iff]
         \\ `m1 = s.MEM` by simp [Abbr `m1`]
         \\ `w2n (ad - 0x40020000w) < 512` by fs [wordsTheory.WORD_LO]
         \\ qexists_tac `9`
         \\ qexists_tac `s with <|
              PC := 0x40020148w;
              REG := s.REG⦇9w ↦ n2w i; 10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40020000w⦈;
              PSTATE := s.PSTATE with <|
                C := F;
                N := word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w);
                V := (word_msb (ad - 0x40020000w) ⇔ word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w) ≠ word_msb (ad - 0x40020000w)) ∧
                     (word_msb (ad - 0x40020000w) ⇔ F);
                Z := (ad - 0x40020000w = 0x200w) |>;
              branch_hint := SOME BranchType_JMP |>`
         \\ conj_tac
         >- (step_bm_det inst_bwd_sub9_th \\ step_bm_det inst_bwd_ldrb_th \\ step_bm_det inst_bwd_add11_th
             \\ step_bm_det inst_bwd_sub1_th \\ step_bm_det inst_bwd_cmp1_th \\ step_bm_det inst_bwd_blo1_nt
             \\ step_bm_det inst_bwd_sub2_th \\ step_bm_det inst_bwd_cmp2_th \\ step_bm_det inst_bwd_blo2_tk
             \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                      arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                      FUN_EQ_THM, bm_cmp_carry_176, bm_cmp_carry_512] \\ rw [] \\ fs [el1_state_ok_def])
         \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
         \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
       \\ `512 ≤ w2n (ad - 0x40020000w)` by (fs [wordsTheory.WORD_LO] \\ decide_tac)
       \\ `ad ∉ bm_guard_region` by fs [bm_guard_region_iff]
       \\ `m1 = (ad =+ EL i bs) s.MEM` by simp [Abbr `m1`]
       \\ qexists_tac `10`
       \\ qexists_tac `s with <|
            MEM := (ad =+ EL i bs) s.MEM;
            PC := 0x40020148w;
            REG := s.REG⦇9w ↦ n2w i; 10w ↦ w2w (EL i bs); 11w ↦ ad; 14w ↦ ad - 0x40020000w⦈;
            PSTATE := s.PSTATE with <|
              C := T;
              N := word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w);
              V := (word_msb (ad - 0x40020000w) ⇔ word_msb ((ad - 0x40020000w) + 0xFFFFFFFFFFFFFE00w) ≠ word_msb (ad - 0x40020000w)) ∧
                   (word_msb (ad - 0x40020000w) ⇔ F);
              Z := (ad - 0x40020000w = 0x200w) |>;
            branch_hint := NONE |>`
       \\ conj_tac
       >- (step_bm_det inst_bwd_sub9_th \\ step_bm_det inst_bwd_ldrb_th \\ step_bm_det inst_bwd_add11_th
           \\ step_bm_det inst_bwd_sub1_th \\ step_bm_det inst_bwd_cmp1_th \\ step_bm_det inst_bwd_blo1_nt
           \\ step_bm_det inst_bwd_sub2_th \\ step_bm_det inst_bwd_cmp2_th \\ step_bm_det inst_bwd_blo2_nt
           \\ step_bm_det inst_bwd_strb_th
           \\ simp [bm_det_run_def, Abbr `ad`, arm8Theory.arm8_state_component_equality,
                    arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                    FUN_EQ_THM, bm_cmp_carry_176, bm_cmp_carry_512] \\ rw [] \\ fs [el1_state_ok_def])
       \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
       \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
  \\ Cases_on `1 < r`
  >- (
    `(n2w i : word64) ≠ 0w` by (simp [Abbr `i`, dimword_64] \\ decide_tac)
    \\ qexists_tac `k1 + 1`
    \\ qexists_tac `s_next with <| PC := 0x40020120w; branch_hint := SOME BranchType_JMP |>`
    \\ conj_tac
    >- (irule bm_det_run_add \\ qexists_tac `s_next` \\ simp []
        \\ step_bm_det inst_bwd_cbnz_tk
        \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality])
    \\ simp [el1_state_ok_def, el1_bits_of_def]
    \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ `r = 1 ∧ i = 0` by (simp [Abbr `i`] \\ decide_tac)
  \\ qexists_tac `k1 + 1`
  \\ qexists_tac `s_next with <| PC := 0x4002014Cw; branch_hint := NONE |>`
  \\ conj_tac
  >- (irule bm_det_run_add \\ qexists_tac `s_next` \\ simp []
      \\ step_bm_det inst_bwd_cbnz_nt
      \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality])
  \\ simp [el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def] \\ EVAL_TAC
QED

Theorem bm_install_bwd_loop[local]:
  ∀r cb_begin cb_end bm_buf_end s src dst n m0 bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020120w ∧
    s.REG 0w = src ∧ s.REG 1w = n2w n ∧ s.REG 2w = dst ∧
    s.REG 9w = n2w r ∧ s.REG 12w = 0x40000000w ∧ s.REG 13w = 0x40020000w ∧
    n < 0x100000 ∧ 0 < r ∧ r ≤ n ∧ LENGTH bs = n ∧
    (dst - src) <₊ n2w n ∧
    (∀j. j < r ⇒ s.MEM (src + n2w j) = EL j bs) ∧
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
         s.MEM a = if ∃k. r ≤ k ∧ k < n ∧ a = dst + n2w k then EL (@k. r ≤ k ∧ k < n ∧ a = dst + n2w k) bs else m0 a) ⇒
    ∃k s'.
      bm_det_run k s s' ∧
      s'.PC = 0x4002014Cw ∧
      s'.REG 2w = dst ∧ s'.REG 30w = s.REG 30w ∧
      (∀r'. r' ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r' = s.REG r') ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1 ∧
      (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
           s'.MEM a = asm_write_bytearray dst bs m0 a)
Proof
  Induct_on `r` >- simp []
  \\ rpt strip_tac
  \\ `SUC r - 1 = r` by decide_tac
  \\ `s.MEM (src + n2w r) = EL r bs` by simp []
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s`, `src`, `dst`, `n`, `SUC r`, `bs`]
       mp_tac bm_install_bwd_step
  \\ impl_tac >- simp [] \\ simp [] \\ strip_tac
  \\ `∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
        s'.MEM a = if ∃k. r ≤ k ∧ k < n ∧ a = dst + n2w k
                   then EL (@k. r ≤ k ∧ k < n ∧ a = dst + n2w k) bs else m0 a` by (
       rpt strip_tac
       \\ `a ∉ bm_guard_region` by metis_tac [bm_prog_disjoint_guard]
       \\ Cases_on `a = dst + n2w r`
       >- (rveq \\ simp [combinTheory.APPLY_UPDATE_THM]
           \\ `∃k. r ≤ k ∧ k < n ∧ dst + n2w r = dst + n2w k` by (qexists_tac `r` \\ simp [])
           \\ simp []
           \\ SELECT_ELIM_TAC \\ conj_tac >- (qexists_tac `r` \\ simp [])
           \\ rpt strip_tac
           \\ `k = r` by (
                qpat_x_assum `dst + n2w r = dst + n2w k` (mp_tac o Q.AP_TERM `λx:word64. x - dst`)
                \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`) \\ simp [dimword_64])
           \\ simp [])
       \\ `s'.MEM a = s.MEM a` by simp [combinTheory.APPLY_UPDATE_THM]
       \\ pop_assum SUBST1_TAC \\ first_x_assum drule \\ disch_then SUBST1_TAC
       \\ `(∃k. r ≤ k ∧ k < n ∧ a = dst + n2w k) ⇔ (∃k. SUC r ≤ k ∧ k < n ∧ a = dst + n2w k)` by (
            eq_tac \\ rpt strip_tac >- (`SUC r ≤ k` by (Cases_on `k = r` \\ fs []) \\ metis_tac [])
            \\ qexists_tac `k` \\ simp [])
       \\ IF_CASES_TAC \\ simp []
       \\ SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
       \\ rpt strip_tac
       \\ SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
       \\ rpt strip_tac
       \\ `k = k'` by (
            `dst + n2w k = dst + n2w k'` by simp []
            \\ pop_assum (mp_tac o Q.AP_TERM `λx:word64. x - dst`)
            \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`) \\ simp [dimword_64])
       \\ simp [])
  \\ Cases_on `r = 0`
  >- (
    rveq \\ fs []
    \\ qexists_tac `k` \\ qexists_tac `s'` \\ simp []
    \\ rpt strip_tac \\ first_x_assum drule \\ disch_then SUBST1_TAC
    \\ IF_CASES_TAC
    >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
        \\ rpt strip_tac \\ rveq \\ irule (GSYM asm_write_bytearray_read_el) \\ simp [dimword_64])
    \\ irule (GSYM asm_write_bytearray_unchanged_lt) \\ metis_tac [])
  \\ `1 < SUC r` by decide_tac \\ fs []
  \\ `∀j. j < r ⇒ s'.MEM (src + n2w j) = EL j bs` by (
       rpt strip_tac
       \\ `dst + n2w r ≠ src + n2w j` by (irule bm_overlap_bwd_disj \\ qexists_tac `n` \\ simp [])
       \\ simp [combinTheory.APPLY_UPDATE_THM])
  \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `src`, `dst`, `n`, `m0`, `bs`] mp_tac)
  \\ impl_tac >- simp [] \\ strip_tac
  \\ qexists_tac `k + k'` \\ qexists_tac `s''`
  \\ simp [] \\ conj_tac >- (irule bm_det_run_add \\ qexists_tac `s'` \\ simp [])
  \\ rpt strip_tac \\ first_x_assum drule \\ simp []
QED

Theorem bm_install_det:
  ∀cb_begin cb_end bm_buf_end s bytes.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_INSTALL_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 0w) (w2n (s.REG 1w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes ⇒
    ∃k s'.
      0 < k ∧
      bm_det_run k s s' ∧
      bm_install_return_ok cb_begin cb_end bm_buf_end bytes s s'
Proof
  rpt strip_tac
  \\ `s.PC = 0x40000090w` by fs [BM_INSTALL_VENEER_def]
  \\ imp_res_tac read_bytearray_mem_eq
  \\ drule_all bm_read_bytearray_len_lt \\ strip_tac
  \\ qabbrev_tac `n = w2n (s.REG 1w)`
  \\ `s.REG 1w = n2w n` by simp [Abbr `n`]
  \\ Cases_on `n = 0`
  >- (
    `bytes = []` by fs [listTheory.LENGTH_NIL] \\ rveq
    \\ qexists_tac `4`
    \\ qexists_tac `s with <| PC := s.REG 30w; REG := s.REG⦇0w ↦ s.REG 2w⦈; branch_hint := SOME BranchType_RET |>`
    \\ conj_tac >- simp []
    \\ conj_tac
    >- (step_bm_det ven_install_th \\ step_bm_det inst_cbz_tk_th
        \\ step_bm_det inst_done_mov0_th \\ step_bm_det inst_done_ret_th
        \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
                 combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
    \\ simp [bm_install_return_ok_def, miscTheory.asm_write_bytearray_def,
             el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ fs [el1_state_ok_def] \\ rpt strip_tac \\ rveq \\ simp [])
  \\ `s.REG 1w ≠ 0w` by (simp [dimword_64] \\ decide_tac)
  \\ Cases_on `(s.REG 2w - s.REG 0w) <₊ n2w n`
  >- (
    (* Backward copy path *)
    qabbrev_tac `s_bwd = s with <|
         PC := 0x40020120w;
         REG := s.REG⦇9w ↦ n2w n; 12w ↦ 0x40000000w; 13w ↦ 0x40020000w⦈;
         PSTATE := s.PSTATE with <|
           C := F;
           N := word_msb ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w);
           V := (word_msb (s.REG 2w - s.REG 0w) ⇔ word_msb ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w) ≠ word_msb (s.REG 2w - s.REG 0w)) ∧
                (word_msb (s.REG 2w - s.REG 0w) ⇔ word_msb (¬(n2w n : word64)));
           Z := ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w = 0w) |>;
         branch_hint := NONE |>`
    \\ `bm_det_run 8 s s_bwd` by (
         `¬((n2w n : word64) ≤₊ (s.REG 2w - s.REG 0w))` by fs [wordsTheory.WORD_NOT_LOWER_EQUAL]
         \\ step_bm_det ven_install_th \\ step_bm_det inst_cbz_nt_th
         \\ step_bm_det inst_mov12_th \\ step_bm_det inst_mov13_th
         \\ step_bm_det inst_sub9_th \\ step_bm_det inst_cmp91_th
         \\ step_bm_det inst_blo_bwd_th \\ step_bm_det inst_bwd_mov9_th
         \\ simp [bm_det_run_def, Abbr `s_bwd`, arm8Theory.arm8_state_component_equality,
                  arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                  FUN_EQ_THM, bm_cmp_carry_word] \\ rw [] \\ fs [el1_state_ok_def])
    \\ `el1_state_ok s_bwd` by (simp [Abbr `s_bwd`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ qspecl_then [`n`, `cb_begin`, `cb_end`, `bm_buf_end`, `s_bwd`, `s.REG 0w`, `s.REG 2w`, `n`, `s.MEM`, `bytes`]
         mp_tac bm_install_bwd_loop
    \\ impl_tac >- (simp [Abbr `s_bwd`, combinTheory.APPLY_UPDATE_THM] \\ decide_tac)
    \\ strip_tac
    \\ qabbrev_tac `s_fin = s' with <| PC := s.REG 30w; REG := s'.REG⦇0w ↦ s.REG 2w⦈; branch_hint := SOME BranchType_RET |>`
    \\ `bm_det_run 2 s' s_fin` by (
         step_bm_det inst_done_mov0_th \\ step_bm_det inst_done_ret_th
         \\ simp [bm_det_run_def, Abbr `s_fin`, arm8Theory.arm8_state_component_equality,
                  combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
    \\ qexists_tac `8 + (k + 2)` \\ qexists_tac `s_fin`
    \\ rpt conj_tac
    >- decide_tac
    >- (irule bm_det_run_add \\ qexists_tac `s_bwd` \\ simp []
        \\ irule bm_det_run_add \\ qexists_tac `s'` \\ simp [])
    \\ simp [bm_install_return_ok_def, Abbr `s_fin`, Abbr `s_bwd`, el1_state_ok_def, el1_bits_of_def,
             combinTheory.APPLY_UPDATE_THM]
    \\ fs [el1_state_ok_def, el1_bits_of_def]
    \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM])
  (* Forward copy path *)
  \\ qabbrev_tac `s_fwd = s with <|
       PC := 0x400200E8w;
       REG := s.REG⦇9w ↦ 0w; 12w ↦ 0x40000000w; 13w ↦ 0x40020000w⦈;
       PSTATE := s.PSTATE with <|
         C := T;
         N := word_msb ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w);
         V := (word_msb (s.REG 2w - s.REG 0w) ⇔ word_msb ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w) ≠ word_msb (s.REG 2w - s.REG 0w)) ∧
              (word_msb (s.REG 2w - s.REG 0w) ⇔ word_msb (¬(n2w n : word64)));
         Z := ((s.REG 2w - s.REG 0w) + ¬n2w n + 1w = 0w) |>;
       branch_hint := NONE |>`
  \\ `bm_det_run 8 s s_fwd` by (
       `(n2w n : word64) ≤₊ (s.REG 2w - s.REG 0w)` by fs [wordsTheory.WORD_NOT_LOWER]
       \\ step_bm_det ven_install_th \\ step_bm_det inst_cbz_nt_th
       \\ step_bm_det inst_mov12_th \\ step_bm_det inst_mov13_th
       \\ step_bm_det inst_sub9_th \\ step_bm_det inst_cmp91_th
       \\ step_bm_det inst_blo_fwd_th \\ step_bm_det inst_fwd_mov9_th
       \\ simp [bm_det_run_def, Abbr `s_fwd`, arm8Theory.arm8_state_component_equality,
                arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
                FUN_EQ_THM, bm_cmp_carry_word] \\ rw [] \\ fs [el1_state_ok_def])
  \\ `el1_state_ok s_fwd` by (simp [Abbr `s_fwd`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qspecl_then [`n`, `cb_begin`, `cb_end`, `bm_buf_end`, `s_fwd`, `s.REG 0w`, `s.REG 2w`, `n`, `0`, `s.MEM`, `bytes`]
       mp_tac bm_install_fwd_loop
  \\ impl_tac >- (simp [Abbr `s_fwd`, combinTheory.APPLY_UPDATE_THM] \\ decide_tac)
  \\ strip_tac
  \\ qabbrev_tac `s_fin = s' with <| PC := s.REG 30w; REG := s'.REG⦇0w ↦ s.REG 2w⦈; branch_hint := SOME BranchType_RET |>`
  \\ `bm_det_run 2 s' s_fin` by (
       step_bm_det inst_done_mov0_th \\ step_bm_det inst_done_ret_th
       \\ simp [bm_det_run_def, Abbr `s_fin`, arm8Theory.arm8_state_component_equality,
                combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] \\ rw [] \\ fs [])
  \\ qexists_tac `8 + (k + 2)` \\ qexists_tac `s_fin`
  \\ rpt conj_tac
  >- decide_tac
  >- (irule bm_det_run_add \\ qexists_tac `s_fwd` \\ simp []
      \\ irule bm_det_run_add \\ qexists_tac `s'` \\ simp [])
  \\ simp [bm_install_return_ok_def, Abbr `s_fin`, Abbr `s_fwd`, el1_state_ok_def, el1_bits_of_def,
           combinTheory.APPLY_UPDATE_THM]
  \\ fs [el1_state_ok_def, el1_bits_of_def]
  \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM]
QED

end;

(* ---- 7. Bare-Metal PL011 UART0 ffirecv64 & ffisend64 Proofs (Zero SVC #0) ---- *)

local
  val ven_recv_th       = prove_bm_step   "veneer" 28
  val recv_cmp_th       = prove_bm_step   "shim"   22
  val recv_blo_tk_th    = prove_bm_branch "shim"   23 0x4002008C
  val recv_blo_nt_th    = prove_bm_branch "shim"   23 0x40020060
  val recv_mov9_th      = prove_bm_step   "shim"   24
  val recv_mov10_th     = prove_bm_step   "shim"   25
  val recv_mov11_th     = prove_bm_step   "shim"   26
  val recv_uartfr_nosvc = prove_bm_nosvc  "shim"   27
  val recv_tbnz_tk_th   = prove_bm_branch "shim"   28 0x4002006C
  val recv_tbnz_nt_th   = prove_bm_branch "shim"   28 0x40020074
  val recv_uartdr_nosvc = prove_bm_nosvc  "shim"   29
  val recv_strb_th      = prove_bm_step   "shim"   30
  val recv_add11_th     = prove_bm_step   "shim"   31
  val recv_cmp11_th     = prove_bm_step   "shim"   32
  val recv_lblo_tk_th   = prove_bm_branch "shim"   33 0x4002006C
  val recv_lblo_nt_th   = prove_bm_branch "shim"   33 0x40020088
  val recv_strb0_th     = prove_bm_step   "shim"   34
  val recv_ret_th       = prove_bm_step   "shim"   35

  val ven_send_th       = prove_bm_step   "veneer" 32
  val send_cmp_th       = prove_bm_step   "shim"   36
  val send_blo_tk_th    = prove_bm_branch "shim"   37 0x400200C4
  val send_blo_nt_th    = prove_bm_branch "shim"   37 0x40020098
  val send_mov9_th      = prove_bm_step   "shim"   38
  val send_mov10_th     = prove_bm_step   "shim"   39
  val send_mov11_th     = prove_bm_step   "shim"   40
  val send_uartfr_nosvc = prove_bm_nosvc  "shim"   41
  val send_tbnz_tk_th   = prove_bm_branch "shim"   42 0x400200A4
  val send_tbnz_nt_th   = prove_bm_branch "shim"   42 0x400200AC
  val send_ldrb_th      = prove_bm_step   "shim"   43
  val send_uartdr_nosvc = prove_bm_nosvc  "shim"   44
  val send_add11_th     = prove_bm_step   "shim"   45
  val send_cmp11_th     = prove_bm_step   "shim"   46
  val send_lblo_tk_th   = prove_bm_branch "shim"   47 0x400200A4
  val send_lblo_nt_th   = prove_bm_branch "shim"   47 0x400200C0
  val send_strb0_th     = prove_bm_step   "shim"   48
  val send_ret_th       = prove_bm_step   "shim"   49
in

(* -- 7a. ffirecv64 short-buffer deterministic return -- *)
Theorem bm_ffirecv64_short_det[local]:
  ∀cb_begin cb_end bm_buf_end s bytes2.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFIRECV_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
    w2n (s.REG 3w) < 65 ⇒
    ∃s'. bm_det_run 4 s s' ∧ bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s'
Proof
  rpt strip_tac
  \\ imp_res_tac read_bytearray_mem_eq
  \\ `s.PC = 0x40000070w` by fs [BM_FFIRECV_VENEER_def]
  \\ qabbrev_tac `ps1 = s.PSTATE with <|
       C := (if w2n (s.REG 3w) + 18446744073709551550 + 1 < 18446744073709551616
             then w2n (s.REG 3w) + 18446744073709551550 + 1
             else (w2n (s.REG 3w) + 18446744073709551550 + 1) MOD 18446744073709551616) ≠
            w2n (s.REG 3w) + 18446744073709551550 + 1;
       N := word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw);
       V := (word_msb (s.REG 3w) ⇔ word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw) ≠ word_msb (s.REG 3w)) ∧
            (word_msb (s.REG 3w) ⇔ F);
       Z := (s.REG 3w = 65w) |>`
  \\ qabbrev_tac `s_tgt = s with <| PC := s.REG 30w; PSTATE := ps1; branch_hint := SOME BranchType_RET |>`
  \\ qexists_tac `s_tgt`
  \\ conj_tac
  >- (
    step_bm_det ven_recv_th
    \\ step_bm_det recv_cmp_th
    \\ step_bm_det recv_blo_tk_th
    \\ step_bm_det recv_ret_th
    \\ simp [bm_det_run_def, Abbr `s_tgt`, Abbr `ps1`, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, bm_cmp_carry_65]
    \\ fs [el1_state_ok_def])
  \\ simp [bm_ffi_return_ok_def, Abbr `s_tgt`, Abbr `ps1`, el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def]
QED

(* -- 7b. ffirecv64 loop body: 4 deterministic instructions after UARTDR read -- *)
Theorem bm_ffirecv64_post_byte_det[local]:
  ∀cb_begin cb_end bm_buf_end s p j b.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020078w ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧
    s.REG 11w = n2w j ∧ s.REG 12w = w2w b ∧
    1 ≤ j ∧ j ≤ 64 ∧
    (p + n2w j) ∈ bm_prog_addresses cb_end bm_buf_end ⇒
    ∃s'.
      bm_det_run 4 s s' ∧
      s'.PC = (if j < 64 then 0x4002006Cw else 0x40020088w) ∧
      s'.MEM = (p + n2w j =+ b) s.MEM ∧
      s'.REG 9w = p ∧ s'.REG 10w = PL011_UART_BASE ∧
      s'.REG 11w = n2w (j + 1) ∧
      s'.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ drule bm_regions_disjoint_slot \\ strip_tac
  \\ `(p + n2w j) ∉ bm_shim_code_region` by metis_tac []
  \\ Cases_on `j < 64`
  >- (
    `w2n (n2w (j + 1) : word64) < 65` by simp [dimword_64]
    \\ qexists_tac `s with <|
         MEM := (p + n2w j =+ b) s.MEM;
         PC := 0x4002006Cw;
         REG := s.REG⦇11w ↦ n2w (j + 1)⦈;
         PSTATE := s.PSTATE with <|
           C := F;
           N := word_msb (n2w (j + 1) + 0xFFFFFFFFFFFFFFBFw : word64);
           V := F;
           Z := (n2w (j + 1) = (65w:word64)) |>;
         branch_hint := SOME BranchType_JMP |>`
    \\ conj_tac
    >- (
      step_bm_det recv_strb_th
      \\ step_bm_det recv_add11_th
      \\ step_bm_det recv_cmp11_th
      \\ step_bm_det recv_lblo_tk_th
      \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
               arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
               FUN_EQ_THM, bm_cmp_carry_65, wordsTheory.word_add_n2w]
      \\ `¬word_msb (n2w (j + 1) : word64)` by
           (simp [wordsTheory.word_msb_n2w, bitTheory.BIT_def, bitTheory.BITS_THM2, dimword_64] \\ decide_tac)
      \\ simp [])
    \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM, bm_shim_loaded_update]
    \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
  \\ `j = 64` by decide_tac \\ rveq
  \\ qexists_tac `s with <|
       MEM := (p + 64w =+ b) s.MEM;
       PC := 0x40020088w;
       REG := s.REG⦇11w ↦ 65w⦈;
       PSTATE := s.PSTATE with <| C := T; N := F; V := F; Z := T |>;
       branch_hint := NONE |>`
  \\ conj_tac
  >- (
    step_bm_det recv_strb_th
    \\ step_bm_det recv_add11_th
    \\ step_bm_det recv_cmp11_th
    \\ step_bm_det recv_lblo_nt_th
    \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
             FUN_EQ_THM] \\ EVAL_TAC)
  \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM, bm_shim_loaded_update]
  \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC
QED

(* -- 7c. ffirecv64 epilogue (strb wzr, [x9]; ret) -- *)
Theorem bm_ffirecv64_epilogue_det[local]:
  ∀cb_begin cb_end bm_buf_end s p.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x40020088w ∧ s.REG 9w = p ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    p ∈ bm_prog_addresses cb_end bm_buf_end ⇒
    ∃s'.
      bm_det_run 2 s s' ∧
      s'.PC = s.REG 30w ∧
      s'.MEM = (p =+ 0w) s.MEM ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ drule bm_regions_disjoint_slot \\ strip_tac
  \\ `p ∉ bm_shim_code_region` by metis_tac []
  \\ qexists_tac `s with <| MEM := (p =+ 0w) s.MEM; PC := s.REG 30w; branch_hint := SOME BranchType_RET |>`
  \\ conj_tac
  >- (
    step_bm_det recv_strb0_th
    \\ step_bm_det recv_ret_th
    \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality])
  \\ simp [el1_state_ok_def, el1_bits_of_def, bm_shim_loaded_update]
  \\ fs [el1_state_ok_def]
QED

(* -- 7d. ffirecv64 loop universal safety (strong induction on remaining steps k) -- *)
Theorem bm_ffirecv64_loop_universal[local]:
  ∀k cb_begin cb_end bm_buf_end s p j inp out inp_f out_f ms_f.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x4002006Cw ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧ s.REG 11w = n2w j ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    1 ≤ j ∧ j ≤ 64 ∧
    (∀i. i < 65 ⇒ (p + n2w i) ∈ bm_prog_addresses cb_end bm_buf_end) ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    out_f = out ∨
    (∃k' s' bs inp_after.
       k' < k ∧ LENGTH bs = 65 - j ∧ inp = bs ++ inp_after ∧
       NRC uart_step_rel k' (inp_after, out, s') (inp_f, out_f, ms_f) ∧
       s'.PC = s.REG 30w ∧
       s'.MEM = (p =+ 0w) (asm_write_bytearray (p + n2w j) bs s.MEM) ∧
       (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
       bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
       el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
       s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1)
Proof
  completeInduct_on `k`
  \\ rpt strip_tac
  \\ Cases_on `k` >- (gvs [arithmeticTheory.NRC])
  \\ rename1 `NRC uart_step_rel (SUC k1) _ _`
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ rename1 `uart_step_rel (inp, out, s) (inp1, out1, s1)`
  \\ `is_uart_mmio_pc s.PC` by simp [is_uart_mmio_pc_def]
  \\ gvs [uart_step_rel_def]
  (* Two branches of UARTFR read at 0x4002006C: ready (x12=0x00, inp<>[]) or busy (x12=0x10) *)
  >- (
    (* Ready branch: x12 = 0x00, PC = 0x40020070 *)
    `el1_state_ok s1` by (simp [el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ Cases_on `k1` >- (gvs [arithmeticTheory.NRC])
    \\ rename1 `NRC uart_step_rel (SUC k2) _ _`
    \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
    \\ `NextStateARM8 s1 = SOME (s1 with <| PC := 0x40020074w; branch_hint := NONE |>) ∧
        ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
          mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] recv_tbnz_nt_th)
          \\ simp [combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
    \\ drule_all uart_step_arm8_det \\ strip_tac \\ fs [] \\ rveq
    \\ qabbrev_tac `s2 = s1 with <| PC := 0x40020074w; branch_hint := NONE |>`
    \\ Cases_on `k2` >- (gvs [arithmeticTheory.NRC])
    \\ rename1 `NRC uart_step_rel (SUC k3) _ _`
    \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
    \\ `is_uart_mmio_pc s2.PC` by simp [Abbr `s2`, is_uart_mmio_pc_def]
    \\ gvs [uart_step_rel_def, Abbr `s2`, combinTheory.APPLY_UPDATE_THM]
    \\ qabbrev_tac `s3 = s1 with <| REG := (12w =+ w2w b) s1.REG; PC := 0x40020078w; branch_hint := NONE |>`
    \\ `el1_state_ok s3` by (simp [Abbr `s3`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s3`, `p`, `j`, `b`] mp_tac bm_ffirecv64_post_byte_det
    \\ impl_tac >- simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM] \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
    \\ Cases_on `j < 64`
    >- (
      fs []
      \\ first_x_assum (qspec_then `k3 - 4` mp_tac)
      \\ impl_tac >- decide_tac
      \\ disch_then (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`, `j + 1`,
                                  `rest`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac)
      \\ impl_tac >- simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM]
      \\ strip_tac >- simp []
      \\ disj2_tac
      \\ qexists_tac `k'` \\ qexists_tac `s''` \\ qexists_tac `b :: bs` \\ qexists_tac `inp_after`
      \\ rpt conj_tac
      >- decide_tac
      >- simp []
      >- simp []
      >- simp []
      >- simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM]
      >- (simp [miscTheory.asm_write_bytearray_def]
          \\ `p + n2w j + 1w = p + n2w (j + 1)` by simp [bm_word_add_n2w_right]
          \\ pop_assum SUBST1_TAC
          \\ `asm_write_bytearray (p + n2w (j + 1)) bs ((p + n2w j =+ b) s.MEM) =
              (p + n2w j =+ b) (asm_write_bytearray (p + n2w (j + 1)) bs s.MEM)` by (
               simp [FUN_EQ_THM] \\ gen_tac
               \\ Cases_on `x = p + n2w j`
               >- (simp [combinTheory.APPLY_UPDATE_THM]
                   \\ `asm_write_bytearray (p + n2w (j + 1)) bs ((p + n2w j =+ b) s.MEM) (p + n2w j) =
                       ((p + n2w j =+ b) s.MEM) (p + n2w j)` by (
                        irule asm_write_bytearray_unchanged_lt \\ rpt strip_tac
                        \\ simp [bm_word_add_n2w_right]
                        \\ spose_not_then (mp_tac o Q.AP_TERM `λy:word64. y - p`)
                        \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`)
                        \\ simp [dimword_64] \\ decide_tac)
                   \\ simp [combinTheory.APPLY_UPDATE_THM])
               \\ simp [combinTheory.APPLY_UPDATE_THM]
               \\ irule asm_write_bytearray_pointwise \\ simp [combinTheory.APPLY_UPDATE_THM])
          \\ simp [Abbr `s3`])
      >- (rpt strip_tac \\ first_x_assum drule \\ simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM])
      \\ simp [Abbr `s3`, el1_bits_of_def])
    \\ `j = 64` by decide_tac \\ rveq \\ fs []
    \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`] mp_tac bm_ffirecv64_epilogue_det
    \\ impl_tac >- (simp [Abbr `s3`, combinTheory.APPLY_UPDATE_THM]
                    \\ first_x_assum (qspec_then `0` mp_tac) \\ simp [])
    \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
    \\ disj2_tac
    \\ qexists_tac `k3 - 4 - 2` \\ qexists_tac `s''` \\ qexists_tac `[b]` \\ qexists_tac `rest`
    \\ simp [miscTheory.asm_write_bytearray_def, Abbr `s3`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM])
  (* Busy branch: x12 = 0x10, PC = 0x40020070 -> tbnz taken -> PC = 0x4002006C *)
  \\ `el1_state_ok s1` by (simp [el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ Cases_on `k1` >- (gvs [arithmeticTheory.NRC])
  \\ rename1 `NRC uart_step_rel (SUC k2) _ _`
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ `NextStateARM8 s1 = SOME (s1 with <| PC := 0x4002006Cw; branch_hint := SOME BranchType_JMP |>) ∧
      ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
        mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] recv_tbnz_tk_th)
        \\ simp [combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  \\ drule_all uart_step_arm8_det \\ strip_tac \\ fs [] \\ rveq
  \\ qabbrev_tac `s2 = s1 with <| PC := 0x4002006Cw; branch_hint := SOME BranchType_JMP |>`
  \\ `el1_state_ok s2` by (simp [Abbr `s2`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ first_x_assum (qspec_then `k2` mp_tac)
  \\ impl_tac >- decide_tac
  \\ disch_then (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s2`, `p`, `j`,
                              `inp`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac)
  \\ impl_tac >- simp [Abbr `s2`, combinTheory.APPLY_UPDATE_THM]
  \\ strip_tac >- simp []
  \\ disj2_tac
  \\ qexists_tac `k'` \\ qexists_tac `s'` \\ qexists_tac `bs` \\ qexists_tac `inp_after`
  \\ simp [Abbr `s2`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM]
QED

(* -- 7e. ffirecv64 entry deterministic 6 steps -- *)
Theorem bm_ffirecv64_entry_det[local]:
  ∀cb_begin cb_end bm_buf_end s.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFIRECV_VENEER ∧
    65 ≤ w2n (s.REG 3w) ⇒
    ∃s1.
      bm_det_run 6 s s1 ∧
      s1.PC = 0x4002006Cw ∧
      s1.MEM = s.MEM ∧
      s1.REG 9w = s.REG 2w ∧ s1.REG 10w = PL011_UART_BASE ∧ s1.REG 11w = 1w ∧
      s1.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s1.REG r = s.REG r) ∧
      el1_state_ok s1 ∧ el1_bits_of s1 = el1_bits_of s ∧
      s1.SCTLR_EL1 = s.SCTLR_EL1 ∧ s1.TCR_EL1 = s.TCR_EL1 ∧ s1.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ `s.PC = 0x40000070w` by fs [BM_FFIRECV_VENEER_def]
  \\ qabbrev_tac `ps1 = s.PSTATE with <|
       C := T;
       N := word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw);
       V := (word_msb (s.REG 3w) ⇔ word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw) ≠ word_msb (s.REG 3w)) ∧
            (word_msb (s.REG 3w) ⇔ F);
       Z := (s.REG 3w = 65w) |>`
  \\ qexists_tac `s with <|
       PC := 0x4002006Cw;
       REG := s.REG⦇9w ↦ s.REG 2w; 10w ↦ 0x09000000w; 11w ↦ 1w⦈;
       PSTATE := ps1;
       branch_hint := NONE |>`
  \\ conj_tac
  >- (
    step_bm_det ven_recv_th
    \\ step_bm_det recv_cmp_th
    \\ step_bm_det recv_blo_nt_th
    \\ step_bm_det recv_mov9_th
    \\ step_bm_det recv_mov10_th
    \\ step_bm_det recv_mov11_th
    \\ simp [bm_det_run_def, Abbr `ps1`, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
             FUN_EQ_THM, bm_cmp_carry_65]
    \\ rw [] \\ fs [el1_state_ok_def])
  \\ simp [PL011_UART_BASE_def, el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC
QED

Theorem bm_ffirecv64_universal:
  ∀cb_begin cb_end bm_buf_end k s inp out inp_f out_f ms_f bytes2.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFIRECV_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    out_f = out ∨
    (w2n (s.REG 3w) < 65 ∧
     ∃k' s'. k' < k ∧ NRC uart_step_rel k' (inp, out, s') (inp_f, out_f, ms_f) ∧
             bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s') ∨
    (65 ≤ w2n (s.REG 3w) ∧
     ∃k' s' frame inp_after.
       k' < k ∧ LENGTH frame = 64 ∧ inp = frame ++ inp_after ∧
       NRC uart_step_rel k' (inp_after, out, s') (inp_f, out_f, ms_f) ∧
       bm_ffi_return_ok cb_begin cb_end bm_buf_end (0w :: frame ++ DROP 65 bytes2) s s')
Proof
  rpt strip_tac
  \\ Cases_on `w2n (s.REG 3w) < 65`
  >- (
    drule_all bm_ffirecv64_short_det \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
    \\ disj2_tac \\ disj1_tac \\ qexists_tac `k - 4` \\ qexists_tac `s'` \\ simp [])
  \\ `65 ≤ w2n (s.REG 3w)` by decide_tac
  \\ imp_res_tac read_bytearray_mem_eq
  \\ drule_all bm_ffirecv64_entry_det \\ strip_tac
  \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
  \\ qspecl_then [`k - 6`, `cb_begin`, `cb_end`, `bm_buf_end`, `s1`, `s.REG 2w`, `1`,
                  `inp`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac bm_ffirecv64_loop_universal
  \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum irule \\ decide_tac)
  \\ strip_tac >- simp []
  \\ disj2_tac \\ disj2_tac \\ simp []
  \\ qexists_tac `k'` \\ qexists_tac `s'` \\ qexists_tac `bs` \\ qexists_tac `inp_after`
  \\ rpt conj_tac \\ TRY decide_tac \\ TRY (first_assum ACCEPT_TAC)
  \\ simp [bm_ffi_return_ok_def]
  \\ `s'.MEM = asm_write_bytearray (s.REG 2w) (0w :: bs ++ DROP 65 bytes2) s.MEM` by (
       simp [] \\ irule (GSYM asm_write_bytearray_drop_np1) \\ simp []
       \\ qexists_tac `bm_prog_addresses cb_end bm_buf_end` \\ simp [])
  \\ simp []
  \\ conj_tac
  >- (rpt strip_tac \\ irule asm_write_bytearray_unchanged_lt \\ simp [])
  \\ rpt strip_tac \\ irule asm_write_bytearray_read_el \\ simp [dimword_64]
  \\ assume_tac (Q.ISPEC `(s:arm8_state).REG 3w` wordsTheory.w2n_lt) \\ fs [dimword_64]
QED

(* -- 7f. ffirecv64 constructive liveness for any 64B frame -- *)
Theorem bm_ffirecv64_loop_exists[local]:
  ∀n cb_begin cb_end bm_buf_end s p j bs.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x4002006Cw ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧ s.REG 11w = n2w j ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    1 ≤ j ∧ j ≤ 64 ∧ n = 65 - j ∧ LENGTH bs = n ∧
    (∀i. i < 65 ⇒ (p + n2w i) ∈ bm_prog_addresses cb_end bm_buf_end) ⇒
    ∃s'.
      (∀rest out. RTC uart_step_rel (bs ++ rest, out, s) (rest, out, s')) ∧
      s'.PC = s.REG 30w ∧
      s'.MEM = (p =+ 0w) (asm_write_bytearray (p + n2w j) bs s.MEM) ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  Induct_on `n` >- simp []
  \\ rpt strip_tac
  \\ Cases_on `bs` \\ fs []
  \\ qabbrev_tac `s1 = s with <| REG := (12w =+ 0x00w) s.REG; PC := 0x40020070w |>`
  \\ `¬is_svc0_at s` by (irule recv_uartfr_nosvc \\ simp [] \\ metis_tac [])
  \\ `∀rest out. uart_step_rel (h :: (t ++ rest), out, s) (h :: (t ++ rest), out, s1)` by (
       rpt gen_tac \\ simp [uart_step_rel_def, Abbr `s1`] \\ disj2_tac \\ disj2_tac \\ disj1_tac \\ simp [])
  \\ `el1_state_ok s1` by (simp [Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `s2 = s1 with <| PC := 0x40020074w; branch_hint := NONE |>`
  \\ `NextStateARM8 s1 = SOME s2 ∧ ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
       simp [Abbr `s2`] \\ mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] recv_tbnz_nt_th)
       \\ simp [Abbr `s1`, combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  \\ `∀rest out. uart_step_rel (h :: (t ++ rest), out, s1) (h :: (t ++ rest), out, s2)` by
       (drule_all uart_step_arm8_det \\ simp [])
  \\ qabbrev_tac `s3 = s2 with <| REG := (12w =+ w2w h) s2.REG; PC := 0x40020078w |>`
  \\ `¬is_svc0_at s2` by (irule recv_uartdr_nosvc \\ simp [Abbr `s2`, Abbr `s1`] \\ metis_tac [])
  \\ `∀rest out. uart_step_rel (h :: (t ++ rest), out, s2) (t ++ rest, out, s3)` by (
       rpt gen_tac \\ simp [uart_step_rel_def, Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
       \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ disj1_tac \\ simp []
       \\ qexists_tac `h` \\ qexists_tac `t ++ rest` \\ simp [])
  \\ `el1_state_ok s3` by (simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s3`, `p`, `j`, `h`] mp_tac bm_ffirecv64_post_byte_det
  \\ impl_tac >- simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM] \\ strip_tac
  \\ Cases_on `j < 64`
  >- (
    fs []
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`, `j + 1`, `t`] mp_tac)
    \\ impl_tac >- simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
    \\ strip_tac
    \\ qexists_tac `s''`
    \\ rpt conj_tac
    >- (rpt gen_tac
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(h :: (t ++ rest), out, s1)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(h :: (t ++ rest), out, s2)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(t ++ rest, out, s3)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(t ++ rest, out, s')`
        \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `4` \\ simp [])
        \\ simp [])
    >- simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
    >- (simp [miscTheory.asm_write_bytearray_def]
        \\ `p + n2w j + 1w = p + n2w (j + 1)` by simp [bm_word_add_n2w_right]
        \\ pop_assum SUBST1_TAC
        \\ `asm_write_bytearray (p + n2w (j + 1)) t ((p + n2w j =+ h) s.MEM) =
            (p + n2w j =+ h) (asm_write_bytearray (p + n2w (j + 1)) t s.MEM)` by (
             simp [FUN_EQ_THM] \\ gen_tac
             \\ Cases_on `x = p + n2w j`
             >- (simp [combinTheory.APPLY_UPDATE_THM]
                 \\ `asm_write_bytearray (p + n2w (j + 1)) t ((p + n2w j =+ h) s.MEM) (p + n2w j) =
                     ((p + n2w j =+ h) s.MEM) (p + n2w j)` by (
                      irule asm_write_bytearray_unchanged_lt \\ rpt strip_tac
                      \\ simp [bm_word_add_n2w_right]
                      \\ spose_not_then (mp_tac o Q.AP_TERM `λy:word64. y - p`)
                      \\ simp [] \\ disch_then (mp_tac o Q.AP_TERM `w2n`)
                      \\ simp [dimword_64] \\ decide_tac)
                 \\ simp [combinTheory.APPLY_UPDATE_THM])
             \\ simp [combinTheory.APPLY_UPDATE_THM]
             \\ irule asm_write_bytearray_pointwise \\ simp [combinTheory.APPLY_UPDATE_THM])
        \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`])
    >- (rpt strip_tac \\ first_x_assum drule \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM])
    \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_bits_of_def])
  \\ `j = 64 ∧ t = []` by (Cases_on `t` \\ fs []) \\ rveq \\ fs []
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`] mp_tac bm_ffirecv64_epilogue_det
  \\ impl_tac >- (simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
                  \\ first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ strip_tac
  \\ qexists_tac `s''`
  \\ rpt conj_tac
  >- (rpt gen_tac
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(h :: rest, out, s1)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(h :: rest, out, s2)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(rest, out, s3)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(rest, out, s')`
      \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `4` \\ simp [])
      \\ irule bm_det_run_imp_rtc \\ qexists_tac `2` \\ simp [])
  >- simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
  >- simp [miscTheory.asm_write_bytearray_def, Abbr `s3`, Abbr `s2`, Abbr `s1`]
  >- (rpt strip_tac \\ first_x_assum drule \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM])
  \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_bits_of_def]
QED

Theorem bm_ffirecv64_exists:
  ∀cb_begin cb_end bm_buf_end s bytes2.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFIRECV_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ⇒
    (w2n (s.REG 3w) < 65 ⇒
       ∃s'. (∀inp out. RTC uart_step_rel (inp, out, s) (inp, out, s')) ∧
            bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s') ∧
    (∀f. 65 ≤ w2n (s.REG 3w) ∧ LENGTH f = 64 ⇒
       ∃s'. (∀rest out. RTC uart_step_rel (f ++ rest, out, s) (rest, out, s')) ∧
            bm_ffi_return_ok cb_begin cb_end bm_buf_end (0w :: f ++ DROP 65 bytes2) s s')
Proof
  rpt strip_tac
  >- (drule_all bm_ffirecv64_short_det \\ strip_tac
      \\ qexists_tac `s'` \\ simp [] \\ metis_tac [bm_det_run_imp_rtc])
  \\ imp_res_tac read_bytearray_mem_eq
  \\ drule_all bm_ffirecv64_entry_det \\ strip_tac
  \\ qspecl_then [`64`, `cb_begin`, `cb_end`, `bm_buf_end`, `s1`, `s.REG 2w`, `1`, `f`]
       mp_tac bm_ffirecv64_loop_exists
  \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum irule \\ decide_tac)
  \\ strip_tac
  \\ qexists_tac `s'`
  \\ conj_tac
  >- (rpt gen_tac \\ irule relationTheory.RTC_RTC \\ qexists_tac `(f ++ rest, out, s1)`
      \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `6` \\ simp [])
      \\ simp [])
  \\ simp [bm_ffi_return_ok_def]
  \\ `s'.MEM = asm_write_bytearray (s.REG 2w) (0w :: f ++ DROP 65 bytes2) s.MEM` by (
       simp [] \\ irule (GSYM asm_write_bytearray_drop_np1) \\ simp []
       \\ qexists_tac `bm_prog_addresses cb_end bm_buf_end` \\ simp [])
  \\ simp []
  \\ conj_tac
  >- (rpt strip_tac \\ irule asm_write_bytearray_unchanged_lt \\ simp [])
  \\ rpt strip_tac \\ irule asm_write_bytearray_read_el \\ simp [dimword_64]
  \\ assume_tac (Q.ISPEC `(s:arm8_state).REG 3w` wordsTheory.w2n_lt) \\ fs [dimword_64]
QED

(* -- 7g. ffisend64 short-buffer, entry, post-byte, epilogue, universal & liveness -- *)
Theorem bm_ffisend64_short_det[local]:
  ∀cb_begin cb_end bm_buf_end s bytes2.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFISEND_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
    w2n (s.REG 3w) < 65 ⇒
    ∃s'. bm_det_run 4 s s' ∧ bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s'
Proof
  rpt strip_tac
  \\ imp_res_tac read_bytearray_mem_eq
  \\ `s.PC = 0x40000080w` by fs [BM_FFISEND_VENEER_def]
  \\ qabbrev_tac `ps1 = s.PSTATE with <|
       C := (if w2n (s.REG 3w) + 18446744073709551550 + 1 < 18446744073709551616
             then w2n (s.REG 3w) + 18446744073709551550 + 1
             else (w2n (s.REG 3w) + 18446744073709551550 + 1) MOD 18446744073709551616) ≠
            w2n (s.REG 3w) + 18446744073709551550 + 1;
       N := word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw);
       V := (word_msb (s.REG 3w) ⇔ word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw) ≠ word_msb (s.REG 3w)) ∧
            (word_msb (s.REG 3w) ⇔ F);
       Z := (s.REG 3w = 65w) |>`
  \\ qabbrev_tac `s_tgt = s with <| PC := s.REG 30w; PSTATE := ps1; branch_hint := SOME BranchType_RET |>`
  \\ qexists_tac `s_tgt`
  \\ conj_tac
  >- (
    step_bm_det ven_send_th
    \\ step_bm_det send_cmp_th
    \\ step_bm_det send_blo_tk_th
    \\ step_bm_det send_ret_th
    \\ simp [bm_det_run_def, Abbr `s_tgt`, Abbr `ps1`, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, bm_cmp_carry_65]
    \\ fs [el1_state_ok_def])
  \\ simp [bm_ffi_return_ok_def, Abbr `s_tgt`, Abbr `ps1`, el1_state_ok_def, el1_bits_of_def]
  \\ fs [el1_state_ok_def]
QED

Theorem bm_ffisend64_entry_det[local]:
  ∀cb_begin cb_end bm_buf_end s.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFISEND_VENEER ∧
    65 ≤ w2n (s.REG 3w) ⇒
    ∃s1.
      bm_det_run 6 s s1 ∧
      s1.PC = 0x400200A4w ∧
      s1.MEM = s.MEM ∧
      s1.REG 9w = s.REG 2w ∧ s1.REG 10w = PL011_UART_BASE ∧ s1.REG 11w = 1w ∧
      s1.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s1.REG r = s.REG r) ∧
      el1_state_ok s1 ∧ el1_bits_of s1 = el1_bits_of s ∧
      s1.SCTLR_EL1 = s.SCTLR_EL1 ∧ s1.TCR_EL1 = s.TCR_EL1 ∧ s1.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ `s.PC = 0x40000080w` by fs [BM_FFISEND_VENEER_def]
  \\ qabbrev_tac `ps1 = s.PSTATE with <|
       C := T;
       N := word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw);
       V := (word_msb (s.REG 3w) ⇔ word_msb (s.REG 3w + 0xFFFFFFFFFFFFFFBFw) ≠ word_msb (s.REG 3w)) ∧
            (word_msb (s.REG 3w) ⇔ F);
       Z := (s.REG 3w = 65w) |>`
  \\ qexists_tac `s with <|
       PC := 0x400200A4w;
       REG := s.REG⦇9w ↦ s.REG 2w; 10w ↦ 0x09000000w; 11w ↦ 1w⦈;
       PSTATE := ps1;
       branch_hint := NONE |>`
  \\ conj_tac
  >- (
    step_bm_det ven_send_th
    \\ step_bm_det send_cmp_th
    \\ step_bm_det send_blo_nt_th
    \\ step_bm_det send_mov9_th
    \\ step_bm_det send_mov10_th
    \\ step_bm_det send_mov11_th
    \\ simp [bm_det_run_def, Abbr `ps1`, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
             FUN_EQ_THM, bm_cmp_carry_65]
    \\ rw [] \\ fs [el1_state_ok_def])
  \\ simp [PL011_UART_BASE_def, el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC
QED

Theorem bm_ffisend64_post_byte_det[local]:
  ∀cb_begin cb_end bm_buf_end s p j.
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200B4w ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧ s.REG 11w = n2w j ∧
    1 ≤ j ∧ j ≤ 64 ⇒
    ∃s'.
      bm_det_run 3 s s' ∧
      s'.PC = (if j < 64 then 0x400200A4w else 0x400200C0w) ∧
      s'.MEM = s.MEM ∧
      s'.REG 9w = p ∧ s'.REG 10w = PL011_UART_BASE ∧
      s'.REG 11w = n2w (j + 1) ∧
      s'.REG 30w = s.REG 30w ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ Cases_on `j < 64`
  >- (
    `w2n (n2w (j + 1) : word64) < 65` by simp [dimword_64]
    \\ qexists_tac `s with <|
         PC := 0x400200A4w;
         REG := s.REG⦇11w ↦ n2w (j + 1)⦈;
         PSTATE := s.PSTATE with <|
           C := F;
           N := word_msb (n2w (j + 1) + 0xFFFFFFFFFFFFFFBFw : word64);
           V := F;
           Z := (n2w (j + 1) = (65w:word64)) |>;
         branch_hint := SOME BranchType_JMP |>`
    \\ conj_tac
    >- (
      step_bm_det send_add11_th
      \\ step_bm_det send_cmp11_th
      \\ step_bm_det send_lblo_tk_th
      \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
               arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
               FUN_EQ_THM, bm_cmp_carry_65, wordsTheory.word_add_n2w]
      \\ `¬word_msb (n2w (j + 1) : word64)` by
           (simp [wordsTheory.word_msb_n2w, bitTheory.BIT_def, bitTheory.BITS_THM2, dimword_64] \\ decide_tac)
      \\ simp [])
    \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC)
  \\ `j = 64` by decide_tac \\ rveq
  \\ qexists_tac `s with <|
       PC := 0x400200C0w;
       REG := s.REG⦇11w ↦ 65w⦈;
       PSTATE := s.PSTATE with <| C := T; N := F; V := F; Z := T |>;
       branch_hint := NONE |>`
  \\ conj_tac
  >- (
    step_bm_det send_add11_th
    \\ step_bm_det send_cmp11_th
    \\ step_bm_det send_lblo_nt_th
    \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality,
             arm8Theory.ProcState_component_equality, combinTheory.APPLY_UPDATE_THM,
             FUN_EQ_THM] \\ EVAL_TAC)
  \\ simp [el1_state_ok_def, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ fs [el1_state_ok_def] \\ CONJ_TAC >- (rpt strip_tac \\ rveq \\ simp []) \\ EVAL_TAC
QED

Theorem bm_ffisend64_epilogue_det[local]:
  ∀cb_begin cb_end bm_buf_end s p.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200C0w ∧ s.REG 9w = p ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    p ∈ bm_prog_addresses cb_end bm_buf_end ⇒
    ∃s'.
      bm_det_run 2 s s' ∧
      s'.PC = s.REG 30w ∧
      s'.MEM = (p =+ 0w) s.MEM ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  rpt strip_tac
  \\ drule bm_regions_disjoint_slot \\ strip_tac
  \\ `p ∉ bm_shim_code_region` by metis_tac []
  \\ qexists_tac `s with <| MEM := (p =+ 0w) s.MEM; PC := s.REG 30w; branch_hint := SOME BranchType_RET |>`
  \\ conj_tac
  >- (
    step_bm_det send_strb0_th
    \\ step_bm_det send_ret_th
    \\ simp [bm_det_run_def, arm8Theory.arm8_state_component_equality])
  \\ simp [el1_state_ok_def, el1_bits_of_def, bm_shim_loaded_update]
  \\ fs [el1_state_ok_def]
QED

Theorem bm_ffisend64_loop_universal[local]:
  ∀k cb_begin cb_end bm_buf_end s p j inp out inp_f out_f ms_f.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200A4w ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧ s.REG 11w = n2w j ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    1 ≤ j ∧ j ≤ 64 ∧
    p ∈ bm_prog_addresses cb_end bm_buf_end ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    (∃chunk. chunk ≼ GENLIST (λi. s.MEM (p + n2w (j + i))) (65 - j) ∧ out_f = out ++ chunk) ∨
    (∃k' s'.
       k' < k ∧
       NRC uart_step_rel k' (inp, out ++ GENLIST (λi. s.MEM (p + n2w (j + i))) (65 - j), s') (inp_f, out_f, ms_f) ∧
       s'.PC = s.REG 30w ∧
       s'.MEM = (p =+ 0w) s.MEM ∧
       (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
       bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
       el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
       s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1)
Proof
  completeInduct_on `k`
  \\ rpt strip_tac
  \\ Cases_on `k` >- (gvs [arithmeticTheory.NRC] \\ disj1_tac \\ qexists_tac `[]` \\ simp [])
  \\ rename1 `NRC uart_step_rel (SUC k1) _ _`
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ rename1 `uart_step_rel (inp, out, s) (inp1, out1, s1)`
  \\ `is_uart_mmio_pc s.PC` by simp [is_uart_mmio_pc_def]
  \\ gvs [uart_step_rel_def]
  >- (
    (* Ready branch: x12 = 0x00 *)
    `el1_state_ok s1` by (simp [el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ Cases_on `k1` >- (gvs [arithmeticTheory.NRC] \\ disj1_tac \\ qexists_tac `[]` \\ simp [])
    \\ rename1 `NRC uart_step_rel (SUC k2) _ _`
    \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
    \\ `NextStateARM8 s1 = SOME (s1 with <| PC := 0x400200ACw; branch_hint := NONE |>) ∧
        ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
          mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] send_tbnz_nt_th)
          \\ simp [combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
    \\ drule_all uart_step_arm8_det \\ strip_tac \\ fs [] \\ rveq
    \\ qabbrev_tac `s2 = s1 with <| PC := 0x400200ACw; branch_hint := NONE |>`
    \\ `el1_state_ok s2` by (simp [Abbr `s2`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ Cases_on `k2` >- (gvs [arithmeticTheory.NRC] \\ disj1_tac \\ qexists_tac `[]` \\ simp [])
    \\ rename1 `NRC uart_step_rel (SUC k3) _ _`
    \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
    \\ `NextStateARM8 s2 = SOME (s2 with <| PC := 0x400200B0w;
                                            REG := (12w =+ w2w (s.MEM (p + n2w j))) s2.REG;
                                            branch_hint := NONE |>) ∧
        ¬is_svc0_at s2 ∧ ¬is_uart_mmio_pc s2.PC` by (
          mp_tac (Thm.INST [``s:arm8_state`` |-> ``s2:arm8_state``] send_ldrb_th)
          \\ simp [Abbr `s2`, combinTheory.APPLY_UPDATE_THM, bm_extend_uxtx_0, bm_w2w_32_64])
    \\ drule_all uart_step_arm8_det \\ strip_tac \\ fs [] \\ rveq
    \\ qabbrev_tac `s3 = s2 with <| PC := 0x400200B0w;
                                    REG := (12w =+ w2w (s.MEM (p + n2w j))) s2.REG;
                                    branch_hint := NONE |>`
    \\ Cases_on `k3` >- (gvs [arithmeticTheory.NRC] \\ disj1_tac \\ qexists_tac `[]` \\ simp [])
    \\ rename1 `NRC uart_step_rel (SUC k4) _ _`
    \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
    \\ `is_uart_mmio_pc s3.PC` by simp [Abbr `s3`, is_uart_mmio_pc_def]
    \\ gvs [uart_step_rel_def, Abbr `s3`, Abbr `s2`, combinTheory.APPLY_UPDATE_THM, bm_w2w_byte_extract]
    \\ qabbrev_tac `s4 = s1 with <| PC := 0x400200B4w;
                                    REG := (12w =+ w2w (s.MEM (p + n2w j))) s1.REG;
                                    branch_hint := NONE |>`
    \\ `el1_state_ok s4` by (simp [Abbr `s4`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
    \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s4`, `p`, `j`] mp_tac bm_ffisend64_post_byte_det
    \\ impl_tac >- simp [Abbr `s4`, combinTheory.APPLY_UPDATE_THM] \\ strip_tac
    \\ `GENLIST (λi. s.MEM (p + n2w (j + i))) (65 - j) =
        s.MEM (p + n2w j) :: GENLIST (λi. s.MEM (p + n2w (j + 1 + i))) (65 - (j + 1))` by (
         `65 - j = SUC (65 - (j + 1))` by decide_tac
         \\ pop_assum SUBST1_TAC
         \\ simp [listTheory.GENLIST_CONS, combinTheory.o_DEF]
         \\ AP_TERM_TAC \\ irule listTheory.GENLIST_CONG \\ rpt strip_tac
         \\ `j + SUC x = j + 1 + x` by decide_tac \\ simp [])
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac
    >- (disj1_tac \\ qexists_tac `[s.MEM (p + n2w j)]` \\ simp [])
    \\ Cases_on `j < 64`
    >- (
      fs []
      \\ first_x_assum (qspec_then `k4 - 3` mp_tac)
      \\ impl_tac >- decide_tac
      \\ disch_then (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`, `j + 1`,
                                  `inp`, `out ++ [s.MEM (p + n2w j)]`, `inp_f`, `out_f`, `ms_f`] mp_tac)
      \\ impl_tac >- simp [Abbr `s4`, combinTheory.APPLY_UPDATE_THM]
      \\ strip_tac
      >- (disj1_tac \\ qexists_tac `s.MEM (p + n2w j) :: chunk` \\ simp [])
      \\ disj2_tac \\ qexists_tac `k'` \\ qexists_tac `s''`
      \\ simp [Abbr `s4`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
      \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM])
    \\ `j = 64` by decide_tac \\ rveq \\ fs []
    \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`] mp_tac bm_ffisend64_epilogue_det
    \\ impl_tac >- simp [Abbr `s4`, combinTheory.APPLY_UPDATE_THM] \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac
    >- (disj1_tac \\ qexists_tac `[s.MEM (p + 64w)]` \\ simp [])
    \\ disj2_tac \\ qexists_tac `k4 - 3 - 2` \\ qexists_tac `s''`
    \\ simp [Abbr `s4`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM])
  (* Busy branch: x12 = 0x20 -> tbnz taken -> PC = 0x400200A4 *)
  \\ `el1_state_ok s1` by (simp [el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ Cases_on `k1` >- (gvs [arithmeticTheory.NRC] \\ disj1_tac \\ qexists_tac `[]` \\ simp [])
  \\ rename1 `NRC uart_step_rel (SUC k2) _ _`
  \\ gvs [arithmeticTheory.NRC, pairTheory.EXISTS_PROD]
  \\ `NextStateARM8 s1 = SOME (s1 with <| PC := 0x400200A4w; branch_hint := SOME BranchType_JMP |>) ∧
      ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
        mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] send_tbnz_tk_th)
        \\ simp [combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  \\ drule_all uart_step_arm8_det \\ strip_tac \\ fs [] \\ rveq
  \\ qabbrev_tac `s2 = s1 with <| PC := 0x400200A4w; branch_hint := SOME BranchType_JMP |>`
  \\ `el1_state_ok s2` by (simp [Abbr `s2`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ first_x_assum (qspec_then `k2` mp_tac)
  \\ impl_tac >- decide_tac
  \\ disch_then (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s2`, `p`, `j`,
                              `inp`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac)
  \\ impl_tac >- simp [Abbr `s2`, combinTheory.APPLY_UPDATE_THM]
  \\ strip_tac
  >- (disj1_tac \\ qexists_tac `chunk` \\ simp [Abbr `s2`])
  \\ disj2_tac \\ qexists_tac `k'` \\ qexists_tac `s'`
  \\ simp [Abbr `s2`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM]
QED

Theorem bm_ffisend64_universal:
  ∀cb_begin cb_end bm_buf_end k s inp out inp_f out_f ms_f bytes2.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFISEND_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
    NRC uart_step_rel k (inp, out, s) (inp_f, out_f, ms_f) ⇒
    (w2n (s.REG 3w) < 65 ∧
     (out_f = out ∨
      ∃k' s'. k' < k ∧ NRC uart_step_rel k' (inp, out, s') (inp_f, out_f, ms_f) ∧
              bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s')) ∨
    (65 ≤ w2n (s.REG 3w) ∧
     ((∃chunk. chunk ≼ TAKE 64 (DROP 1 bytes2) ∧ out_f = out ++ chunk) ∨
      ∃k' s'. k' < k ∧
              NRC uart_step_rel k' (inp, out ++ TAKE 64 (DROP 1 bytes2), s') (inp_f, out_f, ms_f) ∧
              bm_ffi_return_ok cb_begin cb_end bm_buf_end (0w :: DROP 1 bytes2) s s'))
Proof
  rpt strip_tac
  \\ Cases_on `w2n (s.REG 3w) < 65`
  >- (
    disj1_tac \\ simp []
    \\ drule_all bm_ffisend64_short_det \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
    \\ disj2_tac \\ qexists_tac `k - 4` \\ qexists_tac `s'` \\ simp [])
  \\ disj2_tac \\ `65 ≤ w2n (s.REG 3w)` by decide_tac \\ simp []
  \\ imp_res_tac read_bytearray_mem_eq
  \\ `s.REG 2w ∈ bm_prog_addresses cb_end bm_buf_end` by
       (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ drule_all bm_ffisend64_entry_det \\ strip_tac
  \\ drule_all bm_det_run_peel_nrc \\ strip_tac
  >- (disj1_tac \\ qexists_tac `[]` \\ simp [])
  \\ `GENLIST (λi. s.MEM (s.REG 2w + n2w (1 + i))) 64 = TAKE 64 (DROP 1 bytes2)` by (
       irule listTheory.LIST_EQ \\ simp [] \\ rpt strip_tac
       \\ simp [rich_listTheory.EL_TAKE, rich_listTheory.EL_DROP]
       \\ `1 + x = x + 1` by decide_tac
       \\ qpat_x_assum `∀i. i < _ ⇒ s.MEM _ = _` (qspec_then `x + 1` mp_tac) \\ simp [])
  \\ qspecl_then [`k - 6`, `cb_begin`, `cb_end`, `bm_buf_end`, `s1`, `s.REG 2w`, `1`,
                  `inp`, `out`, `inp_f`, `out_f`, `ms_f`] mp_tac bm_ffisend64_loop_universal
  \\ impl_tac >- simp []
  \\ simp [] \\ strip_tac
  >- (disj1_tac \\ qexists_tac `chunk` \\ simp [])
  \\ disj2_tac \\ qexists_tac `k'` \\ qexists_tac `s'`
  \\ rpt conj_tac \\ TRY decide_tac \\ TRY (first_assum ACCEPT_TAC)
  \\ simp [bm_ffi_return_ok_def]
  \\ `s'.MEM = asm_write_bytearray (s.REG 2w) (0w :: DROP 1 bytes2) s.MEM` by (
       simp [] \\ irule (GSYM asm_write_bytearray_drop1) \\ simp []
       \\ qexists_tac `bm_prog_addresses cb_end bm_buf_end` \\ simp [])
  \\ simp []
  \\ conj_tac
  >- (rpt strip_tac \\ irule asm_write_bytearray_unchanged_lt \\ simp [])
  \\ rpt strip_tac \\ irule asm_write_bytearray_read_el \\ simp [dimword_64]
  \\ assume_tac (Q.ISPEC `(s:arm8_state).REG 3w` wordsTheory.w2n_lt) \\ fs [dimword_64]
QED

Theorem bm_ffisend64_loop_exists[local]:
  ∀n cb_begin cb_end bm_buf_end s p j.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = 0x400200A4w ∧
    s.REG 9w = p ∧ s.REG 10w = PL011_UART_BASE ∧ s.REG 11w = n2w j ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    1 ≤ j ∧ j ≤ 64 ∧ n = 65 - j ∧
    p ∈ bm_prog_addresses cb_end bm_buf_end ⇒
    ∃s'.
      (∀inp out. RTC uart_step_rel (inp, out, s) (inp, out ++ GENLIST (λi. s.MEM (p + n2w (j + i))) n, s')) ∧
      s'.PC = s.REG 30w ∧
      s'.MEM = (p =+ 0w) s.MEM ∧
      (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
      el1_state_ok s' ∧ el1_bits_of s' = el1_bits_of s ∧
      s'.SCTLR_EL1 = s.SCTLR_EL1 ∧ s'.TCR_EL1 = s.TCR_EL1 ∧ s'.SP_EL1 = s.SP_EL1
Proof
  Induct_on `n` >- simp []
  \\ rpt strip_tac
  \\ qabbrev_tac `s1 = s with <| REG := (12w =+ 0x00w) s.REG; PC := 0x400200A8w |>`
  \\ `¬is_svc0_at s` by (irule send_uartfr_nosvc \\ simp [] \\ metis_tac [])
  \\ `∀inp out. uart_step_rel (inp, out, s) (inp, out, s1)` by (
       rpt gen_tac \\ simp [uart_step_rel_def, Abbr `s1`] \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ disj1_tac \\ simp [])
  \\ `el1_state_ok s1` by (simp [Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `s2 = s1 with <| PC := 0x400200ACw; branch_hint := NONE |>`
  \\ `NextStateARM8 s1 = SOME s2 ∧ ¬is_svc0_at s1 ∧ ¬is_uart_mmio_pc s1.PC` by (
       simp [Abbr `s2`] \\ mp_tac (Thm.INST [``s:arm8_state`` |-> ``s1:arm8_state``] send_tbnz_nt_th)
       \\ simp [Abbr `s1`, combinTheory.APPLY_UPDATE_THM] \\ EVAL_TAC)
  \\ `∀inp out. uart_step_rel (inp, out, s1) (inp, out, s2)` by (drule_all uart_step_arm8_det \\ simp [])
  \\ `el1_state_ok s2` by (simp [Abbr `s2`, Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qabbrev_tac `s3 = s2 with <| PC := 0x400200B0w;
                                  REG := (12w =+ w2w (s.MEM (p + n2w j))) s2.REG;
                                  branch_hint := NONE |>`
  \\ `NextStateARM8 s2 = SOME s3 ∧ ¬is_svc0_at s2 ∧ ¬is_uart_mmio_pc s2.PC` by (
       simp [Abbr `s3`] \\ mp_tac (Thm.INST [``s:arm8_state`` |-> ``s2:arm8_state``] send_ldrb_th)
       \\ simp [Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM, bm_extend_uxtx_0, bm_w2w_32_64])
  \\ `∀inp out. uart_step_rel (inp, out, s2) (inp, out, s3)` by (drule_all uart_step_arm8_det \\ simp [])
  \\ qabbrev_tac `s4 = s3 with PC := 0x400200B4w`
  \\ `¬is_svc0_at s3` by (irule send_uartdr_nosvc \\ simp [Abbr `s3`, Abbr `s2`, Abbr `s1`] \\ metis_tac [])
  \\ `∀inp out. uart_step_rel (inp, out, s3) (inp, out ++ [s.MEM (p + n2w j)], s4)` by (
       rpt gen_tac \\ simp [uart_step_rel_def, Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`,
                            combinTheory.APPLY_UPDATE_THM, bm_w2w_byte_extract]
       \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ disj2_tac \\ simp [])
  \\ `el1_state_ok s4` by (simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_state_ok_def] \\ fs [el1_state_ok_def] \\ EVAL_TAC)
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s4`, `p`, `j`] mp_tac bm_ffisend64_post_byte_det
  \\ impl_tac >- simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM] \\ strip_tac
  \\ `GENLIST (λi. s.MEM (p + n2w (j + i))) (SUC n) =
      s.MEM (p + n2w j) :: GENLIST (λi. s.MEM (p + n2w (j + 1 + i))) n` by (
       simp [listTheory.GENLIST_CONS, combinTheory.o_DEF]
       \\ AP_TERM_TAC \\ irule listTheory.GENLIST_CONG \\ rpt strip_tac
       \\ `j + SUC x = j + 1 + x` by decide_tac \\ simp [])
  \\ Cases_on `j < 64`
  >- (
    fs []
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`, `j + 1`] mp_tac)
    \\ impl_tac >- simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
    \\ strip_tac
    \\ qexists_tac `s''`
    \\ rpt conj_tac
    >- (rpt gen_tac
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s1)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s2)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s3)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out ++ [s.MEM (p + n2w j)], s4)`
        \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
        \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out ++ [s.MEM (p + n2w j)], s')`
        \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `3` \\ simp [])
        \\ simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`])
    \\ simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
    \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM])
  \\ `j = 64 ∧ n = 0` by decide_tac \\ rveq \\ fs []
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_buf_end`, `s'`, `p`] mp_tac bm_ffisend64_epilogue_det
  \\ impl_tac >- simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, combinTheory.APPLY_UPDATE_THM]
  \\ strip_tac
  \\ qexists_tac `s''`
  \\ rpt conj_tac
  >- (rpt gen_tac
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s1)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s2)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s3)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out ++ [s.MEM (p + 64w)], s4)`
      \\ conj_tac >- (irule relationTheory.RTC_SUBSET \\ simp [])
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out ++ [s.MEM (p + 64w)], s')`
      \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `3` \\ simp [])
      \\ irule bm_det_run_imp_rtc \\ qexists_tac `2` \\ simp [])
  \\ simp [Abbr `s4`, Abbr `s3`, Abbr `s2`, Abbr `s1`, el1_bits_of_def, combinTheory.APPLY_UPDATE_THM]
  \\ rpt strip_tac \\ first_x_assum drule \\ simp [combinTheory.APPLY_UPDATE_THM]
QED

Theorem bm_ffisend64_exists:
  ∀cb_begin cb_end bm_buf_end s bytes2.
    bm_layout_ok cb_begin cb_end bm_buf_end ∧
    el1_state_ok s ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s.MEM ∧
    s.PC = BM_FFISEND_VENEER ∧
    aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
    read_bytearray (s.REG 2w) (w2n (s.REG 3w))
      (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ⇒
    (w2n (s.REG 3w) < 65 ⇒
       ∃s'. (∀inp out. RTC uart_step_rel (inp, out, s) (inp, out, s')) ∧
            bm_ffi_return_ok cb_begin cb_end bm_buf_end bytes2 s s') ∧
    (65 ≤ w2n (s.REG 3w) ⇒
       ∃s'. (∀inp out. RTC uart_step_rel (inp, out, s) (inp, out ++ TAKE 64 (DROP 1 bytes2), s')) ∧
            bm_ffi_return_ok cb_begin cb_end bm_buf_end (0w :: DROP 1 bytes2) s s')
Proof
  rpt strip_tac
  >- (drule_all bm_ffisend64_short_det \\ strip_tac
      \\ qexists_tac `s'` \\ simp [] \\ metis_tac [bm_det_run_imp_rtc])
  \\ imp_res_tac read_bytearray_mem_eq
  \\ `s.REG 2w ∈ bm_prog_addresses cb_end bm_buf_end` by
       (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ drule_all bm_ffisend64_entry_det \\ strip_tac
  \\ `GENLIST (λi. s.MEM (s.REG 2w + n2w (1 + i))) 64 = TAKE 64 (DROP 1 bytes2)` by (
       irule listTheory.LIST_EQ \\ simp [] \\ rpt strip_tac
       \\ simp [rich_listTheory.EL_TAKE, rich_listTheory.EL_DROP]
       \\ `1 + x = x + 1` by decide_tac
       \\ qpat_x_assum `∀i. i < _ ⇒ s.MEM _ = _` (qspec_then `x + 1` mp_tac) \\ simp [])
  \\ qspecl_then [`64`, `cb_begin`, `cb_end`, `bm_buf_end`, `s1`, `s.REG 2w`, `1`]
       mp_tac bm_ffisend64_loop_exists
  \\ impl_tac >- simp [] \\ simp [] \\ strip_tac
  \\ qexists_tac `s'`
  \\ conj_tac
  >- (rpt gen_tac \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp, out, s1)`
      \\ conj_tac >- (irule bm_det_run_imp_rtc \\ qexists_tac `6` \\ simp [])
      \\ simp [])
  \\ simp [bm_ffi_return_ok_def]
  \\ `s'.MEM = asm_write_bytearray (s.REG 2w) (0w :: DROP 1 bytes2) s.MEM` by (
       simp [] \\ irule (GSYM asm_write_bytearray_drop1) \\ simp []
       \\ qexists_tac `bm_prog_addresses cb_end bm_buf_end` \\ simp [])
  \\ simp []
  \\ conj_tac
  >- (rpt strip_tac \\ irule asm_write_bytearray_unchanged_lt \\ simp [])
  \\ rpt strip_tac \\ irule asm_write_bytearray_read_el \\ simp [dimword_64]
  \\ assume_tac (Q.ISPEC `(s:arm8_state).REG 3w` wordsTheory.w2n_lt) \\ fs [dimword_64]
QED

end;

(* ---- 8. Bare-Metal Machine Configuration & Interference Proofs ---- *)

Definition bm_canonical_ffi_post_def:
  bm_canonical_ffi_post (new_bytes:word8 list) (s:arm8_state) : arm8_state =
    s with <| PC := s.REG 30w;
              MEM := asm_write_bytearray (s.REG 2w) new_bytes s.MEM |>
End

Definition mk_bm_ffi_if_slot_def:
  mk_bm_ffi_if_slot (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64)
                    (P : num -> num -> word8 list -> arm8_state -> arm8_state -> bool)
                    (k:num) (index:num, new_bytes:word8 list, s:arm8_state) : arm8_state =
    if ∃s'. P k index new_bytes s s' ∧
            bm_ffi_return_ok cb_begin cb_end bm_buf_end new_bytes s s' then
      @s'. P k index new_bytes s s' ∧
           bm_ffi_return_ok cb_begin cb_end bm_buf_end new_bytes s s'
    else
      bm_canonical_ffi_post new_bytes s
End

Definition bm_real_install_if_def:
  bm_real_install_if (k:num) (bytes:word8 list, s:arm8_state) : arm8_state =
    s with <| PC := s.REG 30w;
              REG := (0w =+ s.REG 2w) s.REG;
              MEM := asm_write_bytearray (s.REG 2w) bytes s.MEM |>
End

Definition mk_bm_inst_if_slot_def:
  mk_bm_inst_if_slot (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64)
                     (Q : num -> word8 list -> arm8_state -> arm8_state -> bool)
                     (k:num) (bytes:word8 list, s:arm8_state) : arm8_state =
    if ∃s'. Q k bytes s s' ∧
            bm_install_return_ok cb_begin cb_end bm_buf_end bytes s s' then
      @s'. Q k bytes s s' ∧
           bm_install_return_ok cb_begin cb_end bm_buf_end bytes s s'
    else
      bm_real_install_if k (bytes, s)
End

Theorem bm_mc_slot_mmio_min:
  ∀cb_end bm_buf_end sn rn ffi_if inst_if.
    mmio_pcs_min_index
      (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if).ffi_names = SOME 2
Proof
  rpt gen_tac
  \\ simp [bm_mc_slot_def, targetSemTheory.mmio_pcs_min_index_def]
  \\ DEEP_INTRO_TAC optionTheory.some_intro
  \\ conj_tac
  >- (rpt strip_tac \\ `x = 2` suffices_by simp []
      \\ CCONTR_TAC \\ `x < 2` by decide_tac
      \\ first_x_assum (qspec_then `x` mp_tac) \\ simp []
      \\ `x = 0 ∨ x = 1` by decide_tac \\ rveq \\ simp [])
  \\ simp [] \\ qexists_tac `2` \\ simp []
  \\ gen_tac \\ Cases_on `j` \\ simp [] \\ Cases_on `n` \\ simp []
QED

Theorem bm_mc_slot_lo55:
  ∀cb_begin cb_end bm_buf_end ffi_names_l ffi_if inst_if.
    bm_layout_ok cb_begin cb_end bm_buf_end ⇒
    lo55 (bm_mc_slot cb_end bm_buf_end ffi_names_l ffi_if inst_if)
Proof
  rpt strip_tac
  \\ drule bm_regions_disjoint_slot \\ strip_tac
  \\ simp [lo55_def, bm_mc_slot_def, BM_EXIT_VENEER_def, BM_INSTALL_VENEER_def,
           BM_FFISEND_VENEER_def, BM_FFIRECV_VENEER_def, untagged_def]
  \\ rpt strip_tac
  >- (first_x_assum drule \\ simp [untagged_def])
  \\ rveq \\ EVAL_TAC
QED

Theorem bm_mc_slot_start_pc_ok:
  ∀cb_begin cb_end bm_buf_end sn rn ffi_if inst_if.
    bm_layout_ok cb_begin cb_end bm_buf_end ⇒
    start_pc_ok (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if) BM_CAKE_MAIN
Proof
  rpt strip_tac
  \\ fs [bm_layout_ok_def]
  \\ simp [targetSemTheory.start_pc_ok_def, bm_mc_slot_def,
           BM_CAKE_MAIN_def, BM_EXIT_VENEER_def, BM_INSTALL_VENEER_def,
           BM_FFISEND_VENEER_def, BM_FFIRECV_VENEER_def,
           lab_to_targetTheory.ffi_offset_def]
  \\ rpt conj_tac
  >- (simp [bm_prog_addresses_def, bm_code_region_def, bm_bitmaps_region_def,
            bm_heap_stack_region_def, BM_CAKE_MAIN_def, BM_SLOT_END_def,
            BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def, BM_HEAP_def, BM_STACKEND_def]
      \\ fs [BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
             wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  >- (simp [bm_prog_addresses_def, bm_code_region_def, bm_bitmaps_region_def,
            bm_heap_stack_region_def, BM_CAKE_MAIN_def, BM_SLOT_END_def,
            BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def, BM_HEAP_def, BM_STACKEND_def]
      \\ fs [BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
             wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  \\ qexists_tac `2`
  \\ rpt conj_tac
  >- (mp_tac (Q.SPECL [`cb_end`, `bm_buf_end`, `sn`, `rn`, `ffi_if`, `inst_if`] bm_mc_slot_mmio_min)
      \\ simp [bm_mc_slot_def])
  >- (gen_tac \\ strip_tac
      \\ `index = 0 ∨ index = 1` by decide_tac \\ rveq
      \\ simp [miscTheory.find_index_def, bm_prog_addresses_def, bm_code_region_def,
               bm_bitmaps_region_def, bm_heap_stack_region_def, BM_CAKE_MAIN_def,
               BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
               BM_HEAP_def, BM_STACKEND_def]
      \\ fs [BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
             wordsTheory.WORD_LS, wordsTheory.WORD_LO] \\ decide_tac)
  \\ rpt strip_tac \\ decide_tac
QED

Theorem mk_bm_ffi_inst_if_slot_ok:
  ∀cb_begin cb_end bm_buf_end cbspace sn rn B P Q.
    bm_interfer_ok_slot cb_end bm_buf_end cbspace [ExtCall sn; ExtCall rn] B
      (mk_bm_ffi_if_slot cb_begin cb_end bm_buf_end P)
      (mk_bm_inst_if_slot cb_begin cb_end bm_buf_end Q)
Proof
  rpt gen_tac \\ PairCases_on `B`
  \\ simp [bm_interfer_ok_slot_def, LET_THM]
  \\ rpt conj_tac
  >- (
    simp [targetSemTheory.ffi_interfer_ok_def, bm_mc_slot_def, arm8_target_def,
          arm8_config_def, mk_bm_ffi_if_slot_def]
    \\ rpt gen_tac \\ strip_tac
    \\ `i = 2` by
       (qpat_x_assum `mmio_pcs_min_index _ = SOME i` mp_tac
        \\ mp_tac (Q.SPECL [`cb_end`, `bm_buf_end`, `sn`, `rn`, `ARB`, `ARB`] bm_mc_slot_mmio_min)
        \\ simp [bm_mc_slot_def])
    \\ rveq \\ simp []
    \\ disch_then strip_assume_tac
    \\ `t1.regs 30 = ms2.REG 30w ∧ t1.regs 2 = ms2.REG 2w ∧
        (∀a. a ∈ t1.mem_domain ⇒ t1.mem a = ms2.MEM a) ∧
        (∀r. r < 32 ∧ ¬MEM r [18;26;31] ⇒ t1.regs r = ms2.REG (n2w r)) ∧
        arm8_ok ms2` by
       fs [asmPropsTheory.target_state_rel_def, arm8_target_def, arm8_config_def]
    \\ IF_CASES_TAC
    >- (
      SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
      \\ rpt strip_tac
      \\ fs [bm_ffi_return_ok_def, el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields, restore_el1_def]
      \\ rpt strip_tac \\ simp []
      \\ `asm_write_bytearray (ms2.REG 2w) new_bytes ms2.MEM a =
          (if ∃i. i < LENGTH new_bytes ∧ a = ms2.REG 2w + n2w i
           then EL (@i. i < LENGTH new_bytes ∧ a = ms2.REG 2w + n2w i) new_bytes
           else ms2.MEM a)` by (
           IF_CASES_TAC
           >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
               \\ rpt strip_tac \\ rveq \\ irule asm_write_bytearray_read_el
               \\ fs [targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def]
               \\ imp_res_tac read_bytearray_mem_eq
               \\ assume_tac (Q.ISPEC `(ms2:arm8_state).REG 3w` wordsTheory.w2n_lt) \\ fs [dimword_64])
           \\ irule asm_write_bytearray_unchanged_lt \\ metis_tac [])
      \\ pop_assum (fn th => REWRITE_TAC [th])
      \\ IF_CASES_TAC
      >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ rpt strip_tac \\ rveq \\ simp [])
      \\ first_x_assum irule \\ simp [])
    \\ simp [bm_canonical_ffi_post_def, erase_el1_fields, arm8_ok_erase_el1, restore_el1_def]
    \\ fs [arm8_ok_def]
    \\ rpt strip_tac \\ irule asm_write_bytearray_pointwise \\ simp [])
  >- (
    simp [targetSemTheory.install_interfer_ok_def, bm_mc_slot_def, arm8_target_def,
          arm8_config_def, mk_bm_inst_if_slot_def]
    \\ rpt strip_tac
    \\ `t1.regs 30 = ms2.REG 30w ∧ t1.regs 2 = ms2.REG 2w ∧
        (∀a. a ∈ t1.mem_domain ⇒ t1.mem a = ms2.MEM a) ∧
        (∀r. r < 32 ∧ ¬MEM r [18;26;31] ⇒ t1.regs r = ms2.REG (n2w r)) ∧
        arm8_ok ms2` by
       fs [asmPropsTheory.target_state_rel_def, arm8_target_def, arm8_config_def]
    \\ IF_CASES_TAC
    >- (
      SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
      \\ rpt strip_tac
      \\ fs [bm_install_return_ok_def, el1_state_ok_def, arm8_ok_erase_el1, erase_el1_fields, restore_el1_def]
      \\ rpt conj_tac
      >- (rpt strip_tac \\ first_x_assum drule \\ disch_then SUBST1_TAC
          \\ irule asm_write_bytearray_pointwise \\ simp [])
      \\ rpt strip_tac \\ rveq \\ simp [])
    \\ simp [bm_real_install_if_def, erase_el1_fields, arm8_ok_erase_el1, restore_el1_def,
             arm8_ok_def, combinTheory.APPLY_UPDATE_THM]
    \\ fs [arm8_ok_def]
    \\ rpt conj_tac
    >- (rpt strip_tac \\ irule asm_write_bytearray_pointwise \\ simp [])
    \\ rpt strip_tac \\ rveq \\ simp [combinTheory.APPLY_UPDATE_THM])
  >- (
    rpt gen_tac \\ strip_tac \\ simp [mk_bm_ffi_if_slot_def]
    \\ IF_CASES_TAC
    >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
        \\ rpt strip_tac \\ fs [bm_ffi_return_ok_def, el1_state_ok_def, el1_sp_ok_def, el1_mode_ok_def])
    \\ simp [bm_canonical_ffi_post_def, el1_sp_ok_def, el1_mode_ok_def, el1_bits_of_def]
    \\ fs [el1_sp_ok_def, el1_mode_ok_def, el1_bits_of_def])
  \\ rpt gen_tac \\ strip_tac \\ simp [mk_bm_inst_if_slot_def]
  \\ IF_CASES_TAC
  >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac []
      \\ rpt strip_tac \\ fs [bm_install_return_ok_def, el1_state_ok_def, el1_sp_ok_def, el1_mode_ok_def])
  \\ simp [bm_real_install_if_def, el1_sp_ok_def, el1_mode_ok_def, el1_bits_of_def]
  \\ fs [el1_sp_ok_def, el1_mode_ok_def, el1_bits_of_def]
QED

Theorem bm_interfer_ok_slot_imp_erase_ok:
  ∀cb_end bm_buf_end cbspace sn rn B ffi_if inst_if.
    bm_interfer_ok_slot cb_end bm_buf_end cbspace [ExtCall sn; ExtCall rn] B ffi_if inst_if ⇒
    ffi_interfer_ok BM_CAKE_MAIN
      (erase_el1_mc B (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if)) ∧
    install_interfer_ok BM_CAKE_MAIN cbspace
      (erase_el1_mc B (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if)) ∧
    interference_ok
      (erase_el1_mc B (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if)).next_interfer
      ((erase_el1_mc B (bm_mc_slot cb_end bm_buf_end [ExtCall sn; ExtCall rn] ffi_if inst_if)).target.proj
         (bm_prog_addresses cb_end bm_buf_end))
Proof
  rpt gen_tac \\ PairCases_on `B`
  \\ simp [bm_interfer_ok_slot_def, LET_THM] \\ strip_tac
  \\ rpt conj_tac
  >- (
    simp [targetSemTheory.ffi_interfer_ok_def, erase_el1_mc_def, bm_mc_slot_def,
          arm8_target_exact_def, arm8_target_def, arm8_config_def, LET_THM]
    \\ rpt gen_tac \\ strip_tac
    \\ `mmio_pcs_min_index [ExtCall sn; ExtCall rn] = SOME 2` by
         (mp_tac (Q.SPECL [`cb_end`, `bm_buf_end`, `sn`, `rn`, `ARB`, `ARB`] bm_mc_slot_mmio_min)
          \\ simp [bm_mc_slot_def])
    \\ `i = 2` by fs [] \\ rveq \\ simp []
    \\ strip_tac
    \\ qpat_x_assum `ffi_interfer_ok _ _`
         (mp_tac o Q.SPECL [`ms2`, `k`, `index`, `new_bytes`, `t1`, `bytes`, `bytes2`, `2`] o
          REWRITE_RULE [targetSemTheory.ffi_interfer_ok_def])
    \\ simp [bm_mc_slot_def, arm8_target_def, arm8_config_def, LET_THM]
    \\ impl_tac
    >- fs [targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
           asmPropsTheory.target_state_rel_def, arm8_target_exact_def, arm8_target_def,
           arm8_config_def, bm_mc_slot_def]
    \\ strip_tac \\ fs [erase_el1_fields]
    \\ `el1_sp_ok (restore_el1 (B0,B1,B2,B3,B4) ms2)` by (
         irule (CONJUNCT1 (SPEC_ALL el1_state_ok_imp_sp_ok))
         \\ irule el1_state_ok_restore_el1
         \\ fs [asmPropsTheory.target_state_rel_def, arm8_target_exact_def])
    \\ `(ffi_if k (index, new_bytes, restore_el1 (B0,B1,B2,B3,B4) ms2)).SP_EL1 = ms2.SP_EL0` by
         (qpat_x_assum `∀k i bs s. el1_sp_ok s ∧ el1_bits_of s = _ ⇒ _`
            (qspecl_then [`k`, `index`, `new_bytes`, `restore_el1 (B0,B1,B2,B3,B4) ms2`] mp_tac)
          \\ simp [el1_bits_of_restore_el1, restore_el1_def])
    \\ qpat_x_assum `target_state_rel _ _ _` mp_tac
    \\ simp [asmPropsTheory.target_state_rel_def]
    \\ rpt strip_tac \\ qpat_x_assum `∀r. _ ⇒ (ffi_if _ _).REG _ = _` irule \\ simp [])
  >- (
    simp [targetSemTheory.install_interfer_ok_def, erase_el1_mc_def, bm_mc_slot_def,
          arm8_target_exact_def, arm8_target_def, arm8_config_def, LET_THM]
    \\ rpt strip_tac
    \\ qpat_x_assum `install_interfer_ok _ _ _`
         (mp_tac o Q.SPECL [`ms2`, `t1`, `k`, `bytes`] o
          REWRITE_RULE [targetSemTheory.install_interfer_ok_def])
    \\ simp [bm_mc_slot_def, arm8_target_def, arm8_config_def, LET_THM]
    \\ impl_tac
    >- gvs [targetSemTheory.read_ffi_bytearray_def, asmPropsTheory.target_state_rel_def,
            arm8_target_exact_def, arm8_target_def, arm8_config_def, bm_mc_slot_def]
    \\ strip_tac \\ fs [erase_el1_fields]
    \\ `el1_sp_ok (restore_el1 (B0,B1,B2,B3,B4) ms2)` by (
         irule (CONJUNCT1 (SPEC_ALL el1_state_ok_imp_sp_ok))
         \\ irule el1_state_ok_restore_el1
         \\ fs [asmPropsTheory.target_state_rel_def, arm8_target_exact_def])
    \\ `(inst_if k (bytes, restore_el1 (B0,B1,B2,B3,B4) ms2)).SP_EL1 = ms2.SP_EL0` by
         (qpat_x_assum `∀k bs s. el1_sp_ok s ∧ el1_bits_of s = _ ⇒ _`
            (qspecl_then [`k`, `bytes`, `restore_el1 (B0,B1,B2,B3,B4) ms2`] mp_tac)
          \\ simp [el1_bits_of_restore_el1, restore_el1_def])
    \\ qpat_x_assum `target_state_rel _ _ _` mp_tac
    \\ simp [asmPropsTheory.target_state_rel_def]
    \\ rpt strip_tac \\ qpat_x_assum `∀r. _ ⇒ (inst_if _ _).REG _ = _` irule \\ simp [])
  \\ simp [asmPropsTheory.interference_ok_def, erase_el1_mc_def, bm_mc_slot_def]
QED
