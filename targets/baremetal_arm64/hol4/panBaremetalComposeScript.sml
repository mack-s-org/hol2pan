(*
  hol2pan Zero-OS Bare-Metal ARM64 EL1h Whole-Binary Composition Theory
  (ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC).

  Bridges pure HOL4 -> Pancake 64-byte reactive semantics (`panFrame64Runner`)
  through CakeML's `pan_to_targetProof$pan_to_target_compile_semantics`,
  `panBaremetalErasure$machine_sem_el1_eq_exact`, and `panBaremetalShimProof`
  to prove ONE generic bare-metal EL1h theorem (`pan_bm_frame64_kernel_compose`):
    1. 49-step CPU EL1h reset -> PL011 UART0 enable -> CakeML main entry + no-fault `¬machine_sem`.
    2. Unconditional universal safety across ALL `RTC uart_step_rel` prefixes:
       every transmitted UART byte is a prefix of `FLAT (SND (frame64_run stepf init (chunks64 inp)))`
       with ZERO `svc #0`.
    3. Unconditional constructive liveness across ALL finite 64-byte frame streams:
       from EL1h reset `ms0`, there exists a concrete zero-`svc` `RTC uart_step_rel`
       execution consuming `FLAT fs` and emitting exact `FLAT (SND (frame64_run stepf init fs))`.
    4. Constructive EL1h non-vacuity (`∃ms0` with `EL=1w, SPS=T, TBI0=T, TBI1=F, SA=T`).
*)
Theory panBaremetalCompose
Ancestors
  hol2panCore panShimSpec panFrameSpec panCompileCv panFrameRunner
  panArm8Erasure panShimProof panSlotUtil panCompileLift panCompose
  panBaremetalSpec panBaremetalErasure panBaremetalShimProof
  panLang panSem pan_globals pan_to_word pan_to_wordProof pan_to_target pan_to_targetProof
  backend backendProof arm8_config arm8_configProof arm8_target
  lab_to_targetProof stack_removeProof crep_to_loopProof
  targetSem targetProps semanticsProps alignment set_sep byte
  words arithmetic list pred_set ffi relation
Libs
  preamble blastLib wordsLib

(* ---- 1. Bare-Metal Slot Arithmetic, Installed & Non-Vacuity ---- *)

Theorem bm_align_up_64k_bounds[local]:
  ∀a:word64. 0x400000B0w <₊ a ∧ a ≤₊ 0x40010000w ⇒
    a ≤₊ align_up_64k a ∧ align_up_64k a ≤₊ 0x40010000w
Proof
  simp [align_up_64k_def] \\ blastLib.BBLAST_TAC
QED

Theorem bm_params_props:
  ∀code_len data_len.
    0 < code_len ∧ code_len ≤ BM_MAX_CODE_BYTES ∧ data_len ≤ BM_MAX_BITMAP_WORDS ⇒
    let cb_begin = bm_cb_begin code_len in
    let cb_end = bm_cb_end code_len in
    let cbsp = bm_cbspace code_len in
    let bm_end = bm_bm_buf_end data_len in
      bm_layout_ok cb_begin cb_end bm_end ∧
      BM_CAKE_MAIN + n2w code_len = cb_begin ∧
      cb_begin + n2w cbsp = cb_end ∧
      BM_CAKE_MAIN + n2w code_len + n2w cbsp = cb_end ∧
      w2n BM_CAKE_MAIN + code_len = w2n cb_begin ∧
      w2n BM_CAKE_MAIN + code_len + cbsp = w2n cb_end ∧
      w2n cb_end ≤ 0x40010000 ∧
      BM_CAKE_BITMAPS + n2w (8 * data_len) = bm_end ∧
      BM_CAKE_BITMAPS + n2w data_len * (bytes_in_word:word64) = bm_end ∧
      w2n BM_CAKE_BITMAPS + 8 * data_len = w2n bm_end ∧
      w2n bm_end ≤ 0x40040000
Proof
  rpt strip_tac
  \\ PURE_REWRITE_TAC [LET_THM] \\ BETA_TAC
  \\ fs [BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def]
  \\ qabbrev_tac `cb_begin = bm_cb_begin code_len`
  \\ qabbrev_tac `cb_end = bm_cb_end code_len`
  \\ qabbrev_tac `cbsp = bm_cbspace code_len`
  \\ qabbrev_tac `bm_end = bm_bm_buf_end data_len`
  \\ `cb_begin = BM_CAKE_MAIN + n2w code_len` by simp [Abbr `cb_begin`, bm_cb_begin_def]
  \\ `w2n cb_begin = 0x400000B0 + code_len` by
       simp [BM_CAKE_MAIN_def, wordsTheory.word_add_n2w, w2n_n2w_64]
  \\ `0x400000B0w <₊ cb_begin ∧ cb_begin ≤₊ 0x40010000w` by
       simp [wordsTheory.WORD_LO, wordsTheory.WORD_LS]
  \\ `cb_end = align_up_64k cb_begin` by
       simp [Abbr `cb_end`, Abbr `cb_begin`, bm_cb_end_def]
  \\ `cb_begin ≤₊ cb_end ∧ cb_end ≤₊ 0x40010000w` by
       (qpat_assum `cb_end = align_up_64k cb_begin` SUBST1_TAC
        \\ MATCH_MP_TAC bm_align_up_64k_bounds \\ simp [])
  \\ `w2n cb_end ≤ 0x40010000` by fs [wordsTheory.WORD_LS]
  \\ `cbsp = w2n (cb_end - cb_begin)` by
       (mp_tac (Q.SPEC `code_len` bm_cbspace_def)
        \\ qpat_assum `Abbrev (cbsp = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
        \\ qpat_assum `Abbrev (cb_end = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
        \\ qpat_assum `Abbrev (cb_begin = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
        \\ simp [])
  \\ `w2n cb_begin + cbsp = w2n cb_end` by
       (qpat_assum `cbsp = _` SUBST1_TAC
        \\ qspecl_then [`cb_end`, `cb_begin`] mp_tac wordsTheory.word_sub_w2n
        \\ impl_tac >- first_assum ACCEPT_TAC
        \\ disch_then SUBST1_TAC
        \\ qpat_assum `cb_begin ≤₊ cb_end` mp_tac
        \\ REWRITE_TAC [wordsTheory.WORD_LS] \\ decide_tac)
  \\ `cb_begin + n2w cbsp = cb_end` by
       (qpat_assum `cbsp = _` SUBST1_TAC \\ REWRITE_TAC [wordsTheory.n2w_w2n] \\ blastLib.BBLAST_TAC)
  \\ `BM_CAKE_MAIN + n2w code_len + n2w cbsp = cb_end` by
       (qpat_assum `cb_begin = _` (SUBST1_TAC o SYM) \\ first_assum ACCEPT_TAC)
  \\ `w2n BM_CAKE_MAIN + code_len = w2n cb_begin` by simp [BM_CAKE_MAIN_def]
  \\ `w2n BM_CAKE_MAIN + code_len + cbsp = w2n cb_end` by decide_tac
  \\ `bm_end = BM_CAKE_BITMAPS + n2w (8 * data_len)` by simp [Abbr `bm_end`, bm_bm_buf_end_def]
  \\ `w2n bm_end = 0x40030018 + 8 * data_len` by
       simp [BM_CAKE_BITMAPS_def, wordsTheory.word_add_n2w, w2n_n2w_64]
  \\ `w2n bm_end ≤ 0x40040000` by decide_tac
  \\ `BM_CAKE_BITMAPS ≤₊ bm_end ∧ bm_end ≤₊ BM_DATA_SLOT_END` by
       simp [BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def, wordsTheory.WORD_LS]
  \\ `bm_layout_ok cb_begin cb_end bm_end` by
       (REWRITE_TAC [bm_layout_ok_def, BM_CAKE_MAIN_def, BM_SLOT_END_def]
        \\ rpt conj_tac \\ first_assum ACCEPT_TAC)
  \\ `BM_CAKE_BITMAPS + n2w data_len * (bytes_in_word:word64) = bm_end` by
       (qpat_assum `bm_end = _` SUBST1_TAC
        \\ AP_TERM_TAC \\ simp [bytes_in_word_64, wordsTheory.word_mul_n2w])
  \\ `w2n BM_CAKE_BITMAPS + 8 * data_len = w2n bm_end` by simp [BM_CAKE_BITMAPS_def]
  \\ `BM_CAKE_MAIN + n2w code_len = cb_begin` by (irule EQ_SYM \\ first_assum ACCEPT_TAC)
  \\ `BM_CAKE_BITMAPS + n2w (8 * data_len) = bm_end` by (irule EQ_SYM \\ first_assum ACCEPT_TAC)
  \\ rpt conj_tac
  \\ TRY (first_assum ACCEPT_TAC)
  \\ TRY decide_tac
  \\ TRY (qpat_assum `cb_begin + n2w cbsp = cb_end` (SUBST1_TAC o SYM) \\ blastLib.BBLAST_TAC)
  \\ qpat_assum `BM_CAKE_BITMAPS + n2w data_len * _ = bm_end` (SUBST1_TAC o SYM)
  \\ blastLib.BBLAST_TAC
QED

Theorem bm_veneer_facts_slot:
  ∀cb_begin cb_end bm_end.
    bm_layout_ok cb_begin cb_end bm_end ⇒
    BM_EXIT_VENEER ∉ bm_prog_addresses cb_end bm_end ∧
    BM_INSTALL_VENEER ∉ bm_prog_addresses cb_end bm_end ∧
    BM_FFISEND_VENEER ∉ bm_prog_addresses cb_end bm_end ∧
    BM_FFIRECV_VENEER ∉ bm_prog_addresses cb_end bm_end ∧
    BM_EXIT_VENEER ≠ BM_INSTALL_VENEER ∧
    BM_EXIT_VENEER ≠ BM_FFISEND_VENEER ∧
    BM_EXIT_VENEER ≠ BM_FFIRECV_VENEER ∧
    BM_INSTALL_VENEER ≠ BM_FFISEND_VENEER ∧
    BM_INSTALL_VENEER ≠ BM_FFIRECV_VENEER ∧
    BM_FFISEND_VENEER ≠ BM_FFIRECV_VENEER ∧
    BM_INSTALL_VENEER ≠ BM_EXIT_VENEER ∧
    BM_FFISEND_VENEER ≠ BM_EXIT_VENEER ∧
    BM_FFISEND_VENEER ≠ BM_INSTALL_VENEER ∧
    BM_FFIRECV_VENEER ≠ BM_EXIT_VENEER ∧
    BM_FFIRECV_VENEER ≠ BM_INSTALL_VENEER ∧
    BM_FFIRECV_VENEER ≠ BM_FFISEND_VENEER
Proof
  rpt strip_tac
  \\ fs [bm_layout_ok_def, bm_prog_addresses_def, bm_code_region_def,
         bm_bitmaps_region_def, bm_heap_stack_region_def,
         BM_CAKE_MAIN_def, BM_SLOT_END_def, BM_CAKE_BITMAPS_def, BM_DATA_SLOT_END_def,
         BM_HEAP_def, BM_STACKEND_def,
         BM_EXIT_VENEER_def, BM_INSTALL_VENEER_def,
         BM_FFISEND_VENEER_def, BM_FFIRECV_VENEER_def]
  \\ blastLib.BBLAST_TAC
QED

Theorem bm_stack_not_in_heap_addrs:
  BM_STACK ∉ stack_removeProof$addresses BM_HEAP 32768
Proof
  simp [stack_removeProofTheory.addresses_thm, BM_STACK_def, BM_HEAP_def, bytes_in_word_64]
  \\ rpt strip_tac
  \\ qabbrev_tac `wi = (n2w i : word64)`
  \\ `wi <₊ 32768w` by simp [Abbr `wi`, wordsTheory.WORD_LO, w2n_n2w_64]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem bm_globals_allocatable_empty:
  ∀(s:(64,'ffi) panSem$state) pan_code.
    dec_shapes pan_code = [] ∧
    decs_stcnames [] pan_code = SOME [] ∧
    s.top_addr = BM_STACK ∧
    s.memaddrs = stack_removeProof$addresses BM_HEAP 32768 ⇒
    pan_to_wordProof$globals_allocatable s pan_code
Proof
  rw [pan_to_wordProofTheory.globals_allocatable_def, stack_removeProofTheory.addresses_def,
      bm_stack_not_in_heap_addrs, dimword_64]
QED

Theorem bm_slot_buf_mem_ok:
  buf_mem_ok (BM_HEAP + 64w) (addresses BM_HEAP 32768) 65
Proof
  `∀j. j < 65 ⇒ byte_align (BM_HEAP + 64w + n2w j) ∈ addresses BM_HEAP 32768` by (
    rpt strip_tac
    \\ simp [stack_removeProofTheory.addresses_thm]
    \\ qexists_tac `8 + j DIV 8`
    \\ simp [BM_HEAP_def, bytes_in_word_64, byte_align_64]
    \\ `j DIV 8 < 9` by simp [arithmeticTheory.DIV_LT_X]
    \\ `j = j DIV 8 * 8 + j MOD 8 ∧ j MOD 8 < 8` by (
         `0 < (8:num)` by simp []
         \\ drule arithmeticTheory.DIVISION \\ simp [])
    \\ qabbrev_tac `wq = (n2w (j DIV 8) : word64)`
    \\ qabbrev_tac `wr = (n2w (j MOD 8) : word64)`
    \\ `wq <₊ 9w ∧ wr <₊ 8w` by simp [Abbr `wq`, Abbr `wr`, wordsTheory.WORD_LO, w2n_n2w_64]
    \\ `n2w j = wq * 8w + wr ∧ n2w (j DIV 8 + 8) = wq + 8w` by
         simp [Abbr `wq`, Abbr `wr`, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w, GSYM arithmeticTheory.DIVISION]
    \\ conj_tac >- (simp [] \\ blastLib.FULL_BBLAST_TAC)
    \\ simp [])
  \\ rw [panFrameRunnerTheory.buf_mem_ok_def]
QED

Theorem bm_erase_mc_conf_ok_slot:
  ∀cb_end bm_end fnames B ffi_if inst_if.
    mc_conf_ok (erase_el1_mc B (bm_mc_slot cb_end bm_end fnames ffi_if inst_if))
Proof
  rpt gen_tac \\ PairCases_on `B`
  \\ `mc_conf_ok (bm_mc_slot cb_end bm_end fnames ffi_if inst_if)` by (
       irule arm8_configProofTheory.arm8_machine_config_ok
       \\ simp [arm8_configProofTheory.is_arm8_machine_config_def, bm_mc_slot_def])
  \\ pop_assum mp_tac
  \\ simp [lab_to_targetProofTheory.mc_conf_ok_def, erase_el1_mc_def, bm_mc_slot_def,
           arm8_target_exact_encoder_correct]
  \\ simp [arm8_target_exact_def]
QED

Theorem bm_erase_mc_init_ok_slot:
  ∀cb_end bm_end fnames B ffi_if inst_if oracle.
    mc_init_ok arm8_config (backend$set_oracle pan_arm8_config oracle)
      (erase_el1_mc B (bm_mc_slot cb_end bm_end fnames ffi_if inst_if))
Proof
  rpt gen_tac \\ PairCases_on `B`
  \\ `mc_init_ok arm8_config arm8_backend_config (bm_mc_slot cb_end bm_end fnames ffi_if inst_if)` by (
       irule arm8_configProofTheory.arm8_init_ok
       \\ simp [arm8_configProofTheory.is_arm8_machine_config_def, bm_mc_slot_def])
  \\ pop_assum mp_tac
  \\ simp [backendProofTheory.mc_init_ok_def, erase_el1_mc_def, bm_mc_slot_def,
           arm8_target_exact_def, backendTheory.set_oracle_def, panCompileCvTheory.pan_arm8_config_def]
QED

Theorem bm_slot_read_limits_gt_32000:
  ∀cb_end bm_end sn rn B ffi_if inst_if oracle ms1.
    ms1.REG 1w = BM_HEAP ∧
    ms1.REG 2w = BM_STACK ∧
    ms1.REG 3w = BM_STACKEND ⇒
    32000 < FST (backendProof$read_limits arm8_config (backend$set_oracle pan_arm8_config oracle)
                   (erase_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if))
                   (erase_el1 ms1))
Proof
  rpt strip_tac
  \\ simp [backendProofTheory.read_limits_def, erase_el1_mc_def, bm_mc_slot_def,
           arm8_target_exact_def, arm8_targetTheory.arm8_target_def, erase_el1_fields,
           backendTheory.set_oracle_def, panCompileCvTheory.pan_arm8_config_def]
  \\ EVAL_TAC
  \\ fs [BM_HEAP_def, BM_STACK_def, BM_STACKEND_def]
  \\ EVAL_TAC
QED

Theorem bm_slot_heap_arith[local]:
  0w <₊ BM_HEAP ∧
  BM_HEAP <₊ BM_STACK ∧
  w2n (BM_STACK + -1w * BM_HEAP) DIV 8 = 32768 ∧
  BM_HEAP + bytes_in_word * 32768w = BM_STACK ∧
  aligned 4 (BM_STACK + -1w * BM_HEAP) ∧
  BM_HEAP + bytes_in_word * n2w stack_remove$max_stack_alloc ≤₊ BM_STACK ∧
  BM_STACK ≤₊ BM_STACKEND - bytes_in_word * n2w stack_remove$max_stack_alloc ∧
  w2n (BM_STACK + -1w * BM_HEAP) ≤
    w2n (bytes_in_word:word64) * (2 * data_to_word$max_heap_limit 64 pan_arm8_config.data_conf - 1) ∧
  w2n (bytes_in_word:word64) * (2 * data_to_word$max_heap_limit 64 pan_arm8_config.data_conf - 1) < dimword (:64)
Proof
  simp [BM_HEAP_def, BM_STACK_def, BM_STACKEND_def, bytes_in_word_64,
        panCompileCvTheory.pan_arm8_config_def]
  \\ EVAL_TAC
QED

Definition bm_pan_init_state_def:
  bm_pan_init_state (mem:word64 -> word8) (ffi:'ffi ffi_state) : (64,'ffi) panSem$state =
    <| locals      := FEMPTY
     ; globals     := FEMPTY
     ; code        := FEMPTY
     ; structs     := []
     ; eshapes     := FEMPTY
     ; memory      := (λa. panSem$Word (mem_dword mem (byte_align a)))
     ; memaddrs    := stack_removeProof$addresses BM_HEAP 32768
     ; sh_memaddrs := ∅
     ; clock       := 0
     ; be          := F
     ; ffi         := ffi
     ; base_addr   := BM_HEAP
     ; top_addr    := BM_STACK |>
End

Theorem bm_byte_align_in_region[local]:
  ∀(bm_end:word64) (a:word64).
    bm_end && 7w = 0w ∧
    ((0x40050000w ≤₊ (a && 0xFFFFFFFFFFFFFFF8w) ∧ (a && 0xFFFFFFFFFFFFFFF8w) <₊ 0x400D0000w) ∨
     (0x40030018w ≤₊ (a && 0xFFFFFFFFFFFFFFF8w) ∧ (a && 0xFFFFFFFFFFFFFFF8w) <₊ bm_end)) ⇒
    (0x40050000w ≤₊ a ∧ a <₊ 0x400D0000w) ∨
    (0x40030018w ≤₊ a ∧ a <₊ bm_end)
Proof
  blastLib.BBLAST_TAC
QED

Theorem bm_heap_bitmaps_disjoint[local]:
  ∀(bm_end:word64).
    bm_end ≤₊ 0x40040000w ⇒
    DISJOINT bm_heap_stack_region (bm_bitmaps_region bm_end)
Proof
  simp [DISJOINT_DEF, EXTENSION, bm_heap_stack_region_def, bm_bitmaps_region_def,
        BM_HEAP_def, BM_STACKEND_def, BM_CAKE_BITMAPS_def,
        wordsTheory.WORD_LO, wordsTheory.WORD_LS]
  \\ rpt strip_tac \\ decide_tac
QED

Theorem bm_word_list_exists_0[local]:
  ∀a:word64. word_list_exists a 0 = emp
Proof
  gen_tac \\ simp [FUN_EQ_THM, miscTheory.word_list_exists_def, miscTheory.word_list_def,
                   set_sepTheory.SEP_EXISTS_THM, set_sepTheory.SEP_CLAUSES]
QED

Theorem bm_det_run_unique[local]:
  ∀k s s1 s2. bm_det_run k s s1 ∧ bm_det_run k s s2 ⇒ s1 = s2
Proof
  Induct_on `k` \\ simp [bm_det_run_def] \\ rpt strip_tac
  \\ `s1' = s1''` by metis_tac [] \\ rveq \\ metis_tac []
QED

Theorem bm_slot_installed_exact:
  ∀sn rn (code:word8 list) (data:num list) ffi_names ms0 ms1 ffi_if inst_if p_dom.
    ffi_names = SOME [ExtCall sn; ExtCall rn] ∧
    pan_bm_loaded code data ms0 ∧
    bm_det_run 49 ms0 ms1 ∧
    bm_interfer_ok_slot (bm_cb_end (LENGTH code)) (bm_bm_buf_end (LENGTH data))
      (bm_cbspace (LENGTH code)) [ExtCall sn; ExtCall rn] (el1_bits_of ms0) ffi_if inst_if ⇒
    let cb_begin = bm_cb_begin (LENGTH code) in
    let cb_end = bm_cb_end (LENGTH code) in
    let bm_end = bm_bm_buf_end (LENGTH data) in
    let cbsp = bm_cbspace (LENGTH code) in
    let emc = erase_el1_mc (el1_bits_of ms0)
                (bm_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if) in
      ms1.PC = BM_CAKE_MAIN ∧
      el1_bits_of ms1 = el1_bits_of ms0 ∧
      ms1.SP_EL1 = BM_STACKEND ∧
      el1_state_ok ms1 ∧
      bm_shim_loaded cb_begin cb_end bm_end ms1.MEM ∧
      ms1.REG 1w = BM_HEAP ∧
      ms1.REG 2w = BM_STACK ∧
      ms1.REG 3w = BM_STACKEND ∧
      pan_to_targetProof$pan_installed code cbsp data 0 ffi_names (1, 3) emc [] (erase_el1 ms1)
        (crep_to_loopProof$wlab_wloc o (λa. panSem$Word (mem_dword ms1.MEM (byte_align a))))
        p_dom ∅
Proof
  rpt strip_tac
  \\ simp [LET_THM]
  \\ qabbrev_tac `cb_begin = bm_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = bm_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = bm_bm_buf_end (LENGTH data)`
  \\ qabbrev_tac `cbsp = bm_cbspace (LENGTH code)`
  \\ fs [pan_bm_loaded_def, LET_THM]
  \\ qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac bm_params_props
  \\ impl_tac >- simp []
  \\ simp [LET_THM] \\ strip_tac
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `ms0`] mp_tac bm_startup_run_slot
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ `ms1' = ms1` by metis_tac [bm_det_run_unique] \\ pop_assum SUBST_ALL_TAC
  \\ qabbrev_tac `B = el1_bits_of ms0`
  \\ qabbrev_tac `emc = erase_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if)`
  \\ simp [pan_to_targetProofTheory.pan_installed_def]
  \\ qexists_tac `<| regs := λr. ms1.REG (n2w r);
                     fp_regs := K 0w;
                     mem := ms1.MEM;
                     mem_domain := bm_prog_addresses cb_end bm_end;
                     pc := BM_CAKE_MAIN;
                     lr := 30;
                     align := 2;
                     be := F;
                     failed := F |>`
  \\ qexists_tac `λa. Word (mem_dword ms1.MEM (byte_align a))`
  \\ qexists_tac `BM_CAKE_BITMAPS`
  \\ qexists_tac `bm_bitmaps_region bm_end`
  \\ qexists_tac `∅`
  \\ simp [LET_THM, crep_to_loopProofTheory.wlab_wloc_def]
  \\ `{w | BM_HEAP ≤₊ w ∧ w <₊ BM_STACKEND} = bm_heap_stack_region` by
       simp [bm_heap_stack_region_def]
  \\ pop_assum SUBST1_TAC
  \\ `LENGTH code ≤ 16384 ∧ LENGTH data ≤ 8189` by
       fs [BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def]
  \\ `read_bytearray BM_CAKE_MAIN (LENGTH code)
        (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (ms1.MEM a) else NONE) = SOME code` by (
       `read_bytearray BM_CAKE_MAIN (LENGTH code)
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (ms1.MEM a) else NONE) =
        read_bytearray BM_CAKE_MAIN (LENGTH code)
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (ms0.MEM a) else NONE)` by (
         irule read_bytearray_cong \\ rpt strip_tac \\ fs []
         \\ qmatch_goalsub_abbrev_tac `ms1.MEM ad`
         \\ `ad ∉ bm_cml_ptrs_region ∧ ad ∉ bm_heap_hdr_region` by (
              `0x400000B0 + i < 18446744073709551616` by decide_tac
              \\ `w2n ad = 0x400000B0 + i` by
                   simp [Abbr `ad`, BM_CAKE_MAIN_def, wordsTheory.word_add_n2w, w2n_n2w_64]
              \\ fs [bm_cml_ptrs_region_def, bm_heap_hdr_region_def,
                     BM_CML_HEAP_def, BM_CAKE_BITMAPS_def, BM_HEAP_def,
                     wordsTheory.WORD_LO, wordsTheory.WORD_LS]
              \\ decide_tac)
         \\ simp [])
       \\ simp [])
  \\ drule bm_interfer_ok_slot_imp_erase_ok \\ strip_tac
  \\ rpt conj_tac
  >- (
    simp [targetSemTheory.good_init_state_def, targetSemTheory.target_configured_def,
          targetSemTheory.code_loaded_def, asmPropsTheory.target_state_rel_def,
          Abbr `emc`, erase_el1_mc_def, bm_mc_slot_def,
          arm8_target_exact_def, arm8_targetTheory.arm8_target_def,
          arm8_targetTheory.arm8_config_def, erase_el1_fields]
    \\ rpt conj_tac
    >- (fs [el1_state_ok_def, arm8_ok_erase_el1])
    >- (simp [BM_STACKEND_def] \\ EVAL_TAC)
    >- (mp_tac (Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `sn`, `rn`, `ffi_if`, `inst_if`] bm_mc_slot_start_pc_ok)
        \\ simp [targetSemTheory.start_pc_ok_def, bm_mc_slot_def])
    >- (simp [BM_CAKE_MAIN_def] \\ EVAL_TAC)
    >- (qpat_x_assum `interference_ok _ _` mp_tac
        \\ simp [erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def, arm8_targetTheory.arm8_target_def])
    >- (qpat_x_assum `ffi_interfer_ok _ _` mp_tac
        \\ simp [erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def,
                 arm8_targetTheory.arm8_target_def, arm8_targetTheory.arm8_config_def])
    >- (qpat_x_assum `install_interfer_ok _ _ _` mp_tac
        \\ simp [erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def,
                 arm8_targetTheory.arm8_target_def, arm8_targetTheory.arm8_config_def])
    >- (
      qpat_x_assum `read_bytearray _ _ (λa. if a ∈ _ then SOME (ms1.MEM a) else NONE) = SOME code`
        (mp_tac o MATCH_MP read_bytearray_mem_eq) \\ strip_tac
      \\ irule read_bytearray_imp_bytes_in_mem \\ rpt strip_tac \\ fs []
      \\ first_x_assum drule \\ strip_tac \\ simp []
      \\ `w2n (BM_CAKE_MAIN + n2w i) = 0x400000B0 + i` by
           (`0x400000B0 + i < 18446744073709551616` by decide_tac
            \\ simp [BM_CAKE_MAIN_def, wordsTheory.word_add_n2w, w2n_n2w_64])
      \\ fs [bm_heap_stack_region_def, bm_bitmaps_region_def,
             BM_HEAP_def, BM_STACKEND_def, BM_CAKE_BITMAPS_def,
             wordsTheory.WORD_LO, wordsTheory.WORD_LS]
      \\ decide_tac)
    >- simp [bm_prog_addresses_def, SUBSET_DEF]
    >- simp [bm_prog_addresses_def, SUBSET_DEF]
    >- (
      `bm_end && 7w = 0w` by (
        qpat_assum `BM_CAKE_BITMAPS + n2w (8 * LENGTH data) = bm_end` (SUBST1_TAC o SYM)
        \\ REWRITE_TAC [BM_CAKE_BITMAPS_def, GSYM wordsTheory.word_mul_n2w]
        \\ blastLib.BBLAST_TAC)
      \\ rpt strip_tac
      \\ fs [bm_heap_stack_region_def, bm_bitmaps_region_def,
             BM_HEAP_def, BM_STACKEND_def, BM_CAKE_BITMAPS_def, byte_align_64]
      \\ irule bm_byte_align_in_region \\ simp [])
    >- (
      gen_tac
      \\ `byte_align (byte_align a) = byte_align a` by (simp [byte_align_64] \\ blastLib.BBLAST_TAC)
      \\ simp [GSYM mem_dword_get_byte])
    \\ gen_tac \\ strip_tac
    \\ qabbrev_tac `ad = BM_CAKE_MAIN + n2w (n + LENGTH code)`
    \\ `cbsp + (LENGTH code + 0x400000B0) = w2n cb_end` by (
         qpat_x_assum `cbsp + (LENGTH code + w2n BM_CAKE_MAIN) = w2n cb_end` mp_tac
         \\ PURE_REWRITE_TAC [BM_CAKE_MAIN_def]
         \\ CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV wordsLib.WORD_EVAL_CONV))
         \\ simp [])
    \\ `w2n ad = 0x400000B0 + (n + LENGTH code)` by (
         `0x400000B0 + (n + LENGTH code) < 18446744073709551616` by decide_tac
         \\ simp [Abbr `ad`, BM_CAKE_MAIN_def, wordsTheory.word_add_n2w, w2n_n2w_64])
    \\ simp [bm_prog_addresses_def, bm_code_region_def, bm_heap_stack_region_def,
             bm_bitmaps_region_def, BM_CAKE_MAIN_def, BM_HEAP_def, BM_STACKEND_def,
             BM_CAKE_BITMAPS_def, wordsTheory.WORD_LO, wordsTheory.WORD_LS, dimword_64]
    \\ decide_tac)
  >- simp [BM_HEAP_def, byte_aligned_mod8]
  >- simp [BM_STACKEND_def, byte_aligned_mod8]
  >- simp [BM_CAKE_BITMAPS_def, byte_aligned_mod8]
  >- (simp [BM_HEAP_def, BM_STACKEND_def] \\ EVAL_TAC)
  >- (simp [BM_HEAP_def, BM_STACKEND_def, bytes_in_word_64] \\ EVAL_TAC)
  >- (irule bm_heap_bitmaps_disjoint \\ qpat_x_assum `bm_layout_ok _ _ _` mp_tac
      \\ simp [bm_layout_ok_def, BM_DATA_SLOT_END_def])
  >- (`byte_align BM_HEAP = BM_HEAP` by (simp [BM_HEAP_def, byte_align_64] \\ EVAL_TAC) \\ simp [])
  >- (`byte_align (BM_HEAP + bytes_in_word) = BM_HEAP + 8w` by
        (simp [BM_HEAP_def, bytes_in_word_64, byte_align_64] \\ EVAL_TAC) \\ simp [])
  >- (`byte_align (BM_HEAP + 2w * bytes_in_word) = BM_HEAP + 16w` by
        (simp [BM_HEAP_def, bytes_in_word_64, byte_align_64] \\ EVAL_TAC) \\ simp [])
  >- (simp [Abbr `emc`, erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def,
            arm8_targetTheory.arm8_target_def, erase_el1_fields]
      \\ `byte_align (BM_HEAP + 3w * bytes_in_word) = BM_HEAP + 24w` by
           (simp [BM_HEAP_def, bytes_in_word_64, byte_align_64] \\ EVAL_TAC) \\ simp [])
  >- (simp [Abbr `emc`, erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def,
            arm8_targetTheory.arm8_target_def, erase_el1_fields]
      \\ `byte_align (BM_HEAP + 4w * bytes_in_word) = BM_HEAP + 32w` by
           (simp [BM_HEAP_def, bytes_in_word_64, byte_align_64] \\ EVAL_TAC) \\ simp [])
  >- (
    simp [bm_word_list_exists_0, set_sepTheory.SEP_CLAUSES]
    \\ `bm_bitmaps_region bm_end =
          {a | BM_CAKE_BITMAPS ≤₊ a ∧ a <₊ BM_CAKE_BITMAPS + n2w (8 * LENGTH (MAP ((Word : word64 -> 64 word_loc) o n2w) data))}` by
         simp [bm_bitmaps_region_def]
    \\ pop_assum SUBST1_TAC
    \\ irule word_list_slice
    \\ rpt conj_tac
    >- (
      rpt strip_tac \\ fs [] \\ simp [EL_MAP]
      \\ `byte_align (BM_CAKE_BITMAPS + n2w (8 * i)) = BM_CAKE_BITMAPS + n2w (8 * i)` by (
           `byte_aligned (BM_CAKE_BITMAPS + n2w (8 * i))` by (
             `0x40030018 + 8 * i < 18446744073709551616` by decide_tac
             \\ simp [BM_CAKE_BITMAPS_def, byte_aligned_mod8, wordsTheory.word_add_n2w, w2n_n2w_64]
             \\ `0x40030018 + 8 * i = (134242307 + i) * 8` by decide_tac
             \\ pop_assum SUBST1_TAC \\ simp [])
           \\ fs [alignmentTheory.byte_aligned_def, alignmentTheory.aligned_def,
                  alignmentTheory.byte_align_def])
      \\ simp []
      \\ `mem_dword ms1.MEM (BM_CAKE_BITMAPS + n2w (8 * i)) =
          mem_dword ms0.MEM (BM_CAKE_BITMAPS + n2w (8 * i))` by (
           irule mem_dword_cong_util \\ rpt strip_tac \\ first_x_assum irule
           \\ `0x40030018 + (8 * i + j) < 18446744073709551616` by decide_tac
           \\ `w2n (BM_CAKE_BITMAPS + n2w (8 * i) + n2w j) = 0x40030018 + (8 * i + j)` by
                simp [BM_CAKE_BITMAPS_def, word_add_n2w_n2w, wordsTheory.word_add_n2w, w2n_n2w_64]
           \\ fs [bm_cml_ptrs_region_def, bm_heap_hdr_region_def,
                  BM_CAKE_BITMAPS_def, BM_CML_HEAP_def, BM_HEAP_def,
                  wordsTheory.WORD_LO, wordsTheory.WORD_LS]
           \\ decide_tac)
      \\ simp [])
    >- simp [BM_CAKE_BITMAPS_def, byte_aligned_mod8]
    \\ simp [BM_CAKE_BITMAPS_def, dimword_64] \\ decide_tac)
  >- simp [Abbr `emc`, erase_el1_mc_def, bm_mc_slot_def]
  \\ gen_tac \\ strip_tac
  \\ `i = 2` by (
       qpat_x_assum `mmio_pcs_min_index _ = SOME i` mp_tac
       \\ mp_tac (Q.SPECL [`cb_end`, `bm_end`, `sn`, `rn`, `ffi_if`, `inst_if`] bm_mc_slot_mmio_min)
       \\ simp [Abbr `emc`, erase_el1_mc_def])
  \\ rveq
  \\ simp [Abbr `emc`, erase_el1_mc_def, bm_mc_slot_def, BM_CAKE_MAIN_def,
           lab_to_targetTheory.ffi_offset_def, dimword_64]
QED

Theorem bm_words32_in_mem_pw[local]:
  ∀ws (base:word64) (m:word64 -> word8).
    (∀i. i < LENGTH ws ⇒
      m (base + n2w (4 * i))     = (7 >< 0)   (EL i ws) ∧
      m (base + n2w (4 * i + 1)) = (15 >< 8)  (EL i ws) ∧
      m (base + n2w (4 * i + 2)) = (23 >< 16) (EL i ws) ∧
      m (base + n2w (4 * i + 3)) = (31 >< 24) (EL i ws)) ⇒
    words32_in_mem base ws m
Proof
  Induct \\ simp [words32_in_mem_def]
  \\ rpt strip_tac
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ first_x_assum irule \\ gen_tac \\ strip_tac
  \\ first_x_assum (qspec_then `SUC i` mp_tac)
  \\ simp [word_add_n2w_n2w, arithmeticTheory.MULT_SUC, arithmeticTheory.ADD_CLAUSES]
QED

Theorem bm_read_bytearray_pw[local]:
  ∀(bs:word8 list) (a:word64) (dm:word64 set) (m:word64 -> word8).
    (∀i. i < LENGTH bs ⇒ a + n2w i ∈ dm ∧ m (a + n2w i) = EL i bs) ⇒
    read_bytearray a (LENGTH bs) (λx. if x ∈ dm then SOME (m x) else NONE) = SOME bs
Proof
  Induct \\ simp [miscTheory.read_bytearray_def]
  \\ rpt strip_tac
  \\ `a ∈ dm ∧ m a = h` by (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ simp []
  \\ `read_bytearray (a + 1w) (LENGTH bs) (λx. if x ∈ dm then SOME (m x) else NONE) = SOME bs` by (
       first_x_assum irule \\ gen_tac \\ strip_tac
       \\ first_x_assum (qspec_then `SUC i` mp_tac) \\ simp [word_add_1w_n2w])
  \\ simp []
QED

Theorem bm_dword_bytes_reassemble[local]:
  ∀m (a:word64) (w:word64).
    m a = (7 >< 0) w ∧ m (a + 1w) = (15 >< 8) w ∧ m (a + 2w) = (23 >< 16) w ∧
    m (a + 3w) = (31 >< 24) w ∧ m (a + 4w) = (39 >< 32) w ∧ m (a + 5w) = (47 >< 40) w ∧
    m (a + 6w) = (55 >< 48) w ∧ m (a + 7w) = (63 >< 56) w ⇒
    mem_dword m a = w
Proof
  rpt strip_tac \\ simp [arm8_stepTheory.mem_dword_def] \\ blastLib.BBLAST_TAC
QED

Theorem bm_slot_nonvacuous:
  ∀(code:word8 list) (data:num list).
    0 < LENGTH code ∧ LENGTH code ≤ BM_MAX_CODE_BYTES ∧
    LENGTH data ≤ BM_MAX_BITMAP_WORDS ⇒
    ∃ms0:arm8_state.
      pan_bm_loaded code data ms0 ∧
      ms0.PSTATE.EL = 1w ∧
      ms0.PSTATE.SPS = T ∧
      ms0.TCR_EL1.TBI0 ∧
      ¬ms0.TCR_EL1.TBI1 ∧
      ms0.SCTLR_EL1.SA ∧
      aligned 4 ms0.SP_EL1
Proof
  rpt strip_tac
  \\ qabbrev_tac `cb_begin = bm_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = bm_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = bm_bm_buf_end (LENGTH data)`
  \\ qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac bm_params_props
  \\ impl_tac >- simp []
  \\ simp [LET_THM] \\ strip_tac
  \\ `LENGTH code ≤ 16384 ∧ LENGTH data ≤ 8189` by
       fs [BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def]
  \\ qabbrev_tac `m0 = λa:word64.
       if BM_CAKE_MAIN ≤₊ a ∧ a <₊ cb_begin then
         EL (w2n (a - BM_CAKE_MAIN)) code
       else if BM_CAKE_BITMAPS ≤₊ a ∧ a <₊ bm_end then
         let off = w2n (a - BM_CAKE_BITMAPS) in
         let w : word64 = n2w (EL (off DIV 8) data) in
           if off MOD 8 = 0 then (7 >< 0) w
           else if off MOD 8 = 1 then (15 >< 8) w
           else if off MOD 8 = 2 then (23 >< 16) w
           else if off MOD 8 = 3 then (31 >< 24) w
           else if off MOD 8 = 4 then (39 >< 32) w
           else if off MOD 8 = 5 then (47 >< 40) w
           else if off MOD 8 = 6 then (55 >< 48) w
           else (63 >< 56) w
       else if BM_VENEERS_BASE ≤₊ a ∧ a <₊ BM_CAKE_MAIN then
         let off = w2n (a - BM_VENEERS_BASE) in
         let w = EL (off DIV 4) (bm_slot_veneers cb_begin cb_end bm_end) in
           if off MOD 4 = 0 then (7 >< 0) w
           else if off MOD 4 = 1 then (15 >< 8) w
           else if off MOD 4 = 2 then (23 >< 16) w
           else (31 >< 24) w
       else if BM_SHIM_BASE ≤₊ a ∧ a <₊ BM_SHIM_END then
         let off = w2n (a - BM_SHIM_BASE) in
         let w = EL (off DIV 4) pan_baremetal_shim_words in
           if off MOD 4 = 0 then (7 >< 0) w
           else if off MOD 4 = 1 then (15 >< 8) w
           else if off MOD 4 = 2 then (23 >< 16) w
           else (31 >< 24) w
       else 0w`
  \\ qexists_tac `(ARB:arm8_state) with
       <| PSTATE    := ((ARB:ProcState) with <| EL := 1w; SPS := T |>);
          SCTLR_EL1 := ((ARB:SCTLRType) with <| SA := T; SA0 := F; E0E := F; EE := F; A := F |>);
          TCR_EL1   := ((ARB:TCR_EL1) with <| TBI0 := T; TBI1 := F |>);
          SP_EL1    := BM_STACKEND;
          exception := NoException;
          PC        := BM_SHIM_BASE;
          MEM       := m0 |>`
  \\ simp [pan_bm_loaded_def, LET_THM, el1_state_ok_def]
  \\ rpt conj_tac
  >- (simp [BM_SHIM_BASE_def] \\ EVAL_TAC)
  >- (simp [BM_STACKEND_def] \\ EVAL_TAC)
  >- (
    simp [bm_shim_loaded_def]
    \\ `LENGTH (bm_slot_veneers cb_begin cb_end bm_end) = 44` by simp [bm_slot_veneers_def]
    \\ `LENGTH pan_baremetal_shim_words = 85` by simp [pan_baremetal_shim_words_def]
    \\ conj_tac
    >- (
      irule bm_words32_in_mem_pw \\ rpt strip_tac \\ fs []
      \\ `∀j. j < 4 ⇒
            (BM_VENEERS_BASE + n2w (4 * i + j)) <₊ BM_CAKE_MAIN ∧
            BM_VENEERS_BASE ≤₊ (BM_VENEERS_BASE + n2w (4 * i + j)) ∧
            ¬(BM_CAKE_MAIN ≤₊ (BM_VENEERS_BASE + n2w (4 * i + j))) ∧
            ¬(BM_CAKE_BITMAPS ≤₊ (BM_VENEERS_BASE + n2w (4 * i + j))) ∧
            w2n ((BM_VENEERS_BASE + n2w (4 * i + j)) - BM_VENEERS_BASE) = 4 * i + j` by (
           rpt strip_tac
           \\ `0x40000000 + (4 * i + j) < 18446744073709551616 ∧ 4 * i + j < 18446744073709551616` by decide_tac
           \\ fs [wordsTheory.WORD_ADD_SUB2, w2n_n2w_64]
           \\ fs [BM_VENEERS_BASE_def, BM_CAKE_MAIN_def, BM_CAKE_BITMAPS_def, word64_add_lo_ls]
           \\ decide_tac)
      \\ rpt conj_tac
      \\ (simp [Abbr `m0`]
          \\ first_x_assum (fn th =>
               mp_tac (Q.SPEC `0` th) \\ mp_tac (Q.SPEC `1` th) \\
               mp_tac (Q.SPEC `2` th) \\ mp_tac (Q.SPEC `3` th))
          \\ simp [div_mod_4]))
    \\ irule bm_words32_in_mem_pw \\ rpt strip_tac \\ fs []
    \\ `∀j. j < 4 ⇒
          BM_SHIM_BASE ≤₊ (BM_SHIM_BASE + n2w (4 * i + j)) ∧
          (BM_SHIM_BASE + n2w (4 * i + j)) <₊ BM_SHIM_END ∧
          ¬((BM_SHIM_BASE + n2w (4 * i + j)) <₊ cb_begin) ∧
          ¬(BM_CAKE_BITMAPS ≤₊ (BM_SHIM_BASE + n2w (4 * i + j))) ∧
          ¬((BM_SHIM_BASE + n2w (4 * i + j)) <₊ BM_CAKE_MAIN) ∧
          w2n ((BM_SHIM_BASE + n2w (4 * i + j)) - BM_SHIM_BASE) = 4 * i + j` by (
         rpt strip_tac
         \\ `0x40020000 + (4 * i + j) < 18446744073709551616 ∧ 4 * i + j < 18446744073709551616` by decide_tac
         \\ `w2n (BM_SHIM_BASE + n2w (4 * i + j)) = 0x40020000 + (4 * i + j)` by
              simp [BM_SHIM_BASE_def, wordsTheory.word_add_n2w, w2n_n2w_64]
         \\ fs [wordsTheory.WORD_ADD_SUB2, w2n_n2w_64, wordsTheory.WORD_LO, wordsTheory.WORD_LS,
                BM_SHIM_BASE_def, BM_SHIM_END_def, BM_CAKE_MAIN_def, BM_CAKE_BITMAPS_def]
         \\ decide_tac)
    \\ rpt conj_tac
    \\ (simp [Abbr `m0`]
        \\ first_x_assum (fn th =>
             mp_tac (Q.SPEC `0` th) \\ mp_tac (Q.SPEC `1` th) \\
             mp_tac (Q.SPEC `2` th) \\ mp_tac (Q.SPEC `3` th))
        \\ simp [div_mod_4]))
  >- (
    irule bm_read_bytearray_pw \\ gen_tac \\ strip_tac \\ fs []
    \\ `0x400000B0 + i < 18446744073709551616 ∧ i < 18446744073709551616` by decide_tac
    \\ `w2n (BM_CAKE_MAIN + n2w i) = 0x400000B0 + i` by
         simp [BM_CAKE_MAIN_def, wordsTheory.word_add_n2w, w2n_n2w_64]
    \\ conj_tac
    >- (fs [bm_prog_addresses_def, bm_code_region_def, BM_CAKE_MAIN_def,
            wordsTheory.WORD_LO, wordsTheory.WORD_LS] \\ decide_tac)
    \\ fs [Abbr `m0`, wordsTheory.WORD_ADD_SUB2, w2n_n2w_64, wordsTheory.WORD_LO, wordsTheory.WORD_LS,
           BM_CAKE_MAIN_def]
    \\ decide_tac)
  >- (
    rpt strip_tac \\ fs []
    \\ irule bm_dword_bytes_reassemble
    \\ `∀j. j < 8 ⇒
          BM_CAKE_BITMAPS ≤₊ (BM_CAKE_BITMAPS + n2w (8 * i) + n2w j) ∧
          (BM_CAKE_BITMAPS + n2w (8 * i) + n2w j) <₊ bm_end ∧
          ¬((BM_CAKE_BITMAPS + n2w (8 * i) + n2w j) <₊ cb_begin) ∧
          w2n ((BM_CAKE_BITMAPS + n2w (8 * i) + n2w j) - BM_CAKE_BITMAPS) = 8 * i + j` by (
         gen_tac \\ strip_tac
         \\ `0x40030018 + (8 * i + j) < 18446744073709551616 ∧ 8 * i + j < 18446744073709551616` by decide_tac
         \\ qabbrev_tac `ad = BM_CAKE_BITMAPS + n2w (8 * i) + n2w j`
         \\ `w2n ad = 0x40030018 + (8 * i + j)` by
              simp [Abbr `ad`, word_add_n2w_n2w, BM_CAKE_BITMAPS_def, wordsTheory.word_add_n2w, w2n_n2w_64]
         \\ `w2n (ad - BM_CAKE_BITMAPS) = 8 * i + j` by
              simp [Abbr `ad`, word_add_n2w_n2w, wordsTheory.WORD_ADD_SUB2, w2n_n2w_64]
         \\ `8 * LENGTH data + 0x40030018 = w2n bm_end` by (
              qpat_x_assum `8 * LENGTH data + w2n BM_CAKE_BITMAPS = w2n bm_end` mp_tac
              \\ PURE_REWRITE_TAC [BM_CAKE_BITMAPS_def]
              \\ CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV wordsLib.WORD_EVAL_CONV)) \\ simp [])
         \\ `LENGTH code + 0x400000B0 = w2n cb_begin` by (
              qpat_x_assum `LENGTH code + w2n BM_CAKE_MAIN = w2n cb_begin` mp_tac
              \\ PURE_REWRITE_TAC [BM_CAKE_MAIN_def]
              \\ CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV wordsLib.WORD_EVAL_CONV)) \\ simp [])
         \\ simp [wordsTheory.WORD_LO, wordsTheory.WORD_LS, BM_CAKE_BITMAPS_def, dimword_64]
         \\ decide_tac)
    \\ `BM_CAKE_BITMAPS ≤₊ (BM_CAKE_BITMAPS + n2w (8 * i)) ∧
        (BM_CAKE_BITMAPS + n2w (8 * i)) <₊ bm_end ∧
        ¬((BM_CAKE_BITMAPS + n2w (8 * i)) <₊ cb_begin) ∧
        w2n ((BM_CAKE_BITMAPS + n2w (8 * i)) - BM_CAKE_BITMAPS) = 8 * i` by (
         first_x_assum (qspec_then `0` mp_tac) \\ simp [])
    \\ rpt conj_tac
    \\ (simp [Abbr `m0`]
        \\ first_x_assum (fn th =>
             EVERY (map (fn k => mp_tac (Q.SPEC k th)) [`1`, `2`, `3`, `4`, `5`, `6`, `7`]))
        \\ simp [div_mod_8]))
  \\ simp [BM_STACKEND_def] \\ EVAL_TAC
QED

(* ---- 2. Bare-Metal EL1h Compilation Lift ---- *)

Theorem pan_bm_compile_exact_slot:
  ∀sn rn pan_code code data info smax oracle mc0 ms0 ms1 (ffi:'ffi ffi_state) ffi_if inst_if evs.
    pan_compiled_slot_ok sn rn pan_code code data info smax oracle mc0 ∧
    pan_bm_loaded code data ms0 ∧
    bm_det_run 49 ms0 ms1 ∧
    bm_interfer_ok_slot (bm_cb_end (LENGTH code)) (bm_bm_buf_end (LENGTH data))
      (bm_cbspace (LENGTH code)) [ExtCall sn; ExtCall rn] (el1_bits_of ms1) ffi_if inst_if ∧
    panSem$semantics_decls (bm_pan_init_state ms1.MEM ffi) «main» pan_code =
      Terminate Success evs ⇒
    let cb_end = bm_cb_end (LENGTH code) in
    let bm_end = bm_bm_buf_end (LENGTH data) in
    let rmc = bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if) in
      rmc.target = arm8_target_el1 (el1_bits_of ms1) ∧
      ¬machine_sem rmc ffi ms1 Fail ∧
      (∀j. FST (targetSem$evaluate rmc ffi j ms1) ≠ Error) ∧
      (∃ck ms_end st_end.
         targetSem$evaluate rmc ffi ck ms1 = (Halt Success, ms_end, st_end) ∧
         st_end.io_events = evs) ∧
      (∀ck t ms_end st_end.
         targetSem$evaluate rmc ffi ck ms1 = (Halt t, ms_end, st_end) ⇒
         t = Success ∧ st_end.io_events = evs)
Proof
  rpt strip_tac
  \\ fs [pan_compiled_slot_ok_def]
  \\ simp [LET_THM]
  \\ qabbrev_tac `cb_begin = bm_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = bm_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = bm_bm_buf_end (LENGTH data)`
  \\ qabbrev_tac `cbsp = bm_cbspace (LENGTH code)`
  \\ qabbrev_tac `c = backend$set_oracle pan_arm8_config oracle`
  \\ `info.lab_conf.ffi_names = SOME [ffi$ExtCall sn; ffi$ExtCall rn]` by (
       drule (REWRITE_RULE [GSYM AND_IMP_INTRO] compile_prog_max_imp_ffi_names)
       \\ disch_then (qspec_then `[sn; rn]` mp_tac)
       \\ simp [Abbr `c`, backendTheory.set_oracle_def, panCompileCvTheory.pan_arm8_config_def]
       \\ EVAL_TAC)
  \\ `bm_layout_ok cb_begin cb_end bm_end` by (
       fs [pan_bm_loaded_def, LET_THM]
       \\ qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac bm_params_props
       \\ simp [LET_THM])
  \\ `el1_bits_of ms1 = el1_bits_of ms0` by (
       fs [pan_bm_loaded_def, LET_THM]
       \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `ms0`] mp_tac bm_startup_run_slot
       \\ impl_tac >- simp [] \\ strip_tac
       \\ `ms1' = ms1` by metis_tac [bm_det_run_unique] \\ pop_assum SUBST_ALL_TAC \\ simp [])
  \\ qspecl_then [`sn`, `rn`, `code`, `data`, `info.lab_conf.ffi_names`,
                  `ms0`, `ms1`, `ffi_if`, `inst_if`, `stack_removeProof$addresses BM_HEAP 32768`]
       mp_tac bm_slot_installed_exact
  \\ impl_tac >- fs []
  \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `mc1 = bm_mc_slot cb_end bm_end [ffi$ExtCall sn; ffi$ExtCall rn] ffi_if inst_if`
  \\ qabbrev_tac `emc = erase_el1_mc (el1_bits_of ms0) mc1`
  \\ qabbrev_tac `rmc = bm_el1_mc (el1_bits_of ms0) mc1`
  \\ `emc.target.config = arm8_config` by
       simp [Abbr `emc`, erase_el1_mc_def, Abbr `mc1`, bm_mc_slot_def,
             arm8_target_exact_def, arm8_targetTheory.arm8_target_def]
  \\ `pan_to_targetProof$compile_prog_max c emc pan_code = (SOME (code, data, info), SOME smax)` by (
       `mc0.target.config = emc.target.config` by simp []
       \\ metis_tac [compile_prog_max_mc_cong])
  \\ `backend_config_ok arm8_config c` by simp [Abbr `c`, panCompileCvTheory.pan_arm8_config_set_oracle_ok]
  \\ `mc_conf_ok emc` by simp [Abbr `emc`, Abbr `mc1`, bm_erase_mc_conf_ok_slot]
  \\ `mc_init_ok arm8_config c emc` by (
       simp [Abbr `c`, Abbr `emc`, Abbr `mc1`, bm_erase_mc_init_ok_slot])
  \\ `heap_regs c.stack_conf.reg_names = (1, 3)` by
       (simp [Abbr `c`, backendTheory.set_oracle_def] \\ EVAL_TAC)
  \\ `OPTION_ALL (EVERY (λx. ∃s. x = ffi$ExtCall s)) c.lab_conf.ffi_names` by
       (simp [Abbr `c`, backendTheory.set_oracle_def] \\ EVAL_TAC)
  \\ `arm8_config.ISA ≠ Ag32 ∧ arm8_config.big_endian = F` by EVAL_TAC
  \\ `emc.target.get_reg (erase_el1 ms1) emc.len_reg = BM_HEAP ∧
      emc.target.get_reg (erase_el1 ms1) emc.ptr2_reg = BM_STACK ∧
      emc.target.get_reg (erase_el1 ms1) emc.len2_reg = BM_STACKEND` by
       simp [Abbr `emc`, Abbr `mc1`, erase_el1_mc_def, bm_mc_slot_def, arm8_target_exact_def,
             arm8_targetTheory.arm8_target_def, erase_el1_fields]
  \\ qabbrev_tac `s_pan = bm_pan_init_state ms1.MEM ffi`
  \\ `pan_to_wordProof$globals_allocatable s_pan pan_code` by (
       irule bm_globals_allocatable_empty \\ simp [Abbr `s_pan`, bm_pan_init_state_def])
  \\ `smax < FST (backendProof$read_limits arm8_config c emc (erase_el1 ms1))` by (
       qspecl_then [`cb_end`, `bm_end`, `sn`, `rn`, `el1_bits_of ms0`, `ffi_if`, `inst_if`, `oracle`, `ms1`]
         mp_tac bm_slot_read_limits_gt_32000
       \\ simp [Abbr `c`, Abbr `emc`, Abbr `mc1`])
  \\ `c.data_conf = pan_arm8_config.data_conf` by simp [Abbr `c`, backendTheory.set_oracle_def]
  \\ `backend_common$word_shift 64 + 1 = 4` by EVAL_TAC
  \\ `semantics_decls s_pan «main» pan_code = Terminate Success evs` by simp [Abbr `s_pan`]
  \\ `s_pan.code = FEMPTY ∧ s_pan.locals = FEMPTY ∧ s_pan.globals = FEMPTY ∧
      s_pan.eshapes = FEMPTY ∧ s_pan.base_addr = BM_HEAP ∧ s_pan.top_addr = BM_STACK ∧
      s_pan.memaddrs = addresses BM_HEAP 32768 ∧ s_pan.sh_memaddrs = ∅ ∧
      s_pan.ffi = ffi ∧ s_pan.be = F ∧
      s_pan.memory = (λa. Word (mem_dword ms1.MEM (byte_align a)))` by
       simp [Abbr `s_pan`, bm_pan_init_state_def]
  \\ `machine_sem emc ffi (erase_el1 ms1) ⊆ {Terminate Success evs}` by (
       qspecl_then [`«main»`, `SOME smax`, `s_pan`, `pan_code`, `data`, `erase_el1 ms1`, `emc`,
                    `32768`, `0`, `ffi`, `0`, `cbsp`, `info`, `c`, `code`,
                    `BM_STACKEND - bytes_in_word * n2w stack_remove$max_stack_alloc`,
                    `BM_HEAP + bytes_in_word * n2w stack_remove$max_stack_alloc`]
         mp_tac (GEN_ALL pan_to_targetProofTheory.pan_to_target_compile_semantics)
       \\ impl_tac
       >- (simp [bm_slot_heap_arith, wordsTheory.dimindex_64, dimword_64, LET_THM]
           \\ simp [BM_HEAP_def, BM_STACK_def, BM_STACKEND_def, bytes_in_word_64,
                    panCompileCvTheory.pan_arm8_config_def]
           \\ EVAL_TAC)
       \\ simp [panCompileCvTheory.extend_with_resource_limit_elim])
  \\ `∀b. machine_sem emc ffi (erase_el1 ms1) b ⇒ b = Terminate Success evs` by (
       qpat_x_assum `machine_sem emc ffi (erase_el1 ms1) ⊆ _`
         (mp_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF])
       \\ simp [IN_DEF])
  \\ `¬machine_sem emc ffi (erase_el1 ms1) Fail` by (
       strip_tac
       \\ qpat_x_assum `∀b. machine_sem emc _ _ b ⇒ _` drule \\ simp [])
  \\ `machine_sem rmc ffi ms1 = machine_sem emc ffi (erase_el1 ms1)` by (
       qspecl_then [`mc1`, `el1_bits_of ms0`, `ffi`, `ms1`] mp_tac machine_sem_el1_eq_exact
       \\ impl_tac
       >- (
         fs [Abbr `rmc`, Abbr `emc`, Abbr `mc1`]
         \\ rpt conj_tac
         >- simp [bm_mc_slot_def]
         >- simp [bm_mc_slot_def]
         >- (irule bm_mc_slot_lo55 \\ qexists_tac `cb_begin` \\ simp [])
         >- fs [el1_state_ok_def, el1_sp_ok_def, el1_mode_ok_def]
         >- gvs [bm_interfer_ok_slot_def, LET_THM, bm_mc_slot_def]
         \\ gvs [bm_interfer_ok_slot_def, LET_THM, bm_mc_slot_def])
       \\ simp [Abbr `rmc`, Abbr `emc`])
  \\ `¬machine_sem rmc ffi ms1 Fail` by simp []
  \\ rpt conj_tac
  >- simp [Abbr `rmc`, bm_el1_mc_def]
  >- simp []
  >- (qpat_x_assum `¬machine_sem rmc _ _ Fail` mp_tac \\ simp [targetSemTheory.machine_sem_def])
  >- (
    qspecl_then [`rmc`, `ffi`, `ms1`] strip_assume_tac
      (Q.GENL [`mc`, `st`, `ms`] targetPropsTheory.machine_sem_total)
    \\ rename1 `machine_sem rmc ffi ms1 beh`
    \\ `beh = Terminate Success evs` by (
         qpat_x_assum `machine_sem rmc ffi ms1 = _` (fn th => fs [th])
         \\ first_x_assum drule \\ simp [])
    \\ rveq \\ fs [targetSemTheory.machine_sem_def] \\ metis_tac [])
  \\ rpt gen_tac \\ strip_tac
  \\ `machine_sem rmc ffi ms1 (Terminate t st_end.io_events)` by
       (simp [targetSemTheory.machine_sem_def] \\ metis_tac [])
  \\ `Terminate t st_end.io_events = Terminate Success evs` by (
       qpat_x_assum `machine_sem rmc ffi ms1 = _` (fn th => fs [th])
       \\ first_x_assum drule \\ simp [])
  \\ fs []
QED

(* ---- 3. Bare-Metal Single-Step Evaluation Cases & Helpers ---- *)

Theorem shift_mk_bm_ffi_if[local]:
  ∀cb_begin cb_end bm_end P.
    shift_seq 1 (mk_bm_ffi_if_slot cb_begin cb_end bm_end P) =
    mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + 1))
Proof
  rpt gen_tac \\ simp [FUN_EQ_THM, pairTheory.FORALL_PROD, miscTheory.shift_seq_def, mk_bm_ffi_if_slot_def]
QED

Theorem shift_mk_bm_inst_if[local]:
  ∀cb_begin cb_end bm_end Q.
    shift_seq 1 (mk_bm_inst_if_slot cb_begin cb_end bm_end Q) =
    mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + 1))
Proof
  rpt gen_tac \\ simp [FUN_EQ_THM, pairTheory.FORALL_PROD, miscTheory.shift_seq_def,
                       mk_bm_inst_if_slot_def, bm_real_install_if_def]
QED

Theorem mk_bm_ffi_if_pc[local]:
  ∀cb_begin cb_end bm_end P k idx new_bs s.
    (mk_bm_ffi_if_slot cb_begin cb_end bm_end P k (idx, new_bs, s)).PC = s.REG 30w
Proof
  rpt gen_tac \\ simp [mk_bm_ffi_if_slot_def]
  \\ IF_CASES_TAC
  >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [bm_ffi_return_ok_def])
  \\ simp [bm_canonical_ffi_post_def]
QED

Theorem mk_bm_inst_if_pc[local]:
  ∀cb_begin cb_end bm_end Q k bytes s.
    (mk_bm_inst_if_slot cb_begin cb_end bm_end Q k (bytes, s)).PC = s.REG 30w
Proof
  rpt gen_tac \\ simp [mk_bm_inst_if_slot_def]
  \\ IF_CASES_TAC
  >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [bm_install_return_ok_def])
  \\ simp [bm_real_install_if_def]
QED

Theorem mk_bm_ffi_if_select[local]:
  ∀cb_begin cb_end bm_end P k idx new_bs s s_tgt.
    (∀s'. P k idx new_bs s s' ⇔ s' = s_tgt) ∧
    bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s_tgt ⇒
    mk_bm_ffi_if_slot cb_begin cb_end bm_end P k (idx, new_bs, s) = s_tgt
Proof
  rpt strip_tac \\ simp [mk_bm_ffi_if_slot_def] \\ SELECT_ELIM_TAC \\ simp []
QED

Theorem mk_bm_inst_if_select[local]:
  ∀cb_begin cb_end bm_end Q k bytes s s_tgt.
    (∀s'. Q k bytes s s' ⇔ s' = s_tgt) ∧
    bm_install_return_ok cb_begin cb_end bm_end bytes s s_tgt ⇒
    mk_bm_inst_if_slot cb_begin cb_end bm_end Q k (bytes, s) = s_tgt
Proof
  rpt strip_tac \\ simp [mk_bm_inst_if_slot_def] \\ SELECT_ELIM_TAC \\ simp []
QED

Theorem bm_ffi_call_send[local]:
  ∀ffi bytes bytes2.
    ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ⇒
    ∃ffi' new_bs.
      call_FFI ffi (ExtCall «send64») bytes bytes2 = FFI_return ffi' new_bs ∧
      ffi'.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
      LENGTH new_bs = LENGTH bytes2 ∧
      ffi'.io_events = ffi.io_events ++ [IO_event (ExtCall «send64») bytes (ZIP (bytes2, new_bs))] ∧
      (LENGTH bytes2 < 65 ⇒
         new_bs = bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state ∧
         sent_frames_of 64 «send64» ffi'.io_events = sent_frames_of 64 «send64» ffi.io_events) ∧
      (65 ≤ LENGTH bytes2 ⇒
         let frame = TAKE 64 (DROP 1 bytes2) in
         sent_frames_of 64 «send64» ffi'.io_events = sent_frames_of 64 «send64» ffi.io_events ++ [frame] ∧
         (ffi.ffi_state.write_limit = NONE ⇒
            new_bs = 0w :: DROP 1 bytes2 ∧
            ffi'.ffi_state = ffi.ffi_state with outputs := ffi.ffi_state.outputs ++ [frame]))
Proof
  rpt strip_tac
  \\ simp [ffiTheory.call_FFI_def]
  \\ fs [frame_ffi_oracle_def]
  \\ (Cases_on `LENGTH bytes2 < 65` \\ simp [])
  >- simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
  \\ (Cases_on `ffi.ffi_state.write_limit` \\ simp [])
  >- (
    `LENGTH (0w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP])
  \\ (Cases_on `x` \\ simp [])
  >- (
    `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP])
  \\ `LENGTH (0w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
  \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP]
QED

Theorem bm_ffi_call_recv[local]:
  ∀ffi bytes bytes2.
    ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ⇒
    ∃ffi' new_bs.
      call_FFI ffi (ExtCall «recv64») bytes bytes2 = FFI_return ffi' new_bs ∧
      ffi'.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
      LENGTH new_bs = LENGTH bytes2 ∧
      ffi'.io_events = ffi.io_events ++ [IO_event (ExtCall «recv64») bytes (ZIP (bytes2, new_bs))] ∧
      sent_frames_of 64 «send64» ffi'.io_events = sent_frames_of 64 «send64» ffi.io_events ∧
      (LENGTH bytes2 < 65 ⇒
         new_bs = bytes2 ∧ ffi'.ffi_state = ffi.ffi_state) ∧
      (65 ≤ LENGTH bytes2 ∧ ffi.ffi_state.inputs = [] ⇒
         new_bs = 1w :: DROP 1 bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state ∧
         event_is_err 64 (IO_event (ExtCall «recv64») bytes (ZIP (bytes2, new_bs)))) ∧
      (∀f fs. 65 ≤ LENGTH bytes2 ∧ ffi.ffi_state.inputs = f :: fs ∧ LENGTH f = 64 ⇒
         new_bs = 0w :: f ++ DROP 65 bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state with inputs := fs)
Proof
  rpt strip_tac
  \\ simp [ffiTheory.call_FFI_def]
  \\ fs [frame_ffi_oracle_def]
  \\ (Cases_on `LENGTH bytes2 < 65` \\ simp [])
  >- simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
  \\ (Cases_on `ffi.ffi_state.inputs` \\ simp [])
  >- (
    `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP, event_is_err_def]
    \\ Cases_on `bytes2` \\ fs [listTheory.ZIP])
  \\ (Cases_on `LENGTH h = 64` \\ simp [])
  >- (
    `LENGTH (0w :: h ++ DROP 65 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP])
  \\ `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
  \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
QED

Theorem bm_eval_step_cases[local]:
  ∀cb_begin cb_end bm_end B P Q ffi s.
    let emc = bm_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                             (mk_bm_ffi_if_slot cb_begin cb_end bm_end P)
                             (mk_bm_inst_if_slot cb_begin cb_end bm_end Q)) in
      bm_layout_ok cb_begin cb_end bm_end ∧
      el1_state_ok s ∧ el1_bits_of s = B ∧
      bm_shim_loaded cb_begin cb_end bm_end s.MEM ∧
      ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
      (∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error) ⇒
      (s.PC ∈ bm_prog_addresses cb_end bm_end ∧ s.PC ≠ BM_FFISEND_VENEER ∧ s.PC ≠ BM_FFIRECV_VENEER ⇒
         ¬is_svc0_at s ∧ ¬is_uart_mmio_pc s.PC ∧
         NextStateARM8 s = SOME (arm8$Next s) ∧
         el1_state_ok (arm8$Next s) ∧ el1_bits_of (arm8$Next s) = B ∧
         bm_shim_loaded cb_begin cb_end bm_end (arm8$Next s).MEM ∧
         (∀k. targetSem$evaluate emc ffi (SUC k) s = targetSem$evaluate emc ffi k (arm8$Next s))) ∧
      (s.PC = BM_EXIT_VENEER ⇒
         ∀k. targetSem$evaluate emc ffi (SUC k) s =
             (if s.REG 0w = 0w then Halt Success else Halt Resource_limit_hit, s, ffi)) ∧
      (s.PC = BM_INSTALL_VENEER ⇒
         aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
         ∃bytes.
           read_bytearray (s.REG 0w) (w2n (s.REG 1w))
             (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes) ∧
      (s.PC = BM_FFISEND_VENEER ∨ s.PC = BM_FFIRECV_VENEER ⇒
         aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
         ∃bytes bytes2.
           read_bytearray (s.REG 0w) (w2n (s.REG 1w))
             (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
           read_bytearray (s.REG 2w) (w2n (s.REG 3w))
             (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2) ∧
      ((s.PC ∈ bm_prog_addresses cb_end bm_end ∧ s.PC ≠ BM_FFISEND_VENEER ∧ s.PC ≠ BM_FFIRECV_VENEER) ∨
       s.PC = BM_EXIT_VENEER ∨ s.PC = BM_INSTALL_VENEER ∨
       s.PC = BM_FFISEND_VENEER ∨ s.PC = BM_FFIRECV_VENEER)
Proof
  rpt gen_tac \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `emc = bm_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                           (mk_bm_ffi_if_slot cb_begin cb_end bm_end P)
                           (mk_bm_inst_if_slot cb_begin cb_end bm_end Q))`
  \\ drule bm_regions_disjoint_slot \\ strip_tac
  \\ drule bm_veneer_facts_slot \\ strip_tac
  \\ rpt conj_tac
  >- (
    strip_tac
    \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC 0` mp_tac)
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
             arm8_target_el1_def, arm8_targetTheory.arm8_target_def, targetSemTheory.apply_oracle_def]
    \\ Cases_on `encoded_bytes_in_mem arm8_config s.PC s.MEM (bm_prog_addresses cb_end bm_end)` \\ simp []
    \\ IF_CASES_TAC \\ fs [] \\ strip_tac
    \\ rpt conj_tac
    >- (irule encoded_bytes_in_mem_not_svc0 \\ qexists_tac `bm_prog_addresses cb_end bm_end` \\ simp [])
    >- (simp [arm8_stepTheory.NextStateARM8_def] \\ fs [el1_state_ok_def])
    >- (irule (iffRL bm_shim_loaded_cong) \\ qexists_tac `s.MEM` \\ simp []
        \\ rpt strip_tac
        \\ qpat_x_assum `∀x. x ∉ bm_prog_addresses _ _ ⇒ _` (qspec_then `a` mp_tac)
        \\ impl_tac >- metis_tac [] \\ simp [])
    \\ gen_tac
    \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
             arm8_target_el1_def, arm8_targetTheory.arm8_target_def, targetSemTheory.apply_oracle_def]
    \\ `shift_seq 1 (K I : num -> arm8_state -> arm8_state) = K I` by
         simp [FUN_EQ_THM, miscTheory.shift_seq_def]
    \\ simp [])
  >- (
    strip_tac \\ gen_tac
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
             arm8_target_el1_def, arm8_targetTheory.arm8_target_def])
  >- (
    strip_tac
    \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC (SUC 0)` mp_tac)
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
             arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
             targetSemTheory.read_ffi_bytearray_def]
    \\ Cases_on `read_bytearray (s.REG 0w) (w2n (s.REG 1w))
                   (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
    \\ rename1 `read_bytearray (s.REG 0w) _ _ = SOME bytes`
    \\ qabbrev_tac `ms_post = mk_bm_inst_if_slot cb_begin cb_end bm_end Q 0 (bytes, s)`
    \\ `ms_post.PC = s.REG 30w` by simp [Abbr `ms_post`, mk_bm_inst_if_pc]
    \\ simp [Once targetSemTheory.evaluate_def, targetSemTheory.apply_oracle_def,
             bm_el1_mc_def, bm_mc_slot_def, arm8_target_el1_def, arm8_targetTheory.arm8_target_def]
    \\ (Cases_on `s.REG 30w = BM_EXIT_VENEER` \\ simp [])
    >- (simp [BM_EXIT_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w = BM_INSTALL_VENEER` \\ simp [])
    >- (simp [BM_INSTALL_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w ∈ bm_prog_addresses cb_end bm_end` \\ simp [])
    >- (
      `s.REG 30w ≠ BM_FFISEND_VENEER ∧ s.REG 30w ≠ BM_FFIRECV_VENEER` by metis_tac []
      \\ simp []
      \\ Cases_on `encoded_bytes_in_mem arm8_config (s.REG 30w) ms_post.MEM (bm_prog_addresses cb_end bm_end)` \\ simp []
      \\ Cases_on `el1_state_ok ms_post` \\ simp []
      \\ strip_tac
      \\ qpat_x_assum `el1_state_ok ms_post` mp_tac \\ simp [el1_state_ok_def])
    \\ (Cases_on `s.REG 30w = BM_FFISEND_VENEER` \\ simp [miscTheory.find_index_def])
    >- (simp [BM_FFISEND_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w = BM_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def])
    \\ simp [BM_FFIRECV_VENEER_def, untagged_def] \\ EVAL_TAC)
  >- (
    disch_tac
    \\ `s.PC ∉ bm_prog_addresses cb_end bm_end ∧ s.PC ≠ BM_EXIT_VENEER ∧ s.PC ≠ BM_INSTALL_VENEER` by metis_tac []
    \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC (SUC 0)` mp_tac)
    \\ (Cases_on `s.PC = BM_FFISEND_VENEER` \\ fs [])
    \\ (simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
              arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
              targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
              targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def]
        \\ Cases_on `read_bytearray (s.REG 0w) (w2n (s.REG 1w))
                       (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
        \\ rename1 `read_bytearray (s.REG 0w) _ _ = SOME bytes`
        \\ Cases_on `read_bytearray (s.REG 2w) (w2n (s.REG 3w))
                       (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
        \\ rename1 `read_bytearray (s.REG 2w) _ _ = SOME bytes2`
        \\ (qspecl_then [`ffi`, `bytes`, `bytes2`] mp_tac bm_ffi_call_send
            \\ impl_tac >- simp [] \\ strip_tac)
        \\ (qspecl_then [`ffi`, `bytes`, `bytes2`] mp_tac bm_ffi_call_recv
            \\ impl_tac >- simp [] \\ strip_tac)
        \\ simp []
        \\ qmatch_goalsub_abbrev_tac `evaluate _ _ _ ms_post`
        \\ `ms_post.PC = s.REG 30w` by simp [Abbr `ms_post`, mk_bm_ffi_if_pc]
        \\ simp [Once targetSemTheory.evaluate_def, targetSemTheory.apply_oracle_def,
                 arm8_targetTheory.arm8_target_def]
        \\ (Cases_on `s.REG 30w = BM_EXIT_VENEER` \\ simp [])
        >- (simp [BM_EXIT_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w = BM_INSTALL_VENEER` \\ simp [])
        >- (simp [BM_INSTALL_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w ∈ bm_prog_addresses cb_end bm_end` \\ simp [])
        >- (
          `s.REG 30w ≠ BM_FFISEND_VENEER ∧ s.REG 30w ≠ BM_FFIRECV_VENEER` by metis_tac []
          \\ simp []
          \\ Cases_on `encoded_bytes_in_mem arm8_config (s.REG 30w) ms_post.MEM (bm_prog_addresses cb_end bm_end)` \\ simp []
          \\ Cases_on `el1_state_ok ms_post` \\ simp []
          \\ strip_tac
          \\ qpat_x_assum `el1_state_ok ms_post` mp_tac \\ simp [el1_state_ok_def])
        \\ (Cases_on `s.REG 30w = BM_FFISEND_VENEER` \\ simp [miscTheory.find_index_def])
        >- (simp [BM_FFISEND_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w = BM_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def])
        \\ simp [BM_FFIRECV_VENEER_def, untagged_def] \\ EVAL_TAC))
  \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC 0` mp_tac)
  \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
           arm8_target_el1_def, arm8_targetTheory.arm8_target_def]
  \\ Cases_on `s.PC ∈ bm_prog_addresses cb_end bm_end ∧ s.PC ≠ BM_FFISEND_VENEER ∧ s.PC ≠ BM_FFIRECV_VENEER` \\ simp []
  \\ Cases_on `s.PC = BM_EXIT_VENEER` \\ simp []
  \\ Cases_on `s.PC = BM_INSTALL_VENEER` \\ simp []
  \\ Cases_on `s.PC = BM_FFISEND_VENEER` \\ simp [miscTheory.find_index_def]
  \\ Cases_on `s.PC = BM_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def]
QED


(* ---- 4. Bare-Metal Unconditional Liveness under PL011 UART0 MMIO ---- *)

Definition bm_live_ffi_P_def:
  bm_live_ffi_P (cb_end:word64) (bm_end:word64)
                (k:num) (idx:num) (new_bs:word8 list)
                (s:arm8_state) (s':arm8_state) ⇔
    (idx = 0 ∧
     ∃bytes2.
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       (w2n (s.REG 3w) < 65 ⇒
          ∀inp out. RTC uart_step_rel (inp, out, s) (inp, out, s')) ∧
       (65 ≤ w2n (s.REG 3w) ⇒
          ∀inp out. RTC uart_step_rel (inp, out, s) (inp, out ++ TAKE 64 (DROP 1 bytes2), s'))) ∨
    (idx = 1 ∧
     ∃bytes2.
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       (w2n (s.REG 3w) < 65 ⇒
          ∀inp out. RTC uart_step_rel (inp, out, s) (inp, out, s')) ∧
       (65 ≤ w2n (s.REG 3w) ∧ HD new_bs = 0w ⇒
          ∀rest out. RTC uart_step_rel (TAKE 64 (DROP 1 new_bs) ++ rest, out, s) (rest, out, s')))
End

Definition bm_live_inst_Q_def:
  bm_live_inst_Q (k:num) (bytes:word8 list) (s:arm8_state) (s':arm8_state) ⇔
    ∀inp out. RTC uart_step_rel (inp, out, s) (inp, out, s')
End

Theorem shift_bm_live_ffi_P[local]:
  ∀cb_begin cb_end bm_end.
    shift_seq 1 (mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end)) =
    mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end)
Proof
  rpt gen_tac \\ simp [shift_mk_bm_ffi_if]
  \\ AP_TERM_TAC \\ simp [FUN_EQ_THM, bm_live_ffi_P_def]
QED

Theorem shift_bm_live_inst_Q[local]:
  ∀cb_begin cb_end bm_end.
    shift_seq 1 (mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q) =
    mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q
Proof
  rpt gen_tac \\ simp [shift_mk_bm_inst_if]
  \\ AP_TERM_TAC \\ simp [FUN_EQ_THM, bm_live_inst_Q_def]
QED

Theorem bm_stop_after_err_prefix_eq[local]:
  ∀es1 es2.
    es1 ≼ es2 ∧ stop_after_err 64 es2 ∧ (∃e. MEM e es1 ∧ event_is_err 64 e) ⇒
    es2 = es1
Proof
  Induct \\ simp []
  \\ rpt strip_tac
  \\ Cases_on `es2` \\ fs [stop_after_err_def]
  \\ rveq
  \\ Cases_on `event_is_err 64 h` \\ fs []
  \\ first_x_assum irule \\ simp [] \\ metis_tac []
QED

Theorem bm_event_not_err_short[local]:
  ∀nm bytes bytes2 new_bs.
    LENGTH bytes2 < 65 ∧ LENGTH new_bs = LENGTH bytes2 ⇒
    ¬event_is_err 64 (IO_event (ExtCall nm) bytes (ZIP (bytes2, new_bs)))
Proof
  rpt strip_tac \\ fs [event_is_err_def, listTheory.LENGTH_ZIP]
QED

Theorem bm_event_not_err_ok[local]:
  ∀nm bytes bytes2 rest.
    LENGTH (0w :: rest) = LENGTH bytes2 ⇒
    ¬event_is_err 64 (IO_event (ExtCall nm) bytes (ZIP (bytes2, 0w :: rest)))
Proof
  rpt strip_tac \\ Cases_on `bytes2` \\ fs [event_is_err_def, listTheory.ZIP]
QED

Theorem mk_bm_inst_if_slot_sat[local]:
  ∀cb_begin cb_end bm_end Q k bytes s.
    (∃s'. Q k bytes s s' ∧ bm_install_return_ok cb_begin cb_end bm_end bytes s s') ⇒
    Q k bytes s (mk_bm_inst_if_slot cb_begin cb_end bm_end Q k (bytes, s)) ∧
    bm_install_return_ok cb_begin cb_end bm_end bytes s
      (mk_bm_inst_if_slot cb_begin cb_end bm_end Q k (bytes, s))
Proof
  rpt strip_tac \\ simp [mk_bm_inst_if_slot_def]
  \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ metis_tac [])
  \\ metis_tac []
QED

Theorem mk_bm_ffi_if_slot_sat[local]:
  ∀cb_begin cb_end bm_end P k idx new_bs s.
    (∃s'. P k idx new_bs s s' ∧ bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s') ⇒
    P k idx new_bs s (mk_bm_ffi_if_slot cb_begin cb_end bm_end P k (idx, new_bs, s)) ∧
    bm_ffi_return_ok cb_begin cb_end bm_end new_bs s
      (mk_bm_ffi_if_slot cb_begin cb_end bm_end P k (idx, new_bs, s))
Proof
  rpt strip_tac \\ simp [mk_bm_ffi_if_slot_def]
  \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ metis_tac [])
  \\ metis_tac []
QED

Theorem bm_liveness_eval_rtc[local]:
  ∀ck cb_begin cb_end bm_end B ffi s rem_in sent_so_far ms_end st_end.
    let emc = bm_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                             (mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end))
                             (mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q)) in
      bm_layout_ok cb_begin cb_end bm_end ∧
      el1_state_ok s ∧ el1_bits_of s = B ∧
      bm_shim_loaded cb_begin cb_end bm_end s.MEM ∧
      ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
      ffi.ffi_state = <| inputs := rem_in; outputs := sent_so_far; write_limit := NONE |> ∧
      EVERY (λf. LENGTH f = 64) rem_in ∧
      sent_frames_of 64 «send64» ffi.io_events = sent_so_far ∧
      (∀e. MEM e ffi.io_events ⇒ ¬event_is_err 64 e) ∧
      stop_after_err 64 st_end.io_events ∧
      (∃e. MEM e st_end.io_events ∧ event_is_err 64 e) ∧
      (∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error) ∧
      targetSem$evaluate emc ffi ck s = (Halt Success, ms_end, st_end) ⇒
      ∃s_wait.
        RTC uart_step_rel
          (FLAT rem_in, FLAT sent_so_far, s)
          ([], FLAT (sent_frames_of 64 «send64» st_end.io_events), s_wait) ∧
        el1_state_ok s_wait
Proof
  CONV_TAC (STRIP_QUANT_CONV (REWR_CONV LET_THM THENC BETA_CONV))
  \\ Induct_on `ck`
  >- (rpt strip_tac \\ pop_assum (mp_tac o ONCE_REWRITE_RULE [targetSemTheory.evaluate_def]) \\ simp [])
  \\ rpt gen_tac \\ strip_tac
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `bm_live_ffi_P cb_end bm_end`,
                  `bm_live_inst_Q`, `ffi`, `s`]
       (mp_tac o SIMP_RULE std_ss [LET_THM]) bm_eval_step_cases
  \\ impl_tac >- simp []
  \\ qabbrev_tac `emc = bm_el1_mc B (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                           (mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end))
                           (mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q))`
  \\ strip_tac
  >- (
    (* Case 1: Normal EL1h ARM8 instruction in prog_addresses *)
    qpat_x_assum `s.PC ∈ bm_prog_addresses _ _ ∧ _ ⇒ _` mp_tac
    \\ impl_tac >- simp [] \\ strip_tac
    \\ `uart_step_rel (FLAT rem_in, FLAT sent_so_far, s) (FLAT rem_in, FLAT sent_so_far, arm8$Next s)` by
         simp [uart_step_rel_def]
    \\ `∀j. FST (targetSem$evaluate emc ffi j (arm8$Next s)) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ `targetSem$evaluate emc ffi ck (arm8$Next s) = (Halt Success, ms_end, st_end)` by fs []
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi`, `arm8$Next s`,
                                   `rem_in`, `sent_so_far`, `ms_end`, `st_end`] mp_tac)
    \\ impl_tac >- (fs [Abbr `emc`] \\ qexists_tac `e` \\ simp [])
    \\ strip_tac
    \\ qexists_tac `s_wait` \\ simp []
    \\ irule relationTheory.RTC_RTC
    \\ qexists_tac `(FLAT rem_in, FLAT sent_so_far, arm8$Next s)`
    \\ simp [relationTheory.RTC_SUBSET])
  >- (
    (* Case 2: Exit veneer — impossible since st_end has an err event while ffi has none *)
    qpat_x_assum `s.PC = BM_EXIT_VENEER ⇒ _` mp_tac
    \\ simp [] \\ disch_then (qspec_then `ck` assume_tac)
    \\ gvs [] \\ first_x_assum drule \\ simp [])
  >- (
    (* Case 3: Install veneer — 34-word guarded overlap-safe copy *)
    `aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
     ∃bytes. read_bytearray (s.REG 0w) (w2n (s.REG 1w))
               (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes` by simp []
    \\ drule_all bm_install_det \\ strip_tac
    \\ qabbrev_tac `s_post = mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q 0 (bytes, s)`
    \\ `bm_live_inst_Q 0 bytes s s_post ∧ bm_install_return_ok cb_begin cb_end bm_end bytes s s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_bm_inst_if_slot_sat
         \\ qexists_tac `s'` \\ simp [bm_live_inst_Q_def]
         \\ rpt gen_tac \\ irule bm_det_run_imp_rtc \\ qexists_tac `k` \\ simp [])
    \\ drule bm_veneer_facts_slot \\ strip_tac
    \\ `∀k. targetSem$evaluate emc ffi (SUC k) s = targetSem$evaluate emc ffi k s_post` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
                  arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_bm_live_inst_Q, Abbr `s_post`]
         \\ `s.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac [] \\ simp [])
    \\ `∀j. FST (targetSem$evaluate emc ffi j s_post) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ `targetSem$evaluate emc ffi ck s_post = (Halt Success, ms_end, st_end)` by fs []
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi`, `s_post`,
                                   `rem_in`, `sent_so_far`, `ms_end`, `st_end`] mp_tac)
    \\ impl_tac >- (fs [bm_install_return_ok_def, Abbr `emc`] \\ qexists_tac `e` \\ simp [])
    \\ strip_tac
    \\ qexists_tac `s_wait` \\ simp []
    \\ irule relationTheory.RTC_RTC
    \\ qexists_tac `(FLAT rem_in, FLAT sent_so_far, s_post)`
    \\ fs [bm_live_inst_Q_def])
  >- (
    (* Case 4: ffisend64 veneer *)
    `aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
     ∃bytes bytes2.
       read_bytearray (s.REG 0w) (w2n (s.REG 1w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2` by simp []
    \\ imp_res_tac read_bytearray_mem_eq
    \\ qspecl_then [`ffi`, `bytes`, `bytes2`]
         (mp_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM]) bm_ffi_call_send
    \\ simp [] \\ strip_tac
    \\ drule_all bm_ffisend64_exists \\ strip_tac
    \\ drule bm_veneer_facts_slot \\ strip_tac
    \\ qabbrev_tac `s_post = mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end) 0 (0, new_bs, s)`
    \\ `∀k. targetSem$evaluate emc ffi (SUC k) s = targetSem$evaluate emc ffi' k s_post` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
                  arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_bm_live_ffi_P, Abbr `s_post`]
         \\ `s.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac [] \\ simp [])
    \\ `∀j. FST (targetSem$evaluate emc ffi' j s_post) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ `targetSem$evaluate emc ffi' ck s_post = (Halt Success, ms_end, st_end)` by fs []
    \\ Cases_on `w2n (s.REG 3w) < 65`
    >- (
      qpat_x_assum `w2n (s.REG 3w) < 65 ⇒ ∃s'. _` mp_tac \\ simp [] \\ strip_tac
      \\ `new_bs = bytes2 ∧ ffi'.ffi_state = ffi.ffi_state ∧
          sent_frames_of 64 «send64» ffi'.io_events = sent_so_far` by
           (qpat_x_assum `ffi'.io_events = _` kall_tac
            \\ qpat_x_assum `w2n (s.REG 3w) < 65 ⇒ _` mp_tac \\ simp [])
      \\ `bm_live_ffi_P cb_end bm_end 0 0 new_bs s s_post ∧
          bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s_post` by (
           simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_bm_ffi_if_slot_sat
           \\ qexists_tac `s'` \\ simp [bm_live_ffi_P_def]
           \\ qexists_tac `bytes2` \\ simp [])
      \\ `∀e. MEM e ffi'.io_events ⇒ ¬event_is_err 64 e` by
           (gen_tac \\ simp [] \\ strip_tac >- (qpat_x_assum `∀e. MEM e ffi.io_events ⇒ _` drule \\ simp []) \\ rveq \\ MATCH_MP_TAC bm_event_not_err_short \\ simp [])
      \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi'`, `s_post`,
                                     `rem_in`, `sent_so_far`, `ms_end`, `st_end`] mp_tac)
      \\ impl_tac >- (qpat_x_assum `ffi'.io_events = _` kall_tac \\ fs [bm_ffi_return_ok_def, Abbr `emc`] \\ qexists_tac `e` \\ simp [])
      \\ strip_tac
      \\ qexists_tac `s_wait` \\ simp []
      \\ irule relationTheory.RTC_RTC
      \\ qexists_tac `(FLAT rem_in, FLAT sent_so_far, s_post)`
      \\ fs [bm_live_ffi_P_def])
    \\ `65 ≤ w2n (s.REG 3w)` by decide_tac
    \\ qpat_x_assum `65 ≤ w2n (s.REG 3w) ⇒ ∃s'. _` mp_tac \\ simp [] \\ strip_tac
    \\ qabbrev_tac `frame = TAKE 64 (DROP 1 bytes2)`
    \\ `sent_frames_of 64 «send64» ffi'.io_events = sent_so_far ++ [frame] ∧
        new_bs = 0w :: DROP 1 bytes2 ∧
        ffi'.ffi_state = <| inputs := rem_in; outputs := sent_so_far ++ [frame]; write_limit := NONE |>` by
         (qpat_x_assum `ffi'.io_events = _` kall_tac
          \\ qpat_x_assum `65 ≤ w2n (s.REG 3w) ⇒ _` mp_tac
          \\ simp [Abbr `frame`, frame_io_component_equality])
    \\ `bm_live_ffi_P cb_end bm_end 0 0 new_bs s s_post ∧
        bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_bm_ffi_if_slot_sat
         \\ qexists_tac `s'` \\ simp [bm_live_ffi_P_def]
         \\ qexists_tac `bytes2` \\ simp [Abbr `frame`])
    \\ `∀e. MEM e ffi'.io_events ⇒ ¬event_is_err 64 e` by
         (gen_tac \\ simp [] \\ strip_tac >- (qpat_x_assum `∀e. MEM e ffi.io_events ⇒ _` drule \\ simp []) \\ rveq \\ MATCH_MP_TAC bm_event_not_err_ok \\ simp [])
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi'`, `s_post`,
                                   `rem_in`, `sent_so_far ++ [frame]`, `ms_end`, `st_end`] mp_tac)
    \\ impl_tac >- (qpat_x_assum `ffi'.io_events = _` kall_tac \\ fs [bm_ffi_return_ok_def, Abbr `emc`, Abbr `frame`] \\ qexists_tac `e` \\ simp [])
    \\ strip_tac
    \\ qexists_tac `s_wait` \\ simp []
    \\ irule relationTheory.RTC_RTC
    \\ qexists_tac `(FLAT rem_in, FLAT sent_so_far ++ frame, s_post)`
    \\ fs [listTheory.FLAT_APPEND]
    \\ qpat_x_assum `bm_live_ffi_P _ _ _ _ _ _ _` mp_tac
    \\ simp [bm_live_ffi_P_def, Abbr `frame`])
  \\ (* Case 5: ffirecv64 veneer *)
     `aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
      ∃bytes bytes2.
        read_bytearray (s.REG 0w) (w2n (s.REG 1w))
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
        read_bytearray (s.REG 2w) (w2n (s.REG 3w))
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2` by simp []
  \\ imp_res_tac read_bytearray_mem_eq
  \\ qspecl_then [`ffi`, `bytes`, `bytes2`] mp_tac bm_ffi_call_recv
  \\ simp [] \\ strip_tac
  \\ drule_all bm_ffirecv64_exists \\ strip_tac
  \\ drule bm_veneer_facts_slot \\ strip_tac
  \\ qabbrev_tac `s_post = mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end) 0 (1, new_bs, s)`
  \\ `∀k. targetSem$evaluate emc ffi (SUC k) s = targetSem$evaluate emc ffi' k s_post` by (
       gen_tac
       \\ simp [Once targetSemTheory.evaluate_def, Abbr `emc`, bm_el1_mc_def, bm_mc_slot_def,
                arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                shift_bm_live_ffi_P, Abbr `s_post`]
       \\ `s.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac [] \\ simp [])
  \\ `∀j. FST (targetSem$evaluate emc ffi' j s_post) ≠ Error` by
       (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate emc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
  \\ `targetSem$evaluate emc ffi' ck s_post = (Halt Success, ms_end, st_end)` by fs []
  \\ Cases_on `w2n (s.REG 3w) < 65`
  >- (
    qpat_x_assum `w2n (s.REG 3w) < 65 ⇒ _` mp_tac \\ simp [] \\ strip_tac
    \\ `new_bs = bytes2` by fs []
    \\ `bm_live_ffi_P cb_end bm_end 0 1 new_bs s s_post ∧
        bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_bm_ffi_if_slot_sat
         \\ qexists_tac `s'` \\ simp [bm_live_ffi_P_def]
         \\ qexists_tac `bytes2` \\ simp [])
    \\ `∀e. MEM e ffi'.io_events ⇒ ¬event_is_err 64 e` by
         (gen_tac \\ simp [] \\ strip_tac >- (qpat_x_assum `∀e. MEM e ffi.io_events ⇒ _` drule \\ simp []) \\ rveq \\ MATCH_MP_TAC bm_event_not_err_short \\ simp [])
    \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi'`, `s_post`,
                                   `rem_in`, `sent_so_far`, `ms_end`, `st_end`] mp_tac)
    \\ impl_tac >- (qpat_x_assum `ffi'.io_events = _` kall_tac \\ fs [bm_ffi_return_ok_def, Abbr `emc`] \\ qexists_tac `e` \\ simp [])
    \\ strip_tac
    \\ qexists_tac `s_wait` \\ simp []
    \\ irule relationTheory.RTC_RTC
    \\ qexists_tac `(FLAT rem_in, FLAT sent_so_far, s_post)`
    \\ fs [bm_live_ffi_P_def])
  \\ `65 ≤ w2n (s.REG 3w)` by decide_tac
  \\ Cases_on `rem_in`
  >- (
    (* All input frames consumed! Stop cleanly at BM_FFIRECV_VENEER with exact output. *)
    `ffi'.io_events ≼ st_end.io_events` by (
       qspecl_then [`emc`, `ffi'`, `ck`, `s_post`] mp_tac targetPropsTheory.evaluate_io_events_mono
       \\ simp [])
    \\ `st_end.io_events = ffi'.io_events` by (
         irule bm_stop_after_err_prefix_eq \\ simp []
         \\ qexists_tac `IO_event (ExtCall «recv64») bytes (ZIP (bytes2, new_bs))` \\ fs [])
    \\ qexists_tac `s` \\ simp [relationTheory.RTC_REFL, sent_frames_of_append, sent_frames_of_def])
  \\ (* Feed head 64-byte frame h over PL011 UART0 RX *)
     rename1 `h :: rest_in`
  \\ `LENGTH h = 64 ∧ EVERY (λf. LENGTH f = 64) rest_in` by fs []
  \\ qpat_x_assum `∀f. 65 ≤ w2n (s.REG 3w) ∧ LENGTH f = 64 ⇒ _` (qspec_then `h` mp_tac) \\ simp [] \\ strip_tac
  \\ `new_bs = 0w :: h ++ DROP 65 bytes2 ∧
      ffi'.ffi_state = <| inputs := rest_in; outputs := sent_so_far; write_limit := NONE |>` by
       (qpat_x_assum `∀f fs. _` (qspecl_then [`h`, `rest_in`] mp_tac)
        \\ simp [frame_io_component_equality])
  \\ `TAKE 64 (DROP 1 new_bs) = h` by simp [listTheory.TAKE_APPEND1]
  \\ `bm_live_ffi_P cb_end bm_end 0 1 new_bs s s_post ∧
      bm_ffi_return_ok cb_begin cb_end bm_end new_bs s s_post` by (
       simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_bm_ffi_if_slot_sat
       \\ qexists_tac `s'` \\ simp [bm_live_ffi_P_def, listTheory.TAKE_APPEND1, listTheory.TAKE_LENGTH_TOO_LONG]
       \\ TRY (qexists_tac `bytes2` \\ simp []))
  \\ `∀e. MEM e ffi'.io_events ⇒ ¬event_is_err 64 e` by
       (gen_tac \\ simp [] \\ strip_tac >- (qpat_x_assum `∀e. MEM e ffi.io_events ⇒ _` drule \\ simp []) \\ rveq \\ MATCH_MP_TAC bm_event_not_err_ok \\ simp [])
  \\ first_x_assum (qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `B`, `ffi'`, `s_post`,
                                 `rest_in`, `sent_so_far`, `ms_end`, `st_end`] mp_tac)
  \\ impl_tac >- (qpat_x_assum `ffi'.io_events = _` kall_tac \\ fs [bm_ffi_return_ok_def, Abbr `emc`] \\ qexists_tac `e` \\ simp [])
  \\ strip_tac
  \\ qexists_tac `s_wait` \\ simp []
  \\ irule relationTheory.RTC_RTC
  \\ qexists_tac `(FLAT rest_in, FLAT sent_so_far, s_post)`
  \\ simp []
  \\ qpat_x_assum `bm_live_ffi_P _ _ _ _ _ _ _` mp_tac
  \\ simp [bm_live_ffi_P_def, listTheory.TAKE_APPEND1, listTheory.TAKE_LENGTH_TOO_LONG]
QED

(* ---- 5. Bare-Metal Universal Prefix Safety across ALL Zero-SVC UART Traces ---- *)

Definition mk_bm_prefix_P_def:
  mk_bm_prefix_P (posts:arm8_state list) (k:num) (idx:num) (new_bs:word8 list)
                 (s:arm8_state) (s':arm8_state) ⇔
    k < LENGTH posts ∧ s' = EL k posts
End

Definition mk_bm_prefix_Q_def:
  mk_bm_prefix_Q (iposts:arm8_state list) (k:num) (bytes:word8 list)
                 (s:arm8_state) (s':arm8_state) ⇔
    k < LENGTH iposts ∧ s' = EL k iposts
End

Theorem bm_sent_frames_prefix[local]:
  ∀xs ys. xs ≼ ys ⇒ sent_frames_of 64 «send64» xs ≼ sent_frames_of 64 «send64» ys
Proof
  rw [IS_PREFIX_APPEND] \\ simp [sent_frames_of_append]
QED

Theorem bm_flat_prefix[local]:
  ∀xs ys. xs ≼ ys ⇒ FLAT xs ≼ FLAT ys
Proof
  rw [IS_PREFIX_APPEND] \\ simp [listTheory.FLAT_APPEND]
QED

Theorem bm_flat_snoc_prefix[local]:
  ∀xs f chunk. chunk ≼ f ⇒ FLAT xs ++ chunk ≼ FLAT (xs ++ [f])
Proof
  simp [listTheory.FLAT_APPEND]
QED

Theorem bm_frame_run_append[local]:
  ∀stepf inps1 inps2 st.
    SND (frame64_run stepf st (inps1 ++ inps2)) =
      SND (frame64_run stepf st inps1) ++
      SND (frame64_run stepf (FST (frame64_run stepf st inps1)) inps2)
Proof
  gen_tac \\ Induct_on `inps1`
  >- simp [frame64_run_def, frame_run_def]
  \\ rpt strip_tac
  \\ simp [frame64_run_def, frame_run_def]
  \\ Cases_on `stepf st (pan_frame64_decode h)` \\ simp []
  \\ Cases_on `frame_run pan_frame64_decode pan_frame64_encode stepf q inps1` \\ simp []
  \\ Cases_on `frame_run pan_frame64_decode pan_frame64_encode stepf q (inps1 ++ inps2)` \\ simp []
  \\ first_x_assum (qspecl_then [`inps2`, `q`] mp_tac) \\ simp [frame64_run_def]
QED

Theorem bm_frame_run_take_prefix[local]:
  ∀stepf r inps st.
    SND (frame64_run stepf st (TAKE r inps)) ≼ SND (frame64_run stepf st inps)
Proof
  rpt strip_tac
  \\ `inps = TAKE r inps ++ DROP r inps` by simp [listTheory.TAKE_DROP]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (RAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))))
  \\ simp [bm_frame_run_append, IS_PREFIX_APPEND]
QED

Theorem bm_chunks64_take_step[local]:
  ∀r inp inp_cur frame inp_after.
    r ≤ LENGTH (chunks64 inp) ∧
    inp = FLAT (TAKE r (chunks64 inp)) ++ inp_cur ∧
    LENGTH frame = 64 ∧ inp_cur = frame ++ inp_after ⇒
    r + 1 ≤ LENGTH (chunks64 inp) ∧
    TAKE (r + 1) (chunks64 inp) = TAKE r (chunks64 inp) ++ [frame] ∧
    inp = FLAT (TAKE (r + 1) (chunks64 inp)) ++ inp_after
Proof
  PURE_REWRITE_TAC [chunks64_def]
  \\ Induct_on `r`
  >- (
    rpt strip_tac \\ gvs []
    \\ `chunks_n 64 (frame ++ inp_after) = frame :: chunks_n 64 inp_after` by
         simp [Once chunks_n_def, listTheory.TAKE_APPEND1, rich_listTheory.DROP_APPEND2]
    \\ simp [])
  \\ rpt gen_tac \\ strip_tac
  \\ `¬(LENGTH inp < 64)` by (strip_tac \\ qpat_x_assum `SUC r ≤ _` mp_tac \\ simp [Once chunks_n_def])
  \\ `chunks_n 64 inp = TAKE 64 inp :: chunks_n 64 (DROP 64 inp)` by simp [Once chunks_n_def]
  \\ `TAKE (SUC r) (chunks_n 64 inp) = TAKE 64 inp :: TAKE r (chunks_n 64 (DROP 64 inp))` by
       (qpat_assum `chunks_n 64 inp = _` (fn th => CONV_TAC (LHS_CONV (PURE_ONCE_REWRITE_CONV [th]))) \\ simp [])
  \\ `DROP 64 inp = FLAT (TAKE r (chunks_n 64 (DROP 64 inp))) ++ inp_cur` by (
       qspecl_then [`TAKE 64 inp`, `DROP 64 inp`,
                    `FLAT (TAKE r (chunks_n 64 (DROP 64 inp))) ++ inp_cur`]
         (irule o iffLR) (CONJUNCT1 listTheory.APPEND_11)
       \\ REWRITE_TAC [listTheory.TAKE_DROP]
       \\ qpat_assum `inp = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th)))
       \\ qpat_assum `TAKE (SUC r) _ = _` (fn th => CONV_TAC (LHS_CONV (PURE_ONCE_REWRITE_CONV [th])))
       \\ simp [listTheory.APPEND_ASSOC])
  \\ `r ≤ LENGTH (chunks_n 64 (DROP 64 inp))` by (
       qpat_x_assum `SUC r ≤ _` mp_tac
       \\ qpat_assum `chunks_n 64 inp = _` (fn th => ONCE_REWRITE_TAC [th]) \\ simp [])
  \\ first_x_assum (qspecl_then [`DROP 64 inp`, `inp_cur`, `frame`, `inp_after`] mp_tac)
  \\ impl_tac >- simp [] \\ strip_tac
  \\ rpt conj_tac
  >- (qpat_assum `chunks_n 64 inp = _` (fn th => ONCE_REWRITE_TAC [th]) \\ simp [])
  >- (`SUC r + 1 = SUC (r + 1)` by decide_tac \\ pop_assum SUBST1_TAC
      \\ qpat_assum `chunks_n 64 inp = _` (fn th => CONV_TAC (LHS_CONV (PURE_ONCE_REWRITE_CONV [th])))
      \\ simp [])
  \\ `SUC r + 1 = SUC (r + 1)` by decide_tac \\ pop_assum SUBST1_TAC
  \\ qpat_assum `chunks_n 64 inp = _` (fn th => CONV_TAC (RHS_CONV (PURE_ONCE_REWRITE_CONV [th])))
  \\ simp []
  \\ `TAKE 64 inp ++ DROP 64 inp = inp` by simp [listTheory.TAKE_DROP]
  \\ metis_tac [listTheory.APPEND_ASSOC]
QED

val fold_bm_abbrevs_tac : tactic =
  qpat_assum `Abbrev (cb_begin = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
  \\ qpat_assum `Abbrev (cb_end = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
  \\ qpat_assum `Abbrev (bm_end = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]);

Theorem bm_prefix_safety_nrc[local]:
  ∀ksteps (stepf:'st -> pan_frame64 -> 'st # pan_frame64) (init:'st)
   pan_code code data info smax oracle mc0
   ms0 ms1 inp r inp_cur out_cur s_cur inp_f out_f ms_f posts iposts sent_so_far step_cnt.
    let cb_begin = bm_cb_begin (LENGTH code) in
    let cb_end = bm_cb_end (LENGTH code) in
    let bm_end = bm_bm_buf_end (LENGTH data) in
    let cbsp = bm_cbspace (LENGTH code) in
      pan_compiled_slot_ok «send64» «recv64» pan_code code data info smax oracle mc0 ∧
      pan_bm_loaded code data ms0 ∧
      bm_det_run 49 ms0 ms1 ∧
      bm_layout_ok cb_begin cb_end bm_end ∧
      (∀(io:frame_io) P Q.
         io.outputs = [] ∧ io.write_limit = NONE ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
         let emc = bm_el1_mc (el1_bits_of ms1)
                     (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                        (mk_bm_ffi_if_slot cb_begin cb_end bm_end P)
                        (mk_bm_inst_if_slot cb_begin cb_end bm_end Q)) in
         ∃ck ms_end st_end.
           (∀j. FST (targetSem$evaluate emc (frame64_ffi io) j ms1) ≠ Error) ∧
           targetSem$evaluate emc (frame64_ffi io) ck ms1 = (Halt Success, ms_end, st_end) ∧
           sent_frames_of 64 «send64» st_end.io_events = SND (frame64_run stepf init io.inputs)) ∧
      r ≤ LENGTH (chunks64 inp) ∧
      inp = FLAT (TAKE r (chunks64 inp)) ++ inp_cur ∧
      FLAT sent_so_far = out_cur ∧
      el1_state_ok s_cur ∧ el1_bits_of s_cur = el1_bits_of ms1 ∧
      bm_shim_loaded cb_begin cb_end bm_end s_cur.MEM ∧
      (∀extra_in P Q.
         EVERY (λf. LENGTH f = 64) extra_in ∧
         (∀j idx new_bs s s'. j < LENGTH posts ⇒ (P j idx new_bs s s' ⇔ s' = EL j posts)) ∧
         (∀j bytes s s'. j < LENGTH iposts ⇒ (Q j bytes s s' ⇔ s' = EL j iposts)) ⇒
         let io0 = <| inputs := TAKE r (chunks64 inp) ++ extra_in; outputs := []; write_limit := NONE |> in
         let emc0 = bm_el1_mc (el1_bits_of ms1)
                      (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                         (mk_bm_ffi_if_slot cb_begin cb_end bm_end P)
                         (mk_bm_inst_if_slot cb_begin cb_end bm_end Q)) in
         let emc_cur = bm_el1_mc (el1_bits_of ms1)
                         (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                            (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                            (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))) in
         ∃ffi_cur.
           ffi_cur.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
           ffi_cur.ffi_state = <| inputs := extra_in; outputs := sent_so_far; write_limit := NONE |> ∧
           sent_frames_of 64 «send64» ffi_cur.io_events = sent_so_far ∧
           (∀k. targetSem$evaluate emc0 (frame64_ffi io0) (step_cnt + k) ms1 =
                targetSem$evaluate emc_cur ffi_cur k s_cur)) ∧
      NRC uart_step_rel ksteps (inp_cur, out_cur, s_cur) (inp_f, out_f, ms_f) ⇒
      out_f ≼ FLAT (SND (frame64_run stepf init (chunks64 inp)))
Proof
  HO_MATCH_MP_TAC arithmeticTheory.COMPLETE_INDUCTION \\ gen_tac \\ strip_tac
  \\ rpt gen_tac \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `cb_begin = bm_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = bm_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = bm_bm_buf_end (LENGTH data)`
  \\ qabbrev_tac `P0 = mk_bm_prefix_P posts`
  \\ qabbrev_tac `Q0 = mk_bm_prefix_Q iposts`
  \\ qpat_assum `∀extra_in P Q. _` (qspecl_then [`[]`, `P0`, `Q0`] mp_tac)
  \\ impl_tac >- (simp [Abbr `P0`, Abbr `Q0`, mk_bm_prefix_P_def, mk_bm_prefix_Q_def])
  \\ simp [LET_THM] \\ strip_tac
  \\ rename1 `ffi0.oracle = frame_ffi_oracle 64 «recv64» «send64»`
  \\ `out_cur ≼ FLAT (SND (frame64_run stepf init (chunks64 inp)))` by (
       qpat_assum `∀io P Q. _`
         (qspecl_then [`<| inputs := TAKE r (chunks64 inp); outputs := []; write_limit := NONE |>`,
                       `P0`, `Q0`] mp_tac)
       \\ impl_tac >- simp [rich_listTheory.EVERY_TAKE, chunks64_every_len64]
       \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
       \\ `targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
             (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                (mk_bm_ffi_if_slot cb_begin cb_end bm_end P0)
                (mk_bm_inst_if_slot cb_begin cb_end bm_end Q0)))
             (frame64_ffi <| inputs := TAKE r (chunks64 inp); outputs := []; write_limit := NONE |>)
             (ck + step_cnt) ms1 = (Halt Success, ms_end, st_end)` by (
            irule targetPropsTheory.evaluate_add_clock \\ simp [])
       \\ `ffi0.io_events ≼ st_end.io_events` by (
            qspecl_then [`bm_el1_mc (el1_bits_of ms1)
                           (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                              (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts)))
                              (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q0 (k + LENGTH iposts))))`,
                         `ffi0`, `ck`, `s_cur`] mp_tac targetPropsTheory.evaluate_io_events_mono
            \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi0 k _`
                 (fn th => simp [GSYM th]))
       \\ `sent_so_far ≼ SND (frame64_run stepf init (TAKE r (chunks64 inp)))` by (
            drule bm_sent_frames_prefix \\ simp [])
       \\ `sent_so_far ≼ SND (frame64_run stepf init (chunks64 inp))` by (
            irule listTheory.isPREFIX_TRANS
            \\ qexists_tac `SND (frame64_run stepf init (TAKE r (chunks64 inp)))`
            \\ simp [bm_frame_run_take_prefix])
       \\ qpat_x_assum `FLAT sent_so_far = out_cur` (SUBST1_TAC o SYM)
       \\ simp [bm_flat_prefix])
  \\ Cases_on `ksteps = 0` >- gvs [arithmeticTheory.NRC]
  \\ `∀j. FST (targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts)))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q0 (k + LENGTH iposts)))))
                ffi0 j s_cur) ≠ Error` by (
       qpat_assum `∀io P Q. _`
         (qspecl_then [`<| inputs := TAKE r (chunks64 inp); outputs := []; write_limit := NONE |>`,
                       `P0`, `Q0`] mp_tac)
       \\ impl_tac >- simp [rich_listTheory.EVERY_TAKE, chunks64_every_len64]
       \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
       \\ gen_tac
       \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j ms1) ≠ Error` (qspec_then `j + step_cnt` mp_tac)
       \\ simp [])
  \\ drule bm_veneer_facts_slot \\ strip_tac
  \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `el1_bits_of ms1`,
                  `λk. P0 (k + LENGTH posts)`, `λk. Q0 (k + LENGTH iposts)`, `ffi0`, `s_cur`]
       (mp_tac o SIMP_RULE std_ss [LET_THM]) bm_eval_step_cases
  \\ impl_tac >- simp []
  \\ strip_tac
  >- (
    (* Case 1: Normal EL1h ARM8 instruction in prog_addresses *)
    qpat_x_assum `s_cur.PC ∈ bm_prog_addresses _ _ ∧ _ ⇒ _` mp_tac
    \\ impl_tac >- simp [] \\ strip_tac
    \\ Cases_on `ksteps` >- fs []
    \\ rename1 `NRC uart_step_rel (SUC k_rem) _ _`
    \\ qpat_x_assum `NRC uart_step_rel (SUC k_rem) _ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [arithmeticTheory.NRC, pairTheory.EXISTS_PROD])
    \\ drule_all uart_step_arm8_det \\ strip_tac
    \\ qpat_x_assum `uart_step_rel _ _` mp_tac \\ simp []
    \\ disch_then (fn th =>
         case CONJUNCTS th of
           [t1, t2, t3] => SUBST_ALL_TAC t1 \\ SUBST_ALL_TAC t2 \\ SUBST_ALL_TAC t3
         | _ => ALL_TAC)
    \\ qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `k_rem` mp_tac) \\ impl_tac >- simp []
    \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `ms0`, `ms1`, `inp`, `r`, `inp_cur`, `out_cur`, `arm8$Next s_cur`,
                                `inp_f`, `out_f`, `ms_f`, `posts`, `iposts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ fold_bm_abbrevs_tac
    \\ impl_tac
    >- (
      simp [] \\ rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`extra_in`, `P`, `Q`] mp_tac)
      \\ simp [LET_THM] \\ strip_tac
      \\ qexists_tac `ffi_cur` \\ simp []
      \\ qpat_assum `∀io P Q. _`
           (qspecl_then [`<| inputs := TAKE r (chunks64 inp) ++ extra_in; outputs := []; write_limit := NONE |>`,
                         `P`, `Q`] mp_tac)
      \\ impl_tac >- simp [rich_listTheory.EVERY_TAKE, chunks64_every_len64]
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
      \\ `∀j. FST (targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                    (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                       (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                       (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                    ffi_cur j s_cur) ≠ Error` by
           (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j ms1) ≠ Error` (qspec_then `j + step_cnt` mp_tac) \\ simp [])
      \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `el1_bits_of ms1`,
                      `λk. P (k + LENGTH posts)`, `λk. Q (k + LENGTH iposts)`, `ffi_cur`, `s_cur`]
           (mp_tac o SIMP_RULE std_ss [LET_THM]) bm_eval_step_cases
      \\ impl_tac >- simp []
      \\ disch_then (mp_tac o CONJUNCT1) \\ simp [] \\ strip_tac
      \\ Q.X_GEN_TAC `ck_k`
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
           (qspec_then `SUC ck_k` mp_tac)
      \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
           (fn th => ONCE_REWRITE_TAC [th])
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  >- (
    (* Case 2: Exit veneer — loops forever without outputting bytes *)
    drule_all bm_exit_universal \\ simp [])
  >- (
    (* Case 3: Install veneer — guarded overlap-safe copy *)
    `aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w) ∧
     ∃bytes. read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
               (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes` by simp []
    \\ drule_all bm_install_det \\ strip_tac
    \\ drule_all bm_det_run_peel_nrc \\ strip_tac >- simp []
    \\ qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `ksteps - k` mp_tac) \\ impl_tac >- decide_tac
    \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `ms0`, `ms1`, `inp`, `r`, `inp_cur`, `out_cur`, `s'`,
                                `inp_f`, `out_f`, `ms_f`, `posts`, `iposts ++ [s']`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ fold_bm_abbrevs_tac
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [bm_install_return_ok_def] >- fs [bm_install_return_ok_def]
      >- fs [bm_install_return_ok_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`extra_in`, `P`, `Q`] mp_tac)
      \\ impl_tac >- (simp [] \\ rpt gen_tac \\ strip_tac \\ qpat_x_assum `∀j bytes s s'. j < LENGTH iposts + 1 ⇒ _` (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1] \\ disch_then (fn th => simp [th]))
      \\ simp [LET_THM] \\ strip_tac
      \\ qexists_tac `ffi_cur` \\ simp []
      \\ `mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)) 0 (bytes, s_cur) = s'` by (
           irule mk_bm_inst_if_select \\ simp []
           \\ qpat_x_assum `∀j bytes s s'. j < LENGTH iposts + 1 ⇒ _` (qspec_then `LENGTH iposts` mp_tac)
           \\ simp [rich_listTheory.EL_LENGTH_APPEND] \\ disch_then (fn th => simp [th]))
      \\ `∀k. targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                ffi_cur (SUC k) s_cur =
              targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + (LENGTH iposts + 1))))))
                ffi_cur k s'` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                    arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_bm_inst_if]
           \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac []
           \\ `(λk. Q (k + 1 + LENGTH iposts)) = (λk. Q (k + (LENGTH iposts + 1)))` by
                (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
           \\ fs [])
      \\ Q.X_GEN_TAC `ck_k`
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
           (qspec_then `SUC ck_k` mp_tac)
      \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
           (fn th => ONCE_REWRITE_TAC [th])
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  >- (
    (* Case 4: ffisend64 veneer *)
    `aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w) ∧
     ∃bytes bytes2.
       read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
       read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
         (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2` by simp []
    \\ imp_res_tac read_bytearray_mem_eq
    \\ drule_all bm_ffisend64_universal \\ strip_tac
    >- simp []
    >- (
      (* Short buffer (< 65) *)
      qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
      \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                  `ms0`, `ms1`, `inp`, `r`, `inp_cur`, `out_cur`, `s'`,
                                  `inp_f`, `out_f`, `ms_f`, `posts ++ [s']`, `iposts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
      \\ simp [LET_THM]
      \\ fold_bm_abbrevs_tac
      \\ impl_tac
      >- (
        simp [] \\ rpt conj_tac >- fs [bm_ffi_return_ok_def] >- fs [bm_ffi_return_ok_def]
        >- fs [bm_ffi_return_ok_def]
        \\ rpt gen_tac \\ strip_tac
        \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`extra_in`, `P`, `Q`] mp_tac)
        \\ impl_tac >- (simp [] \\ rpt gen_tac \\ strip_tac \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1] \\ disch_then (fn th => simp [th]))
        \\ simp [LET_THM] \\ strip_tac
        \\ qspecl_then [`ffi_cur`, `bytes`, `bytes2`]
             (mp_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM]) bm_ffi_call_send
        \\ simp [] \\ strip_tac
        \\ qpat_x_assum `ffi'.io_events = _` kall_tac
        \\ qexists_tac `ffi'` \\ simp []
        \\ `mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (0, bytes2, s_cur) = s'` by (
             irule mk_bm_ffi_if_select \\ simp []
             \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
             \\ simp [rich_listTheory.EL_LENGTH_APPEND] \\ disch_then (fn th => simp [th]))
        \\ `∀k. targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                  (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                     (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                     (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                  ffi_cur (SUC k) s_cur =
                targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                  (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                     (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1))))
                     (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                  ffi' k s'` by (
             gen_tac
             \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                      arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                      targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                      targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                      shift_mk_bm_ffi_if]
             \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac []
             \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                  (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
             \\ fs [])
        \\ Q.X_GEN_TAC `ck_k`
        \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
             (qspec_then `SUC ck_k` mp_tac)
        \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
             (fn th => ONCE_REWRITE_TAC [th])
        \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
      \\ simp [])
    >- (
      (* Partial mid-send UART trace: out_f = out_cur ++ chunk, chunk <= frame *)
      qabbrev_tac `frame = TAKE 64 (DROP 1 bytes2)`
      \\ qspecl_then [`ffi0`, `bytes`, `bytes2`]
           (mp_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM]) bm_ffi_call_send
      \\ simp [] \\ strip_tac
      \\ `sent_frames_of 64 «send64» ffi'.io_events = sent_so_far ++ [frame]` by
           (qpat_x_assum `ffi'.io_events = _` kall_tac \\ simp [Abbr `frame`])
      \\ qpat_assum `∀io P Q. _`
           (qspecl_then [`<| inputs := TAKE r (chunks64 inp); outputs := []; write_limit := NONE |>`,
                         `P0`, `Q0`] mp_tac)
      \\ impl_tac >- simp [rich_listTheory.EVERY_TAKE, chunks64_every_len64]
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
      \\ `targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
            (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
               (mk_bm_ffi_if_slot cb_begin cb_end bm_end P0)
               (mk_bm_inst_if_slot cb_begin cb_end bm_end Q0)))
            (frame64_ffi <| inputs := TAKE r (chunks64 inp); outputs := []; write_limit := NONE |>)
            (step_cnt + SUC ck) ms1 = (Halt Success, ms_end, st_end)` by (
           `step_cnt + SUC ck = ck + (step_cnt + 1)` by decide_tac \\ pop_assum SUBST1_TAC
           \\ irule targetPropsTheory.evaluate_add_clock \\ simp [])
      \\ `ffi'.io_events ≼ st_end.io_events` by (
           qabbrev_tac `s_p = mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts)) 0 (0, 0w :: DROP 1 bytes2, s_cur)`
           \\ `targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                 (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                    (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts)))
                    (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q0 (k + LENGTH iposts)))))
                 ffi0 (SUC ck) s_cur =
               targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                 (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                    (shift_seq 1 (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts))))
                    (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q0 (k + LENGTH iposts)))))
                 ffi' ck s_p` by (
                simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                      arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                      targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                      targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                      Abbr `s_p`]
                \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac [] \\ fs [])
           \\ qspecl_then [`bm_el1_mc (el1_bits_of ms1)
                             (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                                (shift_seq 1 (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts))))
                                (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q0 (k + LENGTH iposts))))`,
                           `ffi'`, `ck`, `s_p`] mp_tac targetPropsTheory.evaluate_io_events_mono
           \\ pop_assum (fn th =>
                qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi0 k _`
                  (fn th2 => fs [SYM th, GSYM th2])))
      \\ `sent_so_far ++ [frame] ≼ SND (frame64_run stepf init (TAKE r (chunks64 inp)))` by (
           drule bm_sent_frames_prefix \\ simp [])
      \\ `sent_so_far ++ [frame] ≼ SND (frame64_run stepf init (chunks64 inp))` by (
           irule listTheory.isPREFIX_TRANS
           \\ qexists_tac `SND (frame64_run stepf init (TAKE r (chunks64 inp)))`
           \\ simp [bm_frame_run_take_prefix])
      \\ `out_cur ++ chunk ≼ FLAT (sent_so_far ++ [frame])` by (
           qpat_x_assum `FLAT sent_so_far = out_cur` (SUBST1_TAC o SYM) \\ simp [bm_flat_snoc_prefix])
      \\ irule listTheory.isPREFIX_TRANS
      \\ qexists_tac `FLAT (sent_so_far ++ [frame])`
      \\ simp [bm_flat_prefix])
    \\ (* Full 64B frame sent *)
       qabbrev_tac `frame = TAKE 64 (DROP 1 bytes2)`
    \\ qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
    \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `ms0`, `ms1`, `inp`, `r`, `inp_cur`, `out_cur ++ frame`, `s'`,
                                `inp_f`, `out_f`, `ms_f`, `posts ++ [s']`, `iposts`, `sent_so_far ++ [frame]`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM, listTheory.FLAT_APPEND]
    \\ fold_bm_abbrevs_tac
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [bm_ffi_return_ok_def] >- fs [bm_ffi_return_ok_def]
      >- fs [bm_ffi_return_ok_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`extra_in`, `P`, `Q`] mp_tac)
      \\ impl_tac >- (simp [] \\ rpt gen_tac \\ strip_tac \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1] \\ disch_then (fn th => simp [th]))
      \\ simp [LET_THM] \\ strip_tac
      \\ qspecl_then [`ffi_cur`, `bytes`, `bytes2`]
           (mp_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM]) bm_ffi_call_send
      \\ simp [] \\ strip_tac
      \\ qpat_x_assum `ffi'.io_events = _` kall_tac
      \\ `sent_frames_of 64 «send64» ffi'.io_events = sent_so_far ++ [frame] ∧
          ffi'.ffi_state = <| inputs := extra_in; outputs := sent_so_far ++ [frame]; write_limit := NONE |>` by
           fs [Abbr `frame`, frame_io_component_equality]
      \\ qexists_tac `ffi'` \\ simp [Abbr `frame`]
      \\ `mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (0, 0w :: DROP 1 bytes2, s_cur) = s'` by (
           irule mk_bm_ffi_if_select \\ simp []
           \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
           \\ simp [rich_listTheory.EL_LENGTH_APPEND] \\ disch_then (fn th => simp [th]))
      \\ `∀k. targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                ffi_cur (SUC k) s_cur =
              targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1))))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                ffi' k s'` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                    arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_bm_ffi_if]
           \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac []
           \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
           \\ fs [])
      \\ Q.X_GEN_TAC `ck_k`
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
           (qspec_then `SUC ck_k` mp_tac)
      \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
           (fn th => ONCE_REWRITE_TAC [th])
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  \\ (* Case 5: ffirecv64 veneer *)
     `aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w) ∧
      ∃bytes bytes2.
        read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
        read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
          (λa. if a ∈ bm_prog_addresses cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2` by simp []
  \\ imp_res_tac read_bytearray_mem_eq
  \\ drule_all bm_ffirecv64_universal \\ strip_tac
  >- simp []
  >- (
    (* Short buffer (< 65) *)
    qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
    \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `ms0`, `ms1`, `inp`, `r`, `inp_cur`, `out_cur`, `s'`,
                                `inp_f`, `out_f`, `ms_f`, `posts ++ [s']`, `iposts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ fold_bm_abbrevs_tac
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [bm_ffi_return_ok_def] >- fs [bm_ffi_return_ok_def]
      >- fs [bm_ffi_return_ok_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`extra_in`, `P`, `Q`] mp_tac)
      \\ impl_tac >- (simp [] \\ rpt gen_tac \\ strip_tac \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1] \\ disch_then (fn th => simp [th]))
      \\ simp [LET_THM] \\ strip_tac
      \\ qspecl_then [`ffi_cur`, `bytes`, `bytes2`] mp_tac bm_ffi_call_recv
      \\ simp [] \\ strip_tac
      \\ qpat_x_assum `ffi'.io_events = _` kall_tac
      \\ qexists_tac `ffi'` \\ simp []
      \\ `mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (1, bytes2, s_cur) = s'` by (
           irule mk_bm_ffi_if_select \\ simp []
           \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
           \\ simp [rich_listTheory.EL_LENGTH_APPEND] \\ disch_then (fn th => simp [th]))
      \\ `∀k. targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                ffi_cur (SUC k) s_cur =
              targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
                (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                   (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1))))
                   (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
                ffi' k s'` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                    arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_bm_ffi_if]
           \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac []
           \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
           \\ fs [])
      \\ Q.X_GEN_TAC `ck_k`
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
           (qspec_then `SUC ck_k` mp_tac)
      \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
           (fn th => ONCE_REWRITE_TAC [th])
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  \\ (* Full 64B frame received *)
     drule_all bm_chunks64_take_step \\ strip_tac
  \\ qpat_x_assum `∀m. m < _ ⇒ ∀stepf. _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
  \\ disch_then (qspecl_then [`stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                              `ms0`, `ms1`, `inp`, `r + 1`, `inp_after`, `out_cur`, `s'`,
                              `inp_f`, `out_f`, `ms_f`, `posts ++ [s']`, `iposts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
  \\ simp [LET_THM]
  \\ fold_bm_abbrevs_tac
  \\ impl_tac
  >- (
    simp [] \\ rpt conj_tac >- fs [bm_ffi_return_ok_def] >- fs [bm_ffi_return_ok_def]
    >- fs [bm_ffi_return_ok_def]
    \\ rpt gen_tac \\ strip_tac
    \\ qpat_x_assum `∀extra_in P Q. _` (qspecl_then [`frame :: extra_in`, `P`, `Q`] mp_tac)
    \\ impl_tac >- (simp [] \\ rpt gen_tac \\ strip_tac \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1] \\ disch_then (fn th => simp [th]))
    \\ simp [LET_THM] \\ strip_tac
    \\ qspecl_then [`ffi_cur`, `bytes`, `bytes2`] mp_tac bm_ffi_call_recv
    \\ simp [] \\ strip_tac
    \\ qpat_x_assum `ffi'.io_events = _` kall_tac
    \\ `ffi'.ffi_state = <| inputs := extra_in; outputs := sent_so_far; write_limit := NONE |>` by
         fs [frame_io_component_equality]
    \\ qexists_tac `ffi'` \\ simp []
    \\ `mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (1, 0w :: frame ++ DROP 65 bytes2, s_cur) = s'` by (
         irule mk_bm_ffi_if_select \\ simp []
         \\ qpat_x_assum `∀j idx new_bs s s'. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
         \\ simp [rich_listTheory.EL_LENGTH_APPEND] \\ disch_then (fn th => simp [th]))
    \\ `∀k. targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
              (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                 (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                 (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
              ffi_cur (SUC k) s_cur =
            targetSem$evaluate (bm_el1_mc (el1_bits_of ms1)
              (bm_mc_slot cb_end bm_end [ExtCall «send64»; ExtCall «recv64»]
                 (mk_bm_ffi_if_slot cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1))))
                 (mk_bm_inst_if_slot cb_begin cb_end bm_end (λk. Q (k + LENGTH iposts)))))
              ffi' k s'` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, bm_el1_mc_def, bm_mc_slot_def,
                  arm8_target_el1_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_mk_bm_ffi_if]
         \\ `s_cur.PC ∉ bm_prog_addresses cb_end bm_end` by metis_tac []
         \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
              (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
         \\ fs [])
    \\ Q.X_GEN_TAC `ck_k`
    \\ `TAKE r (chunks64 inp) ++ [frame] ++ extra_in = TAKE r (chunks64 inp) ++ frame :: extra_in` by
         REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]
    \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ ms1 = targetSem$evaluate _ ffi_cur _ _`
         (qspec_then `SUC ck_k` mp_tac)
    \\ qpat_x_assum `∀k. targetSem$evaluate _ ffi_cur (SUC k) s_cur = _`
         (fn th => ONCE_REWRITE_TAC [th])
    \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
  \\ simp []
QED

(* ---- 6. Top-Level Bare-Metal EL1h Whole-Binary Composition Theorem ---- *)

Theorem chunks64_FLAT:
  ∀fs. EVERY (λf. LENGTH f = 64) fs ⇒ chunks64 (FLAT fs) = fs
Proof
  Induct
  >- simp [chunks64_def, Once chunks_n_def]
  \\ rpt strip_tac
  \\ fs [chunks64_def]
  \\ simp [Once chunks_n_def, listTheory.TAKE_APPEND1,
           listTheory.TAKE_LENGTH_TOO_LONG, rich_listTheory.DROP_APPEND2]
QED

Theorem pan_bm_frame64_kernel_compose:
  ∀(stepf:'st -> pan_frame64 -> 'st # pan_frame64) (init:'st)
   pan_code code data info smax oracle mc0.
    pan_compiled_slot_ok «send64» «recv64» pan_code code data info smax oracle mc0 ∧
    0 < LENGTH code ∧ LENGTH code ≤ BM_MAX_CODE_BYTES ∧
    LENGTH data ≤ BM_MAX_BITMAP_WORDS ∧
    (∀mem (io:frame_io).
       io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
       ∃evs.
         panSem$semantics_decls (bm_pan_init_state mem (frame64_ffi io)) «main» pan_code =
           Terminate Success evs ∧
         stop_after_err 64 evs ∧
         sent_frames_of 64 «send64» evs =
           limit_frames io.write_limit (SND (frame64_run stepf init io.inputs)) ∧
         (io.write_limit = NONE ⇒ ∃e. MEM e evs ∧ event_is_err 64 e)) ⇒
    (∀ms0:arm8_state.
       pan_bm_loaded code data ms0 ⇒
         let cb_end = bm_cb_end (LENGTH code) in
         let bm_end = bm_bm_buf_end (LENGTH data) in
         let cbsp = bm_cbspace (LENGTH code) in
         (∃ms1.
            bm_det_run 49 ms0 ms1 ∧
            ms1.PC = BM_CAKE_MAIN ∧
            el1_state_ok ms1 ∧
            (∀(io:frame_io) ffi_if inst_if.
               io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ∧
               bm_interfer_ok_slot cb_end bm_end cbsp
                 [ExtCall «send64»; ExtCall «recv64»] (el1_bits_of ms1) ffi_if inst_if ⇒
                 let rmc = bm_el1_mc (el1_bits_of ms1)
                             (bm_mc_slot cb_end bm_end
                                [ExtCall «send64»; ExtCall «recv64»] ffi_if inst_if) in
                   rmc.target = arm8_target_el1 (el1_bits_of ms1) ∧
                   ¬machine_sem rmc (frame64_ffi io) ms1 Fail)) ∧
         (∀(inp:word8 list) inp_f out_f ms_f.
            RTC uart_step_rel (inp, [], ms0) (inp_f, out_f, ms_f) ⇒
              list$isPREFIX out_f
                (FLAT (SND (frame64_run stepf init (chunks64 inp))))) ∧
         (∀fs:word8 list list.
            EVERY (λf. LENGTH f = 64) fs ⇒
              ∃ms_wait.
                RTC uart_step_rel
                  (FLAT fs, [], ms0)
                  ([], FLAT (SND (frame64_run stepf init (chunks64 (FLAT fs)))), ms_wait) ∧
                el1_state_ok ms_wait)) ∧
    (∃ms0:arm8_state.
       pan_bm_loaded code data ms0 ∧
       ms0.PSTATE.EL = 1w ∧
       ms0.PSTATE.SPS = T ∧
       ms0.TCR_EL1.TBI0 ∧
       ¬ms0.TCR_EL1.TBI1 ∧
       ms0.SCTLR_EL1.SA ∧
       aligned 4 ms0.SP_EL1)
Proof
  rpt strip_tac
  >- (
    simp [LET_THM]
    \\ qabbrev_tac `cb_begin = bm_cb_begin (LENGTH code)`
    \\ qabbrev_tac `cb_end = bm_cb_end (LENGTH code)`
    \\ qabbrev_tac `bm_end = bm_bm_buf_end (LENGTH data)`
    \\ qabbrev_tac `cbsp = bm_cbspace (LENGTH code)`
    \\ `bm_layout_ok cb_begin cb_end bm_end` by (
         qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac bm_params_props
         \\ simp [LET_THM])
    \\ `∃ms1.
          bm_det_run 49 ms0 ms1 ∧
          ms1.PC = BM_CAKE_MAIN ∧
          el1_state_ok ms1 ∧
          el1_bits_of ms1 = el1_bits_of ms0 ∧
          bm_shim_loaded cb_begin cb_end bm_end ms1.MEM` by (
         fs [pan_bm_loaded_def, LET_THM]
         \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `ms0`] mp_tac bm_startup_run_slot
         \\ impl_tac >- simp [] \\ strip_tac
         \\ qexists_tac `ms1` \\ simp [])
    \\ rpt conj_tac
    >- (
      qexists_tac `ms1` \\ simp []
      \\ rpt gen_tac \\ strip_tac \\ simp [LET_THM]
      \\ qpat_assum `∀mem io. _` (qspecl_then [`ms1.MEM`, `io`] mp_tac)
      \\ impl_tac >- simp [] \\ strip_tac
      \\ qspecl_then [`«send64»`, `«recv64»`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                      `ms0`, `ms1`, `frame64_ffi io`, `ffi_if`, `inst_if`, `evs`]
           mp_tac pan_bm_compile_exact_slot
      \\ impl_tac >- simp []
      \\ simp [LET_THM, bm_el1_mc_def])
    >- (
      rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `RTC _ _ _` (strip_assume_tac o REWRITE_RULE [arithmeticTheory.RTC_eq_NRC])
      \\ drule_all bm_det_run_peel_nrc \\ strip_tac
      >- simp []
      \\ qspecl_then [`n - 49`, `stepf`, `init`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                      `ms0`, `ms1`, `inp`, `0`, `inp`, `[]`, `ms1`, `inp_f`, `out_f`, `ms_f`,
                      `[]`, `[]`, `[]`, `0`] mp_tac bm_prefix_safety_nrc
      \\ simp [LET_THM]
      \\ fold_bm_abbrevs_tac
      \\ impl_tac
      >- (
        (rpt conj_tac \\ TRY (first_assum ACCEPT_TAC) \\ simp [])
        >- (
          rpt strip_tac \\ simp [LET_THM]
          \\ qpat_assum `∀mem io. _` (qspecl_then [`ms1.MEM`, `io`] mp_tac)
          \\ impl_tac >- simp [] \\ strip_tac
          \\ qspecl_then [`«send64»`, `«recv64»`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                          `ms0`, `ms1`, `frame64_ffi io`,
                          `mk_bm_ffi_if_slot cb_begin cb_end bm_end P`,
                          `mk_bm_inst_if_slot cb_begin cb_end bm_end Q`, `evs`]
               mp_tac pan_bm_compile_exact_slot
          \\ impl_tac >- simp [mk_bm_ffi_inst_if_slot_ok]
          \\ simp [LET_THM] \\ strip_tac
          \\ qexists_tac `ck` \\ qexists_tac `ms_end` \\ qexists_tac `st_end`
          \\ fs [limit_frames_def])
        \\ rpt gen_tac \\ strip_tac
        \\ qexists_tac `frame64_ffi <| inputs := extra_in; outputs := []; write_limit := NONE |>`
        \\ `(λk. P k) = P ∧ (λk. Q k) = Q` by simp [FUN_EQ_THM]
        \\ simp [frame64_ffi_def, ffiTheory.initial_ffi_state_def, sent_frames_of_def])
      \\ simp [])
    \\ rpt strip_tac
    \\ simp [chunks64_FLAT]
    \\ qpat_assum `∀mem io. _`
         (qspecl_then [`ms1.MEM`, `<| inputs := fs; outputs := []; write_limit := NONE |>`] mp_tac)
    \\ impl_tac >- simp [] \\ strip_tac
    \\ qspecl_then [`«send64»`, `«recv64»`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                    `ms0`, `ms1`,
                    `frame64_ffi <| inputs := fs; outputs := []; write_limit := NONE |>`,
                    `mk_bm_ffi_if_slot cb_begin cb_end bm_end (bm_live_ffi_P cb_end bm_end)`,
                    `mk_bm_inst_if_slot cb_begin cb_end bm_end bm_live_inst_Q`, `evs`]
         mp_tac pan_bm_compile_exact_slot
    \\ impl_tac >- simp [mk_bm_ffi_inst_if_slot_ok]
    \\ simp [LET_THM] \\ strip_tac
    \\ qspecl_then [`ck`, `cb_begin`, `cb_end`, `bm_end`, `el1_bits_of ms1`,
                    `frame64_ffi <| inputs := fs; outputs := []; write_limit := NONE |>`,
                    `ms1`, `fs`, `[]`, `ms_end`, `st_end`] mp_tac bm_liveness_eval_rtc
    \\ simp [LET_THM]
    \\ impl_tac >- (
         rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
         \\ simp [frame64_ffi_def, ffiTheory.initial_ffi_state_def, sent_frames_of_def])
    \\ strip_tac
    \\ qexists_tac `s_wait` \\ simp []
    \\ irule relationTheory.RTC_TRANS
    \\ qexists_tac `(FLAT fs, [], ms1)`
    \\ conj_tac
    >- (irule bm_det_run_imp_rtc \\ qexists_tac `49` \\ simp [])
    \\ fs [limit_frames_def])
  \\ MATCH_MP_TAC bm_slot_nonvacuous \\ simp []
QED
