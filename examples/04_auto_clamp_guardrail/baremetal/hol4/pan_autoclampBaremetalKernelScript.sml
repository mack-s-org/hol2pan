(*
  pan_autoclampBaremetalKernel: Auto-Generated Zero-OS Bare-Metal EL1h Whole-Binary Theorem & Non-Vacuity.
  ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC.
*)
Theory pan_autoclampBaremetalKernel
Ancestors
  hol2panCore panShimSpec panFrameSpec panFrameRunner panFrame64Runner
  panArm8Erasure panShimProof panSlotUtil panCompileLift panCompose
  panBaremetalSpec panBaremetalErasure panBaremetalShimProof panBaremetalCompose
  pan_autoclampSpec pan_autoclampProg pan_autoclampCompile
  panLang panSem
Libs
  preamble

Theorem autoclamp_bm_pan_semantics_local[local]:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (bm_pan_init_state memf (frame64_ffi io)) «main» autoclamp_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run autoclamp_step autoclamp_init io.inputs)) ∧
      (io.write_limit = NONE ⇒ ∃e. MEM e evs ∧ event_is_err 64 e)
Proof
  rpt strip_tac
  \\ qspecl_then [`bm_pan_init_state memf (frame64_ffi io)`, `io`] mp_tac autoclamp_pan_semantics_any
  \\ impl_tac >- simp [bm_pan_init_state_def, bm_slot_buf_mem_ok]
  \\ strip_tac \\ qexists_tac `evs` \\ simp []
QED

Theorem autoclamp_bm_kernel_correct:
  ∀ms0:arm8_state.
    pan_bm_loaded autoclamp_code autoclamp_data ms0 ⇒
      let cb_end = bm_cb_end (LENGTH autoclamp_code) in
      let bm_end = bm_bm_buf_end (LENGTH autoclamp_data) in
      let cbsp = bm_cbspace (LENGTH autoclamp_code) in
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
           list$isPREFIX out_f (autoclamp_run inp)) ∧
      (∀fs:word8 list list.
         EVERY (λf. LENGTH f = 64) fs ⇒
           ∃ms_wait.
             RTC uart_step_rel
               (FLAT fs, [], ms0)
               ([], autoclamp_run (FLAT fs), ms_wait) ∧
             el1_state_ok ms_wait)
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH autoclamp_code))
                       (bm_bm_buf_end (LENGTH autoclamp_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule autoclamp_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`autoclamp_step`, `autoclamp_init`,
                  `autoclamp_pan_code`, `autoclamp_code`, `autoclamp_data`,
                  `info`, `smax`, `autoclamp_oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\ impl_tac
  >- simp [autoclamp_bm_pan_semantics_local,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ REWRITE_TAC [autoclamp_run_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem autoclamp_bm_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_bm_loaded autoclamp_code autoclamp_data ms0 ∧
    ms0.PSTATE.EL = 1w ∧
    ms0.PSTATE.SPS = T ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA ∧
    aligned 4 ms0.SP_EL1
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH autoclamp_code))
                       (bm_bm_buf_end (LENGTH autoclamp_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule autoclamp_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`autoclamp_step`, `autoclamp_init`,
                  `autoclamp_pan_code`, `autoclamp_code`, `autoclamp_data`,
                  `info`, `smax`, `autoclamp_oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\ impl_tac
  >- simp [autoclamp_bm_pan_semantics_local,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
