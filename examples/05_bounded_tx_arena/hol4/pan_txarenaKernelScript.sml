(*
  pan_txarenaKernel: Auto-Generated Whole-Binary ARM64 Linux Theorem & Non-Vacuity Certificate.
*)
Theory pan_txarenaKernel
Ancestors
  panShimSpec panFrameSpec panArm8Erasure panShimProof panSlotUtil
  panCompileLift panCompose
  pan_txarenaSpec pan_txarenaProg pan_txarenaCompile
Libs
  preamble

Theorem txarena_kernel_correct:
  ∀ms0:arm8_state.
    pan_slot_loaded pan_shim64_words txarena_code txarena_data ms0 ⇒
      let ms1 = FUNPOW arm8$Next 43 ms0 in
      let cb_end = slot_cb_end (LENGTH txarena_code) in
      let bm_end = slot_bm_buf_end (LENGTH txarena_data) in
      let cbsp = slot_cbspace (LENGTH txarena_code) in
      (∀(io:frame_io) ffi_if inst_if.
         io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ∧
         real_interfer_ok_slot cb_end bm_end cbsp
           [ExtCall «send64»; ExtCall «recv64»] (bits_of ms0) ffi_if inst_if ⇒
           let rmc = real_mc (bits_of ms0)
                       (pan_mc_slot cb_end bm_end
                          [ExtCall «send64»; ExtCall «recv64»] ffi_if inst_if) in
             rmc.target = arm8_target_real (bits_of ms0) ∧
             ¬machine_sem rmc (frame64_ffi io) ms1 Fail) ∧
      (∀inp:word8 list.
         ∃inp_f out_f ms_f.
           RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
             (inp, [], ms0) (inp_f, out_f, ms_f) ∧
           svc_exit_group_rel 0w ms_f ∧
           out_f = txarena_run inp) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_rel svc_write_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ⇒
           (exit_code = 0w ∨ exit_code = 1w) ∧
           list$isPREFIX out_f (txarena_run inp)) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ∧
         exit_code = 0w ⇒
           out_f = txarena_run inp)
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH txarena_code))
                       (slot_bm_buf_end (LENGTH txarena_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule txarena_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`txarena_step`, `txarena_init`,
                  `txarena_pan_code`, `txarena_code`, `txarena_data`,
                  `info`, `smax`, `txarena_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac >- simp [txarena_pan_semantics]
  \\ REWRITE_TAC [txarena_run_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem txarena_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_slot_loaded pan_shim64_words txarena_code txarena_data ms0 ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA0 ∧
    aligned 4 ms0.SP_EL0
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH txarena_code))
                       (slot_bm_buf_end (LENGTH txarena_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule txarena_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`txarena_step`, `txarena_init`,
                  `txarena_pan_code`, `txarena_code`, `txarena_data`,
                  `info`, `smax`, `txarena_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac >- simp [txarena_pan_semantics]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
