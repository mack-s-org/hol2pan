(*
  pan_powTarpitKernel: Top-Level Machine-Checked Whole-Binary Theorem & Non-Vacuity
  Certificate for Zero-GC ARM64 Linux 64-Round SHA-256 PoW Tarpit.
*)
Theory pan_powTarpitKernel
Ancestors
  panShimSpec panFrameSpec panArm8Erasure panShimProof panSlotUtil
  panCompileLift panCompose
  pan_powTarpitSpec pan_powTarpitProg pan_powTarpitCompile
Libs
  preamble

Theorem pow_tarpit_kernel_correct:
  ∀ms0:arm8_state.
    pan_slot_loaded pan_shim64_words pow_tarpit_code pow_tarpit_data ms0 ⇒
      let ms1 = FUNPOW arm8$Next 43 ms0 in
      let cb_end = slot_cb_end (LENGTH pow_tarpit_code) in
      let bm_end = slot_bm_buf_end (LENGTH pow_tarpit_data) in
      let cbsp = slot_cbspace (LENGTH pow_tarpit_code) in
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
         ∃inp_f out_f ms_f exit_code.
           RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
             (inp, [], ms0) (inp_f, out_f, ms_f) ∧
           svc_exit_group_rel exit_code ms_f) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_rel svc_write_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ⇒
           (exit_code = 0w ∨ exit_code = 1w ∨ exit_code = 2w) ∧
           list$isPREFIX out_f (pow_tarpit_run inp)) ∧
      (∀(inp:word8 list) inp_f out_f ms_f exit_code.
         RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
           (inp, [], ms0) (inp_f, out_f, ms_f) ∧
         svc_exit_group_rel exit_code ms_f ∧
         exit_code = 0w ⇒
           out_f = pow_tarpit_run inp)
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH pow_tarpit_code))
                       (slot_bm_buf_end (LENGTH pow_tarpit_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule pow_tarpit_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`pow_tarpit_step`, `pow_tarpit_init`,
                  `pow_tarpit_pan_code`, `pow_tarpit_code`, `pow_tarpit_data`,
                  `info`, `smax`, `pow_tarpit_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac
  >- (simp [] \\ rpt strip_tac \\ drule_all pow_tarpit_pan_semantics
      \\ strip_tac \\ qexists_tac `evs` \\ simp [])
  \\ REWRITE_TAC [pow_tarpit_run_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem pow_tarpit_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_slot_loaded pan_shim64_words pow_tarpit_code pow_tarpit_data ms0 ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA0 ∧
    aligned 4 ms0.SP_EL0
Proof
  qabbrev_tac `mc0 = pan_mc_slot (slot_cb_end (LENGTH pow_tarpit_code))
                       (slot_bm_buf_end (LENGTH pow_tarpit_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) pan_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, pan_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule pow_tarpit_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`pow_tarpit_step`, `pow_tarpit_init`,
                  `pow_tarpit_pan_code`, `pow_tarpit_code`, `pow_tarpit_data`,
                  `info`, `smax`, `pow_tarpit_oracle`, `mc0`]
       mp_tac pan_frame64_kernel_compose
  \\ impl_tac
  >- (simp [] \\ rpt strip_tac \\ drule_all pow_tarpit_pan_semantics
      \\ strip_tac \\ qexists_tac `evs` \\ simp [])
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
