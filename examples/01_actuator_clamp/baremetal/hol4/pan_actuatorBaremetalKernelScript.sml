(*
  pan_actuatorBaremetalKernel: Top-Level Machine-Checked Bare-Metal EL1h
  Whole-Binary Theorem & Non-Vacuity Certificate for Zero-OS ARM64 Actuator Clamp.

  ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC.
  Runs the exact same hol2pan-certified ARM64 Pancake code (`actuator_code`)
  directly from EL1h CPU reset (`PC = 0x40020000`) over PL011 UART0 MMIO (`0x09000000`).
*)
Theory pan_actuatorBaremetalKernel
Ancestors
  hol2panCore panShimSpec panFrameSpec panFrameRunner panFrame64Runner
  panArm8Erasure panShimProof panSlotUtil panCompileLift panCompose
  panBaremetalSpec panBaremetalErasure panBaremetalShimProof panBaremetalCompose
  pan_actuatorSpec pan_actuatorProg pan_actuatorCompile
  panLang panSem
Libs
  preamble

Theorem actuator_bm_pan_semantics[local]:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (bm_pan_init_state memf (frame64_ffi io)) «main» actuator_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run actuator_step actuator_init io.inputs)) ∧
      (io.write_limit = NONE ⇒ ∃e. MEM e evs ∧ event_is_err 64 e)
Proof
  rpt strip_tac
  \\ qabbrev_tac `to_st = (λr:actuator_st. RStruct [w64_v r.prev_vel; w64_v r.prev_pos;
                                                    w64_v r.estop_latched; w64_v r.step_count])`
  \\ qabbrev_tac `s0 = bm_pan_init_state memf (frame64_ffi io)`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY
          |+ («main», ([], pan_frame64_body «actuator_step» actuator_st_sh actuator_init_exp, One))
          |+ («actuator_step», ([(«p0_st», actuator_st_sh); («p1_req», pan_frame64_sh)],
                                actuator_step_pan_body, Comb [actuator_st_sh; pan_frame64_sh])) |>`
  \\ `evaluate_decls (s0 with structs := []) actuator_pan_code = SOME s_init` by (
       simp [actuator_pan_code_def, pan_frame64_main_decl_def, actuator_step_pan_decl_def,
             actuator_st_sh_def, pan_frame64_sh_def,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, bm_pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ `(λr:pan_frame64. RStruct [w64_v r.w0; w64_v r.w1; w64_v r.w2; w64_v r.w3;
                                w64_v r.w4; w64_v r.w5; w64_v r.w6; w64_v r.w7]) = pan_frame64_v` by
       simp [FUN_EQ_THM, pan_frame64_v_def, w64_v_def]
  \\ qspecl_then [`io`, `actuator_init`, `actuator_step`, `to_st`, `actuator_st_sh`,
                  `actuator_init_exp`, `«actuator_step»`, `«p0_st»`, `«p1_req»`,
                  `actuator_step_pan_body`, `1`, `actuator_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame64_semantics_decls
  \\ impl_tac
  >- (
    simp [actuator_pan_code_wf, actuator_st_sh_def, actuator_init_exp_def, actuator_init_def,
          Abbr `to_st`, Abbr `s_init`, Abbr `s0`, bm_pan_init_state_def, FLOOKUP_UPDATE,
          no_named_def, shape_of_simps, panSemTheory.shape_of_def, panSemTheory.eval_def, OPT_MMAP_def,
          integer_wordTheory.i2w_pos, w64_v_def, bm_slot_buf_mem_ok]
    \\ rpt strip_tac
    \\ qspecl_then [`x`, `f`, `st`] mp_tac actuator_step_pan_wcet
    \\ simp [w64_v_def, pan_frame64_v_def])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED

Theorem actuator_bm_kernel_correct:
  ∀ms0:arm8_state.
    pan_bm_loaded actuator_code actuator_data ms0 ⇒
      let cb_end = bm_cb_end (LENGTH actuator_code) in
      let bm_end = bm_bm_buf_end (LENGTH actuator_data) in
      let cbsp = bm_cbspace (LENGTH actuator_code) in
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
           list$isPREFIX out_f (actuator_run inp)) ∧
      (∀fs:word8 list list.
         EVERY (λf. LENGTH f = 64) fs ⇒
           ∃ms_wait.
             RTC uart_step_rel
               (FLAT fs, [], ms0)
               ([], actuator_run (FLAT fs), ms_wait) ∧
             el1_state_ok ms_wait)
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH actuator_code))
                       (bm_bm_buf_end (LENGTH actuator_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule actuator_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`actuator_step`, `actuator_init`,
                  `actuator_pan_code`, `actuator_code`, `actuator_data`,
                  `info`, `smax`, `actuator_oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\ impl_tac
  >- simp [actuator_bm_pan_semantics,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ REWRITE_TAC [actuator_run_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem actuator_bm_kernel_nonvacuous:
  ∃ms0:arm8_state.
    pan_bm_loaded actuator_code actuator_data ms0 ∧
    ms0.PSTATE.EL = 1w ∧
    ms0.PSTATE.SPS = T ∧
    ms0.TCR_EL1.TBI0 ∧
    ¬ms0.TCR_EL1.TBI1 ∧
    ms0.SCTLR_EL1.SA ∧
    aligned 4 ms0.SP_EL1
Proof
  qabbrev_tac `mc0 = bm_mc_slot (bm_cb_end (LENGTH actuator_code))
                       (bm_bm_buf_end (LENGTH actuator_data))
                       [ExtCall «send64»; ExtCall «recv64»]
                       (K (λ(_, _, s). s)) bm_real_install_if`
  \\ `mc0.target.config = arm8_config` by
       simp [Abbr `mc0`, bm_mc_slot_def, arm8_targetTheory.arm8_target_def]
  \\ drule actuator_compiled_slot_ok \\ strip_tac
  \\ qspecl_then [`actuator_step`, `actuator_init`,
                  `actuator_pan_code`, `actuator_code`, `actuator_data`,
                  `info`, `smax`, `actuator_oracle`, `mc0`]
       mp_tac pan_bm_frame64_kernel_compose
  \\ impl_tac
  >- simp [actuator_bm_pan_semantics,
           BM_MAX_CODE_BYTES_def, BM_MAX_BITMAP_WORDS_def,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED
