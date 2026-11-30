(*
  pan_actuatorProg: Automatic Certifying Translation of `actuator_step` into
  Zero-GC Pancake + Whole-Program 64-Byte Stateful Reactive Semantics.
*)
Theory pan_actuatorProg
Ancestors
  hol2panCore hol2panLoop panShimSpec panFrameSpec panFrameRunner
  panFrame64Runner panSlotUtil panCompileLift pan_actuatorSpec
  panLang panSem pan_globals pan_to_targetProof
Libs
  preamble hol2panLib

val actuator_res = hol2panLib.pan_translate pan_actuatorSpecTheory.actuator_step_def;
val actuator_step_pan_decl_def = #decl_def actuator_res;
val actuator_step_pan_body_def = #body_def actuator_res;
val actuator_step_pan_wcet     = #wcet_thm actuator_res;
val actuator_wcet_tm           = numSyntax.term_of_int (#wcet actuator_res);

Definition actuator_st_sh_def:
  actuator_st_sh : shape = Comb [One; One; One; One]
End

Definition actuator_init_exp_def:
  actuator_init_exp : panLang$exp = RStruct [Const 0; Const 0; Const 0; Const 0]
End

Definition actuator_pan_code_def:
  actuator_pan_code : panLang$decl list =
    [pan_frame64_main_decl «actuator_step» actuator_st_sh actuator_init_exp;
     actuator_step_pan_decl]
End

Theorem actuator_pan_code_wf:
  pancake_good_code actuator_pan_code ∧
  distinct_params (functions actuator_pan_code) ∧
  ALL_DISTINCT (MAP FST (functions actuator_pan_code)) ∧
  size_of_eids actuator_pan_code < dimword (:64) ∧
  dec_shapes actuator_pan_code = [] ∧
  decs_stcnames [] actuator_pan_code = SOME []
Proof
  simp [actuator_pan_code_def, pan_frame64_main_decl_def, actuator_step_pan_decl_def,
        actuator_step_pan_body_def, actuator_st_sh_def, actuator_init_exp_def,
        pan_frame64_body_def, pan_frame64_while_def, pan_frame64_while_body_def,
        pan_frame64_sh_def, pan_load_le64_exp_def, pan_store_le64_prog_def,
        pan_to_targetProofTheory.pancake_good_code_def,
        panLangTheory.functions_def, panLangTheory.size_of_eids_def,
        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
  \\ EVAL_TAC \\ simp []
QED

Theorem actuator_pan_semantics:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (pan_init_state memf (frame64_ffi io)) «main» actuator_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run actuator_step actuator_init io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `to_st = (λr:actuator_st. RStruct [w64_v r.prev_vel; w64_v r.prev_pos;
                                                    w64_v r.estop_latched; w64_v r.step_count])`
  \\ qabbrev_tac `s0 = pan_init_state memf (frame64_ffi io)`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY
          |+ («main», ([], pan_frame64_body «actuator_step» actuator_st_sh actuator_init_exp, One))
          |+ («actuator_step», ([(«p0_st», actuator_st_sh); («p1_req», pan_frame64_sh)],
                                actuator_step_pan_body, Comb [actuator_st_sh; pan_frame64_sh])) |>`
  \\ `evaluate_decls (s0 with structs := []) actuator_pan_code = SOME s_init` by (
       simp [actuator_pan_code_def, pan_frame64_main_decl_def, actuator_step_pan_decl_def,
             actuator_st_sh_def, pan_frame64_sh_def,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ `(λr:pan_frame64. RStruct [w64_v r.w0; w64_v r.w1; w64_v r.w2; w64_v r.w3;
                                w64_v r.w4; w64_v r.w5; w64_v r.w6; w64_v r.w7]) = pan_frame64_v` by
       simp [FUN_EQ_THM, pan_frame64_v_def, w64_v_def]
  \\ qspecl_then [`io`, `actuator_init`, `actuator_step`, `to_st`, `actuator_st_sh`,
                  `actuator_init_exp`, `«actuator_step»`, `«p0_st»`, `«p1_req»`,
                  `actuator_step_pan_body`, `^(actuator_wcet_tm)`, `actuator_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame64_semantics_decls
  \\ impl_tac
  >- (
    simp [actuator_pan_code_wf, actuator_st_sh_def, actuator_init_exp_def, actuator_init_def,
          Abbr `to_st`, Abbr `s_init`, Abbr `s0`, pan_init_state_def, FLOOKUP_UPDATE,
          no_named_def, shape_of_simps, panSemTheory.shape_of_def, panSemTheory.eval_def, OPT_MMAP_def,
          integer_wordTheory.i2w_pos, w64_v_def, pan_slot_buf_mem_ok]
    \\ rpt strip_tac
    \\ qspecl_then [`x`, `f`, `st`] mp_tac actuator_step_pan_wcet
    \\ simp [w64_v_def, pan_frame64_v_def])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED
