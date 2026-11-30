(*
  pan_guardrailProg: Automatic Certifying Translation of `guardrail_step` into
  Zero-GC Pancake + Whole-Program 64-Byte Stateful Reactive Semantics.
*)
Theory pan_guardrailProg
Ancestors
  hol2panCore hol2panLoop panShimSpec panFrameSpec panFrameRunner
  panFrame64Runner panSlotUtil panCompileLift pan_guardrailSpec
  panLang panSem pan_globals pan_to_targetProof
Libs
  preamble hol2panLib

val guardrail_res = hol2panLib.pan_translate pan_guardrailSpecTheory.guardrail_step_def;
val guardrail_step_pan_decl_def = #decl_def guardrail_res;
val guardrail_step_pan_body_def = #body_def guardrail_res;
val guardrail_step_pan_wcet     = #wcet_thm guardrail_res;
val guardrail_wcet_tm           = numSyntax.term_of_int (#wcet guardrail_res);

Definition guardrail_st_sh_def:
  guardrail_st_sh : shape = Comb [One; One; One; One; One]
End

Definition guardrail_init_exp_def:
  guardrail_init_exp : panLang$exp =
    RStruct [Const 0; Const 1000000; Const 255; Const 0; Const 0]
End

Definition guardrail_pan_code_def:
  guardrail_pan_code : panLang$decl list =
    [pan_frame64_main_decl «guardrail_step» guardrail_st_sh guardrail_init_exp;
     guardrail_step_pan_decl]
End

Theorem guardrail_pan_code_wf:
  pancake_good_code guardrail_pan_code ∧
  distinct_params (functions guardrail_pan_code) ∧
  ALL_DISTINCT (MAP FST (functions guardrail_pan_code)) ∧
  size_of_eids guardrail_pan_code < dimword (:64) ∧
  dec_shapes guardrail_pan_code = [] ∧
  decs_stcnames [] guardrail_pan_code = SOME []
Proof
  simp [guardrail_pan_code_def, pan_frame64_main_decl_def, guardrail_step_pan_decl_def,
        guardrail_step_pan_body_def, guardrail_st_sh_def, guardrail_init_exp_def,
        pan_frame64_body_def, pan_frame64_while_def, pan_frame64_while_body_def,
        pan_frame64_sh_def, pan_load_le64_exp_def, pan_store_le64_prog_def,
        pan_to_targetProofTheory.pancake_good_code_def,
        panLangTheory.functions_def, panLangTheory.size_of_eids_def,
        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
  \\ EVAL_TAC \\ simp []
QED

Theorem guardrail_pan_semantics:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (pan_init_state memf (frame64_ffi io)) «main» guardrail_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run guardrail_step guardrail_init io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `to_st = (λr:guardrail_st. RStruct [w64_v r.spent; w64_v r.budget_cap;
                                                     w64_v r.allow_mask; w64_v r.last_nonce;
                                                     w64_v r.tx_ok])`
  \\ qabbrev_tac `s0 = pan_init_state memf (frame64_ffi io)`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY
          |+ («main», ([], pan_frame64_body «guardrail_step» guardrail_st_sh guardrail_init_exp, One))
          |+ («guardrail_step», ([(«p0_st», guardrail_st_sh); («p1_req», pan_frame64_sh)],
                                 guardrail_step_pan_body, Comb [guardrail_st_sh; pan_frame64_sh])) |>`
  \\ `evaluate_decls (s0 with structs := []) guardrail_pan_code = SOME s_init` by (
       simp [guardrail_pan_code_def, pan_frame64_main_decl_def, guardrail_step_pan_decl_def,
             guardrail_st_sh_def, pan_frame64_sh_def,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ `(λr:pan_frame64. RStruct [w64_v r.w0; w64_v r.w1; w64_v r.w2; w64_v r.w3;
                                w64_v r.w4; w64_v r.w5; w64_v r.w6; w64_v r.w7]) = pan_frame64_v` by
       simp [FUN_EQ_THM, pan_frame64_v_def, w64_v_def]
  \\ qspecl_then [`io`, `guardrail_init`, `guardrail_step`, `to_st`, `guardrail_st_sh`,
                  `guardrail_init_exp`, `«guardrail_step»`, `«p0_st»`, `«p1_req»`,
                  `guardrail_step_pan_body`, `^(guardrail_wcet_tm)`, `guardrail_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame64_semantics_decls
  \\ impl_tac
  >- (
    simp [guardrail_pan_code_wf, guardrail_st_sh_def, guardrail_init_exp_def, guardrail_init_def,
          Abbr `to_st`, Abbr `s_init`, Abbr `s0`, pan_init_state_def, FLOOKUP_UPDATE,
          no_named_def, shape_of_simps, panSemTheory.shape_of_def, panSemTheory.eval_def, OPT_MMAP_def,
          integer_wordTheory.i2w_pos, w64_v_def, pan_slot_buf_mem_ok]
    \\ rpt strip_tac
    \\ qspecl_then [`x`, `f`, `st`] mp_tac guardrail_step_pan_wcet
    \\ simp [w64_v_def, pan_frame64_v_def])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED
