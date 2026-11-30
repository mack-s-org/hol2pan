(*
  pan_powTarpitProg: Automatic Certifying Translation of 64-Round FIPS 180-4
  SHA-256 Proof-of-Work Tarpit (`sha256_k`, `sha256_round`, `pow_tarpit_step`)
  into Zero-GC Pancake + Whole-Program 64-Byte Stateful Reactive Semantics.
*)
Theory pan_powTarpitProg
Ancestors
  hol2panCore hol2panLoop panShimSpec panFrameSpec panFrameRunner
  panFrame64Runner panSlotUtil panCompileLift pan_powTarpitSpec
  panLang panSem pan_globals pan_to_targetProof
Libs
  preamble hol2panLib

val k_res     = hol2panLib.pan_translate pan_powTarpitSpecTheory.sha256_k_def;
val round_res = hol2panLib.pan_translate pan_powTarpitSpecTheory.sha256_round_def;
val step_res  = hol2panLib.pan_translate pan_powTarpitSpecTheory.pow_tarpit_step_def;

val sha256_k_pan_decl_def        = #decl_def k_res;
val sha256_k_pan_body_def        = #body_def k_res;
val sha256_round_pan_decl_def    = #decl_def round_res;
val sha256_round_pan_body_def    = #body_def round_res;
val pow_tarpit_step_pan_decl_def = #decl_def step_res;
val pow_tarpit_step_pan_body_def = #body_def step_res;
val pow_tarpit_step_pan_wcet     = #wcet_thm step_res;
val k_step_tm = numSyntax.term_of_int (#wcet step_res);

Definition pow_tarpit_st_sh_def:
  pow_tarpit_st_sh : shape = Comb [One; One; One; One]
End

Definition pow_tarpit_init_exp_def:
  pow_tarpit_init_exp : panLang$exp =
    RStruct [Const 1152921504606846975; Const 0; Const 0; Const 0]
End

Definition pow_tarpit_pan_code_def:
  pow_tarpit_pan_code : panLang$decl list =
    [pan_frame64_main_decl «pow_tarpit_step» pow_tarpit_st_sh pow_tarpit_init_exp;
     pow_tarpit_step_pan_decl;
     sha256_round_pan_decl;
     sha256_k_pan_decl]
End

Theorem pow_tarpit_pan_code_wf:
  pancake_good_code pow_tarpit_pan_code ∧
  distinct_params (functions pow_tarpit_pan_code) ∧
  ALL_DISTINCT (MAP FST (functions pow_tarpit_pan_code)) ∧
  size_of_eids pow_tarpit_pan_code < dimword (:64) ∧
  dec_shapes pow_tarpit_pan_code = [] ∧
  decs_stcnames [] pow_tarpit_pan_code = SOME []
Proof
  simp [pow_tarpit_pan_code_def, pan_frame64_main_decl_def,
        pow_tarpit_step_pan_decl_def, pow_tarpit_step_pan_body_def,
        sha256_round_pan_decl_def, sha256_round_pan_body_def,
        sha256_k_pan_decl_def, sha256_k_pan_body_def,
        pow_tarpit_st_sh_def, pow_tarpit_init_exp_def,
        pan_frame64_body_def, pan_frame64_while_def, pan_frame64_while_body_def,
        pan_frame64_sh_def, pan_load_le64_exp_def, pan_store_le64_prog_def,
        pan_to_targetProofTheory.pancake_good_code_def,
        panLangTheory.functions_def, panLangTheory.size_of_eids_def,
        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
  \\ EVAL_TAC \\ simp []
QED

Theorem pow_tarpit_pan_semantics:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (pan_init_state memf (frame64_ffi io)) «main» pow_tarpit_pan_code =
        Terminate Success evs ∧
      stop_after_err 64 evs ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run pow_tarpit_step pow_tarpit_init io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `to_st = (λr:pow_tarpit_st. RStruct [w64_v r.target; w64_v r.allow_count;
                                                      w64_v r.deny_count; w64_v r.last_hi64])`
  \\ qabbrev_tac `s0 = pan_init_state memf (frame64_ffi io)`
  \\ qabbrev_tac `sha_sh = Comb [One; One; One; One; One; One; One; One; One;
                                 One; One; One; One; One; One; One; One; One;
                                 One; One; One; One; One; One; One]`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY
          |+ («main», ([], pan_frame64_body «pow_tarpit_step» pow_tarpit_st_sh pow_tarpit_init_exp, One))
          |+ («pow_tarpit_step», ([(«p0_st», pow_tarpit_st_sh); («p1_req», pan_frame64_sh)],
                                  pow_tarpit_step_pan_body, Comb [pow_tarpit_st_sh; pan_frame64_sh]))
          |+ («sha256_round», ([(«p0_s», sha_sh)], sha256_round_pan_body, sha_sh))
          |+ («sha256_k», ([(«p0_r», One)], sha256_k_pan_body, One)) |>`
  \\ `evaluate_decls (s0 with structs := []) pow_tarpit_pan_code = SOME s_init` by (
       simp [pow_tarpit_pan_code_def, pan_frame64_main_decl_def,
             pow_tarpit_step_pan_decl_def, sha256_round_pan_decl_def, sha256_k_pan_decl_def,
             pow_tarpit_st_sh_def, pan_frame64_sh_def, Abbr `sha_sh`,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ `(λr:pan_frame64. RStruct [w64_v r.w0; w64_v r.w1; w64_v r.w2; w64_v r.w3;
                                w64_v r.w4; w64_v r.w5; w64_v r.w6; w64_v r.w7]) = pan_frame64_v` by
       simp [FUN_EQ_THM, pan_frame64_v_def, w64_v_def]
  \\ qspecl_then [`io`, `pow_tarpit_init`, `pow_tarpit_step`, `to_st`, `pow_tarpit_st_sh`,
                  `pow_tarpit_init_exp`, `«pow_tarpit_step»`, `«p0_st»`, `«p1_req»`,
                  `pow_tarpit_step_pan_body`, `^(k_step_tm)`, `pow_tarpit_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame64_semantics_decls
  \\ impl_tac
  >- (
    simp [pow_tarpit_pan_code_wf, pow_tarpit_st_sh_def, pow_tarpit_init_exp_def, pow_tarpit_init_def,
          Abbr `to_st`, Abbr `s_init`, Abbr `s0`, pan_init_state_def, FLOOKUP_UPDATE,
          no_named_def, shape_of_simps, panSemTheory.shape_of_def, panSemTheory.eval_def, OPT_MMAP_def,
          integer_wordTheory.i2w_pos, w64_v_def, pan_slot_buf_mem_ok]
    \\ rpt strip_tac
    \\ qspecl_then [`x`, `f`, `st`] mp_tac pow_tarpit_step_pan_wcet
    \\ simp [Abbr `sha_sh`, FLOOKUP_UPDATE, w64_v_def, pan_frame64_v_def])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED
