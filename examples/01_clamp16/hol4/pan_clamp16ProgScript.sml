(*
  pan_clamp16Prog: Automatic Certifying Translation of `clamp16_step` into Zero-GC
  Pancake + Whole-Program 16-Byte Reactive Stream Semantics.
*)
Theory pan_clamp16Prog
Ancestors
  hol2panCore hol2panLoop panShimSpec panFrameSpec panFrameRunner
  panFrame16Runner panSlotUtil panCompileLift pan_clamp16Spec
  panLang panSem pan_globals pan_to_targetProof
Libs
  preamble hol2panLib

(* 1-line certifying HOL4 -> Pancake translation + WCET proof *)
val clamp16_res = hol2panLib.pan_translate pan_clamp16SpecTheory.clamp16_step_def;
val clamp16_step_pan_decl_def = #decl_def clamp16_res;
val clamp16_step_pan_body_def = #body_def clamp16_res;
val clamp16_step_pan_wcet     = #wcet_thm clamp16_res;
val clamp16_wcet_tm           = numSyntax.term_of_int (#wcet clamp16_res);

Definition clamp16_pan_code_def:
  clamp16_pan_code : panLang$decl list =
    [pan_frame16_main_decl «clamp16_step»; clamp16_step_pan_decl]
End

Theorem clamp16_pan_code_wf:
  pancake_good_code clamp16_pan_code ∧
  distinct_params (functions clamp16_pan_code) ∧
  ALL_DISTINCT (MAP FST (functions clamp16_pan_code)) ∧
  size_of_eids clamp16_pan_code < dimword (:64) ∧
  dec_shapes clamp16_pan_code = [] ∧
  decs_stcnames [] clamp16_pan_code = SOME []
Proof
  simp [clamp16_pan_code_def, pan_frame16_main_decl_def, clamp16_step_pan_decl_def,
        clamp16_step_pan_body_def, pan_frame16_body_def, pan_frame16_while_def,
        pan_frame16_while_body_def, pan_load_le64_exp_def, pan_store_le64_prog_def,
        pan_to_targetProofTheory.pancake_good_code_def,
        panLangTheory.functions_def, panLangTheory.size_of_eids_def,
        pan_globalsTheory.dec_shapes_def, panSemTheory.decs_stcnames_def]
  \\ EVAL_TAC \\ simp []
QED

Theorem clamp16_pan_semantics:
  ∀(memf:word64 -> word8) (io:frame_io).
    io.outputs = [] ∧ EVERY (λf. LENGTH f = 16) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls (pan_init_state memf (frame16_ffi io)) «main» clamp16_pan_code =
        Terminate Success evs ∧
      stop_after_err 16 evs ∧
      sent_frames_of 16 «send16» evs =
        limit_frames io.write_limit
          (SND (frame16_run (λ(u:unit) (x, y). (u, clamp16_step x y)) () io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `s0 = pan_init_state memf (frame16_ffi io)`
  \\ qabbrev_tac `s_init = s0 with <| structs := [];
        code := FEMPTY |+ («main», ([], pan_frame16_body «clamp16_step», One))
                       |+ («clamp16_step», ([(«p0_x», One); («p1_lim», One)], clamp16_step_pan_body, Comb [One; One])) |>`
  \\ `evaluate_decls (s0 with structs := []) clamp16_pan_code = SOME s_init` by (
       simp [clamp16_pan_code_def, pan_frame16_main_decl_def, clamp16_step_pan_decl_def,
             panSemTheory.evaluate_decls_def, panLangTheory.is_wf_shape_def, Abbr `s_init`, Abbr `s0`, pan_init_state_def,
             panSemTheory.state_component_equality])
  \\ qspecl_then [`io`, `clamp16_step`, `«clamp16_step»`, `«p0_x»`, `«p1_lim»`,
                  `clamp16_step_pan_body`, `^(clamp16_wcet_tm)`, `clamp16_pan_code`, `s0`, `s_init`]
       mp_tac pan_frame16_semantics_decls
  \\ impl_tac
  >- (
    simp [clamp16_pan_code_wf, Abbr `s_init`, Abbr `s0`, pan_init_state_def, FLOOKUP_UPDATE]
    \\ conj_tac
    >- (mp_tac pan_slot_buf_mem_ok \\ simp [buf_mem_ok_def])
    \\ rpt strip_tac
    \\ irule clamp16_step_pan_wcet \\ simp [])
  \\ strip_tac
  \\ qexists_tac `evs` \\ simp []
QED
