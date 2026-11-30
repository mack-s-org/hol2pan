(*
  pan_guardrailCompile: Fast In-Logic Zero-GC ARM64 Compilation of `guardrail_pan_code`.
*)
Theory pan_guardrailCompile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_guardrailSpec pan_guardrailProg
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {
    prefix          = "guardrail_",
    pan_code_def    = pan_guardrailProgTheory.guardrail_pan_code_def,
    output_filename = "../build/guardrail_arm8.S"
  };

val guardrail_compiled_raw = save_thm ("guardrail_compiled_raw", #compiled_thm compiled);

Theorem guardrail_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» guardrail_pan_code
        guardrail_code guardrail_data info smax guardrail_oracle mc0 ∧
      0 < LENGTH guardrail_code ∧
      LENGTH guardrail_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH guardrail_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule guardrail_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, guardrail_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\ simp []
QED
