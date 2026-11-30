(*
  pan_actuatorCompile: Fast In-Logic Zero-GC ARM64 Compilation of `actuator_pan_code`.
*)
Theory pan_actuatorCompile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_actuatorSpec pan_actuatorProg
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {
    prefix          = "actuator_",
    pan_code_def    = pan_actuatorProgTheory.actuator_pan_code_def,
    output_filename = "../build/actuator_arm8.S"
  };

val actuator_compiled_raw = save_thm ("actuator_compiled_raw", #compiled_thm compiled);

Theorem actuator_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» actuator_pan_code
        actuator_code actuator_data info smax actuator_oracle mc0 ∧
      0 < LENGTH actuator_code ∧
      LENGTH actuator_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH actuator_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule actuator_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, actuator_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\ simp []
QED
