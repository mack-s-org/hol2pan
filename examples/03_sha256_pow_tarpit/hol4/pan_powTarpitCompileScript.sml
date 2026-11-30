(*
  pan_powTarpitCompile: Fast In-Logic Zero-GC ARM64 Compilation of 64-Round
  SHA-256 PoW Tarpit (`pow_tarpit_pan_code`).
*)
Theory pan_powTarpitCompile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_powTarpitSpec pan_powTarpitProg
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {
    prefix          = "pow_tarpit_",
    pan_code_def    = pan_powTarpitProgTheory.pow_tarpit_pan_code_def,
    output_filename = "../build/pow_tarpit_arm8.S"
  };

val pow_tarpit_compiled_raw = save_thm ("pow_tarpit_compiled_raw", #compiled_thm compiled);

Theorem pow_tarpit_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» pow_tarpit_pan_code
        pow_tarpit_code pow_tarpit_data info smax pow_tarpit_oracle mc0 ∧
      0 < LENGTH pow_tarpit_code ∧
      LENGTH pow_tarpit_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH pow_tarpit_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule pow_tarpit_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, pow_tarpit_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\ simp []
QED
