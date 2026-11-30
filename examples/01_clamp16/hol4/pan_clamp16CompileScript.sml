(*
  pan_clamp16Compile: Fast In-Logic Zero-GC ARM64 Compilation of `clamp16_pan_code`
  (`gc_kind := None`, `code_bytes <= 16,384`, concrete static stack bound `smax < 32000`).
*)
Theory pan_clamp16Compile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_clamp16Spec pan_clamp16Prog
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {
    prefix          = "clamp16_",
    pan_code_def    = pan_clamp16ProgTheory.clamp16_pan_code_def,
    output_filename = "../build/clamp16_arm8.S"
  };

val clamp16_compiled_raw = save_thm ("clamp16_compiled_raw", #compiled_thm compiled);

Theorem clamp16_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send16» «recv16» clamp16_pan_code
        clamp16_code clamp16_data info smax clamp16_oracle mc0 ∧
      0 < LENGTH clamp16_code ∧
      LENGTH clamp16_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH clamp16_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule clamp16_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, clamp16_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ fs [listTheory.LENGTH_NIL]
QED
