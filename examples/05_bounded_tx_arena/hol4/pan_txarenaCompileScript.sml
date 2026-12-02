(*
  pan_txarenaCompile: Auto-Generated In-Logic Zero-GC ARM64 Compilation via cv_trans.
*)
Theory pan_txarenaCompile
Ancestors
  panShimSpec panFrameSpec panCompileCv panCompileLift
  pan_txarenaSpec pan_txarenaProg
  pan_to_targetProof backend_arm8 backend_arm8_cv
Libs
  preamble panCompileArm8Lib

val compiled =
  panCompileArm8Lib.compile_pan_to_arm8 {
    prefix          = "txarena_",
    pan_code_def    = pan_txarenaProgTheory.txarena_pan_code_def,
    output_filename = "../build/txarena_arm8.S"
  };

val txarena_compiled_raw = save_thm ("txarena_compiled_raw", #compiled_thm compiled);

Theorem txarena_compiled_slot_ok:
  ∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
    mc0.target.config = arm8_config ⇒
    ∃info smax.
      pan_compiled_slot_ok «send64» «recv64» txarena_pan_code
        txarena_code txarena_data info smax txarena_oracle mc0 ∧
      0 < LENGTH txarena_code ∧
      LENGTH txarena_code ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH txarena_data ≤ PAN_MAX_BITMAP_WORDS
Proof
  rpt strip_tac
  \\ drule txarena_compiled_raw
  \\ strip_tac
  \\ qexists_tac `c1`
  \\ qpat_x_assum `pan_to_targetProof$compile_prog_max _ _ _ = (_, SOME _)`
       (fn th =>
          let val sm = optionSyntax.dest_some (rand (rhs (concl th)))
          in assume_tac th \\ qexists_tac `^sm` end)
  \\ simp [pan_compiled_slot_ok_def, txarena_pan_code_wf,
           PAN_MAX_CODE_BYTES_def, PAN_MAX_BITMAP_WORDS_def]
  \\ `c1.lab_conf.shmem_extra = []` by fs [listTheory.LENGTH_NIL]
  \\ simp []
QED
