(*
  pan_txarenaProg: Auto-Generated Certifying hol2pan v2 Translation Module.
  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory pan_txarenaProg
Ancestors
  hol2panCore hol2panLoop hol2panV2Core hol2panArena panShimSpec panFrameSpec panFrameRunner panFrame16Runner panFrame64Runner panSlotUtil panCompileLift panLang panSem pan_txarenaSpec
Libs
  preamble hol2panTransLib

val _ =
  hol2panTransLib.translate_kernel_module {
    prefix    = "txarena_",
    helpers   = [
    pan_txarenaSpecTheory.decode_tx_op_def,
    pan_txarenaSpecTheory.tx_mix_bounded_def
  ],
    tailrecs  = [
    (pan_txarenaSpecTheory.tx_mix_go_def, 32)
  ],
    step_def  = pan_txarenaSpecTheory.txarena_step_def,
    init_def  = pan_txarenaSpecTheory.txarena_init_def,
    baremetal = false
  };
