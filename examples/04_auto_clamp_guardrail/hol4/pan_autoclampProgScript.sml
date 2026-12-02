(*
  pan_autoclampProg: Auto-Generated Certifying hol2pan v2 Translation Module.
  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory pan_autoclampProg
Ancestors
  hol2panCore hol2panLoop hol2panV2Core hol2panArena panShimSpec panFrameSpec panFrameRunner panFrame16Runner panFrame64Runner panSlotUtil panCompileLift panLang panSem pan_autoclampSpec
Libs
  preamble hol2panTransLib

val _ =
  hol2panTransLib.translate_kernel_module {
    prefix    = "autoclamp_",
    helpers   = [
    pan_autoclampSpecTheory.decode_auto_op_def,
    pan_autoclampSpecTheory.clamp_i16_def,
    pan_autoclampSpecTheory.guard_u32_def
  ],
    tailrecs  = [],
    step_def  = pan_autoclampSpecTheory.autoclamp_step_def,
    init_def  = pan_autoclampSpecTheory.autoclamp_init_def,
    baremetal = false
  };
