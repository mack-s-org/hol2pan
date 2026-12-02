(*
  pan_authcellProg: Auto-Generated Certifying hol2pan v2 Translation Module.
  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory pan_authcellProg
Ancestors
  hol2panCore hol2panLoop hol2panV2Core hol2panArena panShimSpec panFrameSpec panFrameRunner panFrame16Runner panFrame64Runner panSlotUtil panCompileLift panLang panSem pan_authcellSpec
Libs
  preamble hol2panTransLib

val _ =
  hol2panTransLib.translate_kernel_module {
    prefix    = "authcell_",
    helpers   = [
    pan_authcellSpecTheory.bswap32x2_def,
    pan_authcellSpecTheory.sha256_k_def,
    pan_authcellSpecTheory.sha256_round_def,
    pan_authcellSpecTheory.sha256_compress_def,
    pan_authcellSpecTheory.mac_pair_ok_def,
    pan_authcellSpecTheory.hmac_check_pkt_def
  ],
    tailrecs  = [],
    step_def  = pan_authcellSpecTheory.authcell_step_def,
    init_def  = pan_authcellSpecTheory.authcell_init_def,
    baremetal = false
  };
