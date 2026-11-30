(*
  pan_clamp16Spec: Pure 20-Line HOL4 Safety Clamp Specification (Phase 1 Vertical Slice,
  SHA-256 Pinned by Gate).
*)
Theory pan_clamp16Spec
Ancestors
  panFrameSpec words arithmetic list
Libs
  preamble blastLib

Definition clamp16_step_def:
  clamp16_step (x:word64) (lim:word64) : word64 # word64 =
    let safe_lim = if lim >₊ 10000w then 10000w else lim in
    let clamped  = if x >₊ safe_lim then safe_lim else x in
    let clipped  = if x >₊ safe_lim then 1w else 0w in
      (clamped, clipped)
End

Definition clamp16_run_def:
  clamp16_run (inp:word8 list) : word8 list =
    FLAT (SND (frame16_run (λ(u:unit) (x, lim). (u, clamp16_step x lim)) () (chunks16 inp)))
End

Theorem clamp16_step_safe_bounds:
  ∀x lim.
    FST (clamp16_step x lim) ≤₊ 10000w ∧
    FST (clamp16_step x lim) ≤₊ lim ∧
    (SND (clamp16_step x lim) = 1w ∨ SND (clamp16_step x lim) = 0w)
Proof
  rpt gen_tac \\ Cases_on `lim >₊ 10000w` \\ rw [clamp16_step_def] \\ rpt (pop_assum mp_tac) \\ blastLib.BBLAST_TAC
QED
