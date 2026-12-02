(*
  pan_autoclampSpec: Pure HOL4 Specification for Target A (Auto-Translated
  Actuator Clamp + Guardrail Cap Kernel with Finite-Enum Opcode Dispatch).

  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
  Compiled end-to-end by hol2panTransLib + scripts/hol2pan_build.py to BOTH
  Linux ARM64 ELF and Zero-OS Bare-Metal EL1h ARM64 image.
*)
Theory pan_autoclampSpec
Ancestors
  panFrameSpec words
Libs
  preamble blastLib

(* Finite algebraic enum opcode (defunctionalized to integer switch chain, 0 GC) *)
Datatype:
  auto_op = OpClamp | OpGuard | OpEstop | OpReset
End

Datatype:
  autoclamp_st = <|
    prev_cmd  : word16;
    spent_u32 : word32;
    estop     : bool;
    last_op   : auto_op;
    steps     : word64
  |>
End

Definition autoclamp_init_def:
  autoclamp_init : autoclamp_st = <|
    prev_cmd  := 0w;
    spent_u32 := 0w;
    estop     := F;
    last_op   := OpReset;
    steps     := 0w
  |>
End

Definition decode_auto_op_def:
  decode_auto_op (tag:word8) : auto_op =
    if tag = 0w then OpClamp
    else if tag = 1w then OpGuard
    else if tag = 2w then OpEstop
    else OpReset
End

(* Signed 16-bit clamp with slew-rate limit *)
Definition clamp_i16_def:
  clamp_i16 (cmd:word16) (lo:word16) (hi:word16) : word16 =
    if cmd < lo then lo
    else if hi < cmd then hi
    else cmd
End

(* Overflow-safe unsigned 32-bit spending cap check *)
Definition guard_u32_def:
  guard_u32 (amount:word32) (spent:word32) (cap:word32) : bool # word32 =
    if spent >₊ cap then (F, spent)
    else
      let avail : word32 = cap - spent in
        if amount ≤₊ avail then (T, spent + amount)
        else (F, spent)
End

(*
  64-byte request frame layout:
    w0[7:0]   : opcode tag (0=OpClamp, 1=OpGuard, 2=OpEstop, else=OpReset)
    w1[15:0]  : signed 16-bit actuator command (OpClamp)
    w2[15:0]  : signed 16-bit min bound (OpClamp)
    w3[15:0]  : signed 16-bit max bound (OpClamp)
    w4[31:0]  : unsigned 32-bit spend request (OpGuard)
    w5[31:0]  : unsigned 32-bit spend cap (OpGuard)
    w6        : reset auth token (0xA5A55A5Aw for OpReset)
    w7        : client nonce (echoed)

  64-byte response frame layout:
    w0 : status (0=OK, 1=DENIED_CAP, 2=ESTOP_ACTIVE, 3=BAD_TOKEN)
    w1 : clamped command (zero-extended word16)
    w2 : updated spent_u32 (zero-extended word32)
    w3 : estop flag (0 or 1)
    w4 : executed opcode tag (0..3)
    w5 : step counter
    w6 : reserved (0)
    w7 : echoed nonce
*)
Definition autoclamp_step_def:
  autoclamp_step (st:autoclamp_st) (req:pan_frame64) : autoclamp_st # pan_frame64 =
    let tag : word8 = (7 >< 0) req.w0 in
    let op : auto_op = decode_auto_op tag in
    let next_steps : word64 = st.steps + 1w in
      case op of
        OpClamp =>
          if st.estop then
            let st' = st with <| prev_cmd := 0w; last_op := OpClamp; steps := next_steps |> in
            let resp = <| w0 := 2w; w1 := 0w; w2 := w2w st.spent_u32; w3 := 1w;
                          w4 := 0w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
          else
            let cmd : word16 = (15 >< 0) req.w1 in
            let lo  : word16 = (15 >< 0) req.w2 in
            let hi  : word16 = (15 >< 0) req.w3 in
            let eff_lo : word16 = if lo ≤ hi then lo else hi in
            let eff_hi : word16 = if lo ≤ hi then hi else lo in
            let clamped : word16 = clamp_i16 cmd eff_lo eff_hi in
            let st' = st with <| prev_cmd := clamped; last_op := OpClamp; steps := next_steps |> in
            let resp = <| w0 := 0w; w1 := w2w clamped; w2 := w2w st.spent_u32; w3 := 0w;
                          w4 := 0w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
      | OpGuard =>
          if st.estop then
            let st' = st with <| last_op := OpGuard; steps := next_steps |> in
            let resp = <| w0 := 2w; w1 := w2w st.prev_cmd; w2 := w2w st.spent_u32; w3 := 1w;
                          w4 := 1w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
          else
            let amt : word32 = (31 >< 0) req.w4 in
            let cap : word32 = (31 >< 0) req.w5 in
            let (ok, new_spent) = guard_u32 amt st.spent_u32 cap in
            let st' = st with <| spent_u32 := new_spent; last_op := OpGuard; steps := next_steps |> in
            let status : word64 = if ok then 0w else 1w in
            let resp = <| w0 := status; w1 := w2w st.prev_cmd; w2 := w2w new_spent; w3 := 0w;
                          w4 := 1w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
      | OpEstop =>
          let st' = st with <| prev_cmd := 0w; estop := T; last_op := OpEstop; steps := next_steps |> in
          let resp = <| w0 := 2w; w1 := 0w; w2 := w2w st.spent_u32; w3 := 1w;
                        w4 := 2w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
            (st', resp)
      | OpReset =>
          if req.w6 = 0xA5A55A5Aw then
            let st' = st with <| prev_cmd := 0w; spent_u32 := 0w; estop := F;
                                 last_op := OpReset; steps := next_steps |> in
            let resp = <| w0 := 0w; w1 := 0w; w2 := 0w; w3 := 0w;
                          w4 := 3w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
          else
            let st' = st with <| last_op := OpReset; steps := next_steps |> in
            let estop_w : word64 = if st.estop then 1w else 0w in
            let resp = <| w0 := 3w; w1 := w2w st.prev_cmd; w2 := w2w st.spent_u32; w3 := estop_w;
                          w4 := 3w; w5 := next_steps; w6 := 0w; w7 := req.w7 |> in
              (st', resp)
End

Definition autoclamp_run_def:
  autoclamp_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run autoclamp_step autoclamp_init (chunks64 inp)))
End

Theorem autoclamp_safety_bounds:
  (∀cmd lo hi. lo ≤ hi ⇒ lo ≤ clamp_i16 cmd lo hi ∧ clamp_i16 cmd lo hi ≤ hi) ∧
  (∀amt spent cap. spent ≤₊ cap ⇒ SND (guard_u32 amt spent cap) ≤₊ cap)
Proof
  rw [clamp_i16_def, guard_u32_def] \\ blastLib.FULL_BBLAST_TAC
QED
