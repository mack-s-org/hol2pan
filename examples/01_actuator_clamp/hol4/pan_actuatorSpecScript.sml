(*
  pan_actuatorSpec: Physical AI Motor Actuator Safety Controller Specification
  (Torque Clamp, Velocity Slew-Rate Envelope, Position Envelope, Latched E-Stop).
  SHA-256 Pinned by Gate.
*)
Theory pan_actuatorSpec
Ancestors
  panFrameSpec words arithmetic list
Libs
  preamble blastLib

Datatype:
  actuator_st = <|
    prev_vel      : word64;
    prev_pos      : word64;
    estop_latched : word64;
    step_count    : word64
  |>
End

Definition actuator_init_def:
  actuator_init : actuator_st =
    <| prev_vel := 0w; prev_pos := 0w; estop_latched := 0w; step_count := 0w |>
End

(*
  Input frame64 (signed two's-complement word64 fields):
    w0 = cmd_torque     (clamped to [-500, +500] and [-max_t, +max_t])
    w1 = cmd_vel        (slew-rate limited to prev_vel ± 50 and clamped to [-2000, +2000])
    w2 = measured_pos   (safe envelope [-10000, +10000]; out-of-envelope forces safe stop)
    w3 = estop_btn      (nonzero permanently latches E-Stop => torque=0, vel=0)
    w4 = max_torque_cfg (unsigned, capped by hard ceiling 500w)
    w5 = max_vel_cfg    (unsigned, capped by hard ceiling 2000w)
    w6 = watchdog_ok    (0w triggers transient safe stop => torque=0, vel=0)
    w7 = seq_id         (echoed)
*)
Definition actuator_step_def:
  actuator_step (st:actuator_st) (req:pan_frame64) : actuator_st # pan_frame64 =
    let estop_now = if st.estop_latched ≠ 0w then 1w
                    else if req.w3 ≠ 0w then 1w else 0w in
    let pos_fault = if req.w2 < -10000w then 1w
                    else if req.w2 > 10000w then 1w else 0w in
    let wd_fault  = if req.w6 = 0w then 1w else 0w in
    let safe_stop = if estop_now ≠ 0w then 1w
                    else if pos_fault ≠ 0w then 1w
                    else if wd_fault ≠ 0w then 1w else 0w in
    let t_cap = if req.w4 >₊ 500w then 500w else req.w4 in
    let v_cap = if req.w5 >₊ 2000w then 2000w else req.w5 in
    let t_neg = 0w - t_cap in
    let v_neg = 0w - v_cap in
    let t_clamped =
          if req.w0 > t_cap then t_cap
          else if req.w0 < t_neg then t_neg
          else req.w0 in
    let slew_hi = st.prev_vel + 50w in
    let slew_lo = st.prev_vel - 50w in
    let v_slewed =
          if req.w1 > slew_hi then slew_hi
          else if req.w1 < slew_lo then slew_lo
          else req.w1 in
    let v_clamped =
          if v_slewed > v_cap then v_cap
          else if v_slewed < v_neg then v_neg
          else v_slewed in
    let out_torque = if safe_stop ≠ 0w then 0w else t_clamped in
    let out_vel    = if safe_stop ≠ 0w then 0w else v_clamped in
    let next_count = st.step_count + 1w in
    let st' = <| prev_vel      := out_vel;
                 prev_pos      := req.w2;
                 estop_latched := estop_now;
                 step_count    := next_count |> in
    let resp = <| w0 := out_torque;
                  w1 := out_vel;
                  w2 := req.w2;
                  w3 := estop_now;
                  w4 := safe_stop;
                  w5 := pos_fault;
                  w6 := next_count;
                  w7 := req.w7 |> in
      (st', resp)
End

Definition actuator_run_def:
  actuator_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run actuator_step actuator_init (chunks64 inp)))
End

Theorem actuator_estop_zero_energy:
  ∀st req.
    (st.estop_latched ≠ 0w ∨ req.w3 ≠ 0w ∨ req.w6 = 0w ∨ req.w2 < -10000w ∨ req.w2 > 10000w) ⇒
    (SND (actuator_step st req)).w0 = 0w ∧
    (SND (actuator_step st req)).w1 = 0w
Proof
  rw [actuator_step_def]
QED

Theorem actuator_estop_monotonic:
  ∀st req.
    st.estop_latched ≠ 0w ⇒ (FST (actuator_step st req)).estop_latched ≠ 0w
Proof
  rw [actuator_step_def]
QED

Theorem actuator_torque_envelope:
  ∀st req.
    -500w ≤ (SND (actuator_step st req)).w0 ∧
    (SND (actuator_step st req)).w0 ≤ 500w
Proof
  rpt gen_tac \\ Cases_on `req.w4 >₊ 500w`
  \\ rw [actuator_step_def] \\ rpt (pop_assum mp_tac) \\ blastLib.BBLAST_TAC
QED

Theorem actuator_vel_envelope:
  ∀st req.
    -2000w ≤ (SND (actuator_step st req)).w1 ∧
    (SND (actuator_step st req)).w1 ≤ 2000w
Proof
  rpt gen_tac
  \\ Cases_on `req.w5 >₊ 2000w`
  \\ Cases_on `req.w1 > st.prev_vel + 50w`
  \\ Cases_on `req.w1 < st.prev_vel - 50w`
  \\ rw [actuator_step_def] \\ rpt (pop_assum mp_tac) \\ blastLib.BBLAST_TAC
QED

Theorem actuator_vel_slew_rate:
  ∀st req.
    st.estop_latched = 0w ∧ req.w3 = 0w ∧ req.w6 ≠ 0w ∧
    -10000w ≤ req.w2 ∧ req.w2 ≤ 10000w ∧
    -2000w ≤ st.prev_vel ∧ st.prev_vel ≤ 2000w ∧
    req.w5 ≥₊ 2000w ⇒
    st.prev_vel - 50w ≤ (SND (actuator_step st req)).w1 ∧
    (SND (actuator_step st req)).w1 ≤ st.prev_vel + 50w
Proof
  rpt strip_tac
  \\ Cases_on `req.w5 >₊ 2000w`
  \\ Cases_on `req.w1 > st.prev_vel + 50w`
  \\ Cases_on `req.w1 < st.prev_vel - 50w`
  \\ rw [actuator_step_def] \\ rpt (pop_assum mp_tac) \\ blastLib.BBLAST_TAC
QED
