(*
  pan_actuatorSpec: Physical AI Motor Actuator Safety Controller Specification
  (Torque Clamp, Velocity Slew-Rate Envelope, Position Envelope, Latched E-Stop).
  SHA-256 Pinned by Gate.
*)
Theory pan_actuatorSpec
Ancestors
  panFrameSpec words integer_word arithmetic list
Libs
  preamble intLib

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
    let wd_fault  = if req.w6 = 0w then (1w:word64) else 0w in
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
  rpt gen_tac \\ strip_tac \\ simp [actuator_step_def]
  \\ rpt (IF_CASES_TAC \\ fs [])
QED

Theorem actuator_estop_monotonic:
  ∀st req.
    st.estop_latched ≠ 0w ⇒ (FST (actuator_step st req)).estop_latched ≠ 0w
Proof
  rw [actuator_step_def]
QED

Theorem w2i_cap_bounds[local]:
  ∀(w:word64) (m:num).
    m ≤ 10000 ∧ w ≤₊ n2w m ⇒
    0 ≤ w2i w ∧ w2i w ≤ &m ∧ w2i (-1w * w) = -(w2i w)
Proof
  rpt gen_tac \\ strip_tac
  \\ `m < dimword (:64)` by simp [wordsTheory.dimword_def, wordsTheory.dimindex_64]
  \\ `w2n w ≤ m` by fs [wordsTheory.WORD_LS, wordsTheory.w2n_n2w]
  \\ `w2i w = &(w2n w)` by (
       qspecl_then [`w2n w`] mp_tac (INST_TYPE [alpha |-> ``:64``] integer_wordTheory.w2i_n2w_pos)
       \\ simp [wordsTheory.INT_MIN_def, wordsTheory.dimindex_64])
  \\ `-1w * w = i2w (0 - &(w2n w))` by (
       `0w - w = i2w (w2i (0w:word64) - w2i w)` by REWRITE_TAC [integer_wordTheory.word_sub_i2w]
       \\ fs [integer_wordTheory.word_0_w2i])
  \\ `w2i (-1w * w) = -(w2i w)` by (
       pop_assum SUBST1_TAC \\ simp []
       \\ irule integer_wordTheory.w2i_i2w
       \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
                wordsTheory.INT_MIN_def, wordsTheory.dimindex_64]
       \\ intLib.ARITH_TAC)
  \\ intLib.ARITH_TAC
QED

Theorem w2i_consts[local]:
  w2i (0w:word64) = 0 ∧
  w2i (50w:word64) = 50 ∧
  w2i (0xFFFFFFFFFFFFFFCEw:word64) = -50 ∧
  w2i (500w:word64) = 500 ∧
  w2i (-500w:word64) = -500 ∧
  w2i (0xFFFFFFFFFFFFFE0Cw:word64) = -500 ∧
  w2i (2000w:word64) = 2000 ∧
  w2i (-2000w:word64) = -2000 ∧
  w2i (0xFFFFFFFFFFFFF830w:word64) = -2000 ∧
  w2i (10000w:word64) = 10000 ∧
  w2i (-10000w:word64) = -10000 ∧
  w2i (0xFFFFFFFFFFFFD8F0w:word64) = -10000
Proof
  EVAL_TAC
QED

Theorem w2i_slew_bounds[local]:
  ∀v:word64.
    -2000w ≤ v ∧ v ≤ 2000w ⇒
    w2i (v + 50w) = w2i v + 50 ∧ w2i (v + 0xFFFFFFFFFFFFFFCEw) = w2i v - 50
Proof
  rpt gen_tac \\ strip_tac
  \\ fs [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ conj_tac
  >- (ONCE_REWRITE_TAC [GSYM integer_wordTheory.word_add_i2w]
      \\ simp [w2i_consts] \\ irule integer_wordTheory.w2i_i2w
      \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
               wordsTheory.INT_MIN_def, wordsTheory.dimindex_64]
      \\ intLib.ARITH_TAC)
  \\ ONCE_REWRITE_TAC [GSYM integer_wordTheory.word_add_i2w]
  \\ `w2i v - 50 = w2i v + -50` by intLib.ARITH_TAC
  \\ simp [w2i_consts] \\ irule integer_wordTheory.w2i_i2w
  \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.dimindex_64]
  \\ intLib.ARITH_TAC
QED

Theorem actuator_torque_envelope:
  ∀st req.
    -500w ≤ (SND (actuator_step st req)).w0 ∧
    (SND (actuator_step st req)).w0 ≤ 500w
Proof
  rpt gen_tac \\ simp [actuator_step_def]
  \\ qmatch_goalsub_abbrev_tac `if ss ≠ 0w then 0w else _`
  \\ Cases_on `ss ≠ 0w` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ pop_assum kall_tac \\ qunabbrev_tac `ss`
  \\ qabbrev_tac `tc = if req.w4 >₊ 500w then 500w else req.w4`
  \\ `tc ≤₊ 500w` by (
       simp [Abbr `tc`] \\ Cases_on `req.w4 >₊ 500w`
       \\ fs [wordsTheory.WORD_LS, wordsTheory.WORD_HI] \\ decide_tac)
  \\ `0 ≤ w2i tc ∧ w2i tc ≤ 500 ∧ w2i (-1w * tc) = -(w2i tc)` by (
       qspecl_then [`tc`, `500`] mp_tac w2i_cap_bounds \\ simp [])
  \\ Cases_on `req.w0 > tc` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  >- intLib.ARITH_TAC
  \\ Cases_on `req.w0 < -1w * tc` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ fs [integer_wordTheory.WORD_GTi, integer_wordTheory.WORD_LTi]
  \\ intLib.ARITH_TAC
QED

Theorem actuator_vel_envelope:
  ∀st req.
    -2000w ≤ (SND (actuator_step st req)).w1 ∧
    (SND (actuator_step st req)).w1 ≤ 2000w
Proof
  rpt gen_tac \\ simp [actuator_step_def]
  \\ qmatch_goalsub_abbrev_tac `if ss ≠ 0w then 0w else _`
  \\ Cases_on `ss ≠ 0w` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ pop_assum kall_tac \\ qunabbrev_tac `ss`
  \\ qabbrev_tac `vc = if req.w5 >₊ 2000w then 2000w else req.w5`
  \\ `vc ≤₊ 2000w` by (
       simp [Abbr `vc`] \\ Cases_on `req.w5 >₊ 2000w`
       \\ fs [wordsTheory.WORD_LS, wordsTheory.WORD_HI] \\ decide_tac)
  \\ `0 ≤ w2i vc ∧ w2i vc ≤ 2000 ∧ w2i (-1w * vc) = -(w2i vc)` by (
       qspecl_then [`vc`, `2000`] mp_tac w2i_cap_bounds \\ simp [])
  \\ qabbrev_tac `vs = if req.w1 > st.prev_vel + 50w then st.prev_vel + 50w
                       else if req.w1 < st.prev_vel + 0xFFFFFFFFFFFFFFCEw then st.prev_vel + 0xFFFFFFFFFFFFFFCEw
                       else req.w1`
  \\ Cases_on `vs > vc` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  >- intLib.ARITH_TAC
  \\ Cases_on `vs < -1w * vc` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ fs [integer_wordTheory.WORD_GTi, integer_wordTheory.WORD_LTi]
  \\ intLib.ARITH_TAC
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
  \\ `¬(req.w2 < 0xFFFFFFFFFFFFD8F0w) ∧ ¬(req.w2 > 10000w)` by (
       fs [integer_wordTheory.WORD_LEi, integer_wordTheory.WORD_LTi,
           integer_wordTheory.WORD_GTi, w2i_consts] \\ intLib.ARITH_TAC)
  \\ `(if req.w5 >₊ 2000w then 2000w else req.w5) = 2000w` by (
       Cases_on `req.w5 >₊ 2000w` \\ simp []
       \\ fs [wordsTheory.WORD_HS, wordsTheory.WORD_HI]
       \\ `w2n req.w5 = 2000` by decide_tac
       \\ metis_tac [wordsTheory.n2w_w2n])
  \\ drule_all w2i_slew_bounds \\ strip_tac
  \\ simp [actuator_step_def]
  \\ qabbrev_tac `vs = if req.w1 > st.prev_vel + 50w then st.prev_vel + 50w
                       else if req.w1 < st.prev_vel + 0xFFFFFFFFFFFFFFCEw then st.prev_vel + 0xFFFFFFFFFFFFFFCEw
                       else req.w1`
  \\ `w2i (st.prev_vel + 0xFFFFFFFFFFFFFFCEw) ≤ w2i vs ∧ w2i vs ≤ w2i (st.prev_vel + 50w)` by (
       simp [Abbr `vs`]
       \\ Cases_on `req.w1 > st.prev_vel + 50w` \\ simp []
       >- intLib.ARITH_TAC
       \\ Cases_on `req.w1 < st.prev_vel + 0xFFFFFFFFFFFFFFCEw` \\ simp []
       \\ fs [integer_wordTheory.WORD_GTi, integer_wordTheory.WORD_LTi]
       \\ intLib.ARITH_TAC)
  \\ Cases_on `vs > 2000w` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  >- (fs [integer_wordTheory.WORD_LEi, integer_wordTheory.WORD_GTi, w2i_consts] \\ intLib.ARITH_TAC)
  \\ Cases_on `vs < 0xFFFFFFFFFFFFF830w` \\ simp [integer_wordTheory.WORD_LEi, w2i_consts]
  \\ fs [integer_wordTheory.WORD_LEi, integer_wordTheory.WORD_GTi, integer_wordTheory.WORD_LTi, w2i_consts]
  \\ intLib.ARITH_TAC
QED
