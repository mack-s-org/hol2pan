(*
  pan_guardrailSpec: 64-Byte Spending Cap + Allowmask + Monotonic Nonce +
  Exact w2n Conservation Specification. SHA-256 Pinned by Gate.
*)
Theory pan_guardrailSpec
Ancestors
  panFrameSpec words arithmetic list
Libs
  preamble blastLib

Datatype:
  guardrail_st = <|
    spent      : word64;
    budget_cap : word64;
    allow_mask : word64;
    last_nonce : word64;
    tx_ok      : word64
  |>
End

Definition guardrail_init_def:
  guardrail_init : guardrail_st =
    <| spent := 0w; budget_cap := 1000000w; allow_mask := 255w; last_nonce := 0w; tx_ok := 0w |>
End

(*
  Input frame64:
    w0 = amount
    w1 = category_mask (must intersect allow_mask)
    w2 = nonce (must be strictly >₊ st.last_nonce)
    w3 = op_code (0w = spend; anything else = read-only status query)
    w7 = seq_id (echoed)
*)
Definition guardrail_step_def:
  guardrail_step (st:guardrail_st) (req:pan_frame64) : guardrail_st # pan_frame64 =
    let rem_budget = st.budget_cap - st.spent in
    let nonce_ok   = if req.w2 >₊ st.last_nonce then (1w:word64) else 0w in
    let cat_ok     = if (req.w1 && st.allow_mask) ≠ 0w then (1w:word64) else 0w in
    let cap_ok     = if req.w0 ≤₊ rem_budget then (1w:word64) else 0w in
    let is_spend   = if req.w3 = 0w then (1w:word64) else 0w in
    let allow =
          if is_spend = 1w then
            if nonce_ok = 1w then
              if cat_ok = 1w then
                if cap_ok = 1w then 1w else 0w
              else 0w
            else 0w
          else 0w in
    let spent' = if allow = 1w then st.spent + req.w0 else st.spent in
    let nonce' = if allow = 1w then req.w2 else st.last_nonce in
    let tx'    = if allow = 1w then st.tx_ok + 1w else st.tx_ok in
    let rem'   = st.budget_cap - spent' in
    let st'    = <| spent      := spent';
                    budget_cap := st.budget_cap;
                    allow_mask := st.allow_mask;
                    last_nonce := nonce';
                    tx_ok      := tx' |> in
    let resp   = <| w0 := allow;
                    w1 := spent';
                    w2 := rem';
                    w3 := nonce';
                    w4 := tx';
                    w5 := st.budget_cap;
                    w6 := st.allow_mask;
                    w7 := req.w7 |> in
      (st', resp)
End

Definition guardrail_run_def:
  guardrail_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run guardrail_step guardrail_init (chunks64 inp)))
End

Theorem guardrail_w2n_conservation:
  ∀st req.
    w2n st.spent ≤ w2n st.budget_cap ⇒
    let (st', resp) = guardrail_step st req in
      st'.budget_cap = st.budget_cap ∧
      w2n st'.spent ≤ w2n st'.budget_cap ∧
      w2n st'.spent + w2n resp.w2 = w2n st.budget_cap ∧
      w2n st.spent ≤ w2n st'.spent ∧
      st.last_nonce ≤₊ st'.last_nonce
Proof
  rpt strip_tac
  \\ `∀b (x:word64). ((if b then x else 0w) = 1w) ⇔ b ∧ x = 1w` by (Cases \\ simp [])
  \\ `∀a b:word64. w2n b ≤ w2n a ⇒ w2n (a + -1w * b) = w2n a - w2n b` by (
       rpt strip_tac
       \\ `a + -1w * b = a - b` by blastLib.BBLAST_TAC
       \\ pop_assum SUBST1_TAC
       \\ irule wordsTheory.word_sub_w2n \\ simp [wordsTheory.WORD_LS])
  \\ `w2n st.budget_cap < dimword (:64)` by simp [wordsTheory.w2n_lt]
  \\ simp [guardrail_step_def]
  \\ IF_CASES_TAC \\ simp [wordsTheory.WORD_LS]
  \\ fs [wordsTheory.WORD_LS, wordsTheory.WORD_HI]
  \\ `w2n (st.budget_cap + -1w * st.spent) = w2n st.budget_cap - w2n st.spent` by simp []
  \\ `w2n st.spent + w2n req.w0 ≤ w2n st.budget_cap` by decide_tac
  \\ `w2n (st.spent + req.w0) = w2n st.spent + w2n req.w0` by (
       simp [wordsTheory.word_add_def]
       \\ `w2n st.spent + w2n req.w0 < dimword (:64)` by decide_tac
       \\ simp [wordsTheory.w2n_n2w])
  \\ `w2n (st.budget_cap + -1w * (st.spent + req.w0)) = w2n st.budget_cap - w2n (st.spent + req.w0)` by simp []
  \\ decide_tac
QED

Theorem guardrail_allowmask_enforced:
  ∀st req.
    (req.w1 && st.allow_mask) = 0w ⇒
    (SND (guardrail_step st req)).w0 = 0w ∧ FST (guardrail_step st req) = st
Proof
  rw [guardrail_step_def, fetch "-" "guardrail_st_component_equality"]
QED

Theorem guardrail_replay_rejected:
  ∀st req.
    req.w2 ≤₊ st.last_nonce ⇒
    (SND (guardrail_step st req)).w0 = 0w ∧ FST (guardrail_step st req) = st
Proof
  rpt strip_tac
  \\ `¬(req.w2 >₊ st.last_nonce)` by (fs [wordsTheory.WORD_LS, wordsTheory.WORD_HI] \\ decide_tac)
  \\ rw [guardrail_step_def, fetch "-" "guardrail_st_component_equality"]
QED
