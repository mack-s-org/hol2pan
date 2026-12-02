(*
  pan_txarenaSpec: Pure HOL4 Specification for Target B (Auto-Translated
  Zero-GC Flat 16-Slot Bounded-Table Transaction Finality Kernel with
  Fuel-Bounded Tail-Recursive Loop Lowered Automatically to Pancake While).

  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory pan_txarenaSpec
Ancestors
  panFrameSpec hol2panV2Core hol2panArena words
Libs
  preamble

Datatype:
  tx_op = TxInsert | TxLookup | TxStats | TxMixLoop
End

(* 20 words total (16-slot btable + 4 counters); + 8-word frame = 28 <= 32 *)
Datatype:
  txarena_st = <|
    seen      : btable;
    accepted  : word64;
    dups      : word64;
    fulls     : word64;
    total_val : word64
  |>
End

Definition txarena_init_def:
  txarena_init : txarena_st = <|
    seen      := btab_empty;
    accepted  := 0w;
    dups      := 0w;
    fulls     := 0w;
    total_val := 0w
  |>
End

Definition decode_tx_op_def:
  decode_tx_op (tag:word8) : tx_op =
    if tag = 0w then TxInsert
    else if tag = 1w then TxLookup
    else if tag = 2w then TxStats
    else TxMixLoop
End

(* Fuel-bounded tail-recursive function automatically lowered to Pancake While *)
Definition tx_mix_go_def:
  tx_mix_go 0 (acc:word64 # word64) = acc ∧
  tx_mix_go (SUC fuel) acc =
    if FST acc >₊ 0w then
      tx_mix_go fuel (FST acc - 1w, (SND acc * 6364136223846793005w) + FST acc + 1w)
    else acc
End

Definition tx_mix_bounded_def:
  tx_mix_bounded (iters:word64) (seed:word64) : word64 =
    SND (tx_mix_go 32 (iters, seed))
End

(*
  64-byte request frame layout:
    w0[7:0] : opcode (0=TxInsert, 1=TxLookup, 2=TxStats, 3=TxMixLoop)
    w1      : tx_id (non-zero word64) or iters (TxMixLoop)
    w2      : value/amount (word64) or seed (TxMixLoop)
    w7      : client nonce (echoed)

  64-byte response frame layout:
    w0 : status (0=ArenaOk/Found, 1=ArenaDuplicate, 2=CapacityFull, 3=NotFound)
    w1 : found value (TxLookup) / mix digest (TxMixLoop) / accepted count (TxStats)
    w2 : accepted count
    w3 : duplicate count
    w4 : capacity-full count
    w5 : total_val sum
    w6 : echoed tx_id
    w7 : echoed nonce
*)
Definition txarena_step_def:
  txarena_step (st:txarena_st) (req:pan_frame64) : txarena_st # pan_frame64 =
    let op : tx_op = decode_tx_op ((7 >< 0) req.w0) in
      case op of
        TxInsert =>
          let (tbl', status) = btab_insert st.seen req.w1 req.w2 in
            (case status of
               ArenaOk =>
                 let acc' = st.accepted + 1w in
                 let tot' = st.total_val + req.w2 in
                 let st' = st with <| seen := tbl'; accepted := acc'; total_val := tot' |> in
                 let resp = <| w0 := 0w; w1 := req.w2; w2 := acc'; w3 := st.dups;
                               w4 := st.fulls; w5 := tot'; w6 := req.w1; w7 := req.w7 |> in
                   (st', resp)
             | ArenaDuplicate =>
                 let dups' = st.dups + 1w in
                 let st' = st with <| seen := tbl'; dups := dups' |> in
                 let resp = <| w0 := 1w; w1 := 0w; w2 := st.accepted; w3 := dups';
                               w4 := st.fulls; w5 := st.total_val; w6 := req.w1; w7 := req.w7 |> in
                   (st', resp)
             | CapacityFull =>
                 let fulls' = st.fulls + 1w in
                 let st' = st with <| seen := tbl'; fulls := fulls' |> in
                 let resp = <| w0 := 2w; w1 := 0w; w2 := st.accepted; w3 := st.dups;
                               w4 := fulls'; w5 := st.total_val; w6 := req.w1; w7 := req.w7 |> in
                   (st', resp))
      | TxLookup =>
          let (found, v) = btab_lookup st.seen req.w1 in
          let status_w : word64 = if found then 0w else 3w in
          let resp = <| w0 := status_w; w1 := v; w2 := st.accepted; w3 := st.dups;
                        w4 := st.fulls; w5 := st.total_val; w6 := req.w1; w7 := req.w7 |> in
            (st, resp)
      | TxStats =>
          let resp = <| w0 := 0w; w1 := st.accepted; w2 := st.accepted; w3 := st.dups;
                        w4 := st.fulls; w5 := st.total_val; w6 := 0w; w7 := req.w7 |> in
            (st, resp)
      | TxMixLoop =>
          let digest = tx_mix_bounded req.w1 req.w2 in
          let resp = <| w0 := 0w; w1 := digest; w2 := st.accepted; w3 := st.dups;
                        w4 := st.fulls; w5 := st.total_val; w6 := req.w1; w7 := req.w7 |> in
            (st, resp)
End

Definition txarena_run_def:
  txarena_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run txarena_step txarena_init (chunks64 inp)))
End

Theorem txarena_overflow_safe:
  ∀st req.
    req.w1 ≠ 0w ∧ ¬btab_mem st.seen req.w1 ∧
    st.seen.k0 ≠ 0w ∧ st.seen.k1 ≠ 0w ∧ st.seen.k2 ≠ 0w ∧ st.seen.k3 ≠ 0w ∧
    st.seen.k4 ≠ 0w ∧ st.seen.k5 ≠ 0w ∧ st.seen.k6 ≠ 0w ∧ st.seen.k7 ≠ 0w ∧
    ((7 >< 0) req.w0 : word8) = 0w ⇒
    (FST (txarena_step st req)).seen = st.seen ∧
    (SND (txarena_step st req)).w0 = 2w
Proof
  rpt strip_tac
  \\ `btab_insert st.seen req.w1 req.w2 = (st.seen, CapacityFull)` by
       (irule (cj 5 hol2panArenaTheory.btab_props) \\ simp [])
  \\ simp [txarena_step_def, decode_tx_op_def, LET_THM]
QED
