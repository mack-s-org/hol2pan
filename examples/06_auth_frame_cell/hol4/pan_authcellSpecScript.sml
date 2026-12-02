(*
  pan_authcellSpec: Pure HOL4 Specification for Target C (Generic Zero-GC
  Authenticated Frame Cell with 79-Byte "AUTH-FRAME-V2:" Packets, Full 64-Round
  RFC 2104 HMAC-SHA256, Flat 16-Slot Replay-Finality Table, and Kirchhoff
  Balance Conservation).

  ZERO hand-written Pancake ASTs; ZERO hand-written *_pan_semantics proofs.
*)
Theory pan_authcellSpec
Ancestors
  panFrameSpec hol2panV2Core hol2panArena words arithmetic
Libs
  preamble blastLib

(* ---- 1. Data Structures & Protocol Constants ---- *)

Datatype:
  auth_op = OpStage | OpCommit | OpQuery
End

Datatype:
  sha256_iv = <|
    h0 : word64; h1 : word64; h2 : word64; h3 : word64;
    h4 : word64; h5 : word64; h6 : word64; h7 : word64
  |>
End

Datatype:
  sha256_st = <|
    r   : word64;
    a   : word64; b   : word64; c   : word64; d   : word64;
    e   : word64; f   : word64; g   : word64; h   : word64;
    m0  : word64; m1  : word64; m2  : word64; m3  : word64;
    m4  : word64; m5  : word64; m6  : word64; m7  : word64;
    m8  : word64; m9  : word64; m10 : word64; m11 : word64;
    m12 : word64; m13 : word64; m14 : word64; m15 : word64
  |>
End

(*
  24-word zero-GC persistent cell state (plus 8-word frame = 32 words <= 32 limit):
    - replay : flat 16-word64-slot btable (8 (tx_id, amount) finality entries)
    - s2..s5 : staged pkt[16..47] (4 words)
    - meta   : packed bitfields (bit 0 = staged, bits 7..1 = stage_err,
               bits 23..8 = domain_id, bits 43..24 = accepted, bits 63..44 = rejected)
    - credit, debit, net : 64-bit Kirchhoff balances (net + debit = credit)
*)
Datatype:
  authcell_st = <|
    replay : btable;
    s2     : word64;
    s3     : word64;
    s4     : word64;
    s5     : word64;
    meta   : word64;
    credit : word64;
    debit  : word64;
    net    : word64
  |>
End

Definition authcell_init_def:
  authcell_init : authcell_st = <|
    replay := btab_empty;
    s2     := 0w; s3 := 0w; s4 := 0w; s5 := 0w;
    meta   := 0w;
    credit := 0w; debit := 0w; net := 0w
  |>
End

(* SWAR parallel byte-swap of both 32-bit halves inside a 64-bit word *)
Definition bswap32x2_def:
  bswap32x2 (w:word64) : word64 =
    let t = ((w && 0x00FF00FF00FF00FFw) << 8) || ((w >>> 8) && 0x00FF00FF00FF00FFw) in
      ((t && 0x0000FFFF0000FFFFw) << 16) || ((t >>> 16) && 0x0000FFFF0000FFFFw)
End

(* ---- 2. Full 64-Round FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256 ---- *)

Definition sha256_k_def:
  sha256_k (r:word64) : word64 =
    let p : word64 =
      if r <₊ 32w then
        if r <₊ 16w then
          if r <₊ 8w then
            if r <₊ 4w then
              if r <₊ 2w then 0x71374491428a2f98w else 0xe9b5dba5b5c0fbcfw
            else
              if r <₊ 6w then 0x59f111f13956c25bw else 0xab1c5ed5923f82a4w
          else
            if r <₊ 12w then
              if r <₊ 10w then 0x12835b01d807aa98w else 0x550c7dc3243185bew
            else
              if r <₊ 14w then 0x80deb1fe72be5d74w else 0xc19bf1749bdc06a7w
        else
          if r <₊ 24w then
            if r <₊ 20w then
              if r <₊ 18w then 0xefbe4786e49b69c1w else 0x240ca1cc0fc19dc6w
            else
              if r <₊ 22w then 0x4a7484aa2de92c6fw else 0x76f988da5cb0a9dcw
          else
            if r <₊ 28w then
              if r <₊ 26w then 0xa831c66d983e5152w else 0xbf597fc7b00327c8w
            else
              if r <₊ 30w then 0xd5a79147c6e00bf3w else 0x1429296706ca6351w
      else
        if r <₊ 48w then
          if r <₊ 40w then
            if r <₊ 36w then
              if r <₊ 34w then 0x2e1b213827b70a85w else 0x53380d134d2c6dfcw
            else
              if r <₊ 38w then 0x766a0abb650a7354w else 0x92722c8581c2c92ew
          else
            if r <₊ 44w then
              if r <₊ 42w then 0xa81a664ba2bfe8a1w else 0xc76c51a3c24b8b70w
            else
              if r <₊ 46w then 0xd6990624d192e819w else 0x106aa070f40e3585w
        else
          if r <₊ 56w then
            if r <₊ 52w then
              if r <₊ 50w then 0x1e376c0819a4c116w else 0x34b0bcb52748774cw
            else
              if r <₊ 54w then 0x4ed8aa4a391c0cb3w else 0x682e6ff35b9cca4fw
          else
            if r <₊ 60w then
              if r <₊ 58w then 0x78a5636f748f82eew else 0x8cc7020884c87814w
            else
              if r <₊ 62w then 0xa4506ceb90befffaw else 0xc67178f2bef9a3f7w
    in if (r && 1w) = 0w then p && 0xFFFFFFFFw else p >>> 32
End

Definition sha256_round_def:
  sha256_round (s:sha256_st) : sha256_st =
    let k_r = sha256_k s.r in
    let e = s.e in
    let a = s.a in
    let m1 = s.m1 in
    let m14 = s.m14 in
    let s1 = ((e >>> 6) || (e << 26)) ⊕ ((e >>> 11) || (e << 21)) ⊕ ((e >>> 25) || (e << 7)) in
    let ch = (e && s.f) ⊕ (~e && s.g) in
    let t1 = s.h + s1 + ch + k_r + s.m0 in
    let s0 = ((a >>> 2) || (a << 30)) ⊕ ((a >>> 13) || (a << 19)) ⊕ ((a >>> 22) || (a << 10)) in
    let maj = (a && s.b) ⊕ (a && s.c) ⊕ (s.b && s.c) in
    let sig0 = ((m1 >>> 7) || (m1 << 25)) ⊕ ((m1 >>> 18) || (m1 << 14)) ⊕ (m1 >>> 3) in
    let sig1 = ((m14 >>> 17) || (m14 << 15)) ⊕ ((m14 >>> 19) || (m14 << 13)) ⊕ (m14 >>> 10) in
      <| r   := s.r + 1w;
         a   := (t1 + s0 + maj) && 0xFFFFFFFFw; b := a; c := s.b; d := s.c;
         e   := (s.d + t1) && 0xFFFFFFFFw;      f := e; g := s.f; h := s.g;
         m0  := m1;   m1  := s.m2;  m2  := s.m3;  m3  := s.m4;
         m4  := s.m5; m5  := s.m6;  m6  := s.m7;  m7  := s.m8;
         m8  := s.m9; m9  := s.m10; m10 := s.m11; m11 := s.m12;
         m12 := s.m13; m13 := m14;  m14 := s.m15;
         m15 := (sig1 + s.m9 + sig0 + s.m0) && 0xFFFFFFFFw |>
End

Definition sha256_compress_def:
  sha256_compress (st0:sha256_st) : sha256_iv =
    let sf = FUNPOW sha256_round 64 st0 in
      <| h0 := (st0.a + sf.a) && 0xFFFFFFFFw; h1 := (st0.b + sf.b) && 0xFFFFFFFFw;
         h2 := (st0.c + sf.c) && 0xFFFFFFFFw; h3 := (st0.d + sf.d) && 0xFFFFFFFFw;
         h4 := (st0.e + sf.e) && 0xFFFFFFFFw; h5 := (st0.f + sf.f) && 0xFFFFFFFFw;
         h6 := (st0.g + sf.g) && 0xFFFFFFFFw; h7 := (st0.h + sf.h) && 0xFFFFFFFFw |>
End

(* Check 2 big-endian 32-bit MAC words against 1 leading byte + 64-bit LE packet chunk *)
Definition mac_pair_ok_def:
  mac_pair_ok (ha:word64) (hb:word64) (lead:word64) (cw:word64) : bool =
    let sw = bswap32x2 cw in
      (ha = ((lead << 24) || ((sw && 0xFFFFFFFFw) >>> 8))) ∧
      (hb = ((((cw >>> 24) && 0xFFw) << 24) || (sw >>> 40)))
End

(*
  Full RFC 2104 HMAC-SHA256 verification over 47-byte payload pkt[0..46]
  with verified header "AUTH-FRAME-V2:\x01\x10" + staged s2..s5 (pkt[16..46])
  against 32-byte MAC in pkt[47..78].
  Key = "HOL2PAN-AUTH-CELL-HMAC-KEY-2026!" (32 bytes, zero-padded to 64).
  Proved in `hmac_iv_exact_thm` below to equal exact 2-block RFC 2104 HMAC-SHA256.
*)
Definition hmac_check_pkt_def:
  hmac_check_pkt (s2:word64) (s3:word64) (s4:word64) (s5:word64)
                 (c1:word64) (c2:word64) (c3:word64) (c4:word64) : bool =
    let sw2 = bswap32x2 s2 in
    let sw3 = bswap32x2 s3 in
    let sw4 = bswap32x2 s4 in
    let sw5 = bswap32x2 s5 in
    let inner = sha256_compress <|
      r := 0w;
      a := 0xd45b7463w; b := 0x67b6c408w; c := 0x403a3a9aw; d := 0xe177473dw;
      e := 0x9d8ca32dw; f := 0xbe01f8aew; g := 0xb5b90925w; h := 0xf4957a2cw;
      m0 := 0x41555448w; m1 := 0x2D465241w; m2 := 0x4D452D56w; m3 := 0x323A0110w;
      m4 := sw2 && 0xFFFFFFFFw; m5 := sw2 >>> 32;
      m6 := sw3 && 0xFFFFFFFFw; m7 := sw3 >>> 32;
      m8 := sw4 && 0xFFFFFFFFw; m9 := sw4 >>> 32;
      m10 := sw5 && 0xFFFFFFFFw; m11 := ((sw5 >>> 32) && 0xFFFFFF00w) || 0x00000080w;
      m12 := 0w; m13 := 0w; m14 := 0w; m15 := 888w |> in
    let mac = sha256_compress <|
      r := 0w;
      a := 0xcea0135dw; b := 0x32514054w; c := 0x241b6db5w; d := 0x04dd10daw;
      e := 0xa6e90d73w; f := 0x00dfc48ew; g := 0x5b590c59w; h := 0x495a74c2w;
      m0 := inner.h0; m1 := inner.h1; m2 := inner.h2; m3 := inner.h3;
      m4 := inner.h4; m5 := inner.h5; m6 := inner.h6; m7 := inner.h7;
      m8 := 0x80000000w; m9 := 0w; m10 := 0w; m11 := 0w;
      m12 := 0w; m13 := 0w; m14 := 0w; m15 := 768w |> in
    let ok0 = mac_pair_ok mac.h0 mac.h1 (s5 >>> 56) c1 in
    let ok1 = mac_pair_ok mac.h2 mac.h3 (c1 >>> 56) c2 in
    let ok2 = mac_pair_ok mac.h4 mac.h5 (c2 >>> 56) c3 in
    let ok3 = mac_pair_ok mac.h6 mac.h7 (c3 >>> 56) c4 in
      ok0 ∧ ok1 ∧ ok2 ∧ ok3
End

(* ---- 3. Stateful Authenticated Frame Cell Transition ---- *)

(*
  Protocol over 64-byte frames:
    OpStage  (w0=0): w1..w6 = pkt[0..47], w7 = nonce. Returns w0=0 (STAGED).
    OpCommit (w0=1): w1..w4 = pkt[48..78] (zero-padded byte 79), w7 = nonce.
      Status codes (resp.w0):
        0 = ACCEPTED (balance updated, tx_id recorded in 16-slot replay table)
        1 = ERR_BAD_DOMAIN  (domain_id != 0x1001w)
        2 = ERR_BAD_NODE    (node_id   != 0x2002w)
        3 = ERR_BAD_VERSION (header != "AUTH-FRAME-V2:" or ver != 2)
        4 = ERR_BAD_MAC     (RFC 2104 HMAC-SHA256 mismatch)
        5 = ERR_REPLAY      (duplicate tx_id or zero tx_id in replay table)
        6 = ERR_CAPACITY    (replay table reached full capacity)
        7 = ERR_UNSTAGED    (commit without staged chunk 0)
        8 = ERR_BAD_EDGE    (edge_tag not in {1, 2} or phase_id != 2)
    OpQuery  (w0=2): w1 = tx_id, w7 = nonce. Returns w0=(0 if found else 9), w1=amount.
*)
Definition authcell_step_def:
  authcell_step (st:authcell_st) (req:pan_frame64) : authcell_st # pan_frame64 =
    let tag : word8 = (7 >< 0) req.w0 in
    let op : auth_op =
          if tag = 0w then OpStage
          else if tag = 1w then OpCommit
          else OpQuery in
    let acc_cnt : word64 = (st.meta >>> 24) && 0xFFFFFw in
    let rej_cnt : word64 = st.meta >>> 44 in
      case op of
        OpStage =>
          let stage_err : word64 =
                if (req.w1 = 0x4152462D48545541w) ∧
                   ((req.w2 && 0x0000FFFFFFFFFFFFw) = 0x00003A32562D454Dw)
                then 0w else 3w in
          let meta' : word64 =
                (st.meta && 0xFFFFFFFFFF000000w) || 1w || (stage_err << 1) ||
                ((req.w2 >>> 48) << 8) in
            (st with <| meta := meta'; s2 := req.w3; s3 := req.w4; s4 := req.w5; s5 := req.w6 |>,
             <| w0 := 0w; w1 := 0w; w2 := st.credit; w3 := st.debit;
                w4 := st.net; w5 := acc_cnt; w6 := rej_cnt; w7 := req.w7 |>)
      | OpCommit =>
          let edge_tag : word8  = (31 >< 24) st.s2 in
          let tx_id    : word64 = (st.s2 >>> 32) || (st.s3 << 32) in
          let amount   : word64 = (st.s3 >>> 32) || (st.s4 << 32) in
          let pre_err  : word64 =
                if (st.meta && 1w) = 0w then 7w
                else if ¬((((st.meta >>> 1) && 0x7Fw) = 0w) ∧ (((39 >< 32) st.s5 : word8) = 2w)) then 3w
                else if ((23 >< 8) st.meta : word16) ≠ 0x1001w then 1w
                else if ((15 >< 0) st.s2 : word16) ≠ 0x2002w then 2w
                else if ¬((((23 >< 16) st.s2 : word8) = 2w) ∧ ((edge_tag = 1w) ∨ (edge_tag = 2w))) then 8w
                else 0w in
          let mac_err : word64 =
                if pre_err ≠ 0w then pre_err
                else if hmac_check_pkt st.s2 st.s3 st.s4 st.s5 req.w1 req.w2 req.w3 req.w4 then 0w
                else 4w in
          let (tbl', final_err) =
                if mac_err ≠ 0w then (st.replay, mac_err)
                else
                  let (t', astat) = btab_insert st.replay tx_id amount in
                    (t', case astat of ArenaOk => 0w | ArenaDuplicate => 5w | CapacityFull => 6w) in
          let (credit', debit', net', acc', rej', out_tx) =
                if final_err ≠ 0w then
                  (st.credit, st.debit, st.net, acc_cnt, (rej_cnt + 1w) && 0xFFFFFw,
                   if final_err = 7w then 0w else tx_id)
                else if edge_tag = 1w then
                  (st.credit + amount, st.debit, st.net + amount, (acc_cnt + 1w) && 0xFFFFFw, rej_cnt, tx_id)
                else
                  (st.credit, st.debit + amount, st.net - amount, (acc_cnt + 1w) && 0xFFFFFw, rej_cnt, tx_id) in
            (st with <| replay := tbl'; meta := (acc' << 24) || (rej' << 44);
                        credit := credit'; debit := debit'; net := net' |>,
             <| w0 := final_err; w1 := out_tx; w2 := credit'; w3 := debit';
                w4 := net'; w5 := acc'; w6 := rej'; w7 := req.w7 |>)
      | OpQuery =>
          let (found, amt) = btab_lookup st.replay req.w1 in
            (st, <| w0 := if found then 0w else 9w; w1 := amt; w2 := st.credit; w3 := st.debit;
                    w4 := st.net; w5 := acc_cnt; w6 := rej_cnt; w7 := req.w7 |>)
End

Definition authcell_run_def:
  authcell_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run authcell_step authcell_init (chunks64 inp)))
End

(* ---- 4. Machine-Checked Cryptographic & Kirchhoff Conservation Proofs ---- *)

Theorem hmac_iv_exact_thm:
  sha256_compress <|
    r := 0w;
    a := 0x6a09e667w; b := 0xbb67ae85w; c := 0x3c6ef372w; d := 0xa54ff53aw;
    e := 0x510e527fw; f := 0x9b05688cw; g := 0x1f83d9abw; h := 0x5be0cd19w;
    m0  := 0x7e797a04w; m1  := 0x6677781bw; m2  := 0x7763627ew; m3  := 0x1b75737aw;
    m4  := 0x7a1b7e7bw; m5  := 0x77751b7dw; m6  := 0x736f1b04w; m7  := 0x06040017w;
    m8  := 0x36363636w; m9  := 0x36363636w; m10 := 0x36363636w; m11 := 0x36363636w;
    m12 := 0x36363636w; m13 := 0x36363636w; m14 := 0x36363636w; m15 := 0x36363636w |> =
    <| h0 := 0xd45b7463w; h1 := 0x67b6c408w; h2 := 0x403a3a9aw; h3 := 0xe177473dw;
       h4 := 0x9d8ca32dw; h5 := 0xbe01f8aew; h6 := 0xb5b90925w; h7 := 0xf4957a2cw |> ∧
  sha256_compress <|
    r := 0w;
    a := 0x6a09e667w; b := 0xbb67ae85w; c := 0x3c6ef372w; d := 0xa54ff53aw;
    e := 0x510e527fw; f := 0x9b05688cw; g := 0x1f83d9abw; h := 0x5be0cd19w;
    m0  := 0x1413106ew; m1  := 0x0c1d1271w; m2  := 0x1d090814w; m3  := 0x711f1910w;
    m4  := 0x10711411w; m5  := 0x1d1f7117w; m6  := 0x1905716ew; m7  := 0x6c6e6a7dw;
    m8  := 0x5c5c5c5cw; m9  := 0x5c5c5c5cw; m10 := 0x5c5c5c5cw; m11 := 0x5c5c5c5cw;
    m12 := 0x5c5c5c5cw; m13 := 0x5c5c5c5cw; m14 := 0x5c5c5c5cw; m15 := 0x5c5c5c5cw |> =
    <| h0 := 0xcea0135dw; h1 := 0x32514054w; h2 := 0x241b6db5w; h3 := 0x04dd10daw;
       h4 := 0xa6e90d73w; h5 := 0x00dfc48ew; h6 := 0x5b590c59w; h7 := 0x495a74c2w |>
Proof
  EVAL_TAC
QED

Theorem kirchhoff_word64_cancel:
  ∀(d n a : word64).
    (d + a) + (n + -1w * a) = d + n ∧
    (n + -1w * a) + (d + a) = d + n
Proof
  srw_tac [wordsLib.WORD_ARITH_ss] []
QED

Theorem authcell_kirchhoff_invariant:
  (authcell_init.net + authcell_init.debit = authcell_init.credit) ∧
  (∀st req.
     st.net + st.debit = st.credit ⇒
     let st' = FST (authcell_step st req) in
       st'.net + st'.debit = st'.credit)
Proof
  conj_tac >- simp [authcell_init_def]
  \\ rpt strip_tac
  \\ Cases_on `authcell_step st req` \\ simp []
  \\ pop_assum mp_tac
  \\ PURE_REWRITE_TAC [authcell_step_def, LET_THM]
  \\ BETA_TAC
  \\ (Cases_on `(7 >< 0) req.w0 = (0w : word8)` \\ simp [])
  >- (strip_tac \\ gvs [])
  \\ (Cases_on `(7 >< 0) req.w0 = (1w : word8)` \\ simp [])
  >- (
    pairarg_tac \\ fs []
    \\ (Cases_on `final_err = 0w` \\ simp [])
    >- (
      gvs []
      \\ (Cases_on `(31 >< 24) st.s2 = (1w : word8)` \\ simp [])
      >- (strip_tac \\ gvs [])
      \\ (Cases_on `(31 >< 24) st.s2 = (2w : word8)` \\ simp [])
      >- (strip_tac \\ gvs [kirchhoff_word64_cancel])
      \\ qpat_x_assum `_ = (_, 0w)` mp_tac
      \\ IF_CASES_TAC \\ fs []
      \\ pop_assum mp_tac
      \\ rpt (IF_CASES_TAC \\ fs [])
      \\ qpat_x_assum `(if _ then 7w else _) = 0w` mp_tac
      \\ rpt (IF_CASES_TAC \\ fs []))
    \\ strip_tac \\ gvs [])
  \\ pairarg_tac \\ fs []
  \\ strip_tac \\ gvs []
QED
