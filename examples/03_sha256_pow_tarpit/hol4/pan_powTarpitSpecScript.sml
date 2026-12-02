(*
  pan_powTarpitSpec: Bounded 64-Round FIPS 180-4 SHA-256 Proof-of-Work Tarpit
  Specification (Doubles Required Difficulty by Right-Shifting Target on DENY).
  Zero heap allocation, zero dynamic lists, pure `FUNPOW sha256_round 64`.
  SHA-256 Pinned by Gate.
*)
Theory pan_powTarpitSpec
Ancestors
  panFrameSpec words arithmetic list
Libs
  preamble blastLib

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

Datatype:
  pow_tarpit_st = <|
    target      : word64;
    allow_count : word64;
    deny_count  : word64;
    last_hi64   : word64
  |>
End

Definition pow_tarpit_init_def:
  pow_tarpit_init : pow_tarpit_st =
    <| target      := 0x0FFFFFFFFFFFFFFFw;
       allow_count := 0w;
       deny_count  := 0w;
       last_hi64   := 0w |>
End

(* Depth-6 binary tree returning exact FIPS 180-4 SHA-256 round constant K[r] *)
Definition sha256_k_def:
  sha256_k (r:word64) : word64 =
    if r <₊ 32w then
      if r <₊ 16w then
        if r <₊ 8w then
          if r <₊ 4w then
            if r <₊ 2w then if r = 0w then 0x428a2f98w else 0x71374491w
            else if r = 2w then 0xb5c0fbcfw else 0xe9b5dba5w
          else
            if r <₊ 6w then if r = 4w then 0x3956c25bw else 0x59f111f1w
            else if r = 6w then 0x923f82a4w else 0xab1c5ed5w
        else
          if r <₊ 12w then
            if r <₊ 10w then if r = 8w then 0xd807aa98w else 0x12835b01w
            else if r = 10w then 0x243185bew else 0x550c7dc3w
          else
            if r <₊ 14w then if r = 12w then 0x72be5d74w else 0x80deb1few
            else if r = 14w then 0x9bdc06a7w else 0xc19bf174w
      else
        if r <₊ 24w then
          if r <₊ 20w then
            if r <₊ 18w then if r = 16w then 0xe49b69c1w else 0xefbe4786w
            else if r = 18w then 0x0fc19dc6w else 0x240ca1ccw
          else
            if r <₊ 22w then if r = 20w then 0x2de92c6fw else 0x4a7484aaw
            else if r = 22w then 0x5cb0a9dcw else 0x76f988daw
        else
          if r <₊ 28w then
            if r <₊ 26w then if r = 24w then 0x983e5152w else 0xa831c66dw
            else if r = 26w then 0xb00327c8w else 0xbf597fc7w
          else
            if r <₊ 30w then if r = 28w then 0xc6e00bf3w else 0xd5a79147w
            else if r = 30w then 0x06ca6351w else 0x14292967w
    else
      if r <₊ 48w then
        if r <₊ 40w then
          if r <₊ 36w then
            if r <₊ 34w then if r = 32w then 0x27b70a85w else 0x2e1b2138w
            else if r = 34w then 0x4d2c6dfcw else 0x53380d13w
          else
            if r <₊ 38w then if r = 36w then 0x650a7354w else 0x766a0abbw
            else if r = 38w then 0x81c2c92ew else 0x92722c85w
        else
          if r <₊ 44w then
            if r <₊ 42w then if r = 40w then 0xa2bfe8a1w else 0xa81a664bw
            else if r = 42w then 0xc24b8b70w else 0xc76c51a3w
          else
            if r <₊ 46w then if r = 44w then 0xd192e819w else 0xd6990624w
            else if r = 46w then 0xf40e3585w else 0x106aa070w
      else
        if r <₊ 56w then
          if r <₊ 52w then
            if r <₊ 50w then if r = 48w then 0x19a4c116w else 0x1e376c08w
            else if r = 50w then 0x2748774cw else 0x34b0bcb5w
          else
            if r <₊ 54w then if r = 52w then 0x391c0cb3w else 0x4ed8aa4aw
            else if r = 54w then 0x5b9cca4fw else 0x682e6ff3w
        else
          if r <₊ 60w then
            if r <₊ 58w then if r = 56w then 0x748f82eew else 0x78a5636fw
            else if r = 58w then 0x84c87814w else 0x8cc70208w
          else
            if r <₊ 62w then if r = 60w then 0x90befffaw else 0xa4506cebw
            else if r = 62w then 0xbef9a3f7w else 0xc67178f2w
End

(* One FIPS 180-4 SHA-256 compression round + sliding 16-word message schedule step *)
Definition sha256_round_def:
  sha256_round (s:sha256_st) : sha256_st =
    let k_r = sha256_k s.r in
    let w_r = s.m0 in
    let e_r6  = ((s.e >>> 6)  || (s.e << 26)) && 0xFFFFFFFFw in
    let e_r11 = ((s.e >>> 11) || (s.e << 21)) && 0xFFFFFFFFw in
    let e_r25 = ((s.e >>> 25) || (s.e << 7))  && 0xFFFFFFFFw in
    let s1    = e_r6 ⊕ e_r11 ⊕ e_r25 in
    let ch    = (s.e && s.f) ⊕ ((s.e ⊕ 0xFFFFFFFFw) && s.g) in
    let t1    = (s.h + s1 + ch + k_r + w_r) && 0xFFFFFFFFw in
    let a_r2  = ((s.a >>> 2)  || (s.a << 30)) && 0xFFFFFFFFw in
    let a_r13 = ((s.a >>> 13) || (s.a << 19)) && 0xFFFFFFFFw in
    let a_r22 = ((s.a >>> 22) || (s.a << 10)) && 0xFFFFFFFFw in
    let s0    = a_r2 ⊕ a_r13 ⊕ a_r22 in
    let maj   = (s.a && s.b) ⊕ (s.a && s.c) ⊕ (s.b && s.c) in
    let t2    = (s0 + maj) && 0xFFFFFFFFw in
    let x1_r7  = ((s.m1 >>> 7)  || (s.m1 << 25)) && 0xFFFFFFFFw in
    let x1_r18 = ((s.m1 >>> 18) || (s.m1 << 14)) && 0xFFFFFFFFw in
    let sig0   = x1_r7 ⊕ x1_r18 ⊕ (s.m1 >>> 3) in
    let x14_r17 = ((s.m14 >>> 17) || (s.m14 << 15)) && 0xFFFFFFFFw in
    let x14_r19 = ((s.m14 >>> 19) || (s.m14 << 13)) && 0xFFFFFFFFw in
    let sig1    = x14_r17 ⊕ x14_r19 ⊕ (s.m14 >>> 10) in
    let w_next  = (sig1 + s.m9 + sig0 + s.m0) && 0xFFFFFFFFw in
    let a' = (t1 + t2) && 0xFFFFFFFFw in
    let e' = (s.d + t1) && 0xFFFFFFFFw in
      <| r   := s.r + 1w;
         a   := a';  b   := s.a; c   := s.b; d   := s.c;
         e   := e';  f   := s.e; g   := s.f; h   := s.g;
         m0  := s.m1;  m1  := s.m2;  m2  := s.m3;  m3  := s.m4;
         m4  := s.m5;  m5  := s.m6;  m6  := s.m7;  m7  := s.m8;
         m8  := s.m9;  m9  := s.m10; m10 := s.m11; m11 := s.m12;
         m12 := s.m13; m13 := s.m14; m14 := s.m15; m15 := w_next |>
End

(*
  Input frame64:
    w0..w3 = 32-byte message (8 big-endian 32-bit words: hi32(w0), lo32(w0), ..., lo32(w3))
    w4..w7 = unused (ignored)
  Output frame64:
    w0 = allow (1w if top-64-bits(SHA256(w0..w3)) <=₊ st.target, else 0w)
    w1 = target' (shifted right by 1 on DENY -> doubles PoW difficulty!)
    w2 = allow_count'
    w3 = deny_count'
    w4 = digest[0..7]   (d0 << 32 || d1)
    w5 = digest[8..15]  (d2 << 32 || d3)
    w6 = digest[16..23] (d4 << 32 || d5)
    w7 = digest[24..31] (d6 << 32 || d7)
*)
Definition pow_tarpit_step_def:
  pow_tarpit_step (st:pow_tarpit_st) (req:pan_frame64) : pow_tarpit_st # pan_frame64 =
    let s0 = <| r   := 0w;
                a   := 0x6a09e667w; b   := 0xbb67ae85w;
                c   := 0x3c6ef372w; d   := 0xa54ff53aw;
                e   := 0x510e527fw; f   := 0x9b05688cw;
                g   := 0x1f83d9abw; h   := 0x5be0cd19w;
                m0  := (req.w0 >>> 32) && 0xFFFFFFFFw;
                m1  := req.w0 && 0xFFFFFFFFw;
                m2  := (req.w1 >>> 32) && 0xFFFFFFFFw;
                m3  := req.w1 && 0xFFFFFFFFw;
                m4  := (req.w2 >>> 32) && 0xFFFFFFFFw;
                m5  := req.w2 && 0xFFFFFFFFw;
                m6  := (req.w3 >>> 32) && 0xFFFFFFFFw;
                m7  := req.w3 && 0xFFFFFFFFw;
                m8  := 0x80000000w;
                m9  := 0w; m10 := 0w; m11 := 0w;
                m12 := 0w; m13 := 0w; m14 := 0w;
                m15 := 0x00000100w |> in
    let sf = FUNPOW (λx. sha256_round x) 64 s0 in
    let d0 = (0x6a09e667w + sf.a) && 0xFFFFFFFFw in
    let d1 = (0xbb67ae85w + sf.b) && 0xFFFFFFFFw in
    let d2 = (0x3c6ef372w + sf.c) && 0xFFFFFFFFw in
    let d3 = (0xa54ff53aw + sf.d) && 0xFFFFFFFFw in
    let d4 = (0x510e527fw + sf.e) && 0xFFFFFFFFw in
    let d5 = (0x9b05688cw + sf.f) && 0xFFFFFFFFw in
    let d6 = (0x1f83d9abw + sf.g) && 0xFFFFFFFFw in
    let d7 = (0x5be0cd19w + sf.h) && 0xFFFFFFFFw in
    let dig0 = (d0 << 32) || d1 in
    let dig1 = (d2 << 32) || d3 in
    let dig2 = (d4 << 32) || d5 in
    let dig3 = (d6 << 32) || d7 in
    let allow = if dig0 ≤₊ st.target then 1w else 0w in
    let shrunk = if st.target >₊ 1w then st.target >>> 1 else 1w in
    let target' = if allow = 1w then 0x0FFFFFFFFFFFFFFFw else shrunk in
    let allow' = if allow = 1w then st.allow_count + 1w else st.allow_count in
    let deny'  = if allow = 1w then st.deny_count else st.deny_count + 1w in
    let st' = <| target      := target';
                 allow_count := allow';
                 deny_count  := deny';
                 last_hi64   := dig0 |> in
    let resp = <| w0 := allow;
                  w1 := target';
                  w2 := allow';
                  w3 := deny';
                  w4 := dig0;
                  w5 := dig1;
                  w6 := dig2;
                  w7 := dig3 |> in
      (st', resp)
End

Definition pow_tarpit_run_def:
  pow_tarpit_run (inp:word8 list) : word8 list =
    FLAT (SND (frame64_run pow_tarpit_step pow_tarpit_init (chunks64 inp)))
End

Theorem pow_tarpit_deny_doubles_difficulty:
  ∀st req.
    st.target >₊ 1w ∧ (SND (pow_tarpit_step st req)).w0 = 0w ⇒
    (FST (pow_tarpit_step st req)).target = st.target >>> 1 ∧
    (FST (pow_tarpit_step st req)).deny_count = st.deny_count + 1w
Proof
  rw [pow_tarpit_step_def] \\ fs []
QED

Theorem pow_tarpit_target_nonzero:
  ∀st req.
    st.target ≠ 0w ⇒ (FST (pow_tarpit_step st req)).target ≠ 0w
Proof
  rw [pow_tarpit_step_def] \\ TRY (qpat_x_assum `st.target >₊ 1w` mp_tac) \\ blastLib.BBLAST_TAC
QED
