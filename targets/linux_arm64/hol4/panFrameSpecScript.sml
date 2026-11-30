(*
  panFrameSpec: Fixed-Size 16-Byte & 64-Byte Binary Frame ABI, Chunking,
  Polymorphic Trace Runners, and Total 2-FFI Oracles (SHA-256 Pinned).
*)
Theory panFrameSpec
Ancestors
  hol2panLoop words arithmetic list ffi mlstring
Libs
  preamble blastLib wordsLib

(* ---- 1. 16-Byte Frame Bijection (2 x LE64) ---- *)

Definition frame16_encode_def:
  frame16_encode (w0:word64, w1:word64) : word8 list =
    w64_to_le8 w0 ++ w64_to_le8 w1
End

Definition frame16_decode_def:
  frame16_decode (bs:word8 list) : word64 # word64 =
    (le8_to_w64 (EL 0 bs) (EL 1 bs) (EL 2 bs) (EL 3 bs)
                (EL 4 bs) (EL 5 bs) (EL 6 bs) (EL 7 bs),
     le8_to_w64 (EL 8 bs) (EL 9 bs) (EL 10 bs) (EL 11 bs)
                (EL 12 bs) (EL 13 bs) (EL 14 bs) (EL 15 bs))
End

Theorem LENGTH_frame16_encode[simp]:
  ∀f. LENGTH (frame16_encode f) = 16
Proof
  PairCases \\ simp [frame16_encode_def, w64_to_le8_def]
QED

Theorem frame16_decode_encode:
  ∀f. frame16_decode (frame16_encode f) = f
Proof
  PairCases \\ simp [frame16_encode_def, frame16_decode_def, w64_to_le8_def, le8_w64_roundtrip]
QED

Theorem frame16_encode_decode:
  ∀bs. LENGTH bs = 16 ⇒ frame16_encode (frame16_decode bs) = bs
Proof
  rpt strip_tac
  \\ `bs = GENLIST (λi. EL i bs) 16` by rw [listTheory.LIST_EQ_REWRITE]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ CONV_TAC (RAND_CONV EVAL)
  \\ simp [frame16_encode_def, frame16_decode_def, w64_le8_roundtrip]
QED

(* ---- 1b. Flat 64-Byte Frame Record Bijection (8 x LE64, matches Pancake Comb [One;...;One]) ---- *)

Datatype:
  pan_frame64 = <|
    w0 : word64; w1 : word64; w2 : word64; w3 : word64;
    w4 : word64; w5 : word64; w6 : word64; w7 : word64
  |>
End

Definition pan_frame64_encode_def:
  pan_frame64_encode (f:pan_frame64) : word8 list =
    w64_to_le8 f.w0 ++ w64_to_le8 f.w1 ++ w64_to_le8 f.w2 ++ w64_to_le8 f.w3 ++
    w64_to_le8 f.w4 ++ w64_to_le8 f.w5 ++ w64_to_le8 f.w6 ++ w64_to_le8 f.w7
End

Definition pan_frame64_decode_def:
  pan_frame64_decode (bs:word8 list) : pan_frame64 =
    <| w0 := le8_to_w64 (EL 0 bs)  (EL 1 bs)  (EL 2 bs)  (EL 3 bs)  (EL 4 bs)  (EL 5 bs)  (EL 6 bs)  (EL 7 bs);
       w1 := le8_to_w64 (EL 8 bs)  (EL 9 bs)  (EL 10 bs) (EL 11 bs) (EL 12 bs) (EL 13 bs) (EL 14 bs) (EL 15 bs);
       w2 := le8_to_w64 (EL 16 bs) (EL 17 bs) (EL 18 bs) (EL 19 bs) (EL 20 bs) (EL 21 bs) (EL 22 bs) (EL 23 bs);
       w3 := le8_to_w64 (EL 24 bs) (EL 25 bs) (EL 26 bs) (EL 27 bs) (EL 28 bs) (EL 29 bs) (EL 30 bs) (EL 31 bs);
       w4 := le8_to_w64 (EL 32 bs) (EL 33 bs) (EL 34 bs) (EL 35 bs) (EL 36 bs) (EL 37 bs) (EL 38 bs) (EL 39 bs);
       w5 := le8_to_w64 (EL 40 bs) (EL 41 bs) (EL 42 bs) (EL 43 bs) (EL 44 bs) (EL 45 bs) (EL 46 bs) (EL 47 bs);
       w6 := le8_to_w64 (EL 48 bs) (EL 49 bs) (EL 50 bs) (EL 51 bs) (EL 52 bs) (EL 53 bs) (EL 54 bs) (EL 55 bs);
       w7 := le8_to_w64 (EL 56 bs) (EL 57 bs) (EL 58 bs) (EL 59 bs) (EL 60 bs) (EL 61 bs) (EL 62 bs) (EL 63 bs) |>
End

Theorem LENGTH_pan_frame64_encode[simp]:
  ∀f. LENGTH (pan_frame64_encode f) = 64
Proof
  gen_tac \\ simp [pan_frame64_encode_def, w64_to_le8_def]
QED

Theorem pan_frame64_decode_encode:
  ∀f. pan_frame64_decode (pan_frame64_encode f) = f
Proof
  gen_tac
  \\ simp [pan_frame64_encode_def, pan_frame64_decode_def, w64_to_le8_def,
           le8_w64_roundtrip, fetch "-" "pan_frame64_component_equality"]
QED

Theorem pan_frame64_encode_decode:
  ∀bs. LENGTH bs = 64 ⇒ pan_frame64_encode (pan_frame64_decode bs) = bs
Proof
  rpt strip_tac
  \\ `bs = GENLIST (λi. EL i bs) 64` by rw [listTheory.LIST_EQ_REWRITE]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ CONV_TAC (RAND_CONV EVAL)
  \\ simp [pan_frame64_encode_def, pan_frame64_decode_def, w64_le8_roundtrip]
QED

(* ---- 2. Generic Chunking & Trace Runner ---- *)

Definition chunks_n_def:
  chunks_n (n:num) (bs:word8 list) : word8 list list =
    if n = 0 ∨ LENGTH bs < n then []
    else TAKE n bs :: chunks_n n (DROP n bs)
Termination
  WF_REL_TAC `measure (LENGTH o SND)` \\ simp []
End

Definition chunks16_def:
  chunks16 bs = chunks_n 16 bs
End

Definition chunks64_def:
  chunks64 bs = chunks_n 64 bs
End

Theorem chunks_n_every_len:
  ∀n bs. 0 < n ⇒ EVERY (λf. LENGTH f = n) (chunks_n n bs)
Proof
  recInduct chunks_n_ind \\ rpt strip_tac
  \\ once_rewrite_tac [chunks_n_def]
  \\ rw []
QED

Theorem chunks16_every_len16:
  ∀bs. EVERY (λf. LENGTH f = 16) (chunks16 bs)
Proof
  simp [chunks16_def, chunks_n_every_len]
QED

Theorem chunks64_every_len64:
  ∀bs. EVERY (λf. LENGTH f = 64) (chunks64 bs)
Proof
  simp [chunks64_def, chunks_n_every_len]
QED

Theorem chunks_n_lt:
  ∀n bs. 0 < n ∧ LENGTH bs < n ⇒ chunks_n n bs = []
Proof
  rw [Once chunks_n_def]
QED

Theorem chunks_n_step:
  ∀n bs. 0 < n ∧ n ≤ LENGTH bs ⇒ chunks_n n bs = TAKE n bs :: chunks_n n (DROP n bs)
Proof
  rw [Once chunks_n_def]
QED

Theorem chunks_n_split_tail:
  ∀n bs. 0 < n ⇒ ∃tail_bs. bs = FLAT (chunks_n n bs) ++ tail_bs ∧ LENGTH tail_bs < n
Proof
  recInduct chunks_n_ind \\ rpt strip_tac
  \\ Cases_on `LENGTH bs < n`
  >- (qexists_tac `bs` \\ simp [Once chunks_n_def])
  \\ fs []
  \\ qexists_tac `tail_bs`
  \\ simp [Once chunks_n_def]
  \\ `TAKE n bs ++ FLAT (chunks_n n (DROP n bs)) ++ tail_bs = TAKE n bs ++ DROP n bs` by simp []
  \\ pop_assum SUBST1_TAC
  \\ simp [listTheory.TAKE_DROP]
QED

Definition frame_run_def:
  (frame_run (dec:word8 list -> 'req) (enc:'resp -> word8 list)
             (step:'st -> 'req -> 'st # 'resp) (st:'st) [] = (st, [])) ∧
  (frame_run dec enc step st (f::fs) =
    let (st', resp) = step st (dec f) in
    let (st_f, outs) = frame_run dec enc step st' fs in
      (st_f, enc resp :: outs))
End

Definition frame16_run_def:
  frame16_run step st fs = frame_run frame16_decode frame16_encode step st fs
End

Definition frame64_run_def:
  frame64_run step st fs = frame_run pan_frame64_decode pan_frame64_encode step st fs
End

(* ---- 3. Total 2-FFI Oracles (recv16/send16 and recv64/send64) ---- *)

Datatype:
  frame_io = <|
    inputs      : word8 list list;
    outputs     : word8 list list;
    write_limit : num option
  |>
End

Definition limit_frames_def:
  (limit_frames NONE xs = xs) ∧
  (limit_frames (SOME n) xs = TAKE (SUC n) xs)
End

Definition frame_ffi_oracle_def:
  frame_ffi_oracle (n:num) (recv_nm:mlstring) (send_nm:mlstring)
                   (name:ffi$ffiname) (io:frame_io) (conf:word8 list) (bytes:word8 list) =
    if name = ffi$ExtCall recv_nm then
      if LENGTH bytes < n + 1 then Oracle_return io bytes
      else
        case io.inputs of
          [] => Oracle_return io (1w :: DROP 1 bytes)
        | f::fs =>
            if LENGTH f = n then
              Oracle_return (io with inputs := fs) (0w :: f ++ DROP (n + 1) bytes)
            else
              Oracle_return (io with inputs := fs) (1w :: DROP 1 bytes)
    else if name = ffi$ExtCall send_nm then
      if LENGTH bytes < n + 1 then Oracle_return io bytes
      else
        let frame = TAKE n (DROP 1 bytes) in
        case io.write_limit of
          NONE =>
            Oracle_return (io with outputs := io.outputs ++ [frame]) (0w :: DROP 1 bytes)
        | SOME 0 =>
            Oracle_return (io with outputs := io.outputs ++ [frame]) (1w :: DROP 1 bytes)
        | SOME (SUC k) =>
            Oracle_return (io with <| outputs := io.outputs ++ [frame]; write_limit := SOME k |>)
              (0w :: DROP 1 bytes)
    else Oracle_final FFI_failed
End

Definition frame16_ffi_def:
  frame16_ffi (io:frame_io) : frame_io ffi_state =
    initial_ffi_state (frame_ffi_oracle 16 «recv16» «send16») io
End

Definition frame64_ffi_def:
  frame64_ffi (io:frame_io) : frame_io ffi_state =
    initial_ffi_state (frame_ffi_oracle 64 «recv64» «send64») io
End

(* ---- 4. FFI Event Trace Predicates (Parameterized by Frame Size & Names) ---- *)

Definition event_is_err_def:
  (event_is_err (n:num) (IO_event (ffi$ExtCall nm) conf bytes) ⇔
    n + 1 ≤ LENGTH bytes ∧ SND (HD bytes) ≠ 0w) ∧
  (event_is_err _ _ ⇔ F)
End

Definition stop_after_err_def:
  (stop_after_err (n:num) [] ⇔ T) ∧
  (stop_after_err n (e::es) ⇔
    if event_is_err n e then es = []
    else stop_after_err n es)
End

Definition sent_frames_of_def:
  (sent_frames_of (n:num) (send_nm:mlstring) [] = []) ∧
  (sent_frames_of n send_nm (IO_event (ffi$ExtCall nm) conf bytes :: es) =
    (if nm = send_nm ∧ n + 1 ≤ LENGTH bytes then [TAKE n (DROP 1 (MAP FST bytes))] else [])
    ++ sent_frames_of n send_nm es) ∧
  (sent_frames_of n send_nm (_ :: es) = sent_frames_of n send_nm es)
End

Theorem sent_frames_of_append[simp]:
  ∀n send_nm xs ys.
    sent_frames_of n send_nm (xs ++ ys) =
    sent_frames_of n send_nm xs ++ sent_frames_of n send_nm ys
Proof
  gen_tac \\ gen_tac \\ Induct \\ simp [sent_frames_of_def]
  \\ Cases \\ simp [sent_frames_of_def]
  \\ rename1 `IO_event fnm _ _` \\ Cases_on `fnm` \\ rw [sent_frames_of_def]
QED

Theorem stop_after_err_append[simp]:
  ∀n xs ys.
    (∀e. MEM e xs ⇒ ¬event_is_err n e) ⇒
    (stop_after_err n (xs ++ ys) ⇔ stop_after_err n ys)
Proof
  gen_tac \\ Induct \\ rw [stop_after_err_def]
  \\ metis_tac []
QED
