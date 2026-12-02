(*
  hol2pan Linux ARM64 Runtime: Polymorphic Whole-Binary Composition Theory
  for Zero-GC 16-Byte & 64-Byte Pancake ARM64 Binaries.

  Proves ONE generic composition theorem (`pan_frame_kernel_compose`) parameterized
  over frame size `n`, FFI names `(sn, rn)`, shim words `shim_ws`, and pure frame
  codec/step `(dec, enc, stepf, init)`, then instantiates it to:
    - `pan_frame16_kernel_compose` (16B frames, `«send16»`/`«recv16»`, `pan_shim16_words`)
    - `pan_frame64_kernel_compose` (64B frames, `«send64»`/`«recv64»`, `pan_shim64_words`)

  Zero `Resource_limit_hit` escape (stack depth `smax < 32000 < read_limits`),
  exact L3 ARMv8 EL0 erasure (`TBI0=T`, `TBI1=F`, `SA0=T`), real Linux
  `read(63)` / `write(64)` / `exit_group(94)` safety + liveness, and constructive
  `∃ms0` non-vacuity.
*)
Theory panCompose
Ancestors
  hol2panCore panShimSpec panFrameSpec panCompileCv
  panArm8Erasure panShimProof panSlotUtil panCompileLift
  panLang panSem pan_to_targetProof
  arm8_target arm8_configProof lab_to_targetProof backendProof
  targetSem targetProps semanticsProps alignment set_sep byte
Libs
  preamble blastLib wordsLib

(* ---- 1. Generic Stream, Prefix, Chunking & Trace Helpers ---- *)

Theorem limit_frames_prefix[local]:
  ∀wlim xs. limit_frames wlim xs ≼ xs
Proof
  Cases \\ simp [limit_frames_def]
  \\ metis_tac [IS_PREFIX_APPEND, listTheory.TAKE_DROP]
QED

Theorem stop_after_err_prefix[local]:
  ∀n xs ys. xs ≼ ys ∧ stop_after_err n ys ⇒ stop_after_err n xs
Proof
  gen_tac \\ Induct \\ simp [stop_after_err_def]
  \\ rpt strip_tac
  \\ Cases_on `ys` \\ fs [stop_after_err_def]
  \\ rveq
  \\ Cases_on `event_is_err n h` \\ fs [stop_after_err_def]
  \\ metis_tac []
QED

Theorem stop_after_err_prefix_eq[local]:
  ∀n es1 es2.
    es1 ≼ es2 ∧ stop_after_err n es2 ∧ (∃e. MEM e es1 ∧ event_is_err n e) ⇒
    es2 = es1
Proof
  gen_tac \\ Induct \\ simp []
  \\ rpt strip_tac
  \\ Cases_on `es2` \\ fs [stop_after_err_def]
  \\ rveq
  \\ Cases_on `event_is_err n h` \\ fs []
  \\ first_x_assum irule \\ simp [] \\ metis_tac []
QED

Theorem sent_frames_of_prefix[local]:
  ∀n sn xs ys. xs ≼ ys ⇒ sent_frames_of n sn xs ≼ sent_frames_of n sn ys
Proof
  rw [IS_PREFIX_APPEND] \\ simp [sent_frames_of_append]
QED

Theorem FLAT_prefix[local]:
  ∀xs ys. xs ≼ ys ⇒ FLAT xs ≼ FLAT ys
Proof
  rw [IS_PREFIX_APPEND] \\ simp [listTheory.FLAT_APPEND]
QED

Theorem FLAT_snoc_prefix[local]:
  ∀xs f chunk. chunk ≼ f ⇒ FLAT xs ++ chunk ≼ FLAT (xs ++ [f])
Proof
  simp [listTheory.FLAT_APPEND]
QED

Theorem frame_run_append[local]:
  ∀dec enc stepf inps1 inps2 st.
    SND (frame_run dec enc stepf st (inps1 ++ inps2)) =
      SND (frame_run dec enc stepf st inps1) ++
      SND (frame_run dec enc stepf (FST (frame_run dec enc stepf st inps1)) inps2)
Proof
  ntac 3 gen_tac \\ Induct_on `inps1`
  >- simp [frame_run_def]
  \\ rpt strip_tac
  \\ simp [frame_run_def]
  \\ Cases_on `stepf st (dec h)` \\ simp []
  \\ Cases_on `frame_run dec enc stepf q inps1` \\ simp []
  \\ Cases_on `frame_run dec enc stepf q (inps1 ++ inps2)` \\ simp []
  \\ first_x_assum (qspecl_then [`inps2`, `q`] mp_tac) \\ simp []
QED

Theorem frame_run_take_prefix[local]:
  ∀dec enc stepf r inps st.
    SND (frame_run dec enc stepf st (TAKE r inps)) ≼ SND (frame_run dec enc stepf st inps)
Proof
  rpt strip_tac
  \\ `inps = TAKE r inps ++ DROP r inps` by simp [listTheory.TAKE_DROP]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (RAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))))
  \\ simp [frame_run_append, IS_PREFIX_APPEND]
QED

Theorem chunks_n_cons[local]:
  ∀n f rest. 0 < n ∧ LENGTH f = n ⇒ chunks_n n (f ++ rest) = f :: chunks_n n rest
Proof
  rpt strip_tac
  \\ simp [Once chunks_n_def, listTheory.TAKE_APPEND1, rich_listTheory.DROP_APPEND2]
QED

Theorem chunks_n_drop_eq[local]:
  ∀n r inp inp_cur.
    0 < n ∧
    r ≤ LENGTH (chunks_n n inp) ∧
    inp = FLAT (TAKE r (chunks_n n inp)) ++ inp_cur ⇒
    chunks_n n inp = TAKE r (chunks_n n inp) ++ chunks_n n inp_cur ∧
    DROP r (chunks_n n inp) = chunks_n n inp_cur
Proof
  gen_tac \\ Induct_on `r`
  >- (rpt strip_tac \\ gvs [])
  \\ rpt gen_tac \\ strip_tac
  \\ `¬(LENGTH inp < n)` by
       (strip_tac \\ drule_all chunks_n_lt \\ strip_tac \\ fs [])
  \\ `chunks_n n inp = TAKE n inp :: chunks_n n (DROP n inp)` by
       simp [Once chunks_n_def]
  \\ `TAKE (SUC r) (chunks_n n inp) = TAKE n inp :: TAKE r (chunks_n n (DROP n inp))` by
       (pop_assum (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV th)))) \\ simp [])
  \\ `DROP n inp = FLAT (TAKE r (chunks_n n (DROP n inp))) ++ inp_cur` by (
       `TAKE n inp ++ DROP n inp =
        TAKE n inp ++ (FLAT (TAKE r (chunks_n n (DROP n inp))) ++ inp_cur)` by (
         REWRITE_TAC [listTheory.TAKE_DROP]
         \\ qpat_x_assum `inp = FLAT (TAKE (SUC r) _) ++ _`
              (fn th => CONV_TAC (LHS_CONV (REWR_CONV th)))
         \\ qpat_x_assum `TAKE (SUC r) _ = _`
              (fn th => CONV_TAC (LHS_CONV (LAND_CONV (RAND_CONV (REWR_CONV th)))))
         \\ simp [])
       \\ fs [])
  \\ `r ≤ LENGTH (chunks_n n (DROP n inp))` by
       (qpat_x_assum `SUC r ≤ _` mp_tac
        \\ qpat_x_assum `chunks_n n inp = _` (fn th => ONCE_REWRITE_TAC [th])
        \\ simp [])
  \\ first_x_assum (qspecl_then [`DROP n inp`, `inp_cur`] mp_tac)
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ conj_tac
  >- (qpat_x_assum `chunks_n n inp = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th)))
      \\ qpat_x_assum `TAKE (SUC r) _ = _` (fn th => CONV_TAC (RHS_CONV (LAND_CONV (REWR_CONV th))))
      \\ simp [])
  \\ qpat_x_assum `chunks_n n inp = _` (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV th))))
  \\ simp []
QED

Theorem chunks_n_take_step[local]:
  ∀n r inp inp_cur frame inp_after.
    0 < n ∧
    r ≤ LENGTH (chunks_n n inp) ∧
    inp = FLAT (TAKE r (chunks_n n inp)) ++ inp_cur ∧
    LENGTH frame = n ∧ inp_cur = frame ++ inp_after ⇒
    r + 1 ≤ LENGTH (chunks_n n inp) ∧
    TAKE (r + 1) (chunks_n n inp) = TAKE r (chunks_n n inp) ++ [frame] ∧
    inp = FLAT (TAKE (r + 1) (chunks_n n inp)) ++ inp_after
Proof
  rpt gen_tac \\ strip_tac
  \\ drule_all chunks_n_drop_eq \\ strip_tac
  \\ `chunks_n n inp_cur = frame :: chunks_n n inp_after` by simp [chunks_n_cons]
  \\ `chunks_n n inp = TAKE r (chunks_n n inp) ++ (frame :: chunks_n n inp_after)` by
       (qpat_x_assum `chunks_n n inp = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th)))
        \\ simp [])
  \\ `LENGTH (TAKE r (chunks_n n inp)) = r` by simp []
  \\ `r < LENGTH (chunks_n n inp)` by
       (qpat_x_assum `chunks_n n inp = TAKE r _ ++ _` (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th))))
        \\ simp [])
  \\ `TAKE (r + 1) (chunks_n n inp) = TAKE r (chunks_n n inp) ++ [frame]` by
       (qpat_x_assum `chunks_n n inp = TAKE r _ ++ _` (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV th))))
        \\ `r + 1 = LENGTH (TAKE r (chunks_n n inp)) + 1` by simp []
        \\ pop_assum SUBST1_TAC
        \\ simp [rich_listTheory.TAKE_APPEND2])
  \\ rpt conj_tac
  >- decide_tac
  >- first_assum ACCEPT_TAC
  \\ qpat_x_assum `TAKE (r + 1) _ = _`
       (fn th => CONV_TAC (RHS_CONV (LAND_CONV (RAND_CONV (REWR_CONV th)))))
  \\ REWRITE_TAC [listTheory.FLAT_APPEND, listTheory.FLAT, listTheory.APPEND_NIL,
                  GSYM listTheory.APPEND_ASSOC]
  \\ qpat_x_assum `inp_cur = _` (fn th => REWRITE_TAC [GSYM th])
  \\ first_assum ACCEPT_TAC
QED

Theorem chunks_n_take_all_of_lt[local]:
  ∀n r inp inp_cur.
    0 < n ∧
    r ≤ LENGTH (chunks_n n inp) ∧
    inp = FLAT (TAKE r (chunks_n n inp)) ++ inp_cur ∧
    LENGTH inp_cur < n ⇒
    TAKE r (chunks_n n inp) = chunks_n n inp
Proof
  rpt strip_tac
  \\ drule_all chunks_n_drop_eq \\ strip_tac
  \\ `chunks_n n inp_cur = []` by simp [chunks_n_lt]
  \\ qpat_x_assum `chunks_n n inp = _` (fn th => CONV_TAC (RHS_CONV (REWR_CONV th)))
  \\ simp []
QED

(* ---- 2. Generic Shim FFI Contract Bundle & Single-Step Helpers ---- *)

Definition shim_ffi_contracts_ok_def:
  shim_ffi_contracts_ok (n:num) (shim_ws:word32 list) ⇔
    (∀cb_begin cb_end bm_buf_end allow_err rrel k s inp out inp_f out_f ms_f ec bytes2.
       slot_layout_ok cb_begin cb_end bm_buf_end ∧
       arm8_ok (erase s) ∧ sp_ok s ∧
       shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end s.MEM ∧
       s.PC = PAN_FFISEND_VENEER ∧
       aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       NRC (whole_step rrel (if allow_err then svc_write_rel else svc_write_noerr_rel))
           k (inp, out, s) (inp_f, out_f, ms_f) ∧
       svc_exit_group_rel ec ms_f ⇒
       (w2n (s.REG 3w) < n + 1 ⇒
          ∃k' s'. k' < k ∧
            NRC (whole_step rrel (if allow_err then svc_write_rel else svc_write_noerr_rel))
                k' (inp, out, s') (inp_f, out_f, ms_f) ∧
            ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end bytes2 s s') ∧
       (n + 1 ≤ w2n (s.REG 3w) ⇒
          (∃k' s'.
             k' < k ∧
             NRC (whole_step rrel (if allow_err then svc_write_rel else svc_write_noerr_rel))
                 k' (inp, out ++ TAKE n (DROP 1 bytes2), s') (inp_f, out_f, ms_f) ∧
             ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (0w :: DROP 1 bytes2) s s') ∨
          (allow_err ∧
           ∃k' s' chunk.
             k' < k ∧ chunk ≼ TAKE n (DROP 1 bytes2) ∧
             NRC (whole_step rrel (if allow_err then svc_write_rel else svc_write_noerr_rel))
                 k' (inp, out ++ chunk, s') (inp_f, out_f, ms_f) ∧
             ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (1w :: DROP 1 bytes2) s s'))) ∧
    (∀cb_begin cb_end bm_buf_end s bytes2.
       slot_layout_ok cb_begin cb_end bm_buf_end ∧
       arm8_ok (erase s) ∧ sp_ok s ∧
       shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end s.MEM ∧
       s.PC = PAN_FFISEND_VENEER ∧
       aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ⇒
       (w2n (s.REG 3w) < n + 1 ⇒
          ∃s'. (∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp, out, s) (inp, out, s')) ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end bytes2 s s') ∧
       (n + 1 ≤ w2n (s.REG 3w) ⇒
          ∃s'. (∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                              (inp, out, s) (inp, out ++ TAKE n (DROP 1 bytes2), s')) ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (0w :: DROP 1 bytes2) s s')) ∧
    (∀cb_begin cb_end bm_buf_end allow_err wrel k s inp out inp_f out_f ms_f ec bytes2.
       slot_layout_ok cb_begin cb_end bm_buf_end ∧
       arm8_ok (erase s) ∧ sp_ok s ∧
       shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end s.MEM ∧
       s.PC = PAN_FFIRECV_VENEER ∧
       aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel) wrel)
           k (inp, out, s) (inp_f, out_f, ms_f) ∧
       svc_exit_group_rel ec ms_f ⇒
       (w2n (s.REG 3w) < n + 1 ⇒
          ∃k' s'. k' < k ∧
            NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel) wrel)
                k' (inp, out, s') (inp_f, out_f, ms_f) ∧
            ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end bytes2 s s') ∧
       (n + 1 ≤ w2n (s.REG 3w) ⇒
          (∃k' s' frame inp_after.
             k' < k ∧ LENGTH frame = n ∧ inp = frame ++ inp_after ∧
             NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel) wrel)
                 k' (inp_after, out, s') (inp_f, out_f, ms_f) ∧
             ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (0w :: frame ++ DROP (n + 1) bytes2) s s') ∨
          (∃k' s' inp_after.
             k' < k ∧ (allow_err ∨ LENGTH inp < n) ∧
             NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel) wrel)
                 k' (inp_after, out, s') (inp_f, out_f, ms_f) ∧
             ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (1w :: DROP 1 bytes2) s s'))) ∧
    (∀cb_begin cb_end bm_buf_end s bytes2.
       slot_layout_ok cb_begin cb_end bm_buf_end ∧
       arm8_ok (erase s) ∧ sp_ok s ∧
       shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end s.MEM ∧
       s.PC = PAN_FFIRECV_VENEER ∧
       aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_buf_end then SOME (s.MEM a) else NONE) = SOME bytes2 ⇒
       (w2n (s.REG 3w) < n + 1 ⇒
          ∃s'. (∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp, out, s) (inp, out, s')) ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end bytes2 s s') ∧
       (∀f. n + 1 ≤ w2n (s.REG 3w) ∧ LENGTH f = n ⇒
          ∃s'. (∀rest out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                               (f ++ rest, out, s) (rest, out, s')) ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (0w :: f ++ DROP (n + 1) bytes2) s s') ∧
       (∀tail_bs. n + 1 ≤ w2n (s.REG 3w) ∧ LENGTH tail_bs < n ⇒
          ∃s'. (∀out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (tail_bs, out, s) ([], out, s')) ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_buf_end (1w :: DROP 1 bytes2) s s'))
End

Theorem shim16_ffi_contracts_ok:
  shim_ffi_contracts_ok 16 pan_shim16_words
Proof
  simp [shim_ffi_contracts_ok_def]
  \\ rpt conj_tac
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffisend16_universal_slot \\ simp [])
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffisend16_noerr_exists_slot \\ simp [])
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffirecv16_universal_slot \\ simp [])
  \\ rpt gen_tac \\ strip_tac \\ drule_all ffirecv16_noerr_exists_slot \\ simp []
QED

Theorem shim64_ffi_contracts_ok:
  shim_ffi_contracts_ok 64 pan_shim64_words
Proof
  simp [shim_ffi_contracts_ok_def]
  \\ rpt conj_tac
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffisend64_universal_slot \\ simp [])
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffisend64_noerr_exists_slot \\ simp [])
  >- (rpt gen_tac \\ strip_tac \\ drule_all ffirecv64_universal_slot \\ simp [])
  \\ rpt gen_tac \\ strip_tac \\ drule_all ffirecv64_noerr_exists_slot \\ simp []
QED

Theorem shift_mk_real_ffi_if[local]:
  ∀shim_ws cb_begin cb_end bm_end P.
    shift_seq 1 (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P) =
    mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + 1))
Proof
  rpt gen_tac \\ simp [FUN_EQ_THM, pairTheory.FORALL_PROD, miscTheory.shift_seq_def, mk_real_ffi_if_slot_def]
QED

Theorem mk_real_ffi_if_pc[local]:
  ∀shim_ws cb_begin cb_end bm_end P k idx new_bs s.
    (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P k (idx, new_bs, s)).PC = s.REG 30w
Proof
  rpt gen_tac \\ simp [mk_real_ffi_if_slot_def]
  \\ IF_CASES_TAC
  >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [ffi_return_ok_slot_def])
  \\ simp [pan_canonical_ffi_post_def]
QED

Theorem mk_real_ffi_if_select[local]:
  ∀shim_ws cb_begin cb_end bm_end P k idx new_bs s s_tgt.
    (∀s'. P k idx new_bs s s' ⇔ s' = s_tgt) ∧
    ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s_tgt ⇒
    mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P k (idx, new_bs, s) = s_tgt
Proof
  rpt strip_tac \\ simp [mk_real_ffi_if_slot_def]
  \\ SELECT_ELIM_TAC \\ simp []
QED

Definition pan_inst_det_Q_def:
  pan_inst_det_Q (k:num) (bytes:word8 list) (s:arm8_state) (s':arm8_state) ⇔
    ∃m. 0 < m ∧ det_run m s s'
End

Theorem shift_mk_real_inst_if[local]:
  ∀shim_ws cb_begin cb_end bm_end Q.
    shift_seq 1 (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end Q) =
    mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end (λk. Q (k + 1))
Proof
  rpt gen_tac \\ simp [FUN_EQ_THM, pairTheory.FORALL_PROD, miscTheory.shift_seq_def,
                       mk_real_inst_if_slot_def, pan_real_install_if_def]
QED

Theorem shift_pan_inst_det_if[local]:
  ∀shim_ws cb_begin cb_end bm_end.
    shift_seq 1 (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q) =
    mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q
Proof
  rpt gen_tac \\ simp [shift_mk_real_inst_if]
  \\ AP_TERM_TAC \\ simp [FUN_EQ_THM, pan_inst_det_Q_def]
QED

Theorem mk_real_inst_if_pc[local]:
  ∀shim_ws cb_begin cb_end bm_end Q k bytes s.
    (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end Q k (bytes, s)).PC = s.REG 30w
Proof
  rpt gen_tac \\ simp [mk_real_inst_if_slot_def]
  \\ IF_CASES_TAC
  >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [install_return_ok_slot_def])
  \\ simp [pan_real_install_if_def]
QED

Theorem mk_real_inst_if_sat[local]:
  ∀shim_ws cb_begin cb_end bm_end Q k bytes s.
    (∃s'. Q k bytes s s' ∧ install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes s s') ⇒
    Q k bytes s (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end Q k (bytes, s)) ∧
    install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes s
      (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end Q k (bytes, s))
Proof
  rpt strip_tac \\ simp [mk_real_inst_if_slot_def]
  \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ metis_tac [])
  \\ metis_tac []
QED

Theorem frame_ffi_call_send[local]:
  ∀n rn sn ffi bytes bytes2.
    0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
    ffi.oracle = frame_ffi_oracle n rn sn ⇒
    ∃ffi' new_bs.
      call_FFI ffi (ExtCall sn) bytes bytes2 = FFI_return ffi' new_bs ∧
      ffi'.oracle = frame_ffi_oracle n rn sn ∧
      LENGTH new_bs = LENGTH bytes2 ∧
      ffi'.io_events = ffi.io_events ++ [IO_event (ExtCall sn) bytes (ZIP (bytes2, new_bs))] ∧
      (LENGTH bytes2 < n + 1 ⇒
         new_bs = bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state ∧
         sent_frames_of n sn ffi'.io_events = sent_frames_of n sn ffi.io_events) ∧
      (n + 1 ≤ LENGTH bytes2 ⇒
         let frame = TAKE n (DROP 1 bytes2) in
         sent_frames_of n sn ffi'.io_events = sent_frames_of n sn ffi.io_events ++ [frame] ∧
         (ffi.ffi_state.write_limit = NONE ⇒
            new_bs = 0w :: DROP 1 bytes2 ∧
            ffi'.ffi_state = ffi.ffi_state with outputs := ffi.ffi_state.outputs ++ [frame]) ∧
         (ffi.ffi_state.write_limit = SOME 0 ⇒
            new_bs = 1w :: DROP 1 bytes2 ∧
            ffi'.ffi_state = ffi.ffi_state with outputs := ffi.ffi_state.outputs ++ [frame] ∧
            event_is_err n (IO_event (ExtCall sn) bytes (ZIP (bytes2, new_bs)))) ∧
         (∀d. ffi.ffi_state.write_limit = SOME (SUC d) ⇒
            new_bs = 0w :: DROP 1 bytes2 ∧
            ffi'.ffi_state = ffi.ffi_state with <| outputs := ffi.ffi_state.outputs ++ [frame];
                                                   write_limit := SOME d |>))
Proof
  rpt strip_tac
  \\ simp [ffiTheory.call_FFI_def]
  \\ fs [frame_ffi_oracle_def]
  \\ (Cases_on `LENGTH bytes2 < n + 1` \\ simp [])
  >- simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
  \\ (Cases_on `ffi.ffi_state.write_limit` \\ simp [])
  >- (
    `LENGTH (0w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP])
  \\ (Cases_on `x` \\ simp [])
  >- (
    `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP,
             event_is_err_def]
    \\ Cases_on `bytes2` \\ fs [listTheory.ZIP])
  \\ `LENGTH (0w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
  \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.MAP_ZIP, listTheory.LENGTH_ZIP]
QED

Theorem frame_ffi_call_recv[local]:
  ∀n rn sn ffi bytes bytes2.
    0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
    ffi.oracle = frame_ffi_oracle n rn sn ⇒
    ∃ffi' new_bs.
      call_FFI ffi (ExtCall rn) bytes bytes2 = FFI_return ffi' new_bs ∧
      ffi'.oracle = frame_ffi_oracle n rn sn ∧
      LENGTH new_bs = LENGTH bytes2 ∧
      ffi'.io_events = ffi.io_events ++ [IO_event (ExtCall rn) bytes (ZIP (bytes2, new_bs))] ∧
      sent_frames_of n sn ffi'.io_events = sent_frames_of n sn ffi.io_events ∧
      (LENGTH bytes2 < n + 1 ⇒
         new_bs = bytes2 ∧ ffi'.ffi_state = ffi.ffi_state) ∧
      (n + 1 ≤ LENGTH bytes2 ∧ ffi.ffi_state.inputs = [] ⇒
         new_bs = 1w :: DROP 1 bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state ∧
         event_is_err n (IO_event (ExtCall rn) bytes (ZIP (bytes2, new_bs)))) ∧
      (∀f fs. n + 1 ≤ LENGTH bytes2 ∧ ffi.ffi_state.inputs = f :: fs ∧ LENGTH f = n ⇒
         new_bs = 0w :: f ++ DROP (n + 1) bytes2 ∧
         ffi'.ffi_state = ffi.ffi_state with inputs := fs)
Proof
  rpt strip_tac
  \\ simp [ffiTheory.call_FFI_def]
  \\ fs [frame_ffi_oracle_def]
  \\ (Cases_on `LENGTH bytes2 < n + 1` \\ simp [])
  >- simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
  \\ (Cases_on `ffi.ffi_state.inputs` \\ simp [])
  >- (
    `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP, event_is_err_def]
    \\ Cases_on `bytes2` \\ fs [listTheory.ZIP])
  \\ (Cases_on `LENGTH h = n` \\ simp [])
  >- (
    `LENGTH (0w :: h ++ DROP (n + 1) bytes2) = LENGTH bytes2` by simp []
    \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP])
  \\ `LENGTH (1w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
  \\ simp [sent_frames_of_append, sent_frames_of_def, listTheory.LENGTH_ZIP]
QED

Theorem frame_eval_step_cases[local]:
  ∀n rn sn shim_ws cb_begin cb_end bm_end B P ffi s.
    let rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P)
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
      0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
      shim_common_words_ok shim_ws ∧
      slot_layout_ok cb_begin cb_end bm_end ∧
      arm8_ok (erase s) ∧ sp_ok s ∧ bits_of s = B ∧
      shim_loaded_slot shim_ws cb_begin cb_end bm_end s.MEM ∧
      ffi.oracle = frame_ffi_oracle n rn sn ∧
      (∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error) ⇒
      (s.PC ∈ pan_prog_addresses_slot cb_end bm_end ∧ s.PC ≠ PAN_FFISEND_VENEER ∧ s.PC ≠ PAN_FFIRECV_VENEER ⇒
         ¬is_svc0_at s ∧
         NextStateARM8 s = SOME (arm8$Next s) ∧
         arm8_ok (erase (arm8$Next s)) ∧ sp_ok (arm8$Next s) ∧
         bits_of (arm8$Next s) = B ∧
         shim_loaded_slot shim_ws cb_begin cb_end bm_end (arm8$Next s).MEM ∧
         (∀k. targetSem$evaluate rmc ffi (SUC k) s = targetSem$evaluate rmc ffi k (arm8$Next s))) ∧
      (s.PC = PAN_EXIT_VENEER ⇒
         ∀k. targetSem$evaluate rmc ffi (SUC k) s =
             (if s.REG 0w = 0w then Halt Success else Halt Resource_limit_hit, s, ffi)) ∧
      (s.PC = PAN_INSTALL_VENEER ⇒
         aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
         ∃bytes.
           read_bytearray (s.REG 0w) (w2n (s.REG 1w))
             (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes) ∧
      (s.PC = PAN_FFISEND_VENEER ∨ s.PC = PAN_FFIRECV_VENEER ⇒
         ∃bytes bytes2.
           read_bytearray (s.REG 0w) (w2n (s.REG 1w))
             (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
           read_bytearray (s.REG 2w) (w2n (s.REG 3w))
             (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
           aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w)) ∧
      ((s.PC ∈ pan_prog_addresses_slot cb_end bm_end ∧ s.PC ≠ PAN_FFISEND_VENEER ∧ s.PC ≠ PAN_FFIRECV_VENEER) ∨
       s.PC = PAN_EXIT_VENEER ∨ s.PC = PAN_INSTALL_VENEER ∨
       s.PC = PAN_FFISEND_VENEER ∨ s.PC = PAN_FFIRECV_VENEER)
Proof
  rpt gen_tac \\ simp [LET_THM]
  \\ qabbrev_tac `rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P)
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
  \\ strip_tac
  \\ `LENGTH shim_ws = 110` by fs [shim_common_words_ok_def]
  \\ drule pan_veneer_facts_slot \\ strip_tac
  \\ drule pan_regions_disjoint_slot \\ strip_tac
  \\ rpt conj_tac
  >- (
    strip_tac
    \\ `s.PC ≠ PAN_EXIT_VENEER ∧ s.PC ≠ PAN_INSTALL_VENEER` by metis_tac []
    \\ `SND (SND B) ⇒ aligned 4 s.SP_EL0` by
         (qpat_x_assum `bits_of s = B` (SUBST1_TAC o SYM) \\ fs [sp_ok_def, bits_of_def])
    \\ `encoded_bytes_in_mem arm8_config s.PC s.MEM (pan_prog_addresses_slot cb_end bm_end) ∧
        arm8_ok (erase (arm8$Next s)) ∧ bits_of (arm8$Next s) = B ∧
        (SND (SND B) ⇒ aligned 4 (arm8$Next s).SP_EL0) ∧
        (∀x. x ∉ pan_prog_addresses_slot cb_end bm_end ⇒ (arm8$Next s).MEM x = s.MEM x)` by (
         qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC 0` mp_tac)
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def]
         \\ Cases_on `encoded_bytes_in_mem arm8_config s.PC s.MEM (pan_prog_addresses_slot cb_end bm_end)` \\ simp []
         \\ Cases_on `((¬SND (SND B) ∨ aligned 4 s.SP_EL0) ∧ arm8_ok (erase (arm8$Next s)) ∧
                       bits_of (arm8$Next s) = B ∧ (¬SND (SND B) ∨ aligned 4 (arm8$Next s).SP_EL0)) ∧
                      (∀x. x ∉ pan_prog_addresses_slot cb_end bm_end ⇒ (arm8$Next s).MEM x = s.MEM x)` \\ simp []
         \\ strip_tac \\ metis_tac [])
    \\ rpt conj_tac
    >- (irule encoded_bytes_in_mem_not_svc0 \\ qexists_tac `pan_prog_addresses_slot cb_end bm_end` \\ simp [])
    >- (simp [arm8_stepTheory.NextStateARM8_def] \\ fs [arm8_ok_erase])
    >- simp []
    >- (fs [sp_ok_def, arm8_ok_erase] \\ Cases_on `(arm8$Next s).SCTLR_EL1.SA0` \\ simp []
        \\ qpat_x_assum `SND (SND B) ⇒ aligned 4 (arm8$Next s).SP_EL0` irule
        \\ qpat_x_assum `bits_of (arm8$Next s) = B` (SUBST1_TAC o SYM) \\ simp [bits_of_def])
    >- simp []
    >- (mp_tac (Q.SPECL [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `(arm8$Next s).MEM`, `s.MEM`] shim_loaded_slot_cong)
        \\ impl_tac
        >- (conj_tac >- simp []
            \\ rpt strip_tac \\ first_x_assum irule
            \\ strip_tac \\ qpat_x_assum `∀a. a ∈ pan_prog_addresses_slot _ _ ⇒ a ∉ pan_shim_code_region` (mp_tac o Q.SPEC `a`) \\ simp [])
        \\ simp [])
    \\ gen_tac
    \\ `shift_seq 1 (K I) = (K I : num -> arm8_state -> arm8_state)` by
         simp [miscTheory.shift_seq_def, FUN_EQ_THM]
    \\ `(¬SND (SND B) ∨ aligned 4 s.SP_EL0) ∧ (¬SND (SND B) ∨ aligned 4 (arm8$Next s).SP_EL0)` by metis_tac []
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
             arm8_target_real_def, arm8_targetTheory.arm8_target_def,
             targetSemTheory.apply_oracle_def])
  >- (
    strip_tac \\ gen_tac
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
             arm8_target_real_def, arm8_targetTheory.arm8_target_def])
  >- (
    strip_tac
    \\ `s.PC ∉ pan_prog_addresses_slot cb_end bm_end ∧ s.PC ≠ PAN_EXIT_VENEER` by metis_tac []
    \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC (SUC 0)` mp_tac)
    \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
             arm8_target_real_def, arm8_targetTheory.arm8_target_def,
             targetSemTheory.read_ffi_bytearray_def]
    \\ Cases_on `read_bytearray (s.REG 0w) (w2n (s.REG 1w))
                   (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
    \\ rename1 `read_bytearray (s.REG 0w) _ _ = SOME bytes`
    \\ qabbrev_tac `ms_post = mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q 0 (bytes, s)`
    \\ `ms_post.PC = s.REG 30w` by simp [Abbr `ms_post`, mk_real_inst_if_pc]
    \\ simp [Once targetSemTheory.evaluate_def, targetSemTheory.apply_oracle_def,
             real_mc_def, pan_mc_slot_def, arm8_target_real_def, arm8_targetTheory.arm8_target_def]
    \\ (Cases_on `s.REG 30w = PAN_EXIT_VENEER` \\ simp [])
    >- (simp [PAN_EXIT_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w = PAN_INSTALL_VENEER` \\ simp [])
    >- (simp [PAN_INSTALL_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w ∈ pan_prog_addresses_slot cb_end bm_end` \\ simp [])
    >- (
      `s.REG 30w ≠ PAN_FFISEND_VENEER ∧ s.REG 30w ≠ PAN_FFIRECV_VENEER` by metis_tac []
      \\ simp []
      \\ Cases_on `encoded_bytes_in_mem arm8_config (s.REG 30w) ms_post.MEM (pan_prog_addresses_slot cb_end bm_end)` \\ simp []
      \\ Cases_on `arm8_ok (erase ms_post)` \\ simp []
      \\ strip_tac
      \\ qpat_x_assum `arm8_ok (erase ms_post)` mp_tac \\ simp [arm8_ok_erase])
    \\ (Cases_on `s.REG 30w = PAN_FFISEND_VENEER` \\ simp [miscTheory.find_index_def])
    >- (simp [PAN_FFISEND_VENEER_def, untagged_def] \\ EVAL_TAC)
    \\ (Cases_on `s.REG 30w = PAN_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def])
    \\ simp [PAN_FFIRECV_VENEER_def, untagged_def] \\ EVAL_TAC)
  >- (
    disch_tac
    \\ `s.PC ∉ pan_prog_addresses_slot cb_end bm_end ∧ s.PC ≠ PAN_EXIT_VENEER ∧ s.PC ≠ PAN_INSTALL_VENEER` by metis_tac []
    \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC (SUC 0)` mp_tac)
    \\ (Cases_on `s.PC = PAN_FFISEND_VENEER` \\ fs [])
    \\ (simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
              arm8_target_real_def, arm8_targetTheory.arm8_target_def,
              targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
              targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def]
        \\ Cases_on `read_bytearray (s.REG 0w) (w2n (s.REG 1w))
                       (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
        \\ rename1 `read_bytearray (s.REG 0w) _ _ = SOME bytes`
        \\ Cases_on `read_bytearray (s.REG 2w) (w2n (s.REG 3w))
                       (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE)` \\ simp []
        \\ rename1 `read_bytearray (s.REG 2w) _ _ = SOME bytes2`
        \\ (qspecl_then [`n`, `rn`, `sn`, `ffi`, `bytes`, `bytes2`] mp_tac frame_ffi_call_send
            \\ impl_tac >- simp [] \\ strip_tac)
        \\ (qspecl_then [`n`, `rn`, `sn`, `ffi`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
            \\ impl_tac >- simp [] \\ strip_tac)
        \\ simp []
        \\ qmatch_goalsub_abbrev_tac `evaluate _ _ _ ms1`
        \\ `ms1.PC = s.REG 30w` by simp [Abbr `ms1`, mk_real_ffi_if_pc]
        \\ simp [Once targetSemTheory.evaluate_def, arm8_targetTheory.arm8_target_def,
                 targetSemTheory.apply_oracle_def]
        \\ (Cases_on `s.REG 30w = PAN_EXIT_VENEER` \\ simp [])
        >- (simp [PAN_EXIT_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w = PAN_INSTALL_VENEER` \\ simp [])
        >- (simp [PAN_INSTALL_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w ∈ pan_prog_addresses_slot cb_end bm_end` \\ simp [])
        >- (
          `s.REG 30w ≠ PAN_FFISEND_VENEER ∧ s.REG 30w ≠ PAN_FFIRECV_VENEER` by metis_tac []
          \\ simp []
          \\ Cases_on `encoded_bytes_in_mem arm8_config (s.REG 30w) ms1.MEM (pan_prog_addresses_slot cb_end bm_end)` \\ simp []
          \\ Cases_on `arm8_ok (erase ms1)` \\ simp []
          \\ strip_tac
          \\ qpat_x_assum `arm8_ok (erase ms1)` mp_tac \\ simp [arm8_ok_erase])
        \\ (Cases_on `s.REG 30w = PAN_FFISEND_VENEER` \\ simp [miscTheory.find_index_def])
        >- (simp [PAN_FFISEND_VENEER_def, untagged_def] \\ EVAL_TAC)
        \\ (Cases_on `s.REG 30w = PAN_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def])
        \\ simp [PAN_FFIRECV_VENEER_def, untagged_def] \\ EVAL_TAC))
  \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC 0` mp_tac)
  \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
           arm8_target_real_def, arm8_targetTheory.arm8_target_def]
  \\ Cases_on `s.PC ∈ pan_prog_addresses_slot cb_end bm_end ∧ s.PC ≠ PAN_FFISEND_VENEER ∧ s.PC ≠ PAN_FFIRECV_VENEER` \\ simp []
  \\ Cases_on `s.PC = PAN_EXIT_VENEER` \\ simp []
  \\ Cases_on `s.PC = PAN_INSTALL_VENEER` \\ simp []
  \\ Cases_on `s.PC = PAN_FFISEND_VENEER` \\ simp [miscTheory.find_index_def]
  \\ Cases_on `s.PC = PAN_FFIRECV_VENEER` \\ simp [miscTheory.find_index_def]
QED

(* ---- 3. Forward Liveness under Error-Free Linux Syscalls ---- *)

Definition noerr_ffi_P_def:
  noerr_ffi_P (n:num) (cb_end:word64) (bm_end:word64) (tail_bs:word8 list)
              (k:num) (idx:num) (new_bs:word8 list)
              (s:arm8_state) (s':arm8_state) ⇔
    (idx = 0 ∧
     ∃bytes2.
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       (w2n (s.REG 3w) < n + 1 ⇒
          ∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp, out, s) (inp, out, s')) ∧
       (n + 1 ≤ w2n (s.REG 3w) ⇒
          ∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                      (inp, out, s) (inp, out ++ TAKE n (DROP 1 bytes2), s'))) ∨
    (idx = 1 ∧
     ∃bytes2.
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       (w2n (s.REG 3w) < n + 1 ⇒
          ∀inp out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp, out, s) (inp, out, s')) ∧
       (n + 1 ≤ w2n (s.REG 3w) ∧ HD new_bs = 0w ⇒
          ∀rest out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                       (TAKE n (DROP 1 new_bs) ++ rest, out, s) (rest, out, s')) ∧
       (n + 1 ≤ w2n (s.REG 3w) ∧ HD new_bs ≠ 0w ⇒
          ∀out. RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (tail_bs, out, s) ([], out, s')))
End

Theorem noerr_ffi_P_shift[local]:
  ∀n cb_end bm_end tail_bs.
    (λk. noerr_ffi_P n cb_end bm_end tail_bs (k + 1)) = noerr_ffi_P n cb_end bm_end tail_bs
Proof
  rpt gen_tac \\ simp [FUN_EQ_THM, noerr_ffi_P_def]
QED

Theorem frame_liveness_eval_rtc[local]:
  ∀ck n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s inp_cur out_cur ms_end st_end.
    let rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end
                              (noerr_ffi_P n cb_end bm_end tail_bs))
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
      0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
      shim_common_words_ok shim_ws ∧
      shim_ffi_contracts_ok n shim_ws ∧
      slot_layout_ok cb_begin cb_end bm_end ∧
      LENGTH tail_bs < n ∧
      arm8_ok (erase s) ∧ sp_ok s ∧ bits_of s = B ∧
      shim_loaded_slot shim_ws cb_begin cb_end bm_end s.MEM ∧
      ffi.oracle = frame_ffi_oracle n rn sn ∧
      ffi.ffi_state.write_limit = NONE ∧
      EVERY (λf. LENGTH f = n) ffi.ffi_state.inputs ∧
      inp_cur = FLAT ffi.ffi_state.inputs ++ tail_bs ∧
      (∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error) ∧
      targetSem$evaluate rmc ffi ck s = (Halt Success, ms_end, st_end) ∧
      stop_after_err n st_end.io_events ∧
      EVERY ($~ o event_is_err n) ffi.io_events ⇒
      ∃inp_f out_f ms_f.
        RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
          (inp_cur, out_cur, s) (inp_f, out_f, ms_f) ∧
        svc_exit_group_rel 0w ms_f
Proof
  Induct_on `ck`
  >- (rpt gen_tac \\ simp [LET_THM] \\ strip_tac
      \\ qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
  \\ rpt gen_tac \\ simp [LET_THM]
  \\ qabbrev_tac `rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end
                              (noerr_ffi_P n cb_end bm_end tail_bs))
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
  \\ strip_tac
  \\ drule pan_veneer_facts_slot \\ strip_tac
  \\ qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`,
                  `noerr_ffi_P n cb_end bm_end tail_bs`, `ffi`, `s`]
       mp_tac frame_eval_step_cases
  \\ simp [LET_THM] \\ strip_tac
  >- (
    first_x_assum drule \\ strip_tac
    \\ `targetSem$evaluate rmc ffi ck (arm8$Next s) = (Halt Success, ms_end, st_end)` by fs []
    \\ `∀j. FST (targetSem$evaluate rmc ffi j (arm8$Next s)) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ qpat_x_assum `∀n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s. _`
         (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `tail_bs`,
                       `ffi`, `arm8$Next s`, `inp_cur`, `out_cur`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM] \\ strip_tac
    \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
    \\ simp []
    \\ ONCE_REWRITE_TAC [relationTheory.RTC_CASES1] \\ disj2_tac
    \\ qexists_tac `(inp_cur, out_cur, arm8$Next s)`
    \\ simp [whole_step_def])
  >- (
    qpat_x_assum `s.PC = PAN_EXIT_VENEER ⇒ _` mp_tac \\ simp []
    \\ disch_then (qspec_then `ck` mp_tac) \\ simp []
    \\ Cases_on `s.REG 0w = 0w` \\ simp [] \\ strip_tac
    \\ qspecl_then [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `s`]
      mp_tac cake_exit_to_svc_exit_group_slot
    \\ simp [LET_THM] \\ strip_tac
    \\ qexists_tac `inp_cur` \\ qexists_tac `out_cur`
    \\ qexists_tac `FUNPOW arm8$Next k s`
    \\ simp [] \\ irule det_run_imp_rtc \\ qexists_tac `k` \\ simp [])
  >- (
    `aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w) ∧
     ∃bytes. read_bytearray (s.REG 0w) (w2n (s.REG 1w))
               (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes` by simp []
    \\ drule_all cake_install_det_slot \\ strip_tac
    \\ qabbrev_tac `s_post = mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q 0 (bytes, s)`
    \\ `pan_inst_det_Q 0 bytes s s_post ∧
        install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes s s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_real_inst_if_sat
         \\ qexists_tac `s'` \\ simp [pan_inst_det_Q_def] \\ qexists_tac `k` \\ simp [])
    \\ `∀j. targetSem$evaluate rmc ffi (SUC j) s = targetSem$evaluate rmc ffi j s_post` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_pan_inst_det_if, Abbr `s_post`]
         \\ `s.PC ∉ pan_prog_addresses_slot cb_end bm_end` by metis_tac [] \\ simp [])
    \\ `targetSem$evaluate rmc ffi ck s_post = (Halt Success, ms_end, st_end)` by fs []
    \\ `∀j. FST (targetSem$evaluate rmc ffi j s_post) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ qpat_x_assum `∀n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s. _`
         (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `tail_bs`,
                       `ffi`, `s_post`, `inp_cur`, `out_cur`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac >- fs [install_return_ok_slot_def]
    \\ strip_tac
    \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
    \\ simp []
    \\ irule relationTheory.RTC_RTC \\ qexists_tac `(inp_cur, out_cur, s_post)`
    \\ simp [] \\ fs [pan_inst_det_Q_def] \\ irule det_run_imp_rtc \\ qexists_tac `m` \\ simp [])
  >- (
    `∃bytes bytes2.
       read_bytearray (s.REG 0w) (w2n (s.REG 1w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
       read_bytearray (s.REG 2w) (w2n (s.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
       aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w)` by simp []
    \\ qspecl_then [`n`, `rn`, `sn`, `ffi`, `bytes`, `bytes2`] mp_tac
         (SIMP_RULE (srw_ss()) [LET_THM] frame_ffi_call_send)
    \\ simp [] \\ strip_tac
    \\ imp_res_tac read_bytearray_mem_eq
    \\ qabbrev_tac `s1 = mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (0, new_bs, s)`
    \\ `targetSem$evaluate rmc ffi (SUC ck) s = targetSem$evaluate rmc ffi' ck s1 ∧
        (∀j. FST (targetSem$evaluate rmc ffi' j s1) ≠ Error)` by (
         `∀m. targetSem$evaluate rmc ffi (SUC m) s = targetSem$evaluate rmc ffi' m s1` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_real_ffi_if, noerr_ffi_P_shift, Abbr `s1`])
         \\ conj_tac >- fs []
         \\ gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac)
         \\ simp [])
    \\ `∃s_ex. noerr_ffi_P n cb_end bm_end tail_bs 0 0 new_bs s s_ex ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s_ex` by (
         qpat_assum `shim_ffi_contracts_ok n shim_ws`
           (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `s`, `bytes2`] o cj 2 o REWRITE_RULE [shim_ffi_contracts_ok_def])
         \\ impl_tac >- simp [] \\ strip_tac
         \\ Cases_on `w2n (s.REG 3w) < n + 1`
         >- (fs [] \\ qexists_tac `s'` \\ simp [noerr_ffi_P_def] \\ qexists_tac `bytes2` \\ simp [])
         \\ `n + 1 ≤ w2n (s.REG 3w)` by decide_tac
         \\ fs [] \\ qexists_tac `s'` \\ simp [noerr_ffi_P_def] \\ qexists_tac `bytes2` \\ simp [])
    \\ `noerr_ffi_P n cb_end bm_end tail_bs 0 0 new_bs s s1 ∧
        ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s1` by (
         simp [Abbr `s1`, mk_real_ffi_if_slot_def]
         \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [])
         \\ metis_tac [])
    \\ `ffi'.ffi_state.inputs = ffi.ffi_state.inputs ∧ ffi'.ffi_state.write_limit = NONE ∧
        EVERY ($~ o event_is_err n) ffi'.io_events ∧
        (∃out_next.
           RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp_cur, out_cur, s) (inp_cur, out_next, s1))` by (
         Cases_on `w2n (s.REG 3w) < n + 1`
         >- (fs [noerr_ffi_P_def, event_is_err_def, listTheory.LENGTH_ZIP] \\ metis_tac [])
         \\ `n + 1 ≤ LENGTH bytes2` by decide_tac
         \\ fs [noerr_ffi_P_def, event_is_err_def, listTheory.LENGTH_ZIP]
         \\ `LENGTH (0w :: DROP 1 bytes2) = LENGTH bytes2` by simp []
         \\ conj_tac >- (Cases_on `bytes2` \\ fs [listTheory.ZIP])
         \\ metis_tac [])
    \\ qpat_x_assum `∀n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s. _`
         (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `tail_bs`,
                       `ffi'`, `s1`, `inp_cur`, `out_next`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac >- fs [ffi_return_ok_slot_def]
    \\ strip_tac
    \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
    \\ simp [] \\ metis_tac [relationTheory.RTC_RTC])
  \\ `∃bytes bytes2.
        read_bytearray (s.REG 0w) (w2n (s.REG 1w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes ∧
        read_bytearray (s.REG 2w) (w2n (s.REG 3w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s.MEM a) else NONE) = SOME bytes2 ∧
        aligned 2 (s.REG 30w) ∧ untagged (s.REG 30w)` by simp []
  \\ qspecl_then [`n`, `rn`, `sn`, `ffi`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
  \\ simp [] \\ strip_tac
  \\ imp_res_tac read_bytearray_mem_eq
  \\ qabbrev_tac `s1 = mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (1, new_bs, s)`
  \\ `targetSem$evaluate rmc ffi (SUC ck) s = targetSem$evaluate rmc ffi' ck s1 ∧
      (∀j. FST (targetSem$evaluate rmc ffi' j s1) ≠ Error)` by (
       `∀m. targetSem$evaluate rmc ffi (SUC m) s = targetSem$evaluate rmc ffi' m s1` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_mk_real_ffi_if, noerr_ffi_P_shift, Abbr `s1`])
       \\ conj_tac >- fs []
       \\ gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi j s) ≠ Error` (qspec_then `SUC j` mp_tac)
       \\ simp [])
  \\ Cases_on `w2n (s.REG 3w) < n + 1`
  >- (
    `∃s_ex. noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s_ex ∧
            ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s_ex` by (
       qpat_assum `shim_ffi_contracts_ok n shim_ws`
         (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `s`, `bytes2`] o cj 4 o REWRITE_RULE [shim_ffi_contracts_ok_def])
       \\ impl_tac >- simp [] \\ strip_tac
       \\ gvs [] \\ qexists_tac `s'` \\ simp [noerr_ffi_P_def] \\ qexists_tac `bytes2` \\ simp [])
    \\ `noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s1 ∧
        ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s1` by (
         simp [Abbr `s1`, mk_real_ffi_if_slot_def]
         \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [])
         \\ metis_tac [])
    \\ `RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (inp_cur, out_cur, s) (inp_cur, out_cur, s1)` by
         (qpat_x_assum `noerr_ffi_P _ _ _ _ _ _ _ _ _` mp_tac \\ simp [noerr_ffi_P_def])
    \\ `EVERY ($~ o event_is_err n) ffi'.io_events` by gvs [event_is_err_def, listTheory.LENGTH_ZIP]
    \\ qpat_x_assum `∀n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s. _`
         (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `tail_bs`,
                       `ffi'`, `s1`, `inp_cur`, `out_cur`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac >- gvs [ffi_return_ok_slot_def]
    \\ strip_tac
    \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
    \\ simp [] \\ metis_tac [relationTheory.RTC_RTC])
  \\ `n + 1 ≤ LENGTH bytes2` by decide_tac
  \\ Cases_on `ffi.ffi_state.inputs`
  >- (
    `new_bs = 1w :: DROP 1 bytes2 ∧ ffi'.ffi_state = ffi.ffi_state ∧
     event_is_err n (IO_event (ExtCall rn) bytes (ZIP (bytes2, new_bs)))` by gvs []
    \\ `∃s_ex. noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s_ex ∧
               ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s_ex` by (
         qpat_assum `shim_ffi_contracts_ok n shim_ws`
           (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `s`, `bytes2`] o cj 4 o REWRITE_RULE [shim_ffi_contracts_ok_def])
         \\ impl_tac >- simp [] \\ strip_tac
         \\ qpat_x_assum `∀tail_bs. n + 1 ≤ _ ∧ LENGTH tail_bs < n ⇒ _` (qspec_then `tail_bs` mp_tac)
         \\ simp [] \\ strip_tac
         \\ qexists_tac `s'` \\ simp [noerr_ffi_P_def] \\ qexists_tac `bytes2` \\ simp [])
    \\ `noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s1 ∧
        ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s1` by (
         simp [Abbr `s1`, mk_real_ffi_if_slot_def]
         \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [])
         \\ metis_tac [])
    \\ `RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) (tail_bs, out_cur, s) ([], out_cur, s1)` by
         (qpat_x_assum `noerr_ffi_P _ _ _ _ _ _ _ _ _` mp_tac \\ simp [noerr_ffi_P_def])
    \\ `∀ck' s' ffi_s.
          arm8_ok (erase s') ∧ sp_ok s' ∧ bits_of s' = B ∧
          shim_loaded_slot shim_ws cb_begin cb_end bm_end s'.MEM ∧
          ffi_s.oracle = frame_ffi_oracle n rn sn ∧
          (∀j. FST (targetSem$evaluate rmc ffi_s j s') ≠ Error) ∧
          targetSem$evaluate rmc ffi_s ck' s' = (Halt Success, ms_end, st_end) ∧
          (∃e. MEM e ffi_s.io_events ∧ event_is_err n e) ⇒
          ∃inp_f out_f ms_f.
            RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel) ([], out_cur, s') (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel 0w ms_f` suffices_by (
          strip_tac \\ first_x_assum (qspecl_then [`ck`, `s1`, `ffi'`] mp_tac)
          \\ impl_tac >- (fs [ffi_return_ok_slot_def] \\ metis_tac [])
          \\ strip_tac
          \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
          \\ simp [] \\ fs [] \\ metis_tac [relationTheory.RTC_RTC])
    \\ Induct_on `ck'`
    >- (rpt strip_tac \\ qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
    \\ rpt strip_tac
    \\ qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`,
                    `noerr_ffi_P n cb_end bm_end tail_bs`, `ffi_s`, `s'`]
         mp_tac frame_eval_step_cases
    \\ simp [LET_THM] \\ strip_tac
    >- (
      qpat_x_assum `s'.PC ∈ pan_prog_addresses_slot cb_end bm_end ∧ _ ⇒ _`
        (fn th => mp_tac th \\ impl_tac >- simp [] \\ strip_tac)
      \\ `targetSem$evaluate rmc ffi_s ck' (arm8$Next s') = (Halt Success, ms_end, st_end)` by fs []
      \\ `∀j. FST (targetSem$evaluate rmc ffi_s j (arm8$Next s')) ≠ Error` by
           (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi_s j s') ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
      \\ qpat_x_assum `∀s' ffi_s. _` (qspecl_then [`arm8$Next s'`, `ffi_s`] mp_tac)
      \\ impl_tac >- (simp [] \\ metis_tac [])
      \\ strip_tac
      \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
      \\ simp []
      \\ ONCE_REWRITE_TAC [relationTheory.RTC_CASES1] \\ disj2_tac
      \\ qexists_tac `([], out_cur, arm8$Next s')`
      \\ simp [whole_step_def])
    >- (
      qpat_x_assum `s'.PC = PAN_EXIT_VENEER ⇒ _` mp_tac \\ simp []
      \\ disch_then (qspec_then `ck'` mp_tac) \\ simp []
      \\ Cases_on `s'.REG 0w = 0w` \\ simp [] \\ strip_tac
      \\ qspecl_then [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `s'`]
        mp_tac cake_exit_to_svc_exit_group_slot
      \\ simp [LET_THM] \\ strip_tac
      \\ qexists_tac `[]` \\ qexists_tac `out_cur` \\ qexists_tac `FUNPOW arm8$Next k s'`
      \\ simp [] \\ irule det_run_imp_rtc \\ qexists_tac `k` \\ simp [])
    >- (
      `aligned 2 (s'.REG 30w) ∧ untagged (s'.REG 30w) ∧
       ∃bytes'. read_bytearray (s'.REG 0w) (w2n (s'.REG 1w))
                  (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s'.MEM a) else NONE) = SOME bytes'` by simp []
      \\ drule_all cake_install_det_slot \\ strip_tac
      \\ qabbrev_tac `s_post = mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q 0 (bytes', s')`
      \\ `pan_inst_det_Q 0 bytes' s' s_post ∧
          install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes' s' s_post` by (
           simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_real_inst_if_sat
           \\ qexists_tac `s''` \\ simp [pan_inst_det_Q_def] \\ qexists_tac `k` \\ simp [])
      \\ `∀j. targetSem$evaluate rmc ffi_s (SUC j) s' = targetSem$evaluate rmc ffi_s j s_post` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_pan_inst_det_if, Abbr `s_post`]
           \\ `s'.PC ∉ pan_prog_addresses_slot cb_end bm_end` by metis_tac [] \\ simp [])
      \\ `targetSem$evaluate rmc ffi_s ck' s_post = (Halt Success, ms_end, st_end)` by fs []
      \\ `∀j. FST (targetSem$evaluate rmc ffi_s j s_post) ≠ Error` by
           (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi_s j s') ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
      \\ qpat_x_assum `∀s' ffi_s. _` (qspecl_then [`s_post`, `ffi_s`] mp_tac)
      \\ impl_tac >- (fs [install_return_ok_slot_def] \\ metis_tac [])
      \\ strip_tac
      \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
      \\ simp []
      \\ irule relationTheory.RTC_RTC \\ qexists_tac `([], out_cur, s_post)`
      \\ simp [] \\ fs [pan_inst_det_Q_def] \\ irule det_run_imp_rtc \\ qexists_tac `m` \\ simp [])
    >- (
      `∃bytes' bytes2'.
         read_bytearray (s'.REG 0w) (w2n (s'.REG 1w))
           (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s'.MEM a) else NONE) = SOME bytes' ∧
         read_bytearray (s'.REG 2w) (w2n (s'.REG 3w))
           (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s'.MEM a) else NONE) = SOME bytes2'` by metis_tac []
      \\ qspecl_then [`n`, `rn`, `sn`, `ffi_s`, `bytes'`, `bytes2'`] mp_tac
           (SIMP_RULE (srw_ss()) [LET_THM] frame_ffi_call_send)
      \\ simp [] \\ strip_tac
      \\ rename1 `call_FFI ffi_s _ _ _ = FFI_return ffi_next new_bs_next`
      \\ `targetSem$evaluate rmc ffi_s (SUC ck') s' =
          targetSem$evaluate rmc ffi_next ck' (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (0, new_bs_next, s'))` by (
           CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [targetSemTheory.evaluate_def]))
           \\ simp [Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_real_ffi_if, noerr_ffi_P_shift])
      \\ `ffi_next.io_events ≼ st_end.io_events` by (
           qspecl_then [`rmc`, `ffi_next`, `ck'`, `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (0, new_bs_next, s')`]
             mp_tac targetPropsTheory.evaluate_io_events_mono
           \\ pop_assum (fn th => simp [SYM th]))
      \\ `ffi_s.io_events ≼ st_end.io_events` by
           (irule listTheory.isPREFIX_TRANS \\ qexists_tac `ffi_next.io_events` \\ fs [IS_PREFIX_APPEND])
      \\ `st_end.io_events = ffi_s.io_events` by
           (qspecl_then [`n`, `ffi_s.io_events`, `st_end.io_events`] mp_tac stop_after_err_prefix_eq
            \\ simp [] \\ disch_then irule \\ metis_tac [])
      \\ qpat_x_assum `ffi_next.io_events ≼ st_end.io_events` mp_tac
      \\ simp [IS_PREFIX_APPEND] \\ strip_tac
      \\ `LENGTH st_end.io_events = LENGTH (ffi_next.io_events ++ l)` by simp []
      \\ fs [])
    \\ `∃bytes' bytes2'.
          read_bytearray (s'.REG 0w) (w2n (s'.REG 1w))
            (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s'.MEM a) else NONE) = SOME bytes' ∧
          read_bytearray (s'.REG 2w) (w2n (s'.REG 3w))
            (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s'.MEM a) else NONE) = SOME bytes2'` by metis_tac []
    \\ qspecl_then [`n`, `rn`, `sn`, `ffi_s`, `bytes'`, `bytes2'`] mp_tac frame_ffi_call_recv
    \\ simp [] \\ strip_tac
    \\ rename1 `call_FFI ffi_s _ _ _ = FFI_return ffi_next new_bs_next`
    \\ `targetSem$evaluate rmc ffi_s (SUC ck') s' =
        targetSem$evaluate rmc ffi_next ck' (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (1, new_bs_next, s'))` by (
         CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [targetSemTheory.evaluate_def]))
         \\ simp [Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_mk_real_ffi_if, noerr_ffi_P_shift])
    \\ `ffi_next.io_events ≼ st_end.io_events` by (
         qspecl_then [`rmc`, `ffi_next`, `ck'`, `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs) 0 (1, new_bs_next, s')`]
           mp_tac targetPropsTheory.evaluate_io_events_mono
         \\ pop_assum (fn th => simp [SYM th]))
    \\ `ffi_s.io_events ≼ st_end.io_events` by
         (irule listTheory.isPREFIX_TRANS \\ qexists_tac `ffi_next.io_events` \\ fs [IS_PREFIX_APPEND])
    \\ `st_end.io_events = ffi_s.io_events` by
         (qspecl_then [`n`, `ffi_s.io_events`, `st_end.io_events`] mp_tac stop_after_err_prefix_eq
          \\ simp [] \\ disch_then irule \\ metis_tac [])
    \\ qpat_x_assum `ffi_next.io_events ≼ st_end.io_events` mp_tac
    \\ simp [IS_PREFIX_APPEND] \\ strip_tac
    \\ `LENGTH st_end.io_events = LENGTH (ffi_next.io_events ++ l)` by simp []
    \\ fs [])
  \\ rename1 `ffi.ffi_state.inputs = h :: rest_inps`
  \\ `LENGTH h = n ∧ EVERY (λf. LENGTH f = n) rest_inps` by gvs []
  \\ `new_bs = 0w :: h ++ DROP (n + 1) bytes2 ∧ ffi'.ffi_state = ffi.ffi_state with inputs := rest_inps` by (
       qpat_x_assum `∀f fs. _` (qspecl_then [`h`, `rest_inps`] mp_tac) \\ simp [])
  \\ `TAKE n h = h` by metis_tac [listTheory.TAKE_LENGTH_ID]
  \\ `TAKE n (DROP 1 new_bs) = h` by simp [listTheory.TAKE_APPEND1]
  \\ `∃s_ex. noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s_ex ∧
             ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s_ex` by (
       qpat_assum `shim_ffi_contracts_ok n shim_ws`
         (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `s`, `bytes2`] o cj 4 o REWRITE_RULE [shim_ffi_contracts_ok_def])
       \\ impl_tac >- simp [] \\ strip_tac
       \\ qpat_x_assum `∀f. n + 1 ≤ _ ∧ LENGTH f = n ⇒ _` (qspec_then `h` mp_tac) \\ simp [] \\ strip_tac
       \\ qexists_tac `s'` \\ simp [noerr_ffi_P_def, listTheory.TAKE_APPEND1, listTheory.TAKE_LENGTH_ID_rwt])
  \\ `noerr_ffi_P n cb_end bm_end tail_bs 0 1 new_bs s s1 ∧
      ffi_return_ok_slot shim_ws cb_begin cb_end bm_end new_bs s s1` by (
       simp [Abbr `s1`, mk_real_ffi_if_slot_def]
       \\ IF_CASES_TAC >- (SELECT_ELIM_TAC \\ conj_tac >- metis_tac [] \\ simp [])
       \\ fs [] \\ metis_tac [])
  \\ `RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
        (h ++ (FLAT rest_inps ++ tail_bs), out_cur, s) (FLAT rest_inps ++ tail_bs, out_cur, s1)` by (
       qpat_x_assum `noerr_ffi_P _ _ _ _ _ _ _ _ _` mp_tac
       \\ simp [noerr_ffi_P_def, listTheory.TAKE_APPEND1, listTheory.TAKE_LENGTH_ID_rwt])
  \\ `EVERY ($~ o event_is_err n) ffi'.io_events` by (
       fs [event_is_err_def, listTheory.LENGTH_ZIP]
       \\ `LENGTH (0w :: h ++ DROP (n + 1) bytes2) = LENGTH bytes2` by simp []
       \\ Cases_on `bytes2` \\ fs [listTheory.ZIP])
  \\ qpat_x_assum `∀n rn sn shim_ws cb_begin cb_end bm_end B tail_bs ffi s. _`
       (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `tail_bs`,
                     `ffi'`, `s1`, `FLAT rest_inps ++ tail_bs`, `out_cur`, `ms_end`, `st_end`] mp_tac)
  \\ simp [LET_THM]
  \\ impl_tac >- gvs [ffi_return_ok_slot_def]
  \\ strip_tac
  \\ qexists_tac `inp_f` \\ qexists_tac `out_f` \\ qexists_tac `ms_f`
  \\ simp [] \\ fs [] \\ metis_tac [relationTheory.RTC_RTC]
QED

(* ---- 4. Universal Safety & Exactness over All OS Syscall Behaviors ---- *)

Definition mk_prefix_P_def:
  mk_prefix_P (posts:arm8_state list) (k:num) (idx:num) (bs:word8 list)
              (s:arm8_state) (s':arm8_state) ⇔
    k < LENGTH posts ∧ s' = EL k posts
End

Theorem frame_post_err_nrc_safety[local]:
  ∀ksteps n rn sn shim_ws cb_begin cb_end bm_end allow_err B P ffi_cur s_cur inp_cur out_cur inp_f out_f ms_f ec ck t ms_end st_end.
    let rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P)
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
      0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
      shim_common_words_ok shim_ws ∧
      slot_layout_ok cb_begin cb_end bm_end ∧
      arm8_ok (erase s_cur) ∧ sp_ok s_cur ∧ bits_of s_cur = B ∧
      shim_loaded_slot shim_ws cb_begin cb_end bm_end s_cur.MEM ∧
      ffi_cur.oracle = frame_ffi_oracle n rn sn ∧
      (∀j. FST (targetSem$evaluate rmc ffi_cur j s_cur) ≠ Error) ∧
      targetSem$evaluate rmc ffi_cur ck s_cur = (Halt t, ms_end, st_end) ∧
      stop_after_err n st_end.io_events ∧
      (∃e. MEM e ffi_cur.io_events ∧ event_is_err n e) ∧
      NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel)
                      (if allow_err then svc_write_rel else svc_write_noerr_rel))
          ksteps (inp_cur, out_cur, s_cur) (inp_f, out_f, ms_f) ∧
      svc_exit_group_rel ec ms_f ⇒
      out_f = out_cur ∧
      (ec = 0w ∨ ec = 1w) ∧
      (ec = 0w ⇒ t = Success ∧ st_end.io_events = ffi_cur.io_events)
Proof
  HO_MATCH_MP_TAC arithmeticTheory.COMPLETE_INDUCTION \\ gen_tac \\ strip_tac
  \\ rpt gen_tac \\ simp [LET_THM]
  \\ qabbrev_tac `rmc = real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                           (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P)
                           (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
  \\ strip_tac
  \\ drule pan_veneer_facts_slot \\ strip_tac
  \\ qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `B`, `P`, `ffi_cur`, `s_cur`]
       mp_tac frame_eval_step_cases
  \\ simp [LET_THM] \\ strip_tac
  >- (
    qpat_x_assum `s_cur.PC ∈ pan_prog_addresses_slot cb_end bm_end ∧ _ ⇒ _`
      (fn th => mp_tac th \\ impl_tac >- simp [] \\ strip_tac)
    \\ Cases_on `ksteps`
    >- (gvs [arithmeticTheory.NRC, svc_exit_group_rel_def, is_svc0_at_def])
    \\ qpat_x_assum `NRC _ (SUC _) _ _` mp_tac
    \\ simp [arithmeticTheory.NRC, pairTheory.EXISTS_PROD, whole_step_def]
    \\ strip_tac
    \\ Cases_on `ck` >- (qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
    \\ rename1 `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur = _`
    \\ `targetSem$evaluate rmc ffi_cur ck' (arm8$Next s_cur) = (Halt t, ms_end, st_end)` by fs []
    \\ `∀j. FST (targetSem$evaluate rmc ffi_cur j (arm8$Next s_cur)) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi_cur j s_cur) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ qpat_x_assum `∀m. m < SUC _ ⇒ _` (qspec_then `n'` mp_tac)
    \\ impl_tac >- decide_tac
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `allow_err`, `B`, `P`,
                                `ffi_cur`, `arm8$Next s_cur`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `ck'`, `t`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM] \\ impl_tac >- (simp [] \\ metis_tac []) \\ simp [])
  >- (
    qspecl_then [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`,
                 `if allow_err then svc_read_rel else svc_read_noerr_rel`,
                 `if allow_err then svc_write_rel else svc_write_noerr_rel`,
                 `ksteps`, `s_cur`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`]
      mp_tac cake_exit_universal_slot
    \\ impl_tac >- simp [] \\ strip_tac
    \\ Cases_on `ck` >- (qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
    \\ rename1 `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur = _`
    \\ qpat_x_assum `s_cur.PC = PAN_EXIT_VENEER ⇒ _` mp_tac
    \\ impl_tac >- simp []
    \\ disch_then (qspec_then `ck'` assume_tac)
    \\ Cases_on `s_cur.REG 0w = 0w` \\ fs [])
  >- (
    `aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w) ∧
     ∃bytes. read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
               (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes` by simp []
    \\ drule_all cake_install_det_slot \\ strip_tac
    \\ qabbrev_tac `s_post = mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q 0 (bytes, s_cur)`
    \\ `pan_inst_det_Q 0 bytes s_cur s_post ∧
        install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes s_cur s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_real_inst_if_sat
         \\ qexists_tac `s'` \\ simp [pan_inst_det_Q_def] \\ qexists_tac `k` \\ simp [])
    \\ qpat_x_assum `pan_inst_det_Q _ _ _ _` (strip_assume_tac o REWRITE_RULE [pan_inst_det_Q_def])
    \\ qpat_x_assum `det_run k s_cur s'` kall_tac
    \\ drule_all det_run_peel_nrc \\ strip_tac
    \\ Cases_on `ck` >- (qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
    \\ rename1 `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur = _`
    \\ `∀j. targetSem$evaluate rmc ffi_cur (SUC j) s_cur = targetSem$evaluate rmc ffi_cur j s_post` by (
         gen_tac
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_pan_inst_det_if, Abbr `s_post`]
         \\ `s_cur.PC ∉ pan_prog_addresses_slot cb_end bm_end` by metis_tac [] \\ simp [])
    \\ `targetSem$evaluate rmc ffi_cur ck' s_post = (Halt t, ms_end, st_end)` by fs []
    \\ `∀j. FST (targetSem$evaluate rmc ffi_cur j s_post) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc ffi_cur j s_cur) ≠ Error` (qspec_then `SUC j` mp_tac) \\ simp [])
    \\ qpat_x_assum `∀m'. m' < ksteps ⇒ _` (qspec_then `ksteps - m` mp_tac)
    \\ impl_tac >- decide_tac
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `allow_err`, `B`, `P`,
                                `ffi_cur`, `s_post`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `ck'`, `t`, `ms_end`, `st_end`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac >- (fs [install_return_ok_slot_def] \\ metis_tac [])
    \\ simp [])
  >- (
    Cases_on `ck` >- (qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
    \\ rename1 `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur = _`
    \\ `∃bytes bytes2.
          read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
            (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
          read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
            (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2` by metis_tac []
    \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac
         (SIMP_RULE (srw_ss()) [LET_THM] frame_ffi_call_send)
    \\ simp [] \\ strip_tac
    \\ `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur =
        targetSem$evaluate (real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + 1))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
          ffi' ck' (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P 0 (0, new_bs, s_cur))` by (
         CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [targetSemTheory.evaluate_def]))
         \\ simp [Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_mk_real_ffi_if])
    \\ `ffi'.io_events ≼ st_end.io_events` by (
         qspecl_then [`real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                        (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + 1))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`,
                      `ffi'`, `ck'`, `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P 0 (0, new_bs, s_cur)`]
           mp_tac targetPropsTheory.evaluate_io_events_mono
         \\ pop_assum (fn th => simp [SYM th]))
    \\ `ffi_cur.io_events ≼ st_end.io_events` by
         (irule listTheory.isPREFIX_TRANS \\ qexists_tac `ffi'.io_events` \\ fs [IS_PREFIX_APPEND])
    \\ `st_end.io_events = ffi_cur.io_events` by
         (qspecl_then [`n`, `ffi_cur.io_events`, `st_end.io_events`] mp_tac stop_after_err_prefix_eq
          \\ simp [] \\ disch_then irule \\ metis_tac [])
    \\ qpat_x_assum `ffi'.io_events ≼ st_end.io_events` mp_tac
    \\ simp [IS_PREFIX_APPEND] \\ strip_tac
    \\ `LENGTH st_end.io_events = LENGTH (ffi'.io_events ++ l)` by simp []
    \\ fs [])
  \\ Cases_on `ck` >- (qpat_x_assum `targetSem$evaluate _ _ 0 _ = _` mp_tac \\ simp [Once targetSemTheory.evaluate_def])
  \\ rename1 `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur = _`
  \\ `∃bytes bytes2.
        read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
        read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2` by metis_tac []
  \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
  \\ simp [] \\ strip_tac
  \\ `targetSem$evaluate rmc ffi_cur (SUC ck') s_cur =
      targetSem$evaluate (real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                 (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + 1))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
        ffi' ck' (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P 0 (1, new_bs, s_cur))` by (
       CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [targetSemTheory.evaluate_def]))
       \\ simp [Abbr `rmc`, real_mc_def, pan_mc_slot_def,
                arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                shift_mk_real_ffi_if])
  \\ `ffi'.io_events ≼ st_end.io_events` by (
       qspecl_then [`real_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                      (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + 1))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`,
                    `ffi'`, `ck'`, `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P 0 (1, new_bs, s_cur)`]
         mp_tac targetPropsTheory.evaluate_io_events_mono
       \\ pop_assum (fn th => simp [SYM th]))
  \\ `ffi_cur.io_events ≼ st_end.io_events` by
       (irule listTheory.isPREFIX_TRANS \\ qexists_tac `ffi'.io_events` \\ fs [IS_PREFIX_APPEND])
  \\ `st_end.io_events = ffi_cur.io_events` by
       (qspecl_then [`n`, `ffi_cur.io_events`, `st_end.io_events`] mp_tac stop_after_err_prefix_eq
        \\ simp [] \\ disch_then irule \\ metis_tac [])
  \\ qpat_x_assum `ffi'.io_events ≼ st_end.io_events` mp_tac
  \\ simp [IS_PREFIX_APPEND] \\ strip_tac
  \\ `LENGTH st_end.io_events = LENGTH (ffi'.io_events ++ l)` by simp []
  \\ fs []
QED

Theorem frame_pre_err_nrc_safety[local]:
  ∀ksteps n rn sn shim_ws dec enc (stepf:'st -> 'req -> 'st # 'resp) (init:'st)
     pan_code code data info smax oracle mc0
     allow_err ms0 inp r w inp_cur out_cur s_cur inp_f out_f ms_f ec posts sent_so_far step_cnt.
    let cb_begin = slot_cb_begin (LENGTH code) in
    let cb_end = slot_cb_end (LENGTH code) in
    let bm_end = slot_bm_buf_end (LENGTH data) in
    0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
    shim_common_words_ok shim_ws ∧
    shim_ffi_contracts_ok n shim_ws ∧
    pan_compiled_slot_ok sn rn pan_code code data info smax oracle mc0 ∧
    (∀mem (io0:frame_io).
       io0.outputs = [] ∧ EVERY (λf. LENGTH f = n) io0.inputs ⇒
       ∃evs.
         panSem$semantics_decls
           (pan_init_state mem (initial_ffi_state (frame_ffi_oracle n rn sn) io0))
           «main» pan_code = Terminate Success evs ∧
         stop_after_err n evs ∧
         sent_frames_of n sn evs =
           limit_frames io0.write_limit (SND (frame_run dec enc stepf init io0.inputs))) ∧
    pan_slot_loaded shim_ws code data ms0 ∧
    inp = FLAT (TAKE r (chunks_n n inp)) ++ inp_cur ∧
    r ≤ LENGTH (chunks_n n inp) ∧
    LENGTH sent_so_far = w ∧
    FLAT sent_so_far = out_cur ∧
    arm8_ok (erase s_cur) ∧ sp_ok s_cur ∧ bits_of s_cur = bits_of ms0 ∧
    shim_loaded_slot shim_ws cb_begin cb_end bm_end s_cur.MEM ∧
    (∀extra_in wlim_rem P.
       EVERY (λf. LENGTH f = n) extra_in ∧
       (∀j. j < LENGTH posts ⇒ ∀idx bs s s'. P j idx bs s s' ⇔ s' = EL j posts) ⇒
       let io = <| inputs := TAKE r (chunks_n n inp) ++ extra_in;
                   outputs := [];
                   write_limit := OPTION_MAP (λd. w + d) wlim_rem |> in
       let rmc0 = real_mc (bits_of ms0)
                    (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                       (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P)
                       (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
       let rmc_cur = real_mc (bits_of ms0)
                       (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                          (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                          (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
       ∃ffi_cur.
         ffi_cur.oracle = frame_ffi_oracle n rn sn ∧
         ffi_cur.ffi_state = <| inputs := extra_in; outputs := sent_so_far; write_limit := wlim_rem |> ∧
         sent_frames_of n sn ffi_cur.io_events = sent_so_far ∧
         (∀k. targetSem$evaluate rmc0 (initial_ffi_state (frame_ffi_oracle n rn sn) io) (step_cnt + k) (FUNPOW arm8$Next 43 ms0) =
              targetSem$evaluate rmc_cur ffi_cur k s_cur)) ∧
    NRC (whole_step (if allow_err then svc_read_rel else svc_read_noerr_rel)
                    (if allow_err then svc_write_rel else svc_write_noerr_rel))
        ksteps (inp_cur, out_cur, s_cur) (inp_f, out_f, ms_f) ∧
    svc_exit_group_rel ec ms_f ⇒
    (ec = 0w ∨ ec = 1w) ∧
    out_f ≼ FLAT (SND (frame_run dec enc stepf init (chunks_n n inp))) ∧
    (¬allow_err ∧ ec = 0w ⇒ out_f = FLAT (SND (frame_run dec enc stepf init (chunks_n n inp))))
Proof
  HO_MATCH_MP_TAC arithmeticTheory.COMPLETE_INDUCTION \\ gen_tac \\ strip_tac
  \\ rpt gen_tac \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `cb_begin = slot_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = slot_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = slot_bm_buf_end (LENGTH data)`
  \\ `slot_layout_ok cb_begin cb_end bm_end` by (
       qpat_x_assum `pan_slot_loaded _ _ _ _` mp_tac
       \\ simp [pan_slot_loaded_def, LET_THM] \\ strip_tac
       \\ qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac slot_params_props
       \\ simp [LET_THM])
  \\ drule pan_veneer_facts_slot \\ strip_tac
  \\ qabbrev_tac `P0 = mk_prefix_P posts`
  \\ `∀j. j < LENGTH posts ⇒ ∀idx bs s s'. P0 j idx bs s s' ⇔ s' = EL j posts` by
       simp [Abbr `P0`, mk_prefix_P_def]
  (* Helper: compile_exact for ANY io with outputs = [] and valid lengths *)
  \\ `∀(io_c:frame_io) P_c.
        io_c.outputs = [] ∧ EVERY (λf. LENGTH f = n) io_c.inputs ⇒
        let rmc_c = real_mc (bits_of ms0)
                      (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                         (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P_c)
                         (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
        ∃evs.
          stop_after_err n evs ∧
          sent_frames_of n sn evs =
            limit_frames io_c.write_limit (SND (frame_run dec enc stepf init io_c.inputs)) ∧
          (∀j. FST (targetSem$evaluate rmc_c (initial_ffi_state (frame_ffi_oracle n rn sn) io_c) j (FUNPOW arm8$Next 43 ms0)) ≠ Error) ∧
          (∃ck ms_end st_end.
             targetSem$evaluate rmc_c (initial_ffi_state (frame_ffi_oracle n rn sn) io_c) ck (FUNPOW arm8$Next 43 ms0) =
               (Halt Success, ms_end, st_end) ∧
             st_end.io_events = evs) ∧
          (∀ck t ms_end st_end.
             targetSem$evaluate rmc_c (initial_ffi_state (frame_ffi_oracle n rn sn) io_c) ck (FUNPOW arm8$Next 43 ms0) =
               (Halt t, ms_end, st_end) ⇒
             t = Success ∧ st_end.io_events = evs)` by (
       rpt strip_tac \\ simp [LET_THM]
       \\ qpat_assum `∀mem io0. _` (qspecl_then [`(FUNPOW arm8$Next 43 ms0).MEM`, `io_c`] mp_tac)
       \\ impl_tac >- simp [] \\ strip_tac
       \\ qspecl_then [`shim_ws`, `sn`, `rn`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                       `ms0`, `initial_ffi_state (frame_ffi_oracle n rn sn) io_c`,
                       `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P_c`,
                       `(mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)`, `evs`] mp_tac pan_compile_exact_slot
       \\ impl_tac >- (fs [pan_compiled_slot_ok_def, mk_real_ffi_inst_if_slot_ok])
       \\ simp [LET_THM] \\ strip_tac
       \\ qexists_tac `evs` \\ simp [] \\ metis_tac [])
  \\ `∃ffi0.
        let io0 = <| inputs := chunks_n n inp; outputs := []; write_limit := NONE |> in
        let rmc0 = real_mc (bits_of ms0)
                     (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                        (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P0)
                        (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
        let rmc_c = real_mc (bits_of ms0)
                      (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                         (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P0 (k + LENGTH posts)))
                         (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)) in
        ffi0.oracle = frame_ffi_oracle n rn sn ∧
        ffi0.ffi_state = <| inputs := chunks_n n inp_cur; outputs := sent_so_far; write_limit := NONE |> ∧
        sent_frames_of n sn ffi0.io_events = sent_so_far ∧
        (∀k. targetSem$evaluate rmc0 (initial_ffi_state (frame_ffi_oracle n rn sn) io0) (step_cnt + k) (FUNPOW arm8$Next 43 ms0) =
             targetSem$evaluate rmc_c ffi0 k s_cur) ∧
        (∀j. FST (targetSem$evaluate rmc_c ffi0 j s_cur) ≠ Error)` by (
       drule_all chunks_n_drop_eq \\ strip_tac
       \\ qpat_x_assum `chunks_n n inp = _` (assume_tac o SYM)
       \\ qpat_assum `∀extra_in wlim_rem P. _`
            (qspecl_then [`chunks_n n inp_cur`, `NONE`, `P0`] mp_tac)
       \\ impl_tac >- simp [chunks_n_every_len]
       \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
       \\ qexists_tac `ffi_cur` \\ gvs [LET_THM]
       \\ qpat_assum `∀io_c P_c. _`
            (qspecl_then [`<| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>`, `P0`] mp_tac)
       \\ impl_tac >- simp [chunks_n_every_len]
       \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
       \\ gen_tac
       \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j _) ≠ Error` (qspec_then `j + step_cnt` mp_tac) \\ simp [])
  \\ pop_assum (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
  \\ qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `bits_of ms0`,
                  `λk. P0 (k + LENGTH posts)`, `ffi0`, `s_cur`]
       mp_tac frame_eval_step_cases
  \\ simp [LET_THM] \\ strip_tac
  >- (
    (* Case 1: Normal instruction *)
    first_x_assum drule \\ strip_tac
    \\ Cases_on `ksteps`
    >- (gvs [arithmeticTheory.NRC, svc_exit_group_rel_def, is_svc0_at_def])
    \\ qpat_x_assum `NRC _ (SUC _) _ _` mp_tac
    \\ simp [arithmeticTheory.NRC, pairTheory.EXISTS_PROD, whole_step_def]
    \\ strip_tac
    \\ qpat_x_assum `∀m. m < SUC _ ⇒ _` (qspec_then `n'` mp_tac)
    \\ impl_tac >- decide_tac
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `allow_err`, `ms0`, `inp`, `r`, `w`, `inp_cur`, `out_cur`,
                                `arm8$Next s_cur`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `posts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac
    >- (
      simp [] \\ rpt gen_tac \\ strip_tac
      \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`extra_in`, `wlim_rem`, `P`] mp_tac)
      \\ impl_tac >- simp []
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
      \\ qexists_tac `ffi_cur` \\ simp []
      \\ qpat_assum `∀io_c P_c. _`
           (qspecl_then [`<| inputs := TAKE r (chunks_n n inp) ++ extra_in; outputs := [];
                             write_limit := OPTION_MAP (λd. w + d) wlim_rem |>`, `P`] mp_tac)
      \\ impl_tac >- (simp [rich_listTheory.EVERY_TAKE, chunks_n_every_len])
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
      \\ `∀j. FST (targetSem$evaluate (real_mc (bits_of ms0)
                      (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                         (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                         (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
                    ffi_cur j s_cur) ≠ Error` by
           (gen_tac \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j (FUNPOW _ _ _)) ≠ Error` (qspec_then `j + step_cnt` mp_tac) \\ simp [])
      \\ qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `bits_of ms0`,
                      `λk. P (k + LENGTH posts)`, `ffi_cur`, `s_cur`]
           mp_tac frame_eval_step_cases
      \\ `s_cur.PC ≠ PAN_EXIT_VENEER ∧ s_cur.PC ≠ PAN_INSTALL_VENEER ∧
          s_cur.PC ≠ PAN_FFISEND_VENEER ∧ s_cur.PC ≠ PAN_FFIRECV_VENEER` by metis_tac []
      \\ simp [LET_THM] \\ strip_tac
      \\ gen_tac
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  >- (
    (* Case 2: Exit veneer *)
    qspecl_then [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`,
                 `if allow_err then svc_read_rel else svc_read_noerr_rel`,
                 `if allow_err then svc_write_rel else svc_write_noerr_rel`,
                 `ksteps`, `s_cur`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`]
      mp_tac cake_exit_universal_slot
    \\ impl_tac >- simp [] \\ strip_tac
    \\ qpat_assum `∀io_c P_c. _`
         (qspecl_then [`<| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>`, `P0`] mp_tac)
    \\ impl_tac >- simp [chunks_n_every_len]
    \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
    \\ `targetSem$evaluate (real_mc (bits_of ms0) (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P0) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
          (initial_ffi_state (frame_ffi_oracle n rn sn) <| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>)
          (step_cnt + 1) (FUNPOW arm8$Next 43 ms0) =
        (if s_cur.REG 0w = 0w then Halt Success else Halt Resource_limit_hit, s_cur, ffi0)` by
         (qpat_x_assum `s_cur.PC = PAN_EXIT_VENEER ⇒ _` mp_tac
          \\ impl_tac >- simp []
          \\ disch_then (qspec_then `0` assume_tac)
          \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = _` (qspec_then `SUC 0` mp_tac)
          \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ qpat_x_assum `∀ck t ms_end st_end. _`
         (qspecl_then [`step_cnt + 1`,
                       `if s_cur.REG 0w = 0w then Success else Resource_limit_hit`,
                       `s_cur`, `ffi0`] mp_tac)
    \\ simp [limit_frames_def]
    \\ (Cases_on `s_cur.REG 0w = 0w` \\ simp [])
    \\ strip_tac \\ rveq \\ simp [limit_frames_def])
  >- (
    (* Case 3: Install veneer — overlap-safe guarded copy *)
    `aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w) ∧
     ∃bytes. read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
               (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes` by simp []
    \\ drule_all cake_install_det_slot \\ strip_tac
    \\ qabbrev_tac `s_post = mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q 0 (bytes, s_cur)`
    \\ `pan_inst_det_Q 0 bytes s_cur s_post ∧
        install_return_ok_slot shim_ws cb_begin cb_end bm_end bytes s_cur s_post` by (
         simp [Abbr `s_post`] \\ MATCH_MP_TAC mk_real_inst_if_sat
         \\ qexists_tac `s'` \\ simp [pan_inst_det_Q_def] \\ qexists_tac `k` \\ simp [])
    \\ qpat_x_assum `pan_inst_det_Q _ _ _ _` (strip_assume_tac o REWRITE_RULE [pan_inst_det_Q_def])
    \\ qpat_x_assum `det_run k s_cur s'` kall_tac
    \\ drule_all det_run_peel_nrc \\ strip_tac
    \\ qpat_x_assum `∀m'. m' < ksteps ⇒ _` (qspec_then `ksteps - m` mp_tac)
    \\ impl_tac >- decide_tac
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `allow_err`, `ms0`, `inp`, `r`, `w`, `inp_cur`, `out_cur`,
                                `s_post`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `posts`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [install_return_ok_slot_def] >- fs [install_return_ok_slot_def]
      >- fs [install_return_ok_slot_def] >- fs [install_return_ok_slot_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`extra_in`, `wlim_rem`, `P`] mp_tac)
      \\ impl_tac >- simp []
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
      \\ qexists_tac `ffi_cur` \\ simp []
      \\ `∀k1. targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi_cur (SUC k1) s_cur =
              targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)))
                   (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi_cur k1 s_post` by (
           qx_gen_tac `k1`
           \\ simp [Once targetSemTheory.evaluate_def, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_pan_inst_det_if, Abbr `s_post`]
           \\ `s_cur.PC ∉ pan_prog_addresses_slot cb_end bm_end` by metis_tac [] \\ simp [])
      \\ qx_gen_tac `k1`
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k1` mp_tac)
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  >- (
    (* Case 4: send veneer *)
    `∃bytes bytes2.
       read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
       read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
         (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2 ∧
       aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w)` by simp []
    \\ imp_res_tac read_bytearray_mem_eq
    \\ qpat_assum `shim_ffi_contracts_ok n shim_ws`
         (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `allow_err`,
                            `if allow_err then svc_read_rel else svc_read_noerr_rel`,
                            `ksteps`, `s_cur`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`, `bytes2`]
                 o cj 1 o REWRITE_RULE [shim_ffi_contracts_ok_def])
    \\ impl_tac >- simp [] \\ strip_tac
    \\ Cases_on `w2n (s_cur.REG 3w) < n + 1`
    >- (
      first_x_assum drule \\ strip_tac
      \\ qpat_x_assum `∀m. m < ksteps ⇒ _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
      \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                  `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                  `allow_err`, `ms0`, `inp`, `r`, `w`, `inp_cur`, `out_cur`,
                                  `s'`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                  `posts ++ [s']`, `sent_so_far`, `step_cnt + 1`] mp_tac)
      \\ simp [LET_THM]
      \\ impl_tac
      >- (
        simp [] \\ rpt conj_tac >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
        >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
        \\ rpt gen_tac \\ strip_tac
        \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`extra_in`, `wlim_rem`, `P`] mp_tac)
        \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1])
        \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
        \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac
             (SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM] frame_ffi_call_send)
        \\ simp [] \\ strip_tac
        \\ qexists_tac `ffi'` \\ simp []
        \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (0, bytes2, s_cur) = s'` by (
             irule mk_real_ffi_if_select \\ simp []
             \\ qpat_x_assum `∀j. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
             \\ simp [rich_listTheory.EL_LENGTH_APPEND])
        \\ `∀k. targetSem$evaluate (real_mc (bits_of ms0)
                  (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                     (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
                ffi_cur (SUC k) s_cur =
                targetSem$evaluate (real_mc (bits_of ms0)
                  (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                     (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
                ffi' k s'` by (
             gen_tac
             \\ simp [Once targetSemTheory.evaluate_def, real_mc_def, pan_mc_slot_def,
                      arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                      targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                      targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                      shift_mk_real_ffi_if]
             \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                  (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
             \\ fs [])
        \\ gen_tac
        \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
        \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
      \\ simp [])
    \\ `n + 1 ≤ w2n (s_cur.REG 3w)` by decide_tac
    \\ first_x_assum drule \\ strip_tac
    >- (
      qabbrev_tac `frame = TAKE n (DROP 1 bytes2)`
      \\ qpat_x_assum `∀m. m < ksteps ⇒ _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
      \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                  `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                  `allow_err`, `ms0`, `inp`, `r`, `w + 1`, `inp_cur`,
                                  `out_cur ++ frame`, `s'`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                  `posts ++ [s']`, `sent_so_far ++ [frame]`, `step_cnt + 1`] mp_tac)
      \\ simp [LET_THM]
      \\ impl_tac
      >- (
        simp [listTheory.FLAT_APPEND] \\ rpt conj_tac >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
        >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
        \\ rpt gen_tac \\ strip_tac
        \\ qabbrev_tac `wlim_prev = OPTION_MAP SUC wlim_rem`
        \\ `OPTION_MAP (λd. d + w) wlim_prev = OPTION_MAP (λd. d + (w + 1)) wlim_rem` by
             (Cases_on `wlim_rem` \\ simp [Abbr `wlim_prev`, arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
        \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`extra_in`, `wlim_prev`, `P`] mp_tac)
        \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1])
        \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
        \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac
             (SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM] frame_ffi_call_send)
        \\ simp [] \\ strip_tac
        \\ `new_bs = 0w :: DROP 1 bytes2 ∧
            ffi'.ffi_state = <| inputs := extra_in; outputs := sent_so_far ++ [frame];
                                write_limit := wlim_rem |>` by (
             Cases_on `wlim_rem` \\ fs [Abbr `wlim_prev`, Abbr `frame`, frame_io_component_equality])
        \\ qexists_tac `ffi'` \\ simp [Abbr `frame`]
        \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (0, 0w :: DROP 1 bytes2, s_cur) = s'` by (
             irule mk_real_ffi_if_select \\ simp []
             \\ qpat_x_assum `∀j. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
             \\ simp [rich_listTheory.EL_LENGTH_APPEND])
        \\ `∀k. targetSem$evaluate (real_mc (bits_of ms0)
                  (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                     (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
                ffi_cur (SUC k) s_cur =
                targetSem$evaluate (real_mc (bits_of ms0)
                  (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                     (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
                ffi' k s'` by (
             gen_tac
             \\ simp [Once targetSemTheory.evaluate_def, real_mc_def, pan_mc_slot_def,
                      arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                      targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                      targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                      shift_mk_real_ffi_if]
             \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                  (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
             \\ fs [])
        \\ gen_tac
        \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
        \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
      \\ simp [])
    \\ (* Subcase 4c: partial/error write *)
       qabbrev_tac `frame = TAKE n (DROP 1 bytes2)`
    \\ qabbrev_tac `P1 = mk_prefix_P (posts ++ [s'])`
    \\ drule_all chunks_n_drop_eq \\ strip_tac
    \\ qpat_x_assum `chunks_n n inp = _` (assume_tac o SYM)
    \\ qpat_assum `∀extra_in wlim_rem P. _`
         (qspecl_then [`chunks_n n inp_cur`, `SOME 0`, `P1`] mp_tac)
    \\ impl_tac >- (simp [chunks_n_every_len] \\ rpt strip_tac \\ simp [Abbr `P1`, mk_prefix_P_def, rich_listTheory.EL_APPEND1])
    \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
    \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac
         (SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM] frame_ffi_call_send)
    \\ simp [] \\ strip_tac
    \\ `sent_frames_of n sn ffi'.io_events = sent_so_far ++ [frame]` by simp [Abbr `frame`]
    \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + LENGTH posts)) 0 (0, 1w :: DROP 1 bytes2, s_cur) = s'` by (
         irule mk_real_ffi_if_select \\ simp [Abbr `P1`, mk_prefix_P_def, rich_listTheory.EL_LENGTH_APPEND])
    \\ qabbrev_tac `io_err = <| inputs := chunks_n n inp; outputs := []; write_limit := SOME w |>`
    \\ qabbrev_tac `rmc1 = real_mc (bits_of ms0) (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P1) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
    \\ qabbrev_tac `rmc_post = real_mc (bits_of ms0)
                     (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
    \\ `∀k. targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) io_err) (step_cnt + 1 + k) (FUNPOW arm8$Next 43 ms0) =
            targetSem$evaluate rmc_post ffi' k s'` by (
         gen_tac
         \\ `targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) io_err) (step_cnt + 1 + k) (FUNPOW arm8$Next 43 ms0) =
             targetSem$evaluate (real_mc (bits_of ms0)
               (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
               ffi_cur (SUC k) s_cur` by (
              qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
              \\ simp [Abbr `io_err`, Abbr `rmc1`, arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
         \\ pop_assum SUBST1_TAC
         \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc_post`, real_mc_def, pan_mc_slot_def,
                  arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                  targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                  targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                  shift_mk_real_ffi_if]
         \\ `(λk. P1 (k + 1 + LENGTH posts)) = (λk. P1 (k + (LENGTH posts + 1)))` by
              (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
         \\ simp [])
    \\ qpat_assum `∀io_c P_c. _`
         (qspecl_then [`<| inputs := chunks_n n inp; outputs := []; write_limit := SOME w |>`, `P1`] mp_tac)
    \\ impl_tac >- simp [chunks_n_every_len]
    \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM])
    \\ `targetSem$evaluate rmc_post ffi' ck s' = (Halt Success, ms_end, st_end)` by (
         `targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) <|inputs := chunks_n n inp; outputs := []; write_limit := SOME w|>)
            (step_cnt + 1 + ck) (FUNPOW arm8$Next 43 ms0) = (Halt Success, ms_end, st_end)` by (
              `step_cnt + 1 + ck = ck + (step_cnt + 1)` by decide_tac \\ pop_assum SUBST1_TAC
              \\ irule targetPropsTheory.evaluate_add_clock \\ simp [Abbr `rmc1`])
         \\ pop_assum mp_tac
         \\ qpat_assum `∀k. targetSem$evaluate rmc1 _ _ _ = _` (qspec_then `ck` mp_tac)
         \\ simp [Abbr `io_err`])
    \\ `∀j. FST (targetSem$evaluate rmc_post ffi' j s') ≠ Error` by (
         gen_tac
         \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j (FUNPOW _ _ _)) ≠ Error` (qspec_then `step_cnt + 1 + j` mp_tac)
         \\ qpat_assum `∀k. targetSem$evaluate rmc1 _ _ _ = _` (qspec_then `j` mp_tac)
         \\ simp [Abbr `rmc1`, Abbr `io_err`])
    \\ qspecl_then [`k'`, `n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `allow_err`, `bits_of ms0`,
                    `λk. P1 (k + (LENGTH posts + 1))`, `ffi'`, `s'`, `inp_cur`, `out_cur ++ chunk`,
                    `inp_f`, `out_f`, `ms_f`, `ec`, `ck`, `Success`, `ms_end`, `st_end`]
         mp_tac frame_post_err_nrc_safety
    \\ simp [LET_THM]
    \\ (impl_tac >- (
         qpat_x_assum `ffi_return_ok_slot shim_ws cb_begin cb_end bm_end _ _ _`
           (strip_assume_tac o REWRITE_RULE [ffi_return_ok_slot_def])
         \\ qpat_x_assum `event_is_err n _` mp_tac
         \\ qpat_x_assum `NRC _ k' _ _` mp_tac
         \\ qpat_assum `targetSem$evaluate rmc_post _ _ _ = _` mp_tac
         \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc_post _ _ _) ≠ Error` mp_tac
         \\ simp [Abbr `rmc_post`, boolTheory.RIGHT_AND_OVER_OR, boolTheory.EXISTS_OR_THM]))
    \\ disch_then (EVERY o map assume_tac o CONJUNCTS)
    \\ simp []
    \\ `ffi'.io_events ≼ st_end.io_events` by (
         qspecl_then [`rmc_post`, `ffi'`, `ck`, `s'`] mp_tac targetPropsTheory.evaluate_io_events_mono
         \\ simp [])
    \\ `sent_so_far ++ [frame] ≼ SND (frame_run dec enc stepf init (chunks_n n inp))` by (
         `sent_frames_of n sn ffi'.io_events ≼ sent_frames_of n sn st_end.io_events` by simp [sent_frames_of_prefix]
         \\ `limit_frames (SOME w) (SND (frame_run dec enc stepf init (chunks_n n inp))) ≼
             SND (frame_run dec enc stepf init (chunks_n n inp))` by simp [limit_frames_prefix]
         \\ irule listTheory.isPREFIX_TRANS
         \\ qexists_tac `limit_frames (SOME w) (SND (frame_run dec enc stepf init (chunks_n n inp)))`
         \\ simp []
         \\ qpat_x_assum `sent_frames_of n sn ffi'.io_events ≼ _` mp_tac \\ simp [Abbr `frame`])
    \\ `out_cur ++ chunk ≼ FLAT (sent_so_far ++ [frame])` by
         (qpat_x_assum `FLAT sent_so_far = out_cur` (SUBST1_TAC o SYM) \\ simp [FLAT_snoc_prefix])
    \\ `FLAT (sent_so_far ++ [frame]) ≼ FLAT (SND (frame_run dec enc stepf init (chunks_n n inp)))` by
         simp [FLAT_prefix]
    \\ irule listTheory.isPREFIX_TRANS
    \\ qexists_tac `FLAT (sent_so_far ++ [frame])` \\ simp [])
  \\ (* Case 5: recv veneer *)
     `∃bytes bytes2.
        read_bytearray (s_cur.REG 0w) (w2n (s_cur.REG 1w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes ∧
        read_bytearray (s_cur.REG 2w) (w2n (s_cur.REG 3w))
          (λa. if a ∈ pan_prog_addresses_slot cb_end bm_end then SOME (s_cur.MEM a) else NONE) = SOME bytes2 ∧
        aligned 2 (s_cur.REG 30w) ∧ untagged (s_cur.REG 30w)` by simp []
  \\ imp_res_tac read_bytearray_mem_eq
  \\ qpat_assum `shim_ffi_contracts_ok n shim_ws`
       (mp_tac o Q.SPECL [`cb_begin`, `cb_end`, `bm_end`, `allow_err`,
                          `if allow_err then svc_write_rel else svc_write_noerr_rel`,
                          `ksteps`, `s_cur`, `inp_cur`, `out_cur`, `inp_f`, `out_f`, `ms_f`, `ec`, `bytes2`]
               o cj 3 o REWRITE_RULE [shim_ffi_contracts_ok_def])
  \\ impl_tac >- simp [] \\ strip_tac
  \\ Cases_on `w2n (s_cur.REG 3w) < n + 1`
  >- (
    first_x_assum drule \\ strip_tac
    \\ qpat_x_assum `∀m. m < ksteps ⇒ _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `allow_err`, `ms0`, `inp`, `r`, `w`, `inp_cur`, `out_cur`,
                                `s'`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `posts ++ [s']`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
      >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`extra_in`, `wlim_rem`, `P`] mp_tac)
      \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1])
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
      \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
      \\ simp [] \\ strip_tac
      \\ qexists_tac `ffi'` \\ simp []
      \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (1, bytes2, s_cur) = s'` by (
           irule mk_real_ffi_if_select \\ simp []
           \\ qpat_x_assum `∀j. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
           \\ simp [rich_listTheory.EL_LENGTH_APPEND])
      \\ `∀k. targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi_cur (SUC k) s_cur =
              targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi' k s'` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_real_ffi_if]
           \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
           \\ fs [])
      \\ gen_tac
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  \\ `n + 1 ≤ w2n (s_cur.REG 3w)` by decide_tac
  \\ first_x_assum drule
  \\ disch_then (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN (EVERY o map assume_tac o CONJUNCTS)))
  >- (
    (* Subcase 5b: read full n-byte frame *)
    drule_all chunks_n_take_step \\ strip_tac
    \\ qpat_x_assum `∀m. m < ksteps ⇒ _` (qspec_then `k'` mp_tac) \\ impl_tac >- simp []
    \\ disch_then (qspecl_then [`n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                                `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                                `allow_err`, `ms0`, `inp`, `r + 1`, `w`, `inp_after`, `out_cur`,
                                `s'`, `inp_f`, `out_f`, `ms_f`, `ec`,
                                `posts ++ [s']`, `sent_so_far`, `step_cnt + 1`] mp_tac)
    \\ simp [LET_THM]
    \\ impl_tac
    >- (
      simp [] \\ rpt conj_tac >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
      >- fs [ffi_return_ok_slot_def] >- fs [ffi_return_ok_slot_def]
      \\ rpt gen_tac \\ strip_tac
      \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`frame :: extra_in`, `wlim_rem`, `P`] mp_tac)
      \\ impl_tac >- (simp [] \\ rpt strip_tac \\ first_x_assum (qspec_then `j` mp_tac) \\ simp [rich_listTheory.EL_APPEND1])
      \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
      \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
      \\ simp [] \\ strip_tac
      \\ `ffi'.ffi_state = <| inputs := extra_in; outputs := sent_so_far; write_limit := wlim_rem |>` by
           simp [frame_io_component_equality]
      \\ qexists_tac `ffi'` \\ simp []
      \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts)) 0 (1, 0w :: frame ++ DROP (n + 1) bytes2, s_cur) = s'` by (
           irule mk_real_ffi_if_select \\ simp []
           \\ qpat_x_assum `∀j. j < LENGTH posts + 1 ⇒ _` (qspec_then `LENGTH posts` mp_tac)
           \\ simp [rich_listTheory.EL_LENGTH_APPEND])
      \\ `∀k. targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi_cur (SUC k) s_cur =
              targetSem$evaluate (real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn]
                   (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
              ffi' k s'` by (
           gen_tac
           \\ simp [Once targetSemTheory.evaluate_def, real_mc_def, pan_mc_slot_def,
                    arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                    targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                    targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                    shift_mk_real_ffi_if]
           \\ `(λk. P (k + 1 + LENGTH posts)) = (λk. P (k + (LENGTH posts + 1)))` by
                (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
           \\ fs [])
      \\ gen_tac
      \\ `TAKE r (chunks_n n inp) ++ [frame] ++ extra_in = TAKE r (chunks_n n inp) ++ frame :: extra_in` by
           REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]
      \\ qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
      \\ simp [arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
    \\ simp [])
  \\ (* Subcase 5c: EOF / truncated <n B / read error *)
     qabbrev_tac `P1 = mk_prefix_P (posts ++ [s'])`
  \\ qpat_assum `∀extra_in wlim_rem P. _` (qspecl_then [`[]`, `NONE`, `P1`] mp_tac)
  \\ impl_tac >- (simp [] \\ rpt strip_tac \\ simp [Abbr `P1`, mk_prefix_P_def, rich_listTheory.EL_APPEND1])
  \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss() ++ numSimps.ARITH_ss) [LET_THM])
  \\ qspecl_then [`n`, `rn`, `sn`, `ffi_cur`, `bytes`, `bytes2`] mp_tac frame_ffi_call_recv
  \\ simp [] \\ strip_tac
  \\ `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + LENGTH posts)) 0 (1, 1w :: DROP 1 bytes2, s_cur) = s'` by (
       irule mk_real_ffi_if_select \\ simp [Abbr `P1`, mk_prefix_P_def, rich_listTheory.EL_LENGTH_APPEND])
  \\ qabbrev_tac `io_eof = <| inputs := TAKE r (chunks_n n inp); outputs := []; write_limit := NONE |>`
  \\ qabbrev_tac `rmc1 = real_mc (bits_of ms0) (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end P1) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
  \\ qabbrev_tac `rmc_post = real_mc (bits_of ms0)
                   (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + (LENGTH posts + 1)))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q))`
  \\ `∀k. targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) io_eof) (step_cnt + 1 + k) (FUNPOW arm8$Next 43 ms0) =
          targetSem$evaluate rmc_post ffi' k s'` by (
       gen_tac
       \\ `targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) io_eof) (step_cnt + 1 + k) (FUNPOW arm8$Next 43 ms0) =
           targetSem$evaluate (real_mc (bits_of ms0)
             (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] (mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (λk. P1 (k + LENGTH posts))) (mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)))
             ffi_cur (SUC k) s_cur` by (
            qpat_x_assum `∀k. targetSem$evaluate _ _ _ (FUNPOW _ _ _) = targetSem$evaluate _ ffi_cur _ _` (qspec_then `SUC k` mp_tac)
            \\ simp [Abbr `io_eof`, Abbr `rmc1`, arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES])
       \\ pop_assum SUBST1_TAC
       \\ simp [Once targetSemTheory.evaluate_def, Abbr `rmc_post`, real_mc_def, pan_mc_slot_def,
                arm8_target_real_def, arm8_targetTheory.arm8_target_def,
                targetSemTheory.apply_oracle_def, miscTheory.find_index_def,
                targetSemTheory.read_ffi_bytearrays_def, targetSemTheory.read_ffi_bytearray_def,
                shift_mk_real_ffi_if]
       \\ `(λk. P1 (k + 1 + LENGTH posts)) = (λk. P1 (k + (LENGTH posts + 1)))` by
            (simp [FUN_EQ_THM] \\ gen_tac \\ AP_TERM_TAC \\ decide_tac)
       \\ simp [])
  \\ qpat_assum `∀io_c P_c. _`
       (qspecl_then [`<| inputs := TAKE r (chunks_n n inp); outputs := []; write_limit := NONE |>`, `P1`] mp_tac)
  \\ impl_tac >- simp [rich_listTheory.EVERY_TAKE, chunks_n_every_len]
  \\ disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [LET_THM, limit_frames_def])
  \\ `targetSem$evaluate rmc_post ffi' ck s' = (Halt Success, ms_end, st_end)` by (
       `targetSem$evaluate rmc1 (initial_ffi_state (frame_ffi_oracle n rn sn) <|inputs := TAKE r (chunks_n n inp); outputs := []; write_limit := NONE|>)
          (step_cnt + 1 + ck) (FUNPOW arm8$Next 43 ms0) = (Halt Success, ms_end, st_end)` by (
            `step_cnt + 1 + ck = ck + (step_cnt + 1)` by decide_tac \\ pop_assum SUBST1_TAC
            \\ irule targetPropsTheory.evaluate_add_clock \\ simp [Abbr `rmc1`])
       \\ pop_assum mp_tac
       \\ qpat_assum `∀k. targetSem$evaluate rmc1 _ _ _ = _` (qspec_then `ck` mp_tac)
       \\ simp [Abbr `io_eof`])
  \\ `∀j. FST (targetSem$evaluate rmc_post ffi' j s') ≠ Error` by (
       gen_tac
       \\ qpat_x_assum `∀j. FST (targetSem$evaluate _ _ j (FUNPOW _ _ _)) ≠ Error` (qspec_then `step_cnt + 1 + j` mp_tac)
       \\ qpat_assum `∀k. targetSem$evaluate rmc1 _ _ _ = _` (qspec_then `j` mp_tac)
       \\ simp [Abbr `rmc1`, Abbr `io_eof`])
  \\ qspecl_then [`k'`, `n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `allow_err`, `bits_of ms0`,
                  `λk. P1 (k + (LENGTH posts + 1))`, `ffi'`, `s'`, `inp_after`, `out_cur`,
                  `inp_f`, `out_f`, `ms_f`, `ec`, `ck`, `Success`, `ms_end`, `st_end`]
       mp_tac frame_post_err_nrc_safety
  \\ simp [LET_THM]
  \\ (impl_tac >- (
       qpat_x_assum `ffi_return_ok_slot shim_ws cb_begin cb_end bm_end _ _ _`
         (strip_assume_tac o REWRITE_RULE [ffi_return_ok_slot_def])
       \\ qpat_x_assum `event_is_err n _` mp_tac
       \\ qpat_x_assum `NRC _ k' _ _` mp_tac
       \\ qpat_assum `targetSem$evaluate rmc_post _ _ _ = _` mp_tac
       \\ qpat_x_assum `∀j. FST (targetSem$evaluate rmc_post _ _ _) ≠ Error` mp_tac
       \\ simp [Abbr `rmc_post`, boolTheory.RIGHT_AND_OVER_OR, boolTheory.EXISTS_OR_THM]))
  \\ disch_then (EVERY o map assume_tac o CONJUNCTS)
  \\ simp []
  \\ `ffi'.io_events ≼ st_end.io_events` by (
       qspecl_then [`rmc_post`, `ffi'`, `ck`, `s'`] mp_tac targetPropsTheory.evaluate_io_events_mono
       \\ simp [])
  \\ `out_cur ≼ FLAT (SND (frame_run dec enc stepf init (chunks_n n inp)))` by (
       `sent_so_far ≼ SND (frame_run dec enc stepf init (TAKE r (chunks_n n inp)))` by (
         `sent_frames_of n sn ffi'.io_events ≼ sent_frames_of n sn st_end.io_events` by simp [sent_frames_of_prefix]
         \\ qpat_x_assum `sent_frames_of n sn ffi'.io_events ≼ _` mp_tac \\ simp [])
       \\ `SND (frame_run dec enc stepf init (TAKE r (chunks_n n inp))) ≼
           SND (frame_run dec enc stepf init (chunks_n n inp))` by
            (irule frame_run_take_prefix)
       \\ `sent_so_far ≼ SND (frame_run dec enc stepf init (chunks_n n inp))` by
            (irule listTheory.isPREFIX_TRANS
             \\ qexists_tac `SND (frame_run dec enc stepf init (TAKE r (chunks_n n inp)))` \\ simp [])
       \\ qpat_x_assum `FLAT sent_so_far = out_cur` (SUBST1_TAC o SYM)
       \\ simp [FLAT_prefix])
  \\ simp []
  \\ rpt strip_tac
  \\ `LENGTH inp_cur < n` by (qpat_x_assum `allow_err ∨ _` mp_tac \\ simp [])
  \\ `TAKE r (chunks_n n inp) = chunks_n n inp` by (
       qspecl_then [`n`, `r`, `inp`, `inp_cur`] mp_tac chunks_n_take_all_of_lt
       \\ impl_tac >- (rpt conj_tac \\ TRY (first_assum ACCEPT_TAC) \\ simp [])
       \\ simp [])
  \\ `st_end.io_events = ffi'.io_events` by simp []
  \\ `sent_so_far = SND (frame_run dec enc stepf init (chunks_n n inp))` by (
       qpat_x_assum `sent_frames_of n sn evs = _` mp_tac
       \\ qpat_x_assum `st_end.io_events = evs` (SUBST1_TAC o SYM)
       \\ qpat_x_assum `st_end.io_events = ffi'.io_events` SUBST1_TAC
       \\ qpat_x_assum `TAKE r (chunks_n n inp) = chunks_n n inp` SUBST1_TAC
       \\ simp [])
  \\ qpat_x_assum `FLAT sent_so_far = out_cur` (SUBST1_TAC o SYM)
  \\ simp []
QED

(* ---- 5. Polymorphic Top-Level Whole-Binary Composition Theorem ---- *)

Theorem pan_frame_kernel_compose:
  ∀n rn sn shim_ws dec enc (stepf:'st -> 'req -> 'st # 'resp) (init:'st)
   pan_code code data info smax oracle mc0.
    0 < n ∧ sn ≠ rn ∧ sn ≠ «» ∧ rn ≠ «» ∧
    shim_common_words_ok shim_ws ∧
    shim_ffi_contracts_ok n shim_ws ∧
    pan_compiled_slot_ok sn rn pan_code code data info smax oracle mc0 ∧
    0 < LENGTH code ∧ LENGTH code ≤ PAN_MAX_CODE_BYTES ∧
    LENGTH data ≤ PAN_MAX_BITMAP_WORDS ∧
    (∀mem (io:frame_io).
       io.outputs = [] ∧ EVERY (λf. LENGTH f = n) io.inputs ⇒
       ∃evs.
         panSem$semantics_decls
           (pan_init_state mem (initial_ffi_state (frame_ffi_oracle n rn sn) io))
           «main» pan_code = Terminate Success evs ∧
         stop_after_err n evs ∧
         sent_frames_of n sn evs =
           limit_frames io.write_limit (SND (frame_run dec enc stepf init io.inputs))) ⇒
    (∀ms0:arm8_state.
       pan_slot_loaded shim_ws code data ms0 ⇒
         let ms1 = FUNPOW arm8$Next 43 ms0 in
         let cb_end = slot_cb_end (LENGTH code) in
         let bm_end = slot_bm_buf_end (LENGTH data) in
         let cbsp = slot_cbspace (LENGTH code) in
         (∀(io:frame_io) ffi_if inst_if.
            io.outputs = [] ∧ EVERY (λf. LENGTH f = n) io.inputs ∧
            real_interfer_ok_slot cb_end bm_end cbsp
              [ExtCall sn; ExtCall rn] (bits_of ms0) ffi_if inst_if ⇒
              let rmc = real_mc (bits_of ms0)
                          (pan_mc_slot cb_end bm_end
                             [ExtCall sn; ExtCall rn] ffi_if inst_if) in
                rmc.target = arm8_target_real (bits_of ms0) ∧
                ¬machine_sem rmc (initial_ffi_state (frame_ffi_oracle n rn sn) io) ms1 Fail) ∧
         (∀inp:word8 list.
            ∃inp_f out_f ms_f.
              RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                (inp, [], ms0) (inp_f, out_f, ms_f) ∧
              svc_exit_group_rel 0w ms_f ∧
              out_f = FLAT (SND (frame_run dec enc stepf init (chunks_n n inp)))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_rel svc_write_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ⇒
              (exit_code = 0w ∨ exit_code = 1w) ∧
              list$isPREFIX out_f
                (FLAT (SND (frame_run dec enc stepf init (chunks_n n inp))))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ∧
            exit_code = 0w ⇒
              out_f = FLAT (SND (frame_run dec enc stepf init (chunks_n n inp))))) ∧
    (∃ms0:arm8_state.
       pan_slot_loaded shim_ws code data ms0 ∧
       ms0.TCR_EL1.TBI0 ∧
       ¬ms0.TCR_EL1.TBI1 ∧
       ms0.SCTLR_EL1.SA0 ∧
       aligned 4 ms0.SP_EL0)
Proof
  rpt strip_tac
  >- (
    simp [LET_THM]
    \\ qabbrev_tac `cb_begin = slot_cb_begin (LENGTH code)`
    \\ qabbrev_tac `cb_end = slot_cb_end (LENGTH code)`
    \\ qabbrev_tac `bm_end = slot_bm_buf_end (LENGTH data)`
    \\ qabbrev_tac `cbsp = slot_cbspace (LENGTH code)`
    \\ `slot_layout_ok cb_begin cb_end bm_end` by (
         qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac slot_params_props
         \\ simp [LET_THM])
    \\ `det_run 43 ms0 (FUNPOW arm8$Next 43 ms0) ∧
        arm8_ok (erase (FUNPOW arm8$Next 43 ms0)) ∧
        sp_ok (FUNPOW arm8$Next 43 ms0) ∧
        bits_of (FUNPOW arm8$Next 43 ms0) = bits_of ms0 ∧
        shim_loaded_slot shim_ws cb_begin cb_end bm_end (FUNPOW arm8$Next 43 ms0).MEM` by (
         fs [pan_slot_loaded_def, LET_THM]
         \\ qspecl_then [`shim_ws`, `cb_begin`, `cb_end`, `bm_end`, `ms0`]
              mp_tac startup_to_cake_main_slot
         \\ simp [LET_THM])
    \\ `∀(inp:word8 list) inp_f out_f ms_f.
          RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
            (inp, [], ms0) (inp_f, out_f, ms_f) ∧
          svc_exit_group_rel 0w ms_f ⇒
          out_f = FLAT (SND (frame_run dec enc stepf init (chunks_n n inp)))` by (
         rpt gen_tac \\ strip_tac
         \\ qpat_x_assum `RTC _ _ _` (strip_assume_tac o REWRITE_RULE [arithmeticTheory.RTC_eq_NRC])
         \\ drule_all det_run_peel_nrc \\ strip_tac
         \\ qspecl_then [`n' - 43`, `n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                         `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                         `F`, `ms0`, `inp`, `0`, `0`, `inp`, `[]`,
                         `FUNPOW arm8$Next 43 ms0`, `inp_f`, `out_f`, `ms_f`, `0w`,
                         `[]`, `[]`, `0`] mp_tac frame_pre_err_nrc_safety
         \\ simp [LET_THM]
         \\ impl_tac
         >- (
           simp [] \\ rpt gen_tac \\ strip_tac
           \\ qexists_tac `initial_ffi_state (frame_ffi_oracle n rn sn) <| inputs := extra_in; outputs := []; write_limit := wlim_rem |>`
           \\ simp [ffiTheory.initial_ffi_state_def, sent_frames_of_def]
           \\ `OPTION_MAP (λd. d) wlim_rem = wlim_rem` by (Cases_on `wlim_rem` \\ simp [])
           \\ `(λk. P k) = P` by simp [FUN_EQ_THM]
           \\ simp [])
         \\ simp [])
    \\ pop_assum (fn h_exact =>
       rpt conj_tac
       >- (
         rpt gen_tac \\ strip_tac \\ simp [LET_THM]
         \\ qpat_assum `∀mem io. _` (qspecl_then [`(FUNPOW arm8$Next 43 ms0).MEM`, `io`] mp_tac)
         \\ impl_tac >- simp [] \\ strip_tac
         \\ qspecl_then [`shim_ws`, `sn`, `rn`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                         `ms0`, `initial_ffi_state (frame_ffi_oracle n rn sn) io`,
                         `ffi_if`, `inst_if`, `evs`] mp_tac pan_compile_exact_slot
         \\ impl_tac >- fs [pan_compiled_slot_ok_def]
         \\ simp [LET_THM, real_mc_def])
       >- (
         gen_tac
         \\ qspecl_then [`n`, `inp`] mp_tac chunks_n_split_tail
         \\ impl_tac >- simp [] \\ strip_tac
         \\ qpat_assum `∀mem io. _`
              (qspecl_then [`(FUNPOW arm8$Next 43 ms0).MEM`,
                            `<| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>`] mp_tac)
         \\ impl_tac >- simp [chunks_n_every_len] \\ strip_tac
         \\ qspecl_then [`shim_ws`, `sn`, `rn`, `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                         `ms0`,
                         `initial_ffi_state (frame_ffi_oracle n rn sn) <| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>`,
                         `mk_real_ffi_if_slot shim_ws cb_begin cb_end bm_end (noerr_ffi_P n cb_end bm_end tail_bs)`,
                         `(mk_real_inst_if_slot shim_ws cb_begin cb_end bm_end pan_inst_det_Q)`, `evs`] mp_tac pan_compile_exact_slot
         \\ impl_tac >- fs [pan_compiled_slot_ok_def, mk_real_ffi_inst_if_slot_ok]
         \\ simp [LET_THM] \\ strip_tac
         \\ qspecl_then [`ck`, `n`, `rn`, `sn`, `shim_ws`, `cb_begin`, `cb_end`, `bm_end`,
                         `bits_of ms0`, `tail_bs`,
                         `initial_ffi_state (frame_ffi_oracle n rn sn) <| inputs := chunks_n n inp; outputs := []; write_limit := NONE |>`,
                         `FUNPOW arm8$Next 43 ms0`, `inp`, `[]`, `ms_end`, `st_end`]
              mp_tac frame_liveness_eval_rtc
         \\ simp [LET_THM]
         \\ impl_tac >- (
              rpt conj_tac
              \\ TRY (first_assum ACCEPT_TAC)
              \\ simp [ffiTheory.initial_ffi_state_def, chunks_n_every_len])
         \\ strip_tac
         \\ `RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
               (inp, [], ms0) (inp_f, out_f, ms_f)` by (
              irule relationTheory.RTC_RTC
              \\ qexists_tac `(inp, [], FUNPOW arm8$Next 43 ms0)`
              \\ conj_tac
              >- (irule det_run_imp_rtc \\ qexists_tac `43` \\ first_assum ACCEPT_TAC)
              \\ first_assum ACCEPT_TAC)
         \\ qspecl_then [`inp`, `inp_f`, `out_f`, `ms_f`] mp_tac h_exact
         \\ impl_tac >- (conj_tac >- first_assum ACCEPT_TAC \\ first_assum ACCEPT_TAC)
         \\ disch_then (fn heq =>
              qexists_tac `inp_f` \\ qexists_tac `ms_f`
              \\ REWRITE_TAC [GSYM heq]
              \\ conj_tac >- first_assum ACCEPT_TAC
              \\ first_assum ACCEPT_TAC))
       >- (
         rpt gen_tac \\ strip_tac
         \\ qpat_x_assum `RTC _ _ _` (strip_assume_tac o REWRITE_RULE [arithmeticTheory.RTC_eq_NRC])
         \\ drule_all det_run_peel_nrc \\ strip_tac
         \\ qspecl_then [`n' - 43`, `n`, `rn`, `sn`, `shim_ws`, `dec`, `enc`, `stepf`, `init`,
                         `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`,
                         `T`, `ms0`, `inp`, `0`, `0`, `inp`, `[]`,
                         `FUNPOW arm8$Next 43 ms0`, `inp_f`, `out_f`, `ms_f`, `exit_code`,
                         `[]`, `[]`, `0`] mp_tac frame_pre_err_nrc_safety
         \\ simp [LET_THM]
         \\ impl_tac
         >- (
           simp [] \\ rpt gen_tac \\ strip_tac
           \\ qexists_tac `initial_ffi_state (frame_ffi_oracle n rn sn) <| inputs := extra_in; outputs := []; write_limit := wlim_rem |>`
           \\ simp [ffiTheory.initial_ffi_state_def, sent_frames_of_def]
           \\ `OPTION_MAP (λd. d) wlim_rem = wlim_rem` by (Cases_on `wlim_rem` \\ simp [])
           \\ `(λk. P k) = P` by simp [FUN_EQ_THM]
           \\ simp [])
         \\ simp [])
       \\ ACCEPT_TAC h_exact))
  \\ irule pan_slot_nonvacuous
  \\ fs [shim_common_words_ok_def]
QED

(* ---- 6. Instantiated 16-Byte & 64-Byte Whole-Binary Corollaries ---- *)

Theorem pan_frame16_kernel_compose:
  ∀(stepf:'st -> word64 # word64 -> 'st # (word64 # word64)) (init:'st)
   pan_code code data info smax oracle mc0.
    pan_compiled_slot_ok «send16» «recv16» pan_code code data info smax oracle mc0 ∧
    0 < LENGTH code ∧ LENGTH code ≤ PAN_MAX_CODE_BYTES ∧
    LENGTH data ≤ PAN_MAX_BITMAP_WORDS ∧
    (∀mem (io:frame_io).
       io.outputs = [] ∧ EVERY (λf. LENGTH f = 16) io.inputs ⇒
       ∃evs.
         panSem$semantics_decls (pan_init_state mem (frame16_ffi io)) «main» pan_code =
           Terminate Success evs ∧
         stop_after_err 16 evs ∧
         sent_frames_of 16 «send16» evs =
           limit_frames io.write_limit (SND (frame16_run stepf init io.inputs))) ⇒
    (∀ms0:arm8_state.
       pan_slot_loaded pan_shim16_words code data ms0 ⇒
         let ms1 = FUNPOW arm8$Next 43 ms0 in
         let cb_end = slot_cb_end (LENGTH code) in
         let bm_end = slot_bm_buf_end (LENGTH data) in
         let cbsp = slot_cbspace (LENGTH code) in
         (∀(io:frame_io) ffi_if inst_if.
            io.outputs = [] ∧ EVERY (λf. LENGTH f = 16) io.inputs ∧
            real_interfer_ok_slot cb_end bm_end cbsp
              [ExtCall «send16»; ExtCall «recv16»] (bits_of ms0) ffi_if inst_if ⇒
              let rmc = real_mc (bits_of ms0)
                          (pan_mc_slot cb_end bm_end
                             [ExtCall «send16»; ExtCall «recv16»] ffi_if inst_if) in
                rmc.target = arm8_target_real (bits_of ms0) ∧
                ¬machine_sem rmc (frame16_ffi io) ms1 Fail) ∧
         (∀inp:word8 list.
            ∃inp_f out_f ms_f.
              RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                (inp, [], ms0) (inp_f, out_f, ms_f) ∧
              svc_exit_group_rel 0w ms_f ∧
              out_f = FLAT (SND (frame16_run stepf init (chunks16 inp)))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_rel svc_write_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ⇒
              (exit_code = 0w ∨ exit_code = 1w) ∧
              list$isPREFIX out_f
                (FLAT (SND (frame16_run stepf init (chunks16 inp))))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ∧
            exit_code = 0w ⇒
              out_f = FLAT (SND (frame16_run stepf init (chunks16 inp))))) ∧
    (∃ms0:arm8_state.
       pan_slot_loaded pan_shim16_words code data ms0 ∧
       ms0.TCR_EL1.TBI0 ∧
       ¬ms0.TCR_EL1.TBI1 ∧
       ms0.SCTLR_EL1.SA0 ∧
       aligned 4 ms0.SP_EL0)
Proof
  rpt gen_tac \\ strip_tac
  \\ qspecl_then [`16`, `«recv16»`, `«send16»`, `pan_shim16_words`,
                  `frame16_decode`, `frame16_encode`, `stepf`, `init`,
                  `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`]
       mp_tac pan_frame_kernel_compose
  \\ impl_tac
  >- (simp [shim16_common_words_ok, shim16_ffi_contracts_ok]
      \\ fs [frame16_ffi_def, frame16_run_def, chunks16_def])
  \\ REWRITE_TAC [frame16_ffi_def, frame16_run_def, chunks16_def]
  \\ DISCH_THEN ACCEPT_TAC
QED

Theorem pan_frame64_kernel_compose:
  ∀(stepf:'st -> pan_frame64 -> 'st # pan_frame64) (init:'st)
   pan_code code data info smax oracle mc0.
    pan_compiled_slot_ok «send64» «recv64» pan_code code data info smax oracle mc0 ∧
    0 < LENGTH code ∧ LENGTH code ≤ PAN_MAX_CODE_BYTES ∧
    LENGTH data ≤ PAN_MAX_BITMAP_WORDS ∧
    (∀mem (io:frame_io).
       io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ⇒
       ∃evs.
         panSem$semantics_decls (pan_init_state mem (frame64_ffi io)) «main» pan_code =
           Terminate Success evs ∧
         stop_after_err 64 evs ∧
         sent_frames_of 64 «send64» evs =
           limit_frames io.write_limit (SND (frame64_run stepf init io.inputs))) ⇒
    (∀ms0:arm8_state.
       pan_slot_loaded pan_shim64_words code data ms0 ⇒
         let ms1 = FUNPOW arm8$Next 43 ms0 in
         let cb_end = slot_cb_end (LENGTH code) in
         let bm_end = slot_bm_buf_end (LENGTH data) in
         let cbsp = slot_cbspace (LENGTH code) in
         (∀(io:frame_io) ffi_if inst_if.
            io.outputs = [] ∧ EVERY (λf. LENGTH f = 64) io.inputs ∧
            real_interfer_ok_slot cb_end bm_end cbsp
              [ExtCall «send64»; ExtCall «recv64»] (bits_of ms0) ffi_if inst_if ⇒
              let rmc = real_mc (bits_of ms0)
                          (pan_mc_slot cb_end bm_end
                             [ExtCall «send64»; ExtCall «recv64»] ffi_if inst_if) in
                rmc.target = arm8_target_real (bits_of ms0) ∧
                ¬machine_sem rmc (frame64_ffi io) ms1 Fail) ∧
         (∀inp:word8 list.
            ∃inp_f out_f ms_f.
              RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
                (inp, [], ms0) (inp_f, out_f, ms_f) ∧
              svc_exit_group_rel 0w ms_f ∧
              out_f = FLAT (SND (frame64_run stepf init (chunks64 inp)))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_rel svc_write_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ⇒
              (exit_code = 0w ∨ exit_code = 1w) ∧
              list$isPREFIX out_f
                (FLAT (SND (frame64_run stepf init (chunks64 inp))))) ∧
         (∀(inp:word8 list) inp_f out_f ms_f exit_code.
            RTC (whole_step svc_read_noerr_rel svc_write_noerr_rel)
              (inp, [], ms0) (inp_f, out_f, ms_f) ∧
            svc_exit_group_rel exit_code ms_f ∧
            exit_code = 0w ⇒
              out_f = FLAT (SND (frame64_run stepf init (chunks64 inp))))) ∧
    (∃ms0:arm8_state.
       pan_slot_loaded pan_shim64_words code data ms0 ∧
       ms0.TCR_EL1.TBI0 ∧
       ¬ms0.TCR_EL1.TBI1 ∧
       ms0.SCTLR_EL1.SA0 ∧
       aligned 4 ms0.SP_EL0)
Proof
  rpt gen_tac \\ strip_tac
  \\ qspecl_then [`64`, `«recv64»`, `«send64»`, `pan_shim64_words`,
                  `pan_frame64_decode`, `pan_frame64_encode`, `stepf`, `init`,
                  `pan_code`, `code`, `data`, `info`, `smax`, `oracle`, `mc0`]
       mp_tac pan_frame_kernel_compose
  \\ impl_tac
  >- (simp [shim64_common_words_ok, shim64_ffi_contracts_ok]
      \\ fs [frame64_ffi_def, frame64_run_def, chunks64_def])
  \\ REWRITE_TAC [frame64_ffi_def, frame64_run_def, chunks64_def]
  \\ DISCH_THEN ACCEPT_TAC
QED
