(*
  panFrame16Runner: Generic 16-Byte Reactive Pancake Loop Semantics Proof.

  Proves ONCE for ANY hol2pan-translated pure step function
    `step_fn : word64 -> word64 -> word64 # word64`
  carrying a concrete WCET tick bound `K_step`, that the zero-GC reactive
  Pancake loop (`pan_frame16_main_decl`) terminates cleanly on every finite
  input stream with:
    `panSem$semantics_decls s «main» decls = Terminate Success evs`,
    `stop_after_err 16 evs`, and
    `sent_frames_of 16 «send16» evs = limit_frames io.write_limit (SND (frame16_run ...))`.
*)
Theory panFrame16Runner
Ancestors
  hol2panCore hol2panLoop panFrameSpec panFrameRunner panLang panSem panProps
  asm wordSem words integer_word alignment arithmetic list finite_map ffi mlstring
Libs
  preamble blastLib wordsLib

Definition pan_frame16_while_body_def:
  pan_frame16_while_body (step_nm:funname) : panLang$prog =
    nested_seq [
      ExtCall «recv16» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 17);
      If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
        Break
        (nested_seq [
          Assign Local «_w0» (pan_load_le64_exp 65);
          Assign Local «_w1» (pan_load_le64_exp 73);
          Call (SOME (SOME (Local, «_res»), NONE)) step_nm
            [Var Local «_w0»; Var Local «_w1»];
          Assign Local «_w0» (RField 0 (Var Local «_res»));
          Assign Local «_w1» (RField 1 (Var Local «_res»));
          pan_store_le64_prog 65 «_w0»;
          pan_store_le64_prog 73 «_w1»;
          ExtCall «send16» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 17);
          If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
            Break
            Skip
        ])
    ]
End

Definition pan_frame16_while_def:
  pan_frame16_while (step_nm:funname) : panLang$prog =
    While (Const 1) (pan_frame16_while_body step_nm)
End

Theorem LENGTH_w64_to_le8[simp]:
  ∀w. LENGTH (w64_to_le8 w) = 8
Proof
  simp [hol2panLoopTheory.w64_to_le8_def]
QED

Theorem SND_frame_run_cons[simp]:
  ∀dec enc step st h t.
    SND (frame_run dec enc step st (h::t)) =
    let (st', resp) = step st (dec h) in
      enc resp :: SND (frame_run dec enc step st' t)
Proof
  rpt strip_tac \\ simp [panFrameSpecTheory.frame_run_def]
  \\ rpt (pairarg_tac \\ simp [])
QED

Theorem sent_frames_of_nil[simp]:
  ∀n nm. sent_frames_of n nm [] = []
Proof
  simp [panFrameSpecTheory.sent_frames_of_def]
QED

Theorem sent_frames_of_two_cons[simp]:
  ∀n nm e1 e2 es.
    sent_frames_of n nm (e1::e2::es) =
    sent_frames_of n nm [e1] ++ sent_frames_of n nm [e2] ++ sent_frames_of n nm es
Proof
  rpt strip_tac
  \\ qspecl_then [`n`, `nm`, `[e1]`, `e2::es`] mp_tac panFrameSpecTheory.sent_frames_of_append
  \\ qspecl_then [`n`, `nm`, `[e2]`, `es`] mp_tac panFrameSpecTheory.sent_frames_of_append
  \\ simp []
QED

Theorem pan_frame16_body_eq_while:
  ∀step_nm.
    pan_frame16_body step_nm =
      Dec «_res» (Comb [One; One]) (RStruct [Const 0; Const 0])
       (Dec «_w0» One (Const 0)
        (Dec «_w1» One (Const 0)
         (Seq (pan_frame16_while step_nm) (Return (Const 0)))))
Proof
  simp [pan_frame16_body_def, pan_frame16_while_def, pan_frame16_while_body_def]
QED

Theorem pan_semantics_from_return:
  ∀s start k0 t.
    panSem$evaluate (Call NONE start [], s with clock := k0) = (SOME (Return (ValWord 0w)), t) ⇒
    panSem$semantics s start = Terminate Success t.ffi.io_events ∧
    panSem$semantics s start ≠ Fail
Proof
  rpt gen_tac \\ strip_tac
  \\ `∀k. FST (evaluate (Call NONE start [], s with clock := k)) = SOME TimeOut ∨
          (FST (evaluate (Call NONE start [], s with clock := k)) = SOME (Return (ValWord 0w)) ∧
           (SND (evaluate (Call NONE start [], s with clock := k))).ffi = t.ffi)` by (
       gen_tac
       \\ Cases_on `k ≤ k0`
       >- (
         Cases_on `evaluate (Call NONE start [], s with clock := k)` \\ simp []
         \\ Cases_on `q = SOME TimeOut` \\ simp []
         \\ drule panPropsTheory.evaluate_add_clock_eq
         \\ disch_then (qspec_then `k0 - k` mp_tac)
         \\ `k + (k0 - k) = k0` by decide_tac
         \\ simp [panSemTheory.state_component_equality])
       \\ drule panPropsTheory.evaluate_add_clock_eq
       \\ disch_then (qspec_then `k - k0` mp_tac)
       \\ `k0 + (k - k0) = k` by decide_tac
       \\ simp [panSemTheory.state_component_equality])
  \\ `panSem$semantics s start = Terminate Success t.ffi.io_events` by (
       simp [panSemTheory.semantics_def]
       \\ IF_CASES_TAC
       >- (fs [] \\ first_x_assum (qspec_then `k` strip_assume_tac) \\ fs [])
       \\ DEEP_INTRO_TAC optionTheory.some_intro
       \\ simp []
       \\ conj_tac
       >- (
         rpt strip_tac
         \\ qpat_x_assum `∀k. FST _ = _ ∨ _` (qspec_then `k` strip_assume_tac)
         \\ gvs [])
       \\ qexistsl_tac [`k0`, `t`, `SOME (Return (ValWord 0w))`, `Success`]
       \\ simp [])
  \\ simp []
QED

Theorem read_bytearray_eq_list[local]:
  ∀bs ptr m dm.
    (∀j. j < LENGTH bs ⇒ mem_load_byte m dm F (ptr + n2w j) = SOME (EL j bs)) ⇒
    misc$read_bytearray ptr (LENGTH bs) (mem_load_byte m dm F) = SOME bs
Proof
  Induct \\ rw [miscTheory.read_bytearray_def]
  \\ `mem_load_byte m dm F ptr = SOME h` by (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ simp []
  \\ `misc$read_bytearray (ptr + 1w) (LENGTH bs) (mem_load_byte m dm F) = SOME bs` by (
       first_x_assum irule \\ rpt strip_tac
       \\ `ptr + 1w + n2w j = ptr + n2w (SUC j)` by (
            REWRITE_TAC [wordsTheory.n2w_SUC]
            \\ qabbrev_tac `x : word64 = n2w j` \\ blastLib.BBLAST_TAC)
       \\ pop_assum SUBST1_TAC
       \\ first_x_assum (qspec_then `SUC j` mp_tac) \\ simp [])
  \\ simp []
QED

Theorem buf_mem_ok_shift[local]:
  ∀base dm k.
    buf_mem_ok (base + 64w) dm 17 ∧ k ≤ 16 ⇒
    byte_align (base + n2w (64 + k)) ∈ dm
Proof
  rw [buf_mem_ok_def]
  \\ first_x_assum (qspec_then `k` mp_tac)
  \\ simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem mem_load_byte_buf_64[local]:
  ∀bs base m dm j.
    buf_mem_ok (base + 64w) dm 17 ∧ LENGTH bs = 17 ∧ j < 17 ⇒
    mem_load_byte (panSem$write_bytearray (base + 64w) bs m dm F) dm F (base + n2w (64 + j)) =
      SOME (EL j bs)
Proof
  rpt strip_tac
  \\ qspecl_then [`bs`, `base + 64w`, `m`, `dm`, `base + n2w (64 + j)`]
       mp_tac mem_load_byte_write_bytearray
  \\ impl_tac >- (fs [buf_mem_ok_def, dimword_64])
  \\ disch_then SUBST1_TAC
  \\ `base + n2w (64 + j) = base + 64w + n2w j` by
       simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
  \\ IF_CASES_TAC
  >- (
    `base + n2w (64 + j) - (base + 64w) = n2w j` by (
       qpat_x_assum `base + n2w (64 + j) = _` SUBST1_TAC
       \\ qabbrev_tac `x : word64 = n2w j` \\ blastLib.BBLAST_TAC)
    \\ pop_assum SUBST1_TAC
    \\ simp [wordsTheory.w2n_n2w, dimword_64])
  \\ qsuff_tac `∃j'. j' < 17 ∧ base + n2w (64 + j) = base + 64w + n2w j'`
  >- metis_tac []
  \\ qexists_tac `j` \\ simp []
QED

(* Single-iteration lemma (NO While): handles one full 16B frame cleanly *)
Theorem pan_frame16_iter_step[local]:
  ∀h t wlim outs (step_fn:word64 -> word64 -> word64 # word64)
   step_nm p0 p1 step_body K_step (s:(64,frame_io) panSem$state) wres w0 w1.
    p0 ≠ p1 ∧
    s.be = F ∧
    s.clock ≥ 1 + K_step ∧
    s.ffi.oracle = frame_ffi_oracle 16 «recv16» «send16» ∧
    s.ffi.ffi_state = <| inputs := h::t; outputs := outs; write_limit := wlim |> ∧
    LENGTH h = 16 ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 17 ∧
    FLOOKUP s.locals «_res» = SOME wres ∧ shape_of wres = Comb [One; One] ∧
    FLOOKUP s.locals «_w0» = SOME w0 ∧ shape_of w0 = One ∧
    FLOOKUP s.locals «_w1» = SOME w1 ∧ shape_of w1 = One ∧
    FLOOKUP s.code step_nm = SOME ([(p0, One); (p1, One)], step_body, Comb [One; One]) ∧
    (∀x y (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s.code ∧ st.structs = s.structs ∧
       FLOOKUP st.locals p0 = SOME (w64_v x) ∧ FLOOKUP st.locals p1 = SOME (w64_v y) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v w64_v w64_v (step_fn x y))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ⇒
    let (x0, y0) = frame16_decode h in
    let (r0, r1) = step_fn x0 y0 in
    let out_f = frame16_encode (r0, r1) in
      ∃res s1 ev_r ev_s.
        panSem$evaluate (pan_frame16_while_body step_nm, s) = (res, s1) ∧
        s1.clock ≥ s.clock - (1 + K_step) ∧
        s1.be = F ∧ s1.base_addr = s.base_addr ∧ s1.memaddrs = s.memaddrs ∧
        s1.code = s.code ∧ s1.structs = s.structs ∧
        s1.ffi.oracle = s.ffi.oracle ∧
        s1.ffi.io_events = s.ffi.io_events ++ [ev_r; ev_s] ∧
        ¬event_is_err 16 ev_r ∧
        sent_frames_of 16 «send16» [ev_r] = [] ∧
        FLOOKUP s1.locals «_res» = SOME (RStruct [ValWord r0; ValWord r1]) ∧
        FLOOKUP s1.locals «_w0» = SOME (ValWord r0) ∧
        FLOOKUP s1.locals «_w1» = SOME (ValWord r1) ∧
        (case wlim of
           NONE =>
             res = NONE ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := NONE |> ∧
             ¬event_is_err 16 ev_s ∧
             sent_frames_of 16 «send16» [ev_s] = [out_f]
         | SOME (SUC k) =>
             res = NONE ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := SOME k |> ∧
             ¬event_is_err 16 ev_s ∧
             sent_frames_of 16 «send16» [ev_s] = [out_f]
         | SOME 0 =>
             res = SOME Break ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := SOME 0 |> ∧
             event_is_err 16 ev_s ∧
             sent_frames_of 16 «send16» [ev_s] = [out_f])
Proof
  rpt strip_tac
  \\ `∃x0 y0. frame16_decode h = (x0, y0)` by metis_tac [pairTheory.PAIR]
  \\ `∃r0 r1. step_fn x0 y0 = (r0, r1)` by metis_tac [pairTheory.PAIR]
  \\ qabbrev_tac `out_f = frame16_encode (r0, r1)`
  \\ `LENGTH out_f = 16` by simp [Abbr `out_f`]
  \\ `∃bs0. misc$read_bytearray (s.base_addr + 64w) 17 (mem_load_byte s.memory s.memaddrs F) = SOME bs0 ∧
            LENGTH bs0 = 17` by (
       qspecl_then [`17`, `s.base_addr + 64w`, `s.memory`, `s.memaddrs`] mp_tac read_bytearray_buf_ok
       \\ impl_tac >- fs [buf_mem_ok_def]
       \\ strip_tac \\ qexists_tac `bs` \\ simp [])
  \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte s.memory s.memaddrs F) = SOME []`
       by simp [miscTheory.read_bytearray_def]
  \\ qabbrev_tac `ev_r = IO_event (ExtCall «recv16») [] (ZIP (bs0, 0w::h))`
  \\ qabbrev_tac `ffi1 = s.ffi with <| ffi_state := <| inputs := t; outputs := outs; write_limit := wlim |>;
                                       io_events := s.ffi.io_events ++ [ev_r] |>`
  \\ qabbrev_tac `m1 = panSem$write_bytearray (s.base_addr + 64w) (0w::h) s.memory s.memaddrs F`
  \\ `∀j. j < 17 ⇒ mem_load_byte m1 s.memaddrs F (s.base_addr + n2w (64 + j)) = SOME (EL j (0w::h))` by (
       rpt strip_tac
       \\ qspecl_then [`0w::h`, `s.base_addr`, `s.memory`, `s.memaddrs`, `j`] mp_tac mem_load_byte_buf_64
       \\ simp [Abbr `m1`])
  \\ `mem_load_byte m1 s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
       qpat_x_assum `∀j. j < 17 ⇒ _` (qspec_then `0` mp_tac) \\ simp [])
  \\ `panSem$eval (s with <| memory := m1; ffi := ffi1 |>) (pan_load_le64_exp 65) = SOME (ValWord x0)` by (
       `x0 = le8_to_w64 (EL 0 h) (EL 1 h) (EL 2 h) (EL 3 h) (EL 4 h) (EL 5 h) (EL 6 h) (EL 7 h)` by
         fs [panFrameSpecTheory.frame16_decode_def]
       \\ pop_assum SUBST1_TAC \\ irule pan_load_le64_eval \\ simp []
       \\ rpt conj_tac
       \\ (qpat_x_assum `∀j. j < 17 ⇒ _` (fn th =>
            first_assum (K ALL_TAC) \\
            EVERY (map (fn k => mp_tac (Q.SPEC k th)) [`1`, `2`, `3`, `4`, `5`, `6`, `7`, `8`]))
           \\ simp []))
  \\ `panSem$eval (s with <| locals := s.locals |+ («_w0», ValWord x0); memory := m1; ffi := ffi1 |>)
        (pan_load_le64_exp 73) = SOME (ValWord y0)` by (
       `y0 = le8_to_w64 (EL 8 h) (EL 9 h) (EL 10 h) (EL 11 h) (EL 12 h) (EL 13 h) (EL 14 h) (EL 15 h)` by
         fs [panFrameSpecTheory.frame16_decode_def]
       \\ pop_assum SUBST1_TAC \\ irule pan_load_le64_eval \\ simp []
       \\ rpt conj_tac
       \\ (qpat_x_assum `∀j. j < 17 ⇒ _` (fn th =>
            EVERY (map (fn k => mp_tac (Q.SPEC k th)) [`9`, `10`, `11`, `12`, `13`, `14`, `15`, `16`]))
           \\ simp []))
  \\ qabbrev_tac `st_call = s with <| locals := FEMPTY |++ [(p0, ValWord x0); (p1, ValWord y0)];
                                      memory := m1; clock := s.clock - 1; ffi := ffi1 |>`
  \\ `∃st'. panSem$evaluate (step_body, st_call) = (SOME (Return (pair_v w64_v w64_v (r0, r1))), st') ∧
            st'.clock ≥ st_call.clock - K_step ∧ same_non_locals st' st_call` by (
       qpat_x_assum `∀x y st. _` (qspecl_then [`x0`, `y0`, `st_call`] mp_tac)
       \\ simp [Abbr `st_call`, w64_v_def, FUPDATE_LIST_THM, FLOOKUP_UPDATE])
  \\ qabbrev_tac `lc_step = s.locals |+ («_w0», ValWord x0) |+ («_w1», ValWord y0)
                                     |+ («_res», RStruct [ValWord r0; ValWord r1])
                                     |+ («_w0», ValWord r0) |+ («_w1», ValWord r1)`
  \\ `st' with locals := lc_step = s with <| locals := lc_step; memory := m1; clock := st'.clock; ffi := ffi1 |>` by (
       fs [same_non_locals_def, Abbr `st_call`, panSemTheory.state_component_equality])
  \\ `∃m2. panSem$evaluate (pan_store_le64_prog 65 «_w0»,
             s with <| locals := lc_step; memory := m1; clock := st'.clock; ffi := ffi1 |>) =
           (NONE, s with <| locals := lc_step; memory := m2; clock := st'.clock; ffi := ffi1 |>) ∧
           (∀j. j < 8 ⇒ mem_load_byte m2 s.memaddrs F (s.base_addr + n2w (65 + j)) = SOME (EL j (w64_to_le8 r0))) ∧
           (∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (65 + j)) ⇒
                mem_load_byte m2 s.memaddrs F a = mem_load_byte m1 s.memaddrs F a)` by (
       qspecl_then [`s with <| locals := lc_step; memory := m1; clock := st'.clock; ffi := ffi1 |>`,
                    `65`, `«_w0»`, `r0`] mp_tac pan_store_le64_eval
       \\ simp [Abbr `lc_step`, FLOOKUP_UPDATE, dimword_64]
       \\ impl_tac >- (rpt strip_tac
                       \\ qspecl_then [`s.base_addr`, `s.memaddrs`, `j + 1`] mp_tac buf_mem_ok_shift \\ simp [])
       \\ strip_tac \\ qexists_tac `m'` \\ simp [])
  \\ `∃m3. panSem$evaluate (pan_store_le64_prog 73 «_w1»,
             s with <| locals := lc_step; memory := m2; clock := st'.clock; ffi := ffi1 |>) =
           (NONE, s with <| locals := lc_step; memory := m3; clock := st'.clock; ffi := ffi1 |>) ∧
           (∀j. j < 8 ⇒ mem_load_byte m3 s.memaddrs F (s.base_addr + n2w (73 + j)) = SOME (EL j (w64_to_le8 r1))) ∧
           (∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (73 + j)) ⇒
                mem_load_byte m3 s.memaddrs F a = mem_load_byte m2 s.memaddrs F a)` by (
       qspecl_then [`s with <| locals := lc_step; memory := m2; clock := st'.clock; ffi := ffi1 |>`,
                    `73`, `«_w1»`, `r1`] mp_tac pan_store_le64_eval
       \\ simp [Abbr `lc_step`, FLOOKUP_UPDATE, dimword_64]
       \\ impl_tac >- (rpt strip_tac
                       \\ qspecl_then [`s.base_addr`, `s.memaddrs`, `j + 9`] mp_tac buf_mem_ok_shift \\ simp [])
       \\ strip_tac \\ qexists_tac `m'` \\ simp [])
  \\ `misc$read_bytearray (s.base_addr + 64w) 17 (mem_load_byte m3 s.memaddrs F) = SOME (0w::out_f)` by (
       `17 = LENGTH (0w::out_f)` by simp []
       \\ pop_assum SUBST1_TAC \\ irule read_bytearray_eq_list
       \\ rpt strip_tac
       \\ `s.base_addr + 64w + n2w j = s.base_addr + n2w (64 + j)` by
            simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
       \\ pop_assum SUBST1_TAC
       \\ Cases_on `j`
       >- (
         `mem_load_byte m3 s.memaddrs F (s.base_addr + 64w) = mem_load_byte m2 s.memaddrs F (s.base_addr + 64w)` by (
           qpat_x_assum `∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (73 + j)) ⇒ _` irule
           \\ PURE_REWRITE_TAC [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, dimword_64] \\ simp [])
         \\ `mem_load_byte m2 s.memaddrs F (s.base_addr + 64w) = mem_load_byte m1 s.memaddrs F (s.base_addr + 64w)` by (
           qpat_x_assum `∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (65 + j)) ⇒ _` irule
           \\ PURE_REWRITE_TAC [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, dimword_64] \\ simp [])
         \\ simp [])
       \\ Cases_on `n < 8`
       >- (
         `64 + SUC n = 65 + n` by simp []
         \\ pop_assum SUBST1_TAC
         \\ `mem_load_byte m3 s.memaddrs F (s.base_addr + n2w (65 + n)) =
             mem_load_byte m2 s.memaddrs F (s.base_addr + n2w (65 + n))` by (
              qpat_x_assum `∀a. (∀j. j < 8 ⇒ a ≠ s.base_addr + n2w (73 + j)) ⇒ _` irule
              \\ PURE_REWRITE_TAC [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, dimword_64] \\ simp [])
         \\ pop_assum SUBST1_TAC
         \\ qpat_x_assum `∀j. j < 8 ⇒ mem_load_byte m2 _ _ _ = _` (qspec_then `n` mp_tac)
         \\ rw [Abbr `out_f`, panFrameSpecTheory.frame16_encode_def, rich_listTheory.EL_APPEND1])
       \\ `n - 8 < 8 ∧ 64 + SUC n = 73 + (n - 8)` by fs [Abbr `out_f`, panFrameSpecTheory.frame16_encode_def]
       \\ pop_assum SUBST1_TAC
       \\ qpat_x_assum `∀j. j < 8 ⇒ mem_load_byte m3 _ _ _ = _` (qspec_then `n - 8` mp_tac)
       \\ rw [Abbr `out_f`, panFrameSpecTheory.frame16_encode_def, rich_listTheory.EL_APPEND2])
  \\ `DROP 17 bs0 = []` by simp [listTheory.DROP_LENGTH_TOO_LONG]
  \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte m3 s.memaddrs F) = SOME []`
       by simp [miscTheory.read_bytearray_def]
  \\ simp [pan_frame16_while_body_def, panLangTheory.nested_seq_def, panSemTheory.evaluate_def,
           panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
           integer_wordTheory.i2w_pos, asmTheory.word_cmp_def, ffiTheory.call_FFI_def,
           panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.is_valid_value_def,
           panSemTheory.set_kvar_def, panSemTheory.set_var_def, FLOOKUP_UPDATE,
           panSemTheory.lookup_code_def, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate,
           pair_v_def, w64_v_def, shape_of_simps, panSemTheory.shape_of_def,
           listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
  \\ `¬event_is_err 16 ev_r ∧ sent_frames_of 16 «send16» [ev_r] = []` by (
       simp [Abbr `ev_r`, panFrameSpecTheory.event_is_err_def, panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP]
       \\ Cases_on `bs0` \\ fs [])
  \\ Cases_on `wlim`
  >- (
    `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (0w::out_f) m3 s.memaddrs F)
       s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
         qspecl_then [`0w::out_f`, `s.base_addr`, `m3`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_64 \\ simp [])
    \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
             panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
             integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
             listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
    \\ simp [Abbr `lc_step`, FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP, listTheory.TAKE_LENGTH_TOO_LONG]
    \\ fs [Abbr `st_call`])
  \\ Cases_on `x`
  >- (
    `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (1w::out_f) m3 s.memaddrs F)
       s.memaddrs F (s.base_addr + 64w) = SOME 1w` by (
         qspecl_then [`1w::out_f`, `s.base_addr`, `m3`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_64 \\ simp [])
    \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
             panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
             integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
             listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
    \\ simp [Abbr `lc_step`, FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP, listTheory.TAKE_LENGTH_TOO_LONG]
    \\ fs [Abbr `st_call`])
  \\ `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (0w::out_f) m3 s.memaddrs F)
        s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
       qspecl_then [`0w::out_f`, `s.base_addr`, `m3`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_64 \\ simp [])
  \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
           panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
           integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
           listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
  \\ simp [Abbr `lc_step`, FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
           panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP, listTheory.TAKE_LENGTH_TOO_LONG]
  \\ fs [Abbr `st_call`]
QED

(* Induction on io.inputs: reactive 16B loop terminates cleanly with exact outputs & stop_after_err *)
Theorem pan_frame16_while_eval:
  ∀inps wlim outs (step_fn:word64 -> word64 -> word64 # word64)
   step_nm p0 p1 step_body K_step (s:(64,frame_io) panSem$state) wres w0 w1.
    p0 ≠ p1 ∧
    s.be = F ∧
    s.ffi.oracle = frame_ffi_oracle 16 «recv16» «send16» ∧
    s.ffi.ffi_state = <| inputs := inps; outputs := outs; write_limit := wlim |> ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 17 ∧
    FLOOKUP s.locals «_res» = SOME wres ∧ shape_of wres = Comb [One; One] ∧
    FLOOKUP s.locals «_w0» = SOME w0 ∧ shape_of w0 = One ∧
    FLOOKUP s.locals «_w1» = SOME w1 ∧ shape_of w1 = One ∧
    FLOOKUP s.code step_nm = SOME ([(p0, One); (p1, One)], step_body, Comb [One; One]) ∧
    (∀x y (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s.code ∧ st.structs = s.structs ∧
       FLOOKUP st.locals p0 = SOME (w64_v x) ∧ FLOOKUP st.locals p1 = SOME (w64_v y) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v w64_v w64_v (step_fn x y))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ∧
    EVERY (λf. LENGTH f = 16) inps ⇒
    ∃k s' ev_new.
      panSem$evaluate (pan_frame16_while step_nm, s with clock := k) = (NONE, s') ∧
      s'.ffi.io_events = s.ffi.io_events ++ ev_new ∧
      stop_after_err 16 ev_new ∧
      sent_frames_of 16 «send16» ev_new =
        limit_frames wlim (SND (frame16_run (λ(u:unit) (x, y). (u, step_fn x y)) () inps))
Proof
  Induct_on `inps`
  >- (
    rpt strip_tac
    \\ `∃bs. misc$read_bytearray (s.base_addr + 64w) 17 (mem_load_byte s.memory s.memaddrs F) = SOME bs ∧
             LENGTH bs = 17` by (
         qspecl_then [`17`, `s.base_addr + 64w`, `s.memory`, `s.memaddrs`] mp_tac read_bytearray_buf_ok
         \\ impl_tac >- fs [buf_mem_ok_def]
         \\ strip_tac \\ qexists_tac `bs` \\ simp [])
    \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte s.memory s.memaddrs F) = SOME []`
         by simp [miscTheory.read_bytearray_def]
    \\ Cases_on `bs` \\ fs []
    \\ `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (1w::t) s.memory s.memaddrs F)
          s.memaddrs F (s.base_addr + 64w) = SOME 1w` by (
         qspecl_then [`1w::t`, `s.base_addr`, `s.memory`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_64
         \\ simp [])
    \\ qabbrev_tac `ev_eof = IO_event (ExtCall «recv16») [] (ZIP (h::t, 1w::t))`
    \\ `panSem$evaluate (pan_frame16_while_body step_nm, s with clock := 0) =
          (SOME Break,
           s with <| memory := panSem$write_bytearray (s.base_addr + 64w) (1w::t) s.memory s.memaddrs F;
                     clock := 0;
                     ffi := s.ffi with io_events := s.ffi.io_events ++ [ev_eof] |>)` by (
         simp [pan_frame16_while_body_def, panLangTheory.nested_seq_def, panSemTheory.evaluate_def,
               panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
               integer_wordTheory.i2w_pos, asmTheory.word_cmp_def, ffiTheory.call_FFI_def,
               panFrameSpecTheory.frame_ffi_oracle_def, Abbr `ev_eof`,
               panSemTheory.state_component_equality, ffiTheory.ffi_state_component_equality])
    \\ qexists_tac `1`
    \\ simp [pan_frame16_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ TRY (qexists_tac `[ev_eof]`)
    \\ simp [Abbr `ev_eof`, panFrameSpecTheory.stop_after_err_def, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, panFrameSpecTheory.frame16_run_def,
             panFrameSpecTheory.frame_run_def]
    \\ Cases_on `wlim` \\ simp [panFrameSpecTheory.limit_frames_def])
  \\ rpt strip_tac \\ fs []
  \\ `∃x0 y0. frame16_decode h = (x0, y0)` by metis_tac [pairTheory.PAIR]
  \\ `∃r0 r1. step_fn x0 y0 = (r0, r1)` by metis_tac [pairTheory.PAIR]
  \\ Cases_on `wlim = SOME 0`
  >- (
    rveq
    \\ qspecl_then [`h`, `inps`, `SOME 0`, `outs`, `step_fn`, `step_nm`, `p0`, `p1`, `step_body`,
                    `K_step`, `s with clock := 1 + K_step`, `wres`, `w0`, `w1`]
         mp_tac pan_frame16_iter_step
    \\ impl_tac >- (simp [] \\ rpt strip_tac \\ metis_tac [])
    \\ simp [LET_THM] \\ strip_tac
    \\ qexists_tac `SUC (1 + K_step)`
    \\ simp [pan_frame16_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ TRY (qexists_tac `[ev_r; ev_s]`)
    \\ simp [panFrameSpecTheory.stop_after_err_def,
             panFrameSpecTheory.frame16_run_def, panFrameSpecTheory.limit_frames_def])
  (* wlim = NONE or wlim = SOME (SUC n): run one iteration, apply IH to s1, add leftover clock *)
  \\ qspecl_then [`h`, `inps`, `wlim`, `outs`, `step_fn`, `step_nm`, `p0`, `p1`, `step_body`,
                  `K_step`, `s with clock := 1 + K_step`, `wres`, `w0`, `w1`]
       mp_tac pan_frame16_iter_step
  \\ impl_tac >- (simp [] \\ rpt strip_tac \\ metis_tac [])
  \\ simp [LET_THM] \\ strip_tac
  \\ Cases_on `wlim` \\ TRY (Cases_on `x`) \\ fs []
  \\ (
    (* Both NONE and SOME (SUC n) have res = NONE and recurse *)
    qabbrev_tac `wlim_next = s1.ffi.ffi_state.write_limit`
    \\ last_x_assum (qspecl_then
         [`wlim_next`, `outs ++ [frame16_encode (r0, r1)]`, `step_fn`, `step_nm`, `p0`, `p1`,
          `step_body`, `K_step`, `s1`, `RStruct [ValWord r0; ValWord r1]`, `ValWord r0`, `ValWord r1`] mp_tac)
    \\ impl_tac >- (simp [Abbr `wlim_next`, shape_of_simps, panSemTheory.shape_of_def] \\ rpt strip_tac \\ metis_tac [])
    \\ strip_tac
    \\ qpat_x_assum `evaluate (pan_frame16_while step_nm, _) = (NONE, _)` (fn th =>
         mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] panPropsTheory.evaluate_add_clock_eq) th))
    \\ simp [] \\ disch_then (qspec_then `s1.clock` assume_tac)
    \\ qpat_x_assum `evaluate (pan_frame16_while_body step_nm, _) = (NONE, s1)` (fn th =>
         mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] panPropsTheory.evaluate_add_clock_eq) th))
    \\ simp [] \\ disch_then (qspec_then `k` assume_tac)
    \\ qexists_tac `SUC (1 + K_step + k)`
    \\ simp [pan_frame16_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ `s1 with clock := s1.clock + k = s1 with clock := k + s1.clock` by
         simp [panSemTheory.state_component_equality]
    \\ fs [pan_frame16_while_def]
    \\ TRY (qexists_tac `[ev_r; ev_s] ++ ev_new`)
    \\ simp [panFrameSpecTheory.stop_after_err_def, panFrameSpecTheory.sent_frames_of_append,
             panFrameSpecTheory.frame16_run_def,
             panFrameSpecTheory.limit_frames_def, Abbr `wlim_next`])
QED

Theorem pan_frame16_semantics:
  ∀io (step_fn:word64 -> word64 -> word64 # word64)
   step_nm p0 p1 step_body K_step (s:(64,frame_io) panSem$state).
    p0 ≠ p1 ∧
    s.be = F ∧
    io.outputs = [] ∧
    s.ffi = frame16_ffi io ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 17 ∧
    FLOOKUP s.code «main» = SOME ([], pan_frame16_body step_nm, One) ∧
    FLOOKUP s.code step_nm = SOME ([(p0, One); (p1, One)], step_body, Comb [One; One]) ∧
    (∀x y (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s.code ∧ st.structs = s.structs ∧
       FLOOKUP st.locals p0 = SOME (w64_v x) ∧ FLOOKUP st.locals p1 = SOME (w64_v y) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v w64_v w64_v (step_fn x y))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ∧
    EVERY (λf. LENGTH f = 16) io.inputs ⇒
    ∃evs.
      panSem$semantics s «main» = Terminate Success evs ∧
      panSem$semantics s «main» ≠ Fail ∧
      stop_after_err 16 evs ∧
      sent_frames_of 16 «send16» evs =
        limit_frames io.write_limit (SND (frame16_run (λ(u:unit) (x, y). (u, step_fn x y)) () io.inputs))
Proof
  rpt strip_tac
  \\ qabbrev_tac `lc0 = FEMPTY |+ («_res», RStruct [ValWord (0w:word64); ValWord 0w])
                               |+ («_w0», ValWord (0w:word64))
                               |+ («_w1», ValWord (0w:word64))`
  \\ qspecl_then [`io.inputs`, `io.write_limit`, `[]:word8 list list`, `step_fn`, `step_nm`, `p0`, `p1`, `step_body`,
                  `K_step`, `s with locals := lc0`,
                  `RStruct [ValWord (0w:word64); ValWord 0w]`, `ValWord (0w:word64)`, `ValWord (0w:word64)`]
       mp_tac pan_frame16_while_eval
  \\ impl_tac
  >- (
    simp [Abbr `lc0`, panFrameSpecTheory.frame16_ffi_def, ffiTheory.initial_ffi_state_def,
          FLOOKUP_UPDATE, shape_of_simps, panSemTheory.shape_of_def,
          panFrameSpecTheory.frame_io_component_equality]
    \\ rpt strip_tac \\ metis_tac [])
  \\ strip_tac
  \\ `panSem$evaluate (Call NONE «main» [], s with clock := SUC k) =
        (SOME (Return (ValWord 0w)), empty_locals s')` by (
       fs [panSemTheory.evaluate_def, OPT_MMAP_def, panSemTheory.lookup_code_def,
           panSemTheory.dec_clock_def, pan_frame16_body_eq_while, panSemTheory.eval_def,
           integer_wordTheory.i2w_pos, shape_of_simps, panSemTheory.shape_of_def,
           panSemTheory.fix_clock_evaluate, FUPDATE_LIST_THM, panLangTheory.size_of_sh_with_ctxt_def,
           panSemTheory.empty_locals_def])
  \\ drule pan_semantics_from_return
  \\ strip_tac
  \\ qexists_tac `(empty_locals s').ffi.io_events`
  \\ fs [panSemTheory.empty_locals_def, panFrameSpecTheory.frame16_ffi_def,
         ffiTheory.initial_ffi_state_def]
QED

Theorem pan_frame16_semantics_decls:
  ∀io (step_fn:word64 -> word64 -> word64 # word64)
   step_nm p0 p1 step_body K_step decls (s:(64,frame_io) panSem$state) s_init.
    decs_stcnames [] decls = SOME [] ∧
    evaluate_decls (s with structs := []) decls = SOME s_init ∧
    p0 ≠ p1 ∧
    s_init.be = F ∧
    io.outputs = [] ∧
    s_init.ffi = frame16_ffi io ∧
    buf_mem_ok (s_init.base_addr + 64w) s_init.memaddrs 17 ∧
    FLOOKUP s_init.code «main» = SOME ([], pan_frame16_body step_nm, One) ∧
    FLOOKUP s_init.code step_nm = SOME ([(p0, One); (p1, One)], step_body, Comb [One; One]) ∧
    (∀x y (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s_init.code ∧ st.structs = s_init.structs ∧
       FLOOKUP st.locals p0 = SOME (w64_v x) ∧ FLOOKUP st.locals p1 = SOME (w64_v y) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v w64_v w64_v (step_fn x y))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ∧
    EVERY (λf. LENGTH f = 16) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls s «main» decls = Terminate Success evs ∧
      panSem$semantics_decls s «main» decls ≠ Fail ∧
      stop_after_err 16 evs ∧
      sent_frames_of 16 «send16» evs =
        limit_frames io.write_limit (SND (frame16_run (λ(u:unit) (x, y). (u, step_fn x y)) () io.inputs))
Proof
  rw [panSemTheory.semantics_decls_def]
  \\ qspecl_then [`io`, `step_fn`, `step_nm`, `p0`, `p1`, `step_body`, `K_step`, `s_init`]
       mp_tac pan_frame16_semantics
  \\ impl_tac
  >- (simp [] \\ rpt strip_tac \\ metis_tac [])
  \\ simp []
QED
