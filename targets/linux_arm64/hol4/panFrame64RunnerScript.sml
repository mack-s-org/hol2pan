(*
  panFrame64Runner: Generic 64-Byte Stateful Reactive Pancake Loop Semantics Proof.

  Proves ONCE for ANY hol2pan-translated stateful step function
    `step_fn : 'st -> pan_frame64 -> 'st # pan_frame64`
  carrying a concrete WCET tick bound `K_step`, that the zero-GC reactive
  Pancake loop (`pan_frame64_main_decl`) terminates cleanly on every finite
  input stream with:
    `panSem$semantics_decls s «main» decls = Terminate Success evs`,
    `stop_after_err 64 evs`, and
    `sent_frames_of 64 «send64» evs = limit_frames io.write_limit (SND (frame64_run step_fn init_st io.inputs))`.
*)
Theory panFrame64Runner
Ancestors
  hol2panCore hol2panLoop panFrameSpec panFrameRunner panFrame16Runner
  panLang panSem panProps asm wordSem words integer_word alignment
  arithmetic list finite_map ffi mlstring
Libs
  preamble blastLib wordsLib

Definition pan_frame64_v_def:
  pan_frame64_v (f:pan_frame64) : 64 panSem$v =
    RStruct [w64_v f.w0; w64_v f.w1; w64_v f.w2; w64_v f.w3;
             w64_v f.w4; w64_v f.w5; w64_v f.w6; w64_v f.w7]
End

Definition pan_frame64_sh_def:
  pan_frame64_sh : shape = Comb [One; One; One; One; One; One; One; One]
End

Theorem shape_of_pan_frame64_v[simp]:
  ∀f. shape_of (pan_frame64_v f) = pan_frame64_sh
Proof
  simp [pan_frame64_v_def, pan_frame64_sh_def, shape_of_simps, panSemTheory.shape_of_def]
QED

Definition pan_frame64_while_body_def:
  pan_frame64_while_body (step_nm:funname) : panLang$prog =
    nested_seq [
      ExtCall «recv64» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 65);
      If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
        Break
        (nested_seq [
          Assign Local «_w0» (pan_load_le64_exp 65);
          Assign Local «_w1» (pan_load_le64_exp 73);
          Assign Local «_w2» (pan_load_le64_exp 81);
          Assign Local «_w3» (pan_load_le64_exp 89);
          Assign Local «_w4» (pan_load_le64_exp 97);
          Assign Local «_w5» (pan_load_le64_exp 105);
          Assign Local «_w6» (pan_load_le64_exp 113);
          Assign Local «_w7» (pan_load_le64_exp 121);
          Call (SOME (SOME (Local, «_res»), NONE)) step_nm
            [Var Local «_st»;
             RStruct [Var Local «_w0»; Var Local «_w1»; Var Local «_w2»; Var Local «_w3»;
                      Var Local «_w4»; Var Local «_w5»; Var Local «_w6»; Var Local «_w7»]];
          Assign Local «_st» (RField 0 (Var Local «_res»));
          Assign Local «_w0» (RField 0 (RField 1 (Var Local «_res»)));
          Assign Local «_w1» (RField 1 (RField 1 (Var Local «_res»)));
          Assign Local «_w2» (RField 2 (RField 1 (Var Local «_res»)));
          Assign Local «_w3» (RField 3 (RField 1 (Var Local «_res»)));
          Assign Local «_w4» (RField 4 (RField 1 (Var Local «_res»)));
          Assign Local «_w5» (RField 5 (RField 1 (Var Local «_res»)));
          Assign Local «_w6» (RField 6 (RField 1 (Var Local «_res»)));
          Assign Local «_w7» (RField 7 (RField 1 (Var Local «_res»)));
          pan_store_le64_prog 65 «_w0»;
          pan_store_le64_prog 73 «_w1»;
          pan_store_le64_prog 81 «_w2»;
          pan_store_le64_prog 89 «_w3»;
          pan_store_le64_prog 97 «_w4»;
          pan_store_le64_prog 105 «_w5»;
          pan_store_le64_prog 113 «_w6»;
          pan_store_le64_prog 121 «_w7»;
          ExtCall «send64» BaseAddr (Const 0) (Op Add [BaseAddr; Const 64]) (Const 65);
          If (Cmp NotEqual (LoadByte (Op Add [BaseAddr; Const 64])) (Const 0))
            Break
            Skip
        ])
    ]
End

Definition pan_frame64_while_def:
  pan_frame64_while (step_nm:funname) : panLang$prog =
    While (Const 1) (pan_frame64_while_body step_nm)
End

Theorem pan_frame64_body_eq_while:
  ∀step_nm sh_st init_exp.
    pan_frame64_body step_nm sh_st init_exp =
      Dec «_st» sh_st init_exp
       (Dec «_res» (Comb [sh_st; pan_frame64_sh])
         (RStruct [shape_val sh_st; shape_val pan_frame64_sh])
        (Dec «_w0» One (Const 0)
         (Dec «_w1» One (Const 0)
          (Dec «_w2» One (Const 0)
           (Dec «_w3» One (Const 0)
            (Dec «_w4» One (Const 0)
             (Dec «_w5» One (Const 0)
              (Dec «_w6» One (Const 0)
               (Dec «_w7» One (Const 0)
                (Seq (pan_frame64_while step_nm) (Return (Const 0))))))))))))
Proof
  simp [pan_frame64_body_def, pan_frame64_while_def, pan_frame64_while_body_def, pan_frame64_sh_def]
QED

Theorem read_bytearray_eq_list64[local]:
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

Theorem buf_mem_ok_shift64[local]:
  ∀base dm k.
    buf_mem_ok (base + 64w) dm 65 ∧ k ≤ 64 ⇒
    byte_align (base + n2w (64 + k)) ∈ dm
Proof
  rw [buf_mem_ok_def]
  \\ first_x_assum (qspec_then `k` mp_tac)
  \\ simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem mem_load_byte_buf_65[local]:
  ∀bs base m dm j.
    buf_mem_ok (base + 64w) dm 65 ∧ LENGTH bs = 65 ∧ j < 65 ⇒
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
  \\ qsuff_tac `∃j'. j' < 65 ∧ base + n2w (64 + j) = base + 64w + n2w j'`
  >- metis_tac []
  \\ qexists_tac `j` \\ simp []
QED

(* Helper: store 8 words from «_w0»..«_w7» into BaseAddr+65..128, preserving byte 64 = 0w *)
Theorem pan_store_frame64_eval[local]:
  ∀(s:(64,frame_io) panSem$state) (rf:pan_frame64).
    s.be = F ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 65 ∧
    mem_load_byte s.memory s.memaddrs F (s.base_addr + 64w) = SOME 0w ∧
    FLOOKUP s.locals «_w0» = SOME (ValWord rf.w0) ∧
    FLOOKUP s.locals «_w1» = SOME (ValWord rf.w1) ∧
    FLOOKUP s.locals «_w2» = SOME (ValWord rf.w2) ∧
    FLOOKUP s.locals «_w3» = SOME (ValWord rf.w3) ∧
    FLOOKUP s.locals «_w4» = SOME (ValWord rf.w4) ∧
    FLOOKUP s.locals «_w5» = SOME (ValWord rf.w5) ∧
    FLOOKUP s.locals «_w6» = SOME (ValWord rf.w6) ∧
    FLOOKUP s.locals «_w7» = SOME (ValWord rf.w7) ⇒
    ∃m0 m1 m2 m3 m4 m5 m6 m_out.
      panSem$evaluate (pan_store_le64_prog 65  «_w0», s) = (NONE, s with memory := m0) ∧
      panSem$evaluate (pan_store_le64_prog 73  «_w1», s with memory := m0) = (NONE, s with memory := m1) ∧
      panSem$evaluate (pan_store_le64_prog 81  «_w2», s with memory := m1) = (NONE, s with memory := m2) ∧
      panSem$evaluate (pan_store_le64_prog 89  «_w3», s with memory := m2) = (NONE, s with memory := m3) ∧
      panSem$evaluate (pan_store_le64_prog 97  «_w4», s with memory := m3) = (NONE, s with memory := m4) ∧
      panSem$evaluate (pan_store_le64_prog 105 «_w5», s with memory := m4) = (NONE, s with memory := m5) ∧
      panSem$evaluate (pan_store_le64_prog 113 «_w6», s with memory := m5) = (NONE, s with memory := m6) ∧
      panSem$evaluate (pan_store_le64_prog 121 «_w7», s with memory := m6) = (NONE, s with memory := m_out) ∧
      misc$read_bytearray (s.base_addr + 64w) 65 (mem_load_byte m_out s.memaddrs F) =
        SOME (0w :: pan_frame64_encode rf)
Proof
  rpt strip_tac
  \\ `∀a b:num. a < 200 ∧ b < 200 ∧ a ≠ b ⇒ s.base_addr + n2w a ≠ s.base_addr + n2w b` by (
       PURE_REWRITE_TAC [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, dimword_64] \\ simp [])
  \\ `∀off wnm (w:word64) m.
        65 ≤ off ∧ off ≤ 121 ∧ FLOOKUP s.locals wnm = SOME (ValWord w) ⇒
        ∃m'. panSem$evaluate (pan_store_le64_prog off wnm, s with memory := m) =
               (NONE, s with memory := m') ∧
             (∀a. a < 200 ⇒
                mem_load_byte m' s.memaddrs F (s.base_addr + n2w a) =
                  if off ≤ a ∧ a < off + 8 then SOME (EL (a - off) (w64_to_le8 w))
                  else mem_load_byte m s.memaddrs F (s.base_addr + n2w a))` by (
       rpt strip_tac
       \\ qspecl_then [`s with memory := m`, `off`, `wnm`, `w`] mp_tac pan_store_le64_eval
       \\ simp [dimword_64]
       \\ impl_tac >- (rpt strip_tac
                       \\ qspecl_then [`s.base_addr`, `s.memaddrs`, `off - 64 + j`] mp_tac buf_mem_ok_shift64 \\ simp [])
       \\ strip_tac \\ qexists_tac `m'` \\ simp []
       \\ rpt strip_tac \\ rw []
       >- (first_x_assum (qspec_then `a - off` mp_tac) \\ simp [])
       \\ first_x_assum irule \\ rpt strip_tac
       \\ `a ≠ off + j ∧ off + j < 200` by simp []
       \\ metis_tac [])
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`65`,  `«_w0»`, `rf.w0`, `s.memory`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m0` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`73`,  `«_w1»`, `rf.w1`, `m0`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m1` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`81`,  `«_w2»`, `rf.w2`, `m1`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m2` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`89`,  `«_w3»`, `rf.w3`, `m2`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m3` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`97`,  `«_w4»`, `rf.w4`, `m3`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m4` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`105`, `«_w5»`, `rf.w5`, `m4`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m5` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`113`, `«_w6»`, `rf.w6`, `m5`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m6` strip_assume_tac)
  \\ qpat_assum `∀off wnm w m. _` (qspecl_then [`121`, `«_w7»`, `rf.w7`, `m6`] mp_tac)
  \\ impl_tac >- simp [] \\ disch_then (qx_choose_then `m7` strip_assume_tac)
  \\ qexistsl_tac [`m0`, `m1`, `m2`, `m3`, `m4`, `m5`, `m6`, `m7`]
  \\ rpt conj_tac
  >- (`s with memory := s.memory = s` by simp [panSemTheory.state_component_equality] \\ fs [])
  >- simp [] >- simp [] >- simp [] >- simp [] >- simp [] >- simp [] >- simp []
  \\ `65 = LENGTH (0w :: pan_frame64_encode rf)` by simp [panFrameSpecTheory.pan_frame64_encode_def]
  \\ pop_assum SUBST1_TAC
  \\ irule read_bytearray_eq_list64
  \\ rpt strip_tac
  \\ `s.base_addr + 64w + n2w j = s.base_addr + n2w (64 + j)` by
       simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
  \\ pop_assum SUBST1_TAC
  \\ `j < 65` by fs [panFrameSpecTheory.pan_frame64_encode_def]
  \\ `64 + j < 200` by simp []
  \\ simp []
  \\ Cases_on `j = 0` >- simp []
  \\ `EL j (0w :: pan_frame64_encode rf) = EL (j - 1) (pan_frame64_encode rf)` by (Cases_on `j` \\ fs [])
  \\ pop_assum SUBST1_TAC
  \\ rw [panFrameSpecTheory.pan_frame64_encode_def, rich_listTheory.EL_APPEND1, rich_listTheory.EL_APPEND2]
QED

(* Single-iteration lemma (NO While): handles one full 64B stateful frame cleanly *)
Theorem pan_frame64_iter_step[local]:
  ∀h t wlim outs (st_cur:'st) (step_fn:'st -> pan_frame64 -> 'st # pan_frame64)
   (to_st:'st -> 64 panSem$v) (sh_st:shape)
   step_nm p0 p1 step_body K_step (s:(64,frame_io) panSem$state) wres w0 w1 w2 w3 w4 w5 w6 w7.
    p0 ≠ p1 ∧
    s.be = F ∧
    s.clock ≥ 1 + K_step ∧
    (∀x. shape_of (to_st x) = sh_st) ∧
    s.ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
    s.ffi.ffi_state = <| inputs := h::t; outputs := outs; write_limit := wlim |> ∧
    LENGTH h = 64 ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 65 ∧
    FLOOKUP s.locals «_st»  = SOME (to_st st_cur) ∧
    FLOOKUP s.locals «_res» = SOME wres ∧ shape_of wres = Comb [sh_st; pan_frame64_sh] ∧
    FLOOKUP s.locals «_w0» = SOME w0 ∧ shape_of w0 = One ∧
    FLOOKUP s.locals «_w1» = SOME w1 ∧ shape_of w1 = One ∧
    FLOOKUP s.locals «_w2» = SOME w2 ∧ shape_of w2 = One ∧
    FLOOKUP s.locals «_w3» = SOME w3 ∧ shape_of w3 = One ∧
    FLOOKUP s.locals «_w4» = SOME w4 ∧ shape_of w4 = One ∧
    FLOOKUP s.locals «_w5» = SOME w5 ∧ shape_of w5 = One ∧
    FLOOKUP s.locals «_w6» = SOME w6 ∧ shape_of w6 = One ∧
    FLOOKUP s.locals «_w7» = SOME w7 ∧ shape_of w7 = One ∧
    FLOOKUP s.code step_nm = SOME ([(p0, sh_st); (p1, pan_frame64_sh)], step_body, Comb [sh_st; pan_frame64_sh]) ∧
    (∀x f (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s.code ∧ st.structs = s.structs ∧
       FLOOKUP st.locals p0 = SOME (to_st x) ∧ FLOOKUP st.locals p1 = SOME (pan_frame64_v f) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v to_st pan_frame64_v (step_fn x f))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ⇒
    let (st_next, resp) = step_fn st_cur (pan_frame64_decode h) in
    let out_f = pan_frame64_encode resp in
      ∃res s1 ev_r ev_s.
        panSem$evaluate (pan_frame64_while_body step_nm, s) = (res, s1) ∧
        s1.clock ≥ s.clock - (1 + K_step) ∧
        s1.be = F ∧ s1.base_addr = s.base_addr ∧ s1.memaddrs = s.memaddrs ∧
        s1.code = s.code ∧ s1.structs = s.structs ∧
        s1.ffi.oracle = s.ffi.oracle ∧
        s1.ffi.io_events = s.ffi.io_events ++ [ev_r; ev_s] ∧
        ¬event_is_err 64 ev_r ∧
        sent_frames_of 64 «send64» [ev_r] = [] ∧
        FLOOKUP s1.locals «_st» = SOME (to_st st_next) ∧
        FLOOKUP s1.locals «_res» = SOME (pair_v to_st pan_frame64_v (st_next, resp)) ∧
        FLOOKUP s1.locals «_w0» = SOME (ValWord resp.w0) ∧
        FLOOKUP s1.locals «_w1» = SOME (ValWord resp.w1) ∧
        FLOOKUP s1.locals «_w2» = SOME (ValWord resp.w2) ∧
        FLOOKUP s1.locals «_w3» = SOME (ValWord resp.w3) ∧
        FLOOKUP s1.locals «_w4» = SOME (ValWord resp.w4) ∧
        FLOOKUP s1.locals «_w5» = SOME (ValWord resp.w5) ∧
        FLOOKUP s1.locals «_w6» = SOME (ValWord resp.w6) ∧
        FLOOKUP s1.locals «_w7» = SOME (ValWord resp.w7) ∧
        (case wlim of
           NONE =>
             res = NONE ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := NONE |> ∧
             ¬event_is_err 64 ev_s ∧
             sent_frames_of 64 «send64» [ev_s] = [out_f]
         | SOME (SUC k) =>
             res = NONE ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := SOME k |> ∧
             ¬event_is_err 64 ev_s ∧
             sent_frames_of 64 «send64» [ev_s] = [out_f]
         | SOME 0 =>
             res = SOME Break ∧
             s1.ffi.ffi_state = <| inputs := t; outputs := outs ++ [out_f]; write_limit := SOME 0 |> ∧
             event_is_err 64 ev_s ∧
             sent_frames_of 64 «send64» [ev_s] = [out_f])
Proof
  rpt strip_tac
  \\ qabbrev_tac `req = pan_frame64_decode h`
  \\ `∃st_next resp. step_fn st_cur req = (st_next, resp)` by metis_tac [pairTheory.PAIR]
  \\ qabbrev_tac `out_f = pan_frame64_encode resp`
  \\ `LENGTH out_f = 64` by simp [Abbr `out_f`, panFrameSpecTheory.pan_frame64_encode_def]
  \\ `∃bs0. misc$read_bytearray (s.base_addr + 64w) 65 (mem_load_byte s.memory s.memaddrs F) = SOME bs0 ∧
            LENGTH bs0 = 65` by (
       qspecl_then [`65`, `s.base_addr + 64w`, `s.memory`, `s.memaddrs`] mp_tac read_bytearray_buf_ok
       \\ impl_tac >- fs [buf_mem_ok_def]
       \\ strip_tac \\ qexists_tac `bs` \\ simp [])
  \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte s.memory s.memaddrs F) = SOME []`
       by simp [miscTheory.read_bytearray_def]
  \\ qabbrev_tac `ev_r = IO_event (ExtCall «recv64») [] (ZIP (bs0, 0w::h))`
  \\ qabbrev_tac `ffi1 = s.ffi with <| ffi_state := <| inputs := t; outputs := outs; write_limit := wlim |>;
                                       io_events := s.ffi.io_events ++ [ev_r] |>`
  \\ qabbrev_tac `m1 = panSem$write_bytearray (s.base_addr + 64w) (0w::h) s.memory s.memaddrs F`
  \\ `∀j. j < 65 ⇒ mem_load_byte m1 s.memaddrs F (s.base_addr + n2w (64 + j)) = SOME (EL j (0w::h))` by (
       rpt strip_tac
       \\ qspecl_then [`0w::h`, `s.base_addr`, `s.memory`, `s.memaddrs`, `j`] mp_tac mem_load_byte_buf_65
       \\ simp [Abbr `m1`])
  \\ `mem_load_byte m1 s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
       qpat_x_assum `∀j. j < 65 ⇒ _` (qspec_then `0` mp_tac) \\ simp [])
  \\ `∀off_k lc.
        off_k < 8 ⇒
        panSem$eval (s with <| locals := lc; memory := m1; ffi := ffi1 |>) (pan_load_le64_exp (65 + 8 * off_k)) =
          SOME (ValWord (le8_to_w64
            (EL (8 * off_k) h) (EL (8 * off_k + 1) h) (EL (8 * off_k + 2) h) (EL (8 * off_k + 3) h)
            (EL (8 * off_k + 4) h) (EL (8 * off_k + 5) h) (EL (8 * off_k + 6) h) (EL (8 * off_k + 7) h)))` by (
       rpt strip_tac \\ irule pan_load_le64_eval \\ simp [dimword_64]
       \\ qpat_x_assum `∀j. j < 65 ⇒ _` (fn th =>
            mp_tac (Q.SPEC `SUC (8 * off_k)` th) \\ mp_tac (Q.SPEC `SUC (8 * off_k + 1)` th) \\
            mp_tac (Q.SPEC `SUC (8 * off_k + 2)` th) \\ mp_tac (Q.SPEC `SUC (8 * off_k + 3)` th) \\
            mp_tac (Q.SPEC `SUC (8 * off_k + 4)` th) \\ mp_tac (Q.SPEC `SUC (8 * off_k + 5)` th) \\
            mp_tac (Q.SPEC `SUC (8 * off_k + 6)` th) \\ mp_tac (Q.SPEC `SUC (8 * off_k + 7)` th))
       \\ simp [arithmeticTheory.ADD1])
  \\ `panSem$eval (s with <| memory := m1; ffi := ffi1 |>) (pan_load_le64_exp 65) =
        SOME (ValWord (le8_to_w64 (HD h) (EL 1 h) (EL 2 h) (EL 3 h) (EL 4 h) (EL 5 h) (EL 6 h) (EL 7 h)))` by (
       qpat_x_assum `∀off_k lc. _` (qspecl_then [`0`, `s.locals`] mp_tac)
       \\ `s with <| locals := s.locals; memory := m1; ffi := ffi1 |> = s with <| memory := m1; ffi := ffi1 |>` by
            simp [panSemTheory.state_component_equality]
       \\ pop_assum SUBST1_TAC \\ simp [])
  \\ qpat_x_assum `∀off_k lc. _` (fn th =>
       EVERY (map (fn k => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC k th)))
                  [`1`, `2`, `3`, `4`, `5`, `6`, `7`]))
  \\ qabbrev_tac `lc_in = s.locals |+ («_w0», ValWord req.w0) |+ («_w1», ValWord req.w1)
                                   |+ («_w2», ValWord req.w2) |+ («_w3», ValWord req.w3)
                                   |+ («_w4», ValWord req.w4) |+ («_w5», ValWord req.w5)
                                   |+ («_w6», ValWord req.w6) |+ («_w7», ValWord req.w7)`
  \\ qabbrev_tac `st_call = s with <| locals := FEMPTY |++ [(p0, to_st st_cur); (p1, pan_frame64_v req)];
                                      memory := m1; clock := s.clock - 1; ffi := ffi1 |>`
  \\ `∃st'. panSem$evaluate (step_body, st_call) = (SOME (Return (pair_v to_st pan_frame64_v (st_next, resp))), st') ∧
            st'.clock ≥ st_call.clock - K_step ∧ same_non_locals st' st_call` by (
       qpat_x_assum `∀x f st. _` (qspecl_then [`st_cur`, `req`, `st_call`] mp_tac)
       \\ simp [Abbr `st_call`, FUPDATE_LIST_THM, FLOOKUP_UPDATE])
  \\ qabbrev_tac `lc_out = lc_in |+ («_res», pair_v to_st pan_frame64_v (st_next, resp))
                                 |+ («_st», to_st st_next)
                                 |+ («_w0», ValWord resp.w0) |+ («_w1», ValWord resp.w1)
                                 |+ («_w2», ValWord resp.w2) |+ («_w3», ValWord resp.w3)
                                 |+ («_w4», ValWord resp.w4) |+ («_w5», ValWord resp.w5)
                                 |+ («_w6», ValWord resp.w6) |+ («_w7», ValWord resp.w7)`
  \\ `st' with locals := lc_out = s with <| locals := lc_out; memory := m1; clock := st'.clock; ffi := ffi1 |>` by (
       fs [same_non_locals_def, Abbr `st_call`, panSemTheory.state_component_equality])
  \\ qspecl_then [`s with <| locals := lc_out; memory := m1; clock := st'.clock; ffi := ffi1 |>`, `resp`]
       mp_tac pan_store_frame64_eval
  \\ impl_tac >- simp [Abbr `lc_out`, FLOOKUP_UPDATE]
  \\ simp [] \\ strip_tac
  \\ `DROP 65 bs0 = []` by simp [listTheory.DROP_LENGTH_TOO_LONG]
  \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte m_out s.memaddrs F) = SOME []`
       by simp [miscTheory.read_bytearray_def]
  \\ `¬event_is_err 64 ev_r ∧ sent_frames_of 64 «send64» [ev_r] = []` by (
       simp [Abbr `ev_r`, panFrameSpecTheory.event_is_err_def, panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP]
       \\ Cases_on `bs0` \\ fs [])
  \\ fs [Abbr `st_call`, Abbr `lc_out`, Abbr `lc_in`, Abbr `req`,
         pan_frame64_v_def, pan_frame64_sh_def, panFrameSpecTheory.pan_frame64_decode_def,
         pair_v_def, w64_v_def]
  \\ simp [pan_frame64_while_body_def, panLangTheory.nested_seq_def, panSemTheory.evaluate_def,
           panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
           integer_wordTheory.i2w_pos, asmTheory.word_cmp_def, ffiTheory.call_FFI_def,
           panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.is_valid_value_def,
           panSemTheory.set_kvar_def, panSemTheory.set_var_def, FLOOKUP_UPDATE,
           panSemTheory.lookup_code_def, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate,
           shape_of_simps, panSemTheory.shape_of_def,
           listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
  \\ Cases_on `wlim`
  >- (
    `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (0w::out_f) m_out s.memaddrs F)
       s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
         qspecl_then [`0w::out_f`, `s.base_addr`, `m_out`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_65 \\ simp [])
    \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
             panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
             integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
             listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
    \\ simp [FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP,
             pair_v_def, pan_frame64_v_def, w64_v_def, listTheory.TAKE_LENGTH_TOO_LONG])
  \\ Cases_on `x`
  >- (
    `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (1w::out_f) m_out s.memaddrs F)
       s.memaddrs F (s.base_addr + 64w) = SOME 1w` by (
         qspecl_then [`1w::out_f`, `s.base_addr`, `m_out`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_65 \\ simp [])
    \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
             panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
             integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
             listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
    \\ simp [FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP,
             pair_v_def, pan_frame64_v_def, w64_v_def, listTheory.TAKE_LENGTH_TOO_LONG])
  \\ `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (0w::out_f) m_out s.memaddrs F)
        s.memaddrs F (s.base_addr + 64w) = SOME 0w` by (
       qspecl_then [`0w::out_f`, `s.base_addr`, `m_out`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_65 \\ simp [])
  \\ simp [Abbr `ffi1`, panFrameSpecTheory.frame_ffi_oracle_def, panSemTheory.evaluate_def,
           panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
           integer_wordTheory.i2w_pos, asmTheory.word_cmp_def,
           listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
  \\ simp [FLOOKUP_UPDATE, panFrameSpecTheory.event_is_err_def,
           panFrameSpecTheory.sent_frames_of_def, listTheory.MAP_ZIP,
           pair_v_def, pan_frame64_v_def, w64_v_def, listTheory.TAKE_LENGTH_TOO_LONG]
QED

Theorem pan_frame64_while_eval:
  ∀inps wlim outs (st_cur:'st) (step_fn:'st -> pan_frame64 -> 'st # pan_frame64)
   (to_st:'st -> 64 panSem$v) (sh_st:shape)
   step_nm p0 p1 step_body K_step (s:(64,frame_io) panSem$state) wres w0 w1 w2 w3 w4 w5 w6 w7.
    p0 ≠ p1 ∧
    s.be = F ∧
    (∀x. shape_of (to_st x) = sh_st) ∧
    s.ffi.oracle = frame_ffi_oracle 64 «recv64» «send64» ∧
    s.ffi.ffi_state = <| inputs := inps; outputs := outs; write_limit := wlim |> ∧
    buf_mem_ok (s.base_addr + 64w) s.memaddrs 65 ∧
    FLOOKUP s.locals «_st» = SOME (to_st st_cur) ∧
    FLOOKUP s.locals «_res» = SOME wres ∧ shape_of wres = Comb [sh_st; pan_frame64_sh] ∧
    FLOOKUP s.locals «_w0» = SOME w0 ∧ shape_of w0 = One ∧
    FLOOKUP s.locals «_w1» = SOME w1 ∧ shape_of w1 = One ∧
    FLOOKUP s.locals «_w2» = SOME w2 ∧ shape_of w2 = One ∧
    FLOOKUP s.locals «_w3» = SOME w3 ∧ shape_of w3 = One ∧
    FLOOKUP s.locals «_w4» = SOME w4 ∧ shape_of w4 = One ∧
    FLOOKUP s.locals «_w5» = SOME w5 ∧ shape_of w5 = One ∧
    FLOOKUP s.locals «_w6» = SOME w6 ∧ shape_of w6 = One ∧
    FLOOKUP s.locals «_w7» = SOME w7 ∧ shape_of w7 = One ∧
    FLOOKUP s.code step_nm = SOME ([(p0, sh_st); (p1, pan_frame64_sh)], step_body, Comb [sh_st; pan_frame64_sh]) ∧
    (∀x f (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s.code ∧ st.structs = s.structs ∧
       FLOOKUP st.locals p0 = SOME (to_st x) ∧ FLOOKUP st.locals p1 = SOME (pan_frame64_v f) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v to_st pan_frame64_v (step_fn x f))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ∧
    EVERY (λf. LENGTH f = 64) inps ⇒
    ∃k s' ev_new.
      panSem$evaluate (pan_frame64_while step_nm, s with clock := k) = (NONE, s') ∧
      s'.ffi.io_events = s.ffi.io_events ++ ev_new ∧
      stop_after_err 64 ev_new ∧
      (wlim = NONE ⇒ ∃e. MEM e ev_new ∧ event_is_err 64 e) ∧
      sent_frames_of 64 «send64» ev_new =
        limit_frames wlim (SND (frame64_run step_fn st_cur inps))
Proof
  Induct_on `inps`
  >- (
    rpt strip_tac
    \\ `∃bs. misc$read_bytearray (s.base_addr + 64w) 65 (mem_load_byte s.memory s.memaddrs F) = SOME bs ∧
             LENGTH bs = 65` by (
         qspecl_then [`65`, `s.base_addr + 64w`, `s.memory`, `s.memaddrs`] mp_tac read_bytearray_buf_ok
         \\ impl_tac >- fs [buf_mem_ok_def]
         \\ strip_tac \\ qexists_tac `bs` \\ simp [])
    \\ `misc$read_bytearray s.base_addr 0 (mem_load_byte s.memory s.memaddrs F) = SOME []`
         by simp [miscTheory.read_bytearray_def]
    \\ Cases_on `bs` \\ fs []
    \\ `mem_load_byte (panSem$write_bytearray (s.base_addr + 64w) (1w::t) s.memory s.memaddrs F)
          s.memaddrs F (s.base_addr + 64w) = SOME 1w` by (
         qspecl_then [`1w::t`, `s.base_addr`, `s.memory`, `s.memaddrs`, `0`] mp_tac mem_load_byte_buf_65
         \\ simp [])
    \\ qabbrev_tac `ev_eof = IO_event (ExtCall «recv64») [] (ZIP (h::t, 1w::t))`
    \\ `panSem$evaluate (pan_frame64_while_body step_nm, s with clock := 0) =
          (SOME Break,
           s with <| memory := panSem$write_bytearray (s.base_addr + 64w) (1w::t) s.memory s.memaddrs F;
                     clock := 0;
                     ffi := s.ffi with io_events := s.ffi.io_events ++ [ev_eof] |>)` by (
         simp [pan_frame64_while_body_def, panLangTheory.nested_seq_def, panSemTheory.evaluate_def,
               panSemTheory.eval_def, OPT_MMAP_def, wordSemTheory.word_op_def,
               integer_wordTheory.i2w_pos, asmTheory.word_cmp_def, ffiTheory.call_FFI_def,
               panFrameSpecTheory.frame_ffi_oracle_def, Abbr `ev_eof`,
               panSemTheory.state_component_equality, ffiTheory.ffi_state_component_equality])
    \\ qexists_tac `1`
    \\ simp [pan_frame64_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ TRY (qexists_tac `[ev_eof]`)
    \\ simp [Abbr `ev_eof`, panFrameSpecTheory.stop_after_err_def, panFrameSpecTheory.event_is_err_def,
             panFrameSpecTheory.sent_frames_of_def, panFrameSpecTheory.frame64_run_def,
             panFrameSpecTheory.frame_run_def]
    \\ Cases_on `wlim` \\ simp [panFrameSpecTheory.limit_frames_def])
  \\ rpt strip_tac \\ fs []
  \\ `∃st_next resp. step_fn st_cur (pan_frame64_decode h) = (st_next, resp)` by metis_tac [pairTheory.PAIR]
  \\ Cases_on `wlim = SOME 0`
  >- (
    rveq
    \\ qspecl_then [`h`, `inps`, `SOME 0`, `outs`, `st_cur`, `step_fn`, `to_st`, `sh_st`, `step_nm`,
                    `p0`, `p1`, `step_body`, `K_step`, `s with clock := 1 + K_step`,
                    `wres`, `w0`, `w1`, `w2`, `w3`, `w4`, `w5`, `w6`, `w7`]
         mp_tac pan_frame64_iter_step
    \\ impl_tac >- (simp [] \\ rpt strip_tac \\ metis_tac [])
    \\ simp [LET_THM] \\ strip_tac
    \\ qexists_tac `SUC (1 + K_step)`
    \\ simp [pan_frame64_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ TRY (qexists_tac `[ev_r; ev_s]`)
    \\ simp [panFrameSpecTheory.stop_after_err_def,
             panFrameSpecTheory.frame64_run_def,
             panFrameSpecTheory.limit_frames_def])
  \\ qspecl_then [`h`, `inps`, `wlim`, `outs`, `st_cur`, `step_fn`, `to_st`, `sh_st`, `step_nm`,
                  `p0`, `p1`, `step_body`, `K_step`, `s with clock := 1 + K_step`,
                  `wres`, `w0`, `w1`, `w2`, `w3`, `w4`, `w5`, `w6`, `w7`]
       mp_tac pan_frame64_iter_step
  \\ impl_tac >- (simp [] \\ rpt strip_tac \\ metis_tac [])
  \\ simp [LET_THM] \\ strip_tac
  \\ Cases_on `wlim` \\ TRY (Cases_on `x`) \\ fs []
  \\ (
    qabbrev_tac `wlim_next = s1.ffi.ffi_state.write_limit`
    \\ last_x_assum (qspecl_then
         [`wlim_next`, `outs ++ [pan_frame64_encode resp]`, `st_next`, `step_fn`, `to_st`, `sh_st`,
          `step_nm`, `p0`, `p1`, `step_body`, `K_step`, `s1`,
          `pair_v to_st pan_frame64_v (st_next, resp)`,
          `ValWord resp.w0`, `ValWord resp.w1`, `ValWord resp.w2`, `ValWord resp.w3`,
          `ValWord resp.w4`, `ValWord resp.w5`, `ValWord resp.w6`, `ValWord resp.w7`] mp_tac)
    \\ impl_tac >- (simp [Abbr `wlim_next`, shape_of_simps, panSemTheory.shape_of_def, pair_v_def] \\ rpt strip_tac \\ metis_tac [])
    \\ strip_tac
    \\ qpat_x_assum `evaluate (pan_frame64_while step_nm, _) = (NONE, _)` (fn th =>
         mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] panPropsTheory.evaluate_add_clock_eq) th))
    \\ simp [] \\ disch_then (qspec_then `s1.clock` assume_tac)
    \\ qpat_x_assum `evaluate (pan_frame64_while_body step_nm, _) = (NONE, s1)` (fn th =>
         mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] panPropsTheory.evaluate_add_clock_eq) th))
    \\ simp [] \\ disch_then (qspec_then `k` assume_tac)
    \\ qexists_tac `SUC (1 + K_step + k)`
    \\ simp [pan_frame64_while_def, Once panSemTheory.evaluate_def, panSemTheory.eval_def,
             integer_wordTheory.i2w_pos, panSemTheory.dec_clock_def, panSemTheory.fix_clock_evaluate]
    \\ `s1 with clock := s1.clock + k = s1 with clock := k + s1.clock` by
         simp [panSemTheory.state_component_equality]
    \\ fs [pan_frame64_while_def]
    \\ TRY (qexists_tac `[ev_r; ev_s] ++ ev_new`)
    \\ fs [panFrameSpecTheory.stop_after_err_def, panFrameSpecTheory.sent_frames_of_append,
           panFrameSpecTheory.frame64_run_def,
           panFrameSpecTheory.limit_frames_def, Abbr `wlim_next`]
    \\ rfs [] \\ metis_tac [])
QED

Theorem eval_shape_val_any:
  ∀sh. no_named sh ⇒
    ∃v. (∀(s:(64,frame_io) panSem$state). panSem$eval s (shape_val sh) = SOME v) ∧
        shape_of v = sh
Proof
  ho_match_mp_tac hol2panCoreTheory.no_named_ind
  \\ rw [hol2panCoreTheory.no_named_def, panLangTheory.shape_val_def, panSemTheory.eval_def]
  >- simp [panSemTheory.shape_of_def]
  \\ `∃vs. (∀(s:(64,frame_io) panSem$state). OPT_MMAP (panSem$eval s) (shape_vals shs) = SOME vs) ∧
           MAP shape_of vs = shs` by (
       Induct_on `shs` \\ rw [panLangTheory.shape_val_def, OPT_MMAP_def]
       \\ `∃v. (∀(s:(64,frame_io) panSem$state). panSem$eval s (shape_val h) = SOME v) ∧ shape_of v = h` by metis_tac []
       \\ `∃t. (∀(s:(64,frame_io) panSem$state). OPT_MMAP (panSem$eval s) (shape_vals shs) = SOME t) ∧ MAP shape_of t = shs` by metis_tac []
       \\ qexists_tac `v::t` \\ simp [])
  \\ qexists_tac `RStruct vs`
  \\ CONV_TAC (DEPTH_CONV ETA_CONV)
  \\ simp [panSemTheory.shape_of_def]
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp []
QED

Theorem pan_frame64_semantics_decls:
  ∀io (init_st:'st) (step_fn:'st -> pan_frame64 -> 'st # pan_frame64)
   (to_st:'st -> 64 panSem$v) (sh_st:shape) init_exp
   step_nm p0 p1 step_body K_step decls (s:(64,frame_io) panSem$state) s_init.
    decs_stcnames [] decls = SOME [] ∧
    evaluate_decls (s with structs := []) decls = SOME s_init ∧
    p0 ≠ p1 ∧
    s_init.be = F ∧
    no_named sh_st ∧
    (∀x. shape_of (to_st x) = sh_st) ∧
    (∀(st:(64,frame_io) panSem$state). panSem$eval st init_exp = SOME (to_st init_st)) ∧
    io.outputs = [] ∧
    s_init.ffi = frame64_ffi io ∧
    buf_mem_ok (s_init.base_addr + 64w) s_init.memaddrs 65 ∧
    FLOOKUP s_init.code «main» = SOME ([], pan_frame64_body step_nm sh_st init_exp, One) ∧
    FLOOKUP s_init.code step_nm = SOME ([(p0, sh_st); (p1, pan_frame64_sh)], step_body, Comb [sh_st; pan_frame64_sh]) ∧
    (∀x f (st:(64,frame_io) panSem$state).
       st.clock ≥ K_step ∧ st.code = s_init.code ∧ st.structs = s_init.structs ∧
       FLOOKUP st.locals p0 = SOME (to_st x) ∧ FLOOKUP st.locals p1 = SOME (pan_frame64_v f) ⇒
       ∃st'. panSem$evaluate (step_body, st) =
               (SOME (Return (pair_v to_st pan_frame64_v (step_fn x f))), st') ∧
             st'.clock ≥ st.clock - K_step ∧ same_non_locals st' st) ∧
    EVERY (λf. LENGTH f = 64) io.inputs ⇒
    ∃evs.
      panSem$semantics_decls s «main» decls = Terminate Success evs ∧
      panSem$semantics_decls s «main» decls ≠ Fail ∧
      stop_after_err 64 evs ∧
      (io.write_limit = NONE ⇒ ∃e. MEM e evs ∧ event_is_err 64 e) ∧
      sent_frames_of 64 «send64» evs =
        limit_frames io.write_limit (SND (frame64_run step_fn init_st io.inputs))
Proof
  rw [panSemTheory.semantics_decls_def]
  \\ `∃v_st0. (∀(st:(64,frame_io) panSem$state). panSem$eval st (shape_val sh_st) = SOME v_st0) ∧
              shape_of v_st0 = sh_st` by (irule eval_shape_val_any \\ simp [])
  \\ `∃v_f0. (∀(st:(64,frame_io) panSem$state). panSem$eval st (shape_val pan_frame64_sh) = SOME v_f0) ∧
             shape_of v_f0 = pan_frame64_sh` by (
       irule eval_shape_val_any \\ simp [pan_frame64_sh_def, hol2panCoreTheory.no_named_def])
  \\ qabbrev_tac `lc0 = FEMPTY |+ («_st», to_st init_st)
                               |+ («_res», RStruct [v_st0; v_f0])
                               |+ («_w0», ValWord (0w:word64)) |+ («_w1», ValWord (0w:word64))
                               |+ («_w2», ValWord (0w:word64)) |+ («_w3», ValWord (0w:word64))
                               |+ («_w4», ValWord (0w:word64)) |+ («_w5», ValWord (0w:word64))
                               |+ («_w6», ValWord (0w:word64)) |+ («_w7», ValWord (0w:word64))`
  \\ qspecl_then [`io.inputs`, `io.write_limit`, `[]:word8 list list`, `init_st`, `step_fn`, `to_st`, `sh_st`,
                  `step_nm`, `p0`, `p1`, `step_body`, `K_step`, `s_init with locals := lc0`,
                  `RStruct [v_st0; v_f0]`,
                  `ValWord (0w:word64)`, `ValWord (0w:word64)`, `ValWord (0w:word64)`, `ValWord (0w:word64)`,
                  `ValWord (0w:word64)`, `ValWord (0w:word64)`, `ValWord (0w:word64)`, `ValWord (0w:word64)`]
       mp_tac pan_frame64_while_eval
  \\ impl_tac
  >- (
    simp [Abbr `lc0`, panFrameSpecTheory.frame64_ffi_def, ffiTheory.initial_ffi_state_def,
          FLOOKUP_UPDATE, shape_of_simps, panSemTheory.shape_of_def, panFrameSpecTheory.frame_io_component_equality]
    \\ rpt strip_tac \\ metis_tac [])
  \\ strip_tac
  \\ `panSem$evaluate (Call NONE «main» [], s_init with clock := SUC k) =
        (SOME (Return (ValWord 0w)), empty_locals s')` by (
       fs [panSemTheory.evaluate_def, OPT_MMAP_def, panSemTheory.lookup_code_def,
           panSemTheory.dec_clock_def, pan_frame64_body_eq_while, panSemTheory.eval_def,
           integer_wordTheory.i2w_pos, shape_of_simps, panSemTheory.shape_of_def,
           panSemTheory.fix_clock_evaluate, FUPDATE_LIST_THM, panLangTheory.size_of_sh_with_ctxt_def,
           panSemTheory.empty_locals_def])
  \\ drule panFrame16RunnerTheory.pan_semantics_from_return
  \\ strip_tac
  \\ qexists_tac `(empty_locals s').ffi.io_events`
  \\ fs [panSemTheory.empty_locals_def, panFrameSpecTheory.frame64_ffi_def,
         ffiTheory.initial_ffi_state_def]
QED
