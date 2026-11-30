(*
  panCompileLift: Generic Zero-GC Pancake-to-ARM64 Compilation Lift Theorem.

  Bridges `pan_to_targetProof$pan_to_target_compile_semantics` +
  `extend_with_resource_limit_elim` + `panArm8Erasure$machine_sem_real_eq_exact` +
  `panSlotUtil$pan_slot_installed_exact` ONCE for BOTH 16-byte and 64-byte
  zero-GC Pancake binaries (`gc_kind := None`, `code_bytes <= 16,384`,
  `smax < 32000`, zero `Resource_limit_hit` escape!).
*)
Theory panCompileLift
Ancestors
  hol2panCore panShimSpec panFrameSpec panCompileCv
  panArm8Erasure panShimProof panSlotUtil
  panLang panSem pan_globals pan_to_word pan_to_wordProof pan_to_target pan_to_targetProof
  backend backendProof arm8_config arm8_configProof arm8_target
  lab_to_targetProof stack_removeProof crep_to_loopProof
  targetSem targetProps semanticsProps alignment words arithmetic list pred_set ffi
Libs
  preamble blastLib wordsLib

Theorem pan_stack_not_in_heap_addrs:
  PAN_STACK ∉ stack_removeProof$addresses PAN_HEAP 32768
Proof
  simp [stack_removeProofTheory.addresses_thm, PAN_STACK_def, PAN_HEAP_def, bytes_in_word_64]
  \\ rpt strip_tac
  \\ qabbrev_tac `wi = (n2w i : word64)`
  \\ `wi <₊ 32768w` by simp [Abbr `wi`, wordsTheory.WORD_LO, w2n_n2w_64]
  \\ blastLib.FULL_BBLAST_TAC
QED

Theorem pan_globals_allocatable_empty:
  ∀(s:(64,'ffi) panSem$state) pan_code.
    dec_shapes pan_code = [] ∧
    decs_stcnames [] pan_code = SOME [] ∧
    s.top_addr = PAN_STACK ∧
    s.memaddrs = stack_removeProof$addresses PAN_HEAP 32768 ⇒
    pan_to_wordProof$globals_allocatable s pan_code
Proof
  rw [pan_to_wordProofTheory.globals_allocatable_def, stack_removeProofTheory.addresses_def,
      pan_stack_not_in_heap_addrs, dimword_64]
QED

Theorem pan_erase_mc_init_ok_slot:
  ∀cb_begin cb_end bm_end sn rn B ffi_if inst_if oracle.
    slot_layout_ok cb_begin cb_end bm_end ⇒
    mc_init_ok arm8_config (backend$set_oracle pan_arm8_config oracle)
      (erase_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if))
Proof
  rpt strip_tac
  \\ qspecl_then [`cb_end`, `bm_end`, `[ffi$ExtCall sn; ffi$ExtCall rn]`, `B`, `ffi_if`, `inst_if`]
       mp_tac erase_mc_init_ok_slot
  \\ simp [backendProofTheory.mc_init_ok_def, backendTheory.set_oracle_def,
           panCompileCvTheory.pan_arm8_config_def]
QED

Theorem pan_slot_read_limits_gt_32000:
  ∀cb_end bm_end sn rn B ffi_if inst_if oracle ms1.
    ms1.REG 1w = PAN_HEAP ∧
    ms1.REG 2w = PAN_STACK ∧
    ms1.REG 3w = PAN_STACKEND ⇒
    32000 < FST (backendProof$read_limits arm8_config (backend$set_oracle pan_arm8_config oracle)
                   (erase_mc B (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if))
                   (erase ms1))
Proof
  rpt strip_tac
  \\ simp [backendProofTheory.read_limits_def, erase_mc_def, pan_mc_slot_def,
           arm8_target_exact_def, arm8_targetTheory.arm8_target_def, erase_fields,
           backendTheory.set_oracle_def, panCompileCvTheory.pan_arm8_config_def]
  \\ EVAL_TAC
  \\ fs [PAN_HEAP_def, PAN_STACK_def, PAN_STACKEND_def]
  \\ EVAL_TAC
QED

Theorem pan_slot_heap_arith[local]:
  0w <₊ PAN_HEAP ∧
  PAN_HEAP <₊ PAN_STACK ∧
  w2n (PAN_STACK + -1w * PAN_HEAP) DIV 8 = 32768 ∧
  PAN_HEAP + bytes_in_word * 32768w = PAN_STACK ∧
  aligned 4 (PAN_STACK + -1w * PAN_HEAP) ∧
  PAN_HEAP + bytes_in_word * n2w stack_remove$max_stack_alloc ≤₊ PAN_STACK ∧
  PAN_STACK ≤₊ PAN_STACKEND - bytes_in_word * n2w stack_remove$max_stack_alloc ∧
  w2n (PAN_STACK + -1w * PAN_HEAP) ≤
    w2n (bytes_in_word:word64) * (2 * data_to_word$max_heap_limit 64 pan_arm8_config.data_conf - 1) ∧
  w2n (bytes_in_word:word64) * (2 * data_to_word$max_heap_limit 64 pan_arm8_config.data_conf - 1) < dimword (:64)
Proof
  simp [PAN_HEAP_def, PAN_STACK_def, PAN_STACKEND_def, bytes_in_word_64,
        panCompileCvTheory.pan_arm8_config_def]
  \\ EVAL_TAC
QED

Theorem compile_prog_max_mc_cong:
  ∀c mc1 mc2 pan_code.
    mc1.target.config = mc2.target.config ⇒
    pan_to_targetProof$compile_prog_max c mc1 pan_code =
    pan_to_targetProof$compile_prog_max c mc2 pan_code
Proof
  rw [pan_to_targetProofTheory.compile_prog_max_def]
QED

Definition pan_init_state_def:
  pan_init_state (mem:word64 -> word8) (ffi:'ffi ffi_state) : (64,'ffi) panSem$state =
    <| locals      := FEMPTY
     ; globals     := FEMPTY
     ; code        := FEMPTY
     ; structs     := []
     ; eshapes     := FEMPTY
     ; memory      := (λa. panSem$Word (mem_dword mem (byte_align a)))
     ; memaddrs    := stack_removeProof$addresses PAN_HEAP 32768
     ; sh_memaddrs := ∅
     ; clock       := 0
     ; be          := F
     ; ffi         := ffi
     ; base_addr   := PAN_HEAP
     ; top_addr    := PAN_STACK |>
End

Definition pan_compiled_slot_ok_def:
  pan_compiled_slot_ok (sn:mlstring) (rn:mlstring) pan_code code data info smax oracle mc0 ⇔
    mc0.target.config = arm8_config ∧
    pan_to_targetProof$compile_prog_max (backend$set_oracle pan_arm8_config oracle) mc0 pan_code =
      (SOME (code, data, info), SOME smax) ∧
    smax < 32000 ∧
    pancake_good_code pan_code ∧
    distinct_params (functions pan_code) ∧
    ALL_DISTINCT (MAP FST (functions pan_code)) ∧
    size_of_eids pan_code < dimword (:64) ∧
    dec_shapes pan_code = [] ∧
    decs_stcnames [] pan_code = SOME [] ∧
    info.lab_conf.shmem_extra = [] ∧
    ffinames_to_string_list (the [] info.lab_conf.ffi_names) = [sn; rn]
End

Theorem pan_compile_exact_slot:
  ∀shim_ws sn rn pan_code code data info smax oracle mc0 ms0 (ffi:'ffi ffi_state) ffi_if inst_if evs.
    shim_common_words_ok shim_ws ∧
    mc0.target.config = arm8_config ∧
    pan_to_targetProof$compile_prog_max (backend$set_oracle pan_arm8_config oracle) mc0 pan_code =
      (SOME (code, data, info), SOME smax) ∧
    smax < 32000 ∧
    pancake_good_code pan_code ∧
    distinct_params (functions pan_code) ∧
    ALL_DISTINCT (MAP FST (functions pan_code)) ∧
    size_of_eids pan_code < dimword (:64) ∧
    dec_shapes pan_code = [] ∧
    decs_stcnames [] pan_code = SOME [] ∧
    info.lab_conf.shmem_extra = [] ∧
    ffinames_to_string_list (the [] info.lab_conf.ffi_names) = [sn; rn] ∧
    pan_slot_loaded shim_ws code data ms0 ∧
    real_interfer_ok_slot (slot_cb_end (LENGTH code)) (slot_bm_buf_end (LENGTH data))
      (slot_cbspace (LENGTH code)) [ExtCall sn; ExtCall rn] (bits_of ms0) ffi_if inst_if ∧
    panSem$semantics_decls (pan_init_state (FUNPOW arm8$Next 43 ms0).MEM ffi) «main» pan_code =
      Terminate Success evs ⇒
    let ms1 = FUNPOW arm8$Next 43 ms0 in
    let cb_end = slot_cb_end (LENGTH code) in
    let bm_end = slot_bm_buf_end (LENGTH data) in
    let rmc = real_mc (bits_of ms0)
                (pan_mc_slot cb_end bm_end [ExtCall sn; ExtCall rn] ffi_if inst_if) in
      rmc.target = arm8_target_real (bits_of ms0) ∧
      ¬machine_sem rmc ffi ms1 Fail ∧
      (∀j. FST (targetSem$evaluate rmc ffi j ms1) ≠ Error) ∧
      (∃ck ms_end st_end.
         targetSem$evaluate rmc ffi ck ms1 = (Halt Success, ms_end, st_end) ∧
         st_end.io_events = evs) ∧
      (∀ck t ms_end st_end.
         targetSem$evaluate rmc ffi ck ms1 = (Halt t, ms_end, st_end) ⇒
         t = Success ∧ st_end.io_events = evs)
Proof
  rpt strip_tac
  \\ simp [LET_THM]
  \\ qabbrev_tac `cb_begin = slot_cb_begin (LENGTH code)`
  \\ qabbrev_tac `cb_end = slot_cb_end (LENGTH code)`
  \\ qabbrev_tac `bm_end = slot_bm_buf_end (LENGTH data)`
  \\ qabbrev_tac `cbsp = slot_cbspace (LENGTH code)`
  \\ qabbrev_tac `c = backend$set_oracle pan_arm8_config oracle`
  \\ `info.lab_conf.ffi_names = SOME [ffi$ExtCall sn; ffi$ExtCall rn]` by (
       drule (REWRITE_RULE [GSYM AND_IMP_INTRO] compile_prog_max_imp_ffi_names)
       \\ disch_then (qspec_then `[sn; rn]` mp_tac)
       \\ simp [Abbr `c`, backendTheory.set_oracle_def, panCompileCvTheory.pan_arm8_config_def]
       \\ EVAL_TAC)
  \\ `slot_layout_ok cb_begin cb_end bm_end` by (
       fs [pan_slot_loaded_def, LET_THM]
       \\ qspecl_then [`LENGTH code`, `LENGTH data`] mp_tac slot_params_props
       \\ simp [LET_THM])
  \\ qspecl_then [`shim_ws`, `sn`, `rn`, `code`, `data`, `info.lab_conf.ffi_names`,
                  `ms0`, `ffi_if`, `inst_if`, `stack_removeProof$addresses PAN_HEAP 32768`]
       mp_tac pan_slot_installed_exact
  \\ impl_tac >- simp []
  \\ simp [LET_THM] \\ strip_tac
  \\ qabbrev_tac `ms1 = FUNPOW arm8$Next 43 ms0`
  \\ qabbrev_tac `mc1 = pan_mc_slot cb_end bm_end [ffi$ExtCall sn; ffi$ExtCall rn] ffi_if inst_if`
  \\ qabbrev_tac `emc = erase_mc (bits_of ms0) mc1`
  \\ qabbrev_tac `rmc = real_mc (bits_of ms0) mc1`
  \\ `emc.target.config = arm8_config` by
       simp [Abbr `emc`, erase_mc_def, Abbr `mc1`, pan_mc_slot_def,
             arm8_target_exact_def, arm8_targetTheory.arm8_target_def]
  \\ `pan_to_targetProof$compile_prog_max c emc pan_code = (SOME (code, data, info), SOME smax)` by (
       `mc0.target.config = emc.target.config` by simp []
       \\ metis_tac [compile_prog_max_mc_cong])
  \\ `backend_config_ok arm8_config c` by simp [Abbr `c`, panCompileCvTheory.pan_arm8_config_set_oracle_ok]
  \\ `mc_conf_ok emc` by simp [Abbr `emc`, Abbr `mc1`, erase_mc_conf_ok_slot]
  \\ `mc_init_ok arm8_config c emc` by (
       simp [Abbr `c`, Abbr `emc`, Abbr `mc1`]
       \\ qspecl_then [`cb_begin`, `cb_end`, `bm_end`, `sn`, `rn`, `bits_of ms0`, `ffi_if`, `inst_if`, `oracle`]
            mp_tac pan_erase_mc_init_ok_slot \\ simp [])
  \\ `heap_regs c.stack_conf.reg_names = (1, 3)` by
       (simp [Abbr `c`, backendTheory.set_oracle_def] \\ EVAL_TAC)
  \\ `OPTION_ALL (EVERY (λx. ∃s. x = ffi$ExtCall s)) c.lab_conf.ffi_names` by
       (simp [Abbr `c`, backendTheory.set_oracle_def] \\ EVAL_TAC)
  \\ `arm8_config.ISA ≠ Ag32 ∧ arm8_config.big_endian = F` by EVAL_TAC
  \\ `emc.target.get_reg (erase ms1) emc.len_reg = PAN_HEAP ∧
      emc.target.get_reg (erase ms1) emc.ptr2_reg = PAN_STACK ∧
      emc.target.get_reg (erase ms1) emc.len2_reg = PAN_STACKEND` by
       simp [Abbr `emc`, Abbr `mc1`, erase_mc_def, pan_mc_slot_def, arm8_target_exact_def,
             arm8_targetTheory.arm8_target_def, erase_fields]
  \\ qabbrev_tac `s_pan = pan_init_state ms1.MEM ffi`
  \\ `pan_to_wordProof$globals_allocatable s_pan pan_code` by (
       irule pan_globals_allocatable_empty \\ simp [Abbr `s_pan`, pan_init_state_def])
  \\ `smax < FST (backendProof$read_limits arm8_config c emc (erase ms1))` by (
       qspecl_then [`cb_end`, `bm_end`, `sn`, `rn`, `bits_of ms0`, `ffi_if`, `inst_if`, `oracle`, `ms1`]
         mp_tac pan_slot_read_limits_gt_32000
       \\ simp [Abbr `c`, Abbr `emc`, Abbr `mc1`])
  \\ `c.data_conf = pan_arm8_config.data_conf` by simp [Abbr `c`, backendTheory.set_oracle_def]
  \\ `backend_common$word_shift 64 + 1 = 4` by EVAL_TAC
  \\ `semantics_decls s_pan «main» pan_code = Terminate Success evs` by
       simp [Abbr `s_pan`, Abbr `ms1`]
  \\ `s_pan.code = FEMPTY ∧ s_pan.locals = FEMPTY ∧ s_pan.globals = FEMPTY ∧
      s_pan.eshapes = FEMPTY ∧ s_pan.base_addr = PAN_HEAP ∧ s_pan.top_addr = PAN_STACK ∧
      s_pan.memaddrs = addresses PAN_HEAP 32768 ∧ s_pan.sh_memaddrs = ∅ ∧
      s_pan.ffi = ffi ∧ s_pan.be = F ∧
      s_pan.memory = (λa. Word (mem_dword ms1.MEM (byte_align a)))` by
       simp [Abbr `s_pan`, pan_init_state_def]
  \\ `machine_sem emc ffi (erase ms1) ⊆ {Terminate Success evs}` by (
       qspecl_then [`«main»`, `SOME smax`, `s_pan`, `pan_code`, `data`, `erase ms1`, `emc`,
                    `32768`, `0`, `ffi`, `0`, `cbsp`, `info`, `c`, `code`,
                    `PAN_STACKEND - bytes_in_word * n2w stack_remove$max_stack_alloc`,
                    `PAN_HEAP + bytes_in_word * n2w stack_remove$max_stack_alloc`]
         mp_tac (GEN_ALL pan_to_targetProofTheory.pan_to_target_compile_semantics)
       \\ impl_tac
       >- (simp [pan_slot_heap_arith, wordsTheory.dimindex_64, dimword_64, LET_THM]
           \\ simp [PAN_HEAP_def, PAN_STACK_def, PAN_STACKEND_def, bytes_in_word_64,
                    panCompileCvTheory.pan_arm8_config_def]
           \\ EVAL_TAC)
       \\ simp [panCompileCvTheory.extend_with_resource_limit_elim])
  \\ `∀b. machine_sem emc ffi (erase ms1) b ⇒ b = Terminate Success evs` by (
       qpat_x_assum `machine_sem emc ffi (erase ms1) ⊆ _`
         (mp_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF])
       \\ simp [IN_DEF])
  \\ `¬machine_sem emc ffi (erase ms1) Fail` by (
       strip_tac
       \\ qpat_x_assum `∀b. machine_sem emc _ _ b ⇒ _` drule \\ simp [])
  \\ `machine_sem rmc ffi ms1 = machine_sem emc ffi (erase ms1)` by (
       qspecl_then [`mc1`, `bits_of ms0`, `ffi`, `ms1`] mp_tac machine_sem_real_eq_exact
       \\ impl_tac
       >- (
         fs [Abbr `emc`, Abbr `rmc`, Abbr `mc1`]
         \\ rpt conj_tac
         >- simp [pan_mc_slot_def]
         >- simp [pan_mc_slot_def]
         >- (irule pan_mc_slot_lo55 \\ qexists_tac `cb_begin` \\ simp [])
         >- gvs [sp_ok_def, bits_of_def]
         >- gvs [real_interfer_ok_slot_def, LET_THM, pan_mc_slot_def]
         \\ gvs [real_interfer_ok_slot_def, LET_THM, pan_mc_slot_def])
       \\ simp [Abbr `rmc`, Abbr `emc`])
  \\ `¬machine_sem rmc ffi ms1 Fail` by simp []
  \\ rpt conj_tac
  >- simp [Abbr `rmc`, real_mc_def]
  >- simp []
  >- (qpat_x_assum `¬machine_sem rmc _ _ Fail` mp_tac \\ simp [targetSemTheory.machine_sem_def])
  >- (
    qspecl_then [`rmc`, `ffi`, `ms1`] strip_assume_tac
      (Q.GENL [`mc`, `st`, `ms`] targetPropsTheory.machine_sem_total)
    \\ rename1 `machine_sem rmc ffi ms1 beh`
    \\ `beh = Terminate Success evs` by (
         qpat_x_assum `machine_sem rmc ffi ms1 = _` (fn th => fs [th])
         \\ first_x_assum drule \\ simp [])
    \\ rveq
    \\ fs [targetSemTheory.machine_sem_def]
    \\ metis_tac [])
  \\ rpt gen_tac \\ strip_tac
  \\ `machine_sem rmc ffi ms1 (Terminate t st_end.io_events)` by
       (simp [targetSemTheory.machine_sem_def] \\ metis_tac [])
  \\ `Terminate t st_end.io_events = Terminate Success evs` by (
       qpat_x_assum `machine_sem rmc ffi ms1 = _` (fn th => fs [th])
       \\ first_x_assum drule \\ simp [])
  \\ fs []
QED
