# hol2pan Theorem Catalog

Auto-exported directly from compiled HOL4 `.dat` theory files.

- **Root theories:** `pan_clamp16Kernel`, `pan_actuatorKernel`, `pan_guardrailKernel`, `pan_powTarpitKernel`, `pan_actuatorBaremetalKernel`, `pan_autoclampKernel`, `pan_autoclampBaremetalKernel`, `pan_txarenaKernel`, `pan_authcellKernel`
- **Owned theories audited:** `49`
- **Total definitions:** `745`
- **Total theorems:** `814`
- **Max hypotheses:** `0`
- **Oracles:** `[DISK_THM]`
- **Direct axioms:** `[]`
- **Transitive axioms:** `[bool.BOOL_CASES_AX, bool.ETA_AX, bool.INFINITY_AX, bool.SELECT_AX]`

## Theory Summary

| Theory | Defs | Theorems | Max Hyps | Oracles | Direct Axioms |
| --- | ---: | ---: | ---: | --- | --- |
| `hol2panArena` | 72 | 63 | 0 | `[DISK_THM]` | `[]` |
| `hol2panCore` | 8 | 34 | 0 | `[DISK_THM]` | `[]` |
| `hol2panLoop` | 4 | 8 | 0 | `[DISK_THM]` | `[]` |
| `hol2panV2Core` | 3 | 12 | 0 | `[DISK_THM]` | `[]` |
| `panArm8Erasure` | 4 | 51 | 0 | `[DISK_THM]` | `[]` |
| `panBaremetalCompose` | 5 | 13 | 0 | `[DISK_THM]` | `[]` |
| `panBaremetalErasure` | 1 | 33 | 0 | `[DISK_THM]` | `[]` |
| `panBaremetalShimProof` | 8 | 22 | 0 | `[DISK_THM]` | `[]` |
| `panBaremetalSpec` | 55 | 1 | 0 | `[DISK_THM]` | `[]` |
| `panCompileCv` | 3 | 10 | 0 | `[DISK_THM]` | `[]` |
| `panCompileLift` | 2 | 6 | 0 | `[DISK_THM]` | `[]` |
| `panCompose` | 4 | 5 | 0 | `[DISK_THM]` | `[]` |
| `panFrame16Runner` | 2 | 9 | 0 | `[DISK_THM]` | `[]` |
| `panFrame64Runner` | 4 | 5 | 0 | `[DISK_THM]` | `[]` |
| `panFrameRunner` | 7 | 6 | 0 | `[DISK_THM]` | `[]` |
| `panFrameSpec` | 46 | 62 | 0 | `[DISK_THM]` | `[]` |
| `panShimProof` | 9 | 50 | 0 | `[DISK_THM]` | `[]` |
| `panShimSpec` | 65 | 0 | 0 | `[DISK_THM]` | `[]` |
| `panSlotUtil` | 0 | 23 | 0 | `[DISK_THM]` | `[]` |
| `pan_actuatorBaremetalKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_actuatorCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_actuatorKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_actuatorProg` | 5 | 3 | 0 | `[DISK_THM]` | `[]` |
| `pan_actuatorSpec` | 16 | 26 | 0 | `[DISK_THM]` | `[]` |
| `pan_authcellCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_authcellKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_authcellProg` | 21 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_authcellSpec` | 112 | 83 | 0 | `[DISK_THM]` | `[]` |
| `pan_autoclampBaremetalKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_autoclampCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_autoclampKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_autoclampProg` | 11 | 7 | 0 | `[DISK_THM]` | `[]` |
| `pan_autoclampSpec` | 25 | 39 | 0 | `[DISK_THM]` | `[]` |
| `pan_clamp16Compile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_clamp16Kernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_clamp16Prog` | 3 | 3 | 0 | `[DISK_THM]` | `[]` |
| `pan_clamp16Spec` | 2 | 1 | 0 | `[DISK_THM]` | `[]` |
| `pan_guardrailCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_guardrailKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_guardrailProg` | 5 | 3 | 0 | `[DISK_THM]` | `[]` |
| `pan_guardrailSpec` | 18 | 24 | 0 | `[DISK_THM]` | `[]` |
| `pan_powTarpitCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_powTarpitKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_powTarpitProg` | 9 | 5 | 0 | `[DISK_THM]` | `[]` |
| `pan_powTarpitSpec` | 73 | 44 | 0 | `[DISK_THM]` | `[]` |
| `pan_txarenaCompile` | 15 | 12 | 0 | `[DISK_THM]` | `[]` |
| `pan_txarenaKernel` | 0 | 2 | 0 | `[DISK_THM]` | `[]` |
| `pan_txarenaProg` | 13 | 9 | 0 | `[DISK_THM]` | `[]` |
| `pan_txarenaSpec` | 25 | 40 | 0 | `[DISK_THM]` | `[]` |

## Exported Theorems

### `hol2panArena` (72 defs, 63 theorems)

- `EXISTS_btable`
- `EXISTS_bvec`
- `FORALL_btable`
- `FORALL_bvec`
- `arena_status2num_11`
- `arena_status2num_ONTO`
- `arena_status2num_num2arena_status`
- `arena_status2num_thm`
- `arena_status_Axiom`
- `arena_status_EQ_arena_status`
- `arena_status_case_cong`
- `arena_status_case_def`
- `arena_status_case_eq`
- `arena_status_distinct`
- `arena_status_induction`
- `arena_status_nchotomy`
- `btab_mem_iff_lookup`
- `btab_props`
- `btable_11`
- `btable_Axiom`
- `btable_accessors`
- `btable_accfupds`
- `btable_case_cong`
- `btable_case_eq`
- `btable_component_equality`
- `btable_fn_updates`
- `btable_fupdcanon`
- `btable_fupdcanon_comp`
- `btable_fupdfupds`
- `btable_fupdfupds_comp`
- `btable_fupdselfid`
- `btable_induction`
- `btable_literal_11`
- `btable_literal_nchotomy`
- `btable_nchotomy`
- `btable_updates_eq_literal`
- `bvec_11`
- `bvec_Axiom`
- `bvec_accessors`
- `bvec_accfupds`
- `bvec_case_cong`
- `bvec_case_eq`
- `bvec_component_equality`
- `bvec_fn_updates`
- `bvec_fupdcanon`
- `bvec_fupdcanon_comp`
- `bvec_fupdfupds`
- `bvec_fupdfupds_comp`
- `bvec_fupdselfid`
- `bvec_induction`
- `bvec_literal_11`
- `bvec_literal_nchotomy`
- `bvec_nchotomy`
- `bvec_props`
- `bvec_updates_eq_literal`
- `datatype_arena_status`
- `datatype_btable`
- `datatype_bvec`
- `num2arena_status_11`
- `num2arena_status_ONTO`
- `num2arena_status_arena_status2num`
- `num2arena_status_thm`
- `shape_of_arena_status_v`

### `hol2panCore` (8 defs, 34 theorems)

- `eval_shape_val`
- `exp_add_w64`
- `exp_and_w64`
- `exp_bool_ops`
- `exp_cmp_w64`
- `exp_const_bool`
- `exp_const_w64`
- `exp_const_w8`
- `exp_extract_w64_w8`
- `exp_mul_w64`
- `exp_neg_w64`
- `exp_not_w64`
- `exp_or_w64`
- `exp_pair_fst_snd`
- `exp_rfield`
- `exp_rstruct_list`
- `exp_shift_w64`
- `exp_sub_w64`
- `exp_var_local`
- `exp_w8_ops`
- `exp_xor_w64`
- `flookup_res_var`
- `no_named_def`
- `no_named_ind`
- `prog_assign_exp`
- `prog_if_rule`
- `prog_let_exp_rule`
- `prog_let_prog_rule`
- `prog_return_body`
- `prog_weaken_wcet`
- `same_non_locals_refl`
- `same_non_locals_trans`
- `shape_of_simps`
- `size_of_sh_no_named`

### `hol2panLoop` (4 defs, 8 theorems)

- `LENGTH_frame64_encode`
- `frame64_decode_encode`
- `frame64_encode_decode`
- `le8_w64_roundtrip`
- `prog_call_rule`
- `prog_while_funpow`
- `w64_le8_roundtrip`
- `while_funpow_aux`

### `hol2panV2Core` (3 defs, 12 theorems)

- `exp_const_w16`
- `exp_const_w32`
- `exp_extract_v2`
- `exp_shift_w16`
- `exp_shift_w32`
- `exp_tag_eq`
- `exp_w16_ops`
- `exp_w32_ops`
- `prog_tailrec_while_rule`
- `shape_of_v2_simps`
- `tailrec_while_compute`
- `while_tailrec_aux`

### `panArm8Erasure` (4 defs, 51 theorems)

- `BigEndian_erase`
- `BranchTo_EL0_pc`
- `BranchTo_erase_untagged`
- `CheckAlignment_erase`
- `CheckAlignment_frame_EL`
- `CheckSPAlignment_erase`
- `CheckSPAlignment_erase_fault`
- `FOR_erase`
- `FOR_erase_pair`
- `FOR_proj`
- `FOR_snd_const`
- `Fetch_arm8_ok`
- `Fetch_erase`
- `Mem_erase`
- `Mem_state`
- `N1a_tagged_branch_breaks`
- `N1b_bit55_branch_breaks`
- `N2_misaligned_sp_breaks`
- `N3_e0e_not_erasable`
- `NextStateARM8_erase`
- `NextStateARM8_frame`
- `NextStateARM8_restore`
- `Next_erase`
- `Next_exception_erase`
- `Next_frame`
- `P1_bit55_without_TBI1_is_fine`
- `Run_erase`
- `Run_exception_erase`
- `Run_nonbranch_hint`
- `SCTLR_erase`
- `W_linux_bits_nonvacuous`
- `arm8_ok_erase`
- `arm8_target_exact_encoder_correct`
- `arm8_target_exact_ok`
- `bits_of_restore`
- `encoded_bytes_in_mem_not_svc0`
- `erase_fields`
- `erase_idem`
- `erase_reads_all`
- `erase_restore`
- `erase_upds`
- `machine_sem_real_eq_exact`
- `real_mc_evaluate_exact_eq`
- `restore_erase`
- `sp_ok_Fetch`
- `tbi_pc_erase_state`
- `tbi_pc_erased`
- `tbi_pc_untagged`
- `untagged_bits`
- `word2_cases`
- `write_Mem_erase`

### `panBaremetalCompose` (5 defs, 13 theorems)

- `bm_erase_mc_conf_ok_slot`
- `bm_erase_mc_init_ok_slot`
- `bm_globals_allocatable_empty`
- `bm_params_props`
- `bm_slot_buf_mem_ok`
- `bm_slot_installed_exact`
- `bm_slot_nonvacuous`
- `bm_slot_read_limits_gt_32000`
- `bm_stack_not_in_heap_addrs`
- `bm_veneer_facts_slot`
- `chunks64_FLAT`
- `pan_bm_compile_exact_slot`
- `pan_bm_frame64_kernel_compose`

### `panBaremetalErasure` (1 defs, 33 theorems)

- `BigEndian_erase_el1`
- `BranchTo_el1_pc`
- `CheckAlignment_erase_el1`
- `CheckSPAlignment_erase_el1`
- `ConditionHolds_erase_el1`
- `Fetch_erase_el1`
- `Mem_erase_el1`
- `NextStateARM8_el1_frame`
- `NextStateARM8_el1_restore`
- `Next_erase_el1`
- `Next_exception_erase_el1`
- `Next_frame_el1`
- `Run_erase_el1`
- `Run_exception_erase_el1`
- `Run_nonbranch_hint_el1`
- `SCTLR_erase_el1`
- `SP_erase_el1`
- `SetTheFlags_erase_el1`
- `arm8_ok_erase_el1`
- `bm_el1_mc_evaluate_exact_eq`
- `el1_bits_of_restore_el1`
- `el1_sp_ok_Fetch`
- `el1_state_ok_iff_erased`
- `el1_state_ok_imp_sp_ok`
- `el1_state_ok_restore_el1`
- `erase_el1_fields`
- `erase_el1_reads_all`
- `erase_el1_upds`
- `machine_sem_el1_eq_exact`
- `restore_el1_erase_el1`
- `tbi_pc_erase_el1_state`
- `write_Mem_erase_el1`
- `write_SP_erase_el1`

### `panBaremetalShimProof` (8 defs, 22 theorems)

- `bm_det_run_add`
- `bm_det_run_imp_nrc`
- `bm_det_run_imp_rtc`
- `bm_det_run_peel_nrc`
- `bm_exit_universal`
- `bm_ffirecv64_exists`
- `bm_ffirecv64_universal`
- `bm_ffisend64_exists`
- `bm_ffisend64_universal`
- `bm_install_det`
- `bm_interfer_ok_slot_imp_erase_ok`
- `bm_mc_slot_lo55`
- `bm_mc_slot_mmio_min`
- `bm_mc_slot_start_pc_ok`
- `bm_regions_disjoint_slot`
- `bm_shim_loaded_cong`
- `bm_startup_run_slot`
- `bm_step_add_x2`
- `bm_step_adrp_x2`
- `mk_bm_ffi_inst_if_slot_ok`
- `uart_step_arm8_det`
- `uart_step_uartcr_det`

### `panBaremetalSpec` (55 defs, 1 theorems)

- `bm_det_run_compute`

### `panCompileCv` (3 defs, 10 theorems)

- `compile_prog_max_from_arm8_cv`
- `compile_word_to_stack_arm8_eq`
- `cv_pan_word_to_stack_arm8_thm`
- `extend_with_resource_limit_elim`
- `from_stack_arm8_thm`
- `pan_arm8_config_ok`
- `pan_arm8_config_set_oracle_ok`
- `pan_arm8_init_ok`
- `pan_word_to_stack_arm8_eq`
- `word_to_word_inlogic_arm8_thm`

### `panCompileLift` (2 defs, 6 theorems)

- `compile_prog_max_mc_cong`
- `pan_compile_exact_slot`
- `pan_erase_mc_init_ok_slot`
- `pan_globals_allocatable_empty`
- `pan_slot_read_limits_gt_32000`
- `pan_stack_not_in_heap_addrs`

### `panCompose` (4 defs, 5 theorems)

- `pan_frame16_kernel_compose`
- `pan_frame64_kernel_compose`
- `pan_frame_kernel_compose`
- `shim16_ffi_contracts_ok`
- `shim64_ffi_contracts_ok`

### `panFrame16Runner` (2 defs, 9 theorems)

- `LENGTH_w64_to_le8`
- `SND_frame_run_cons`
- `pan_frame16_body_eq_while`
- `pan_frame16_semantics`
- `pan_frame16_semantics_decls`
- `pan_frame16_while_eval`
- `pan_semantics_from_return`
- `sent_frames_of_nil`
- `sent_frames_of_two_cons`

### `panFrame64Runner` (4 defs, 5 theorems)

- `eval_shape_val_any`
- `pan_frame64_body_eq_while`
- `pan_frame64_semantics_decls`
- `pan_frame64_while_eval`
- `shape_of_pan_frame64_v`

### `panFrameRunner` (7 defs, 6 theorems)

- `mem_load_byte_store_byte_eq`
- `mem_load_byte_write_bytearray`
- `mem_store_byte_exists`
- `pan_load_le64_eval`
- `pan_store_le64_eval`
- `read_bytearray_buf_ok`

### `panFrameSpec` (46 defs, 62 theorems)

- `EXISTS_frame_io`
- `EXISTS_pan_frame64`
- `FORALL_frame_io`
- `FORALL_pan_frame64`
- `LENGTH_frame16_encode`
- `LENGTH_pan_frame64_encode`
- `chunks16_every_len16`
- `chunks64_every_len64`
- `chunks_n_def`
- `chunks_n_every_len`
- `chunks_n_ind`
- `chunks_n_lt`
- `chunks_n_split_tail`
- `chunks_n_step`
- `datatype_frame_io`
- `datatype_pan_frame64`
- `event_is_err_def`
- `event_is_err_ind`
- `frame16_decode_encode`
- `frame16_encode_decode`
- `frame_io_11`
- `frame_io_Axiom`
- `frame_io_accessors`
- `frame_io_accfupds`
- `frame_io_case_cong`
- `frame_io_case_eq`
- `frame_io_component_equality`
- `frame_io_fn_updates`
- `frame_io_fupdcanon`
- `frame_io_fupdcanon_comp`
- `frame_io_fupdfupds`
- `frame_io_fupdfupds_comp`
- `frame_io_fupdselfid`
- `frame_io_induction`
- `frame_io_literal_11`
- `frame_io_literal_nchotomy`
- `frame_io_nchotomy`
- `frame_io_updates_eq_literal`
- `pan_frame64_11`
- `pan_frame64_Axiom`
- `pan_frame64_accessors`
- `pan_frame64_accfupds`
- `pan_frame64_case_cong`
- `pan_frame64_case_eq`
- `pan_frame64_component_equality`
- `pan_frame64_decode_encode`
- `pan_frame64_encode_decode`
- `pan_frame64_fn_updates`
- `pan_frame64_fupdcanon`
- `pan_frame64_fupdcanon_comp`
- `pan_frame64_fupdfupds`
- `pan_frame64_fupdfupds_comp`
- `pan_frame64_fupdselfid`
- `pan_frame64_induction`
- `pan_frame64_literal_11`
- `pan_frame64_literal_nchotomy`
- `pan_frame64_nchotomy`
- `pan_frame64_updates_eq_literal`
- `sent_frames_of_append`
- `sent_frames_of_def`
- `sent_frames_of_ind`
- `stop_after_err_append`

### `panShimProof` (9 defs, 50 theorems)

- `asm_write_bytearray_append`
- `asm_write_bytearray_drop1`
- `asm_write_bytearray_drop_np1`
- `asm_write_bytearray_id`
- `asm_write_bytearray_read_el`
- `asm_write_bytearray_unchanged_lt`
- `cake_exit_to_svc_exit_group_slot`
- `cake_exit_universal_slot`
- `cake_install_det_slot`
- `cml_hdr1_slot`
- `cml_hdr2_slot`
- `cml_hdr3_slot`
- `cml_hdr4_slot`
- `det_run_add`
- `det_run_compute`
- `det_run_funpow`
- `det_run_imp_nrc`
- `det_run_imp_rtc`
- `det_run_peel_nrc`
- `ffirecv16_noerr_exists_slot`
- `ffirecv16_universal_slot`
- `ffirecv64_noerr_exists_slot`
- `ffirecv64_universal_slot`
- `ffisend16_noerr_exists_slot`
- `ffisend16_universal_slot`
- `ffisend64_noerr_exists_slot`
- `ffisend64_universal_slot`
- `mk_real_ffi_if_slot_ok`
- `mk_real_ffi_inst_if_slot_ok`
- `pan_mc_slot_lo55`
- `pan_mc_slot_mmio_min`
- `pan_mc_slot_start_pc_ok`
- `pan_regions_disjoint_slot`
- `read_bytearray_mem_eq`
- `real_interfer_ok_slot_imp_erase_ok`
- `real_step_add_x2`
- `real_step_adrp_x2`
- `shim16_common_words_ok`
- `shim64_common_words_ok`
- `shim_loaded_slot_cong`
- `start_16_steps_slot`
- `startup_to_cake_main_slot`
- `svc_read_noerr_imp_rel`
- `svc_write_noerr_imp_rel`
- `whole_step_arm8_det`
- `whole_step_exit_stuck`
- `whole_step_nrc_exit_stuck`
- `whole_step_svc_read_det`
- `whole_step_svc_write_det`
- `words32_in_mem_cong`

### `panShimSpec` (65 defs, 0 theorems)



### `panSlotUtil` (0 defs, 23 theorems)

- `byte_align_64`
- `byte_aligned_mod8`
- `bytes_in_word_64`
- `compile_imp_ffi_names`
- `compile_prog_max_imp_ffi_names`
- `div_mod_4`
- `div_mod_8`
- `erase_mc_conf_ok_slot`
- `erase_mc_init_ok_slot`
- `mem_dword_cong_util`
- `mem_dword_get_byte`
- `pan_slot_buf_mem_ok`
- `pan_slot_installed_exact`
- `pan_slot_nonvacuous`
- `pan_veneer_facts_slot`
- `read_bytearray_cong`
- `read_bytearray_imp_bytes_in_mem`
- `slot_params_props`
- `w2n_n2w_64`
- `word64_add_lo_ls`
- `word_add_1w_n2w`
- `word_add_n2w_n2w`
- `word_list_slice`

### `pan_actuatorBaremetalKernel` (0 defs, 2 theorems)

- `actuator_bm_kernel_correct`
- `actuator_bm_kernel_nonvacuous`

### `pan_actuatorCompile` (15 defs, 12 theorems)

- `actuator_bm0_cv_eq`
- `actuator_bm0_cv_thm`
- `actuator_compiled_raw`
- `actuator_compiled_slot_ok`
- `actuator_oracle_cv_eq`
- `actuator_oracle_cv_thm`
- `actuator_sprog_cv_eq`
- `actuator_sprog_cv_thm`
- `actuator_wprog0_cv_eq`
- `actuator_wprog0_cv_thm`
- `actuator_wprog_cv_eq`
- `actuator_wprog_cv_thm`

### `pan_actuatorKernel` (0 defs, 2 theorems)

- `actuator_kernel_correct`
- `actuator_kernel_nonvacuous`

### `pan_actuatorProg` (5 defs, 3 theorems)

- `actuator_pan_code_wf`
- `actuator_pan_semantics`
- `actuator_step_pan_wcet`

### `pan_actuatorSpec` (16 defs, 26 theorems)

- `EXISTS_actuator_st`
- `FORALL_actuator_st`
- `actuator_estop_monotonic`
- `actuator_estop_zero_energy`
- `actuator_st_11`
- `actuator_st_Axiom`
- `actuator_st_accessors`
- `actuator_st_accfupds`
- `actuator_st_case_cong`
- `actuator_st_case_eq`
- `actuator_st_component_equality`
- `actuator_st_fn_updates`
- `actuator_st_fupdcanon`
- `actuator_st_fupdcanon_comp`
- `actuator_st_fupdfupds`
- `actuator_st_fupdfupds_comp`
- `actuator_st_fupdselfid`
- `actuator_st_induction`
- `actuator_st_literal_11`
- `actuator_st_literal_nchotomy`
- `actuator_st_nchotomy`
- `actuator_st_updates_eq_literal`
- `actuator_torque_envelope`
- `actuator_vel_envelope`
- `actuator_vel_slew_rate`
- `datatype_actuator_st`

### `pan_authcellCompile` (15 defs, 12 theorems)

- `authcell_bm0_cv_eq`
- `authcell_bm0_cv_thm`
- `authcell_compiled_raw`
- `authcell_compiled_slot_ok`
- `authcell_oracle_cv_eq`
- `authcell_oracle_cv_thm`
- `authcell_sprog_cv_eq`
- `authcell_sprog_cv_thm`
- `authcell_wprog0_cv_eq`
- `authcell_wprog0_cv_thm`
- `authcell_wprog_cv_eq`
- `authcell_wprog_cv_thm`

### `pan_authcellKernel` (0 defs, 2 theorems)

- `authcell_kernel_correct`
- `authcell_kernel_nonvacuous`

### `pan_authcellProg` (21 defs, 12 theorems)

- `authcell_pan_code_wf`
- `authcell_pan_semantics`
- `authcell_pan_semantics_any`
- `authcell_step_pan_wcet`
- `bswap32x2_pan_wcet`
- `btab_insert_pan_wcet`
- `btab_lookup_pan_wcet`
- `hmac_check_pkt_pan_wcet`
- `mac_pair_ok_pan_wcet`
- `sha256_compress_pan_wcet`
- `sha256_k_pan_wcet`
- `sha256_round_pan_wcet`

### `pan_authcellSpec` (112 defs, 83 theorems)

- `EXISTS_authcell_st`
- `EXISTS_sha256_iv`
- `EXISTS_sha256_st`
- `FORALL_authcell_st`
- `FORALL_sha256_iv`
- `FORALL_sha256_st`
- `auth_op2num_11`
- `auth_op2num_ONTO`
- `auth_op2num_num2auth_op`
- `auth_op2num_thm`
- `auth_op_Axiom`
- `auth_op_EQ_auth_op`
- `auth_op_case_cong`
- `auth_op_case_def`
- `auth_op_case_eq`
- `auth_op_distinct`
- `auth_op_induction`
- `auth_op_nchotomy`
- `authcell_kirchhoff_invariant`
- `authcell_st_11`
- `authcell_st_Axiom`
- `authcell_st_accessors`
- `authcell_st_accfupds`
- `authcell_st_case_cong`
- `authcell_st_case_eq`
- `authcell_st_component_equality`
- `authcell_st_fn_updates`
- `authcell_st_fupdcanon`
- `authcell_st_fupdcanon_comp`
- `authcell_st_fupdfupds`
- `authcell_st_fupdfupds_comp`
- `authcell_st_fupdselfid`
- `authcell_st_induction`
- `authcell_st_literal_11`
- `authcell_st_literal_nchotomy`
- `authcell_st_nchotomy`
- `authcell_st_updates_eq_literal`
- `datatype_auth_op`
- `datatype_authcell_st`
- `datatype_sha256_iv`
- `datatype_sha256_st`
- `hmac_iv_exact_thm`
- `kirchhoff_word64_cancel`
- `num2auth_op_11`
- `num2auth_op_ONTO`
- `num2auth_op_auth_op2num`
- `num2auth_op_thm`
- `sha256_iv_11`
- `sha256_iv_Axiom`
- `sha256_iv_accessors`
- `sha256_iv_accfupds`
- `sha256_iv_case_cong`
- `sha256_iv_case_eq`
- `sha256_iv_component_equality`
- `sha256_iv_fn_updates`
- `sha256_iv_fupdcanon`
- `sha256_iv_fupdcanon_comp`
- `sha256_iv_fupdfupds`
- `sha256_iv_fupdfupds_comp`
- `sha256_iv_fupdselfid`
- `sha256_iv_induction`
- `sha256_iv_literal_11`
- `sha256_iv_literal_nchotomy`
- `sha256_iv_nchotomy`
- `sha256_iv_updates_eq_literal`
- `sha256_st_11`
- `sha256_st_Axiom`
- `sha256_st_accessors`
- `sha256_st_accfupds`
- `sha256_st_case_cong`
- `sha256_st_case_eq`
- `sha256_st_component_equality`
- `sha256_st_fn_updates`
- `sha256_st_fupdcanon`
- `sha256_st_fupdcanon_comp`
- `sha256_st_fupdfupds`
- `sha256_st_fupdfupds_comp`
- `sha256_st_fupdselfid`
- `sha256_st_induction`
- `sha256_st_literal_11`
- `sha256_st_literal_nchotomy`
- `sha256_st_nchotomy`
- `sha256_st_updates_eq_literal`

### `pan_autoclampBaremetalKernel` (0 defs, 2 theorems)

- `autoclamp_bm_kernel_correct`
- `autoclamp_bm_kernel_nonvacuous`

### `pan_autoclampCompile` (15 defs, 12 theorems)

- `autoclamp_bm0_cv_eq`
- `autoclamp_bm0_cv_thm`
- `autoclamp_compiled_raw`
- `autoclamp_compiled_slot_ok`
- `autoclamp_oracle_cv_eq`
- `autoclamp_oracle_cv_thm`
- `autoclamp_sprog_cv_eq`
- `autoclamp_sprog_cv_thm`
- `autoclamp_wprog0_cv_eq`
- `autoclamp_wprog0_cv_thm`
- `autoclamp_wprog_cv_eq`
- `autoclamp_wprog_cv_thm`

### `pan_autoclampKernel` (0 defs, 2 theorems)

- `autoclamp_kernel_correct`
- `autoclamp_kernel_nonvacuous`

### `pan_autoclampProg` (11 defs, 7 theorems)

- `autoclamp_pan_code_wf`
- `autoclamp_pan_semantics`
- `autoclamp_pan_semantics_any`
- `autoclamp_step_pan_wcet`
- `clamp_i16_pan_wcet`
- `decode_auto_op_pan_wcet`
- `guard_u32_pan_wcet`

### `pan_autoclampSpec` (25 defs, 39 theorems)

- `EXISTS_autoclamp_st`
- `FORALL_autoclamp_st`
- `auto_op2num_11`
- `auto_op2num_ONTO`
- `auto_op2num_num2auto_op`
- `auto_op2num_thm`
- `auto_op_Axiom`
- `auto_op_EQ_auto_op`
- `auto_op_case_cong`
- `auto_op_case_def`
- `auto_op_case_eq`
- `auto_op_distinct`
- `auto_op_induction`
- `auto_op_nchotomy`
- `autoclamp_safety_bounds`
- `autoclamp_st_11`
- `autoclamp_st_Axiom`
- `autoclamp_st_accessors`
- `autoclamp_st_accfupds`
- `autoclamp_st_case_cong`
- `autoclamp_st_case_eq`
- `autoclamp_st_component_equality`
- `autoclamp_st_fn_updates`
- `autoclamp_st_fupdcanon`
- `autoclamp_st_fupdcanon_comp`
- `autoclamp_st_fupdfupds`
- `autoclamp_st_fupdfupds_comp`
- `autoclamp_st_fupdselfid`
- `autoclamp_st_induction`
- `autoclamp_st_literal_11`
- `autoclamp_st_literal_nchotomy`
- `autoclamp_st_nchotomy`
- `autoclamp_st_updates_eq_literal`
- `datatype_auto_op`
- `datatype_autoclamp_st`
- `num2auto_op_11`
- `num2auto_op_ONTO`
- `num2auto_op_auto_op2num`
- `num2auto_op_thm`

### `pan_clamp16Compile` (15 defs, 12 theorems)

- `clamp16_bm0_cv_eq`
- `clamp16_bm0_cv_thm`
- `clamp16_compiled_raw`
- `clamp16_compiled_slot_ok`
- `clamp16_oracle_cv_eq`
- `clamp16_oracle_cv_thm`
- `clamp16_sprog_cv_eq`
- `clamp16_sprog_cv_thm`
- `clamp16_wprog0_cv_eq`
- `clamp16_wprog0_cv_thm`
- `clamp16_wprog_cv_eq`
- `clamp16_wprog_cv_thm`

### `pan_clamp16Kernel` (0 defs, 2 theorems)

- `clamp16_kernel_correct`
- `clamp16_kernel_nonvacuous`

### `pan_clamp16Prog` (3 defs, 3 theorems)

- `clamp16_pan_code_wf`
- `clamp16_pan_semantics`
- `clamp16_step_pan_wcet`

### `pan_clamp16Spec` (2 defs, 1 theorems)

- `clamp16_step_safe_bounds`

### `pan_guardrailCompile` (15 defs, 12 theorems)

- `guardrail_bm0_cv_eq`
- `guardrail_bm0_cv_thm`
- `guardrail_compiled_raw`
- `guardrail_compiled_slot_ok`
- `guardrail_oracle_cv_eq`
- `guardrail_oracle_cv_thm`
- `guardrail_sprog_cv_eq`
- `guardrail_sprog_cv_thm`
- `guardrail_wprog0_cv_eq`
- `guardrail_wprog0_cv_thm`
- `guardrail_wprog_cv_eq`
- `guardrail_wprog_cv_thm`

### `pan_guardrailKernel` (0 defs, 2 theorems)

- `guardrail_kernel_correct`
- `guardrail_kernel_nonvacuous`

### `pan_guardrailProg` (5 defs, 3 theorems)

- `guardrail_pan_code_wf`
- `guardrail_pan_semantics`
- `guardrail_step_pan_wcet`

### `pan_guardrailSpec` (18 defs, 24 theorems)

- `EXISTS_guardrail_st`
- `FORALL_guardrail_st`
- `datatype_guardrail_st`
- `guardrail_allowmask_enforced`
- `guardrail_replay_rejected`
- `guardrail_st_11`
- `guardrail_st_Axiom`
- `guardrail_st_accessors`
- `guardrail_st_accfupds`
- `guardrail_st_case_cong`
- `guardrail_st_case_eq`
- `guardrail_st_component_equality`
- `guardrail_st_fn_updates`
- `guardrail_st_fupdcanon`
- `guardrail_st_fupdcanon_comp`
- `guardrail_st_fupdfupds`
- `guardrail_st_fupdfupds_comp`
- `guardrail_st_fupdselfid`
- `guardrail_st_induction`
- `guardrail_st_literal_11`
- `guardrail_st_literal_nchotomy`
- `guardrail_st_nchotomy`
- `guardrail_st_updates_eq_literal`
- `guardrail_w2n_conservation`

### `pan_powTarpitCompile` (15 defs, 12 theorems)

- `pow_tarpit_bm0_cv_eq`
- `pow_tarpit_bm0_cv_thm`
- `pow_tarpit_compiled_raw`
- `pow_tarpit_compiled_slot_ok`
- `pow_tarpit_oracle_cv_eq`
- `pow_tarpit_oracle_cv_thm`
- `pow_tarpit_sprog_cv_eq`
- `pow_tarpit_sprog_cv_thm`
- `pow_tarpit_wprog0_cv_eq`
- `pow_tarpit_wprog0_cv_thm`
- `pow_tarpit_wprog_cv_eq`
- `pow_tarpit_wprog_cv_thm`

### `pan_powTarpitKernel` (0 defs, 2 theorems)

- `pow_tarpit_kernel_correct`
- `pow_tarpit_kernel_nonvacuous`

### `pan_powTarpitProg` (9 defs, 5 theorems)

- `pow_tarpit_pan_code_wf`
- `pow_tarpit_pan_semantics`
- `pow_tarpit_step_pan_wcet`
- `sha256_k_pan_wcet`
- `sha256_round_pan_wcet`

### `pan_powTarpitSpec` (73 defs, 44 theorems)

- `EXISTS_pow_tarpit_st`
- `EXISTS_sha256_st`
- `FORALL_pow_tarpit_st`
- `FORALL_sha256_st`
- `datatype_pow_tarpit_st`
- `datatype_sha256_st`
- `pow_tarpit_deny_doubles_difficulty`
- `pow_tarpit_st_11`
- `pow_tarpit_st_Axiom`
- `pow_tarpit_st_accessors`
- `pow_tarpit_st_accfupds`
- `pow_tarpit_st_case_cong`
- `pow_tarpit_st_case_eq`
- `pow_tarpit_st_component_equality`
- `pow_tarpit_st_fn_updates`
- `pow_tarpit_st_fupdcanon`
- `pow_tarpit_st_fupdcanon_comp`
- `pow_tarpit_st_fupdfupds`
- `pow_tarpit_st_fupdfupds_comp`
- `pow_tarpit_st_fupdselfid`
- `pow_tarpit_st_induction`
- `pow_tarpit_st_literal_11`
- `pow_tarpit_st_literal_nchotomy`
- `pow_tarpit_st_nchotomy`
- `pow_tarpit_st_updates_eq_literal`
- `pow_tarpit_target_nonzero`
- `sha256_st_11`
- `sha256_st_Axiom`
- `sha256_st_accessors`
- `sha256_st_accfupds`
- `sha256_st_case_cong`
- `sha256_st_case_eq`
- `sha256_st_component_equality`
- `sha256_st_fn_updates`
- `sha256_st_fupdcanon`
- `sha256_st_fupdcanon_comp`
- `sha256_st_fupdfupds`
- `sha256_st_fupdfupds_comp`
- `sha256_st_fupdselfid`
- `sha256_st_induction`
- `sha256_st_literal_11`
- `sha256_st_literal_nchotomy`
- `sha256_st_nchotomy`
- `sha256_st_updates_eq_literal`

### `pan_txarenaCompile` (15 defs, 12 theorems)

- `txarena_bm0_cv_eq`
- `txarena_bm0_cv_thm`
- `txarena_compiled_raw`
- `txarena_compiled_slot_ok`
- `txarena_oracle_cv_eq`
- `txarena_oracle_cv_thm`
- `txarena_sprog_cv_eq`
- `txarena_sprog_cv_thm`
- `txarena_wprog0_cv_eq`
- `txarena_wprog0_cv_thm`
- `txarena_wprog_cv_eq`
- `txarena_wprog_cv_thm`

### `pan_txarenaKernel` (0 defs, 2 theorems)

- `txarena_kernel_correct`
- `txarena_kernel_nonvacuous`

### `pan_txarenaProg` (13 defs, 9 theorems)

- `btab_insert_pan_wcet`
- `btab_lookup_pan_wcet`
- `decode_tx_op_pan_wcet`
- `tx_mix_bounded_pan_wcet`
- `tx_mix_go_eq_tailrec_while`
- `txarena_pan_code_wf`
- `txarena_pan_semantics`
- `txarena_pan_semantics_any`
- `txarena_step_pan_wcet`

### `pan_txarenaSpec` (25 defs, 40 theorems)

- `EXISTS_txarena_st`
- `FORALL_txarena_st`
- `datatype_tx_op`
- `datatype_txarena_st`
- `num2tx_op_11`
- `num2tx_op_ONTO`
- `num2tx_op_thm`
- `num2tx_op_tx_op2num`
- `tx_mix_go_compute`
- `tx_op2num_11`
- `tx_op2num_ONTO`
- `tx_op2num_num2tx_op`
- `tx_op2num_thm`
- `tx_op_Axiom`
- `tx_op_EQ_tx_op`
- `tx_op_case_cong`
- `tx_op_case_def`
- `tx_op_case_eq`
- `tx_op_distinct`
- `tx_op_induction`
- `tx_op_nchotomy`
- `txarena_overflow_safe`
- `txarena_st_11`
- `txarena_st_Axiom`
- `txarena_st_accessors`
- `txarena_st_accfupds`
- `txarena_st_case_cong`
- `txarena_st_case_eq`
- `txarena_st_component_equality`
- `txarena_st_fn_updates`
- `txarena_st_fupdcanon`
- `txarena_st_fupdcanon_comp`
- `txarena_st_fupdfupds`
- `txarena_st_fupdfupds_comp`
- `txarena_st_fupdselfid`
- `txarena_st_induction`
- `txarena_st_literal_11`
- `txarena_st_literal_nchotomy`
- `txarena_st_nchotomy`
- `txarena_st_updates_eq_literal`
