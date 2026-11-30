(*
  panCompileCv: Zero-GC ARM64 Pancake Backend Configuration & Fast In-Logic
  Compilation Bridge (`gc_kind := None`, `backend_arm8_cvTheory`).

  Proves:
    1. `pan_arm8_config` (`arm8_backend_config` with `gc_kind := None`) satisfies
       `backend_config_ok arm8_config pan_arm8_config` and `mc_init_ok`.
    2. Exact correspondence from `backend_arm8`'s `cv_trans`'d functions
       (`word_to_word_inlogic_arm8`, `compile_word_to_stack_arm8`, `from_stack_arm8`)
       directly to `pan_to_targetProof$compile_prog_max` with concrete `SOME smax`.
    3. `extend_with_resource_limit_elim` discharging `Resource_limit_hit`.
*)
Theory panCompileCv
Ancestors
  panLang panSem pan_to_word pan_to_target pan_to_targetProof
  backend backendProof arm8_config arm8_configProof backend_asm backend_arm8 backend_arm8_cv
  word_to_word word_to_stack word_depth word_inst word_alloc lab_to_target
Libs
  preamble cv_transLib

Definition pan_arm8_config_def:
  pan_arm8_config =
    arm8_backend_config with data_conf updated_by (λd. d with gc_kind := None)
End

Theorem pan_arm8_config_ok:
  backend_config_ok arm8_config pan_arm8_config
Proof
  mp_tac arm8_configProofTheory.arm8_backend_config_ok
  \\ simp [backendProofTheory.backend_config_ok_def, pan_arm8_config_def,
           data_to_wordTheory.conf_ok_def, data_to_wordTheory.shift_length_def,
           data_to_wordTheory.max_heap_limit_def]
QED

Theorem pan_arm8_init_ok:
  ∀mc. is_arm8_machine_config mc ⇒
       mc_init_ok arm8_config pan_arm8_config mc
Proof
  rpt strip_tac
  \\ drule arm8_configProofTheory.arm8_init_ok
  \\ simp [backendProofTheory.mc_init_ok_def, pan_arm8_config_def]
QED

Theorem pan_arm8_config_set_oracle_ok:
  ∀x. backend_config_ok arm8_config (backend$set_oracle pan_arm8_config x) ∧
      (∀mc. is_arm8_machine_config mc ⇒
            mc_init_ok arm8_config (backend$set_oracle pan_arm8_config x) mc)
Proof
  simp [pan_arm8_config_ok, pan_arm8_init_ok]
QED

(* ---- Equivalence of backend_arm8 specialised passes to backend_asm / backend ---- *)

Theorem arm8_config_fields[local]:
  arm8_config.ISA = ARMv8 ∧
  arm8_config.encode = arm8_enc ∧
  arm8_config.big_endian = F ∧
  arm8_config.code_alignment = 2 ∧
  arm8_config.link_reg = SOME 30 ∧
  arm8_config.avoid_regs = [18; 26; 31] ∧
  arm8_config.reg_count = 32 ∧
  arm8_config.fp_reg_count = 0 ∧
  arm8_config.two_reg_arith = F ∧
  arm8_config.valid_imm = arm8_valid_imm ∧
  arm8_config.addr_offset = (-4351, 4350) ∧
  arm8_config.hw_offset = (-4351, 4350) ∧
  arm8_config.byte_offset = (-256, 4095) ∧
  arm8_config.jump_offset = (-134217728, 134217727) ∧
  arm8_config.cjump_offset = (-1048572, 1048579) ∧
  arm8_config.loc_offset = (-2147483648, 2147483647)
Proof
  simp [arm8_targetTheory.arm8_config_def]
QED

Theorem inst_select_exp_arm8_eq[local]:
  ∀e bits tar temp.
    backend_arm8$inst_select_exp_arm8 bits tar temp e =
    word_inst$inst_select_exp bits arm8_config tar temp e
Proof
  gen_tac \\ completeInduct_on `wordLang$exp_size e`
  \\ rpt strip_tac \\ gvs [PULL_FORALL]
  \\ simp [Once backend_arm8Theory.inst_select_exp_arm8_def,
           Once (DefnBase.one_line_ify NONE word_instTheory.inst_select_exp_def),
           arm8_config_fields]
  \\ rpt (TOP_CASE_TAC \\ gvs [wordLangTheory.exp_size_def])
QED

Theorem inst_select_arm8_eq[local]:
  ∀p bits temp.
    backend_arm8$inst_select_arm8 bits temp p =
    word_inst$inst_select bits arm8_config temp p
Proof
  gen_tac \\ completeInduct_on `wordLang$prog_size p`
  \\ rpt strip_tac \\ gvs [PULL_FORALL]
  \\ simp [Once backend_arm8Theory.inst_select_arm8_def,
           Once (DefnBase.one_line_ify NONE word_instTheory.inst_select_def),
           arm8_config_fields, inst_select_exp_arm8_eq]
  \\ rpt (TOP_CASE_TAC \\ gvs [inst_select_exp_arm8_eq, wordLangTheory.prog_size_def])
QED

Theorem get_forced_arm8_eq[local]:
  ∀p acc.
    backend_arm8$get_forced_arm8 p acc =
    word_alloc$get_forced arm8_config p acc
Proof
  gen_tac \\ completeInduct_on `wordLang$prog_size p`
  \\ rpt strip_tac \\ gvs [PULL_FORALL]
  \\ simp [Once backend_arm8Theory.get_forced_arm8_def,
           Once (DefnBase.one_line_ify NONE word_allocTheory.get_forced_def),
           arm8_config_fields]
  \\ rpt (TOP_CASE_TAC \\ gvs [wordLangTheory.prog_size_def])
QED

Theorem word_alloc_inlogic_arm8_eq[local]:
  ∀p col.
    backend_arm8$word_alloc_inlogic_arm8 p col =
    backend_asm$word_alloc_inlogic arm8_config p col
Proof
  rw [backend_arm8Theory.word_alloc_inlogic_arm8_def,
      backend_asmTheory.word_alloc_inlogic_def,
      arm8_config_fields, get_forced_arm8_eq]
QED

Theorem each_inlogic_arm8_eq[local]:
  ∀ps.
    backend_arm8$each_inlogic_arm8 ps =
    backend_asm$each_inlogic arm8_config ps
Proof
  Induct
  >- simp [backend_arm8Theory.each_inlogic_arm8_def, backend_asmTheory.each_inlogic_def]
  \\ rpt (PairCases \\ simp [backend_arm8Theory.each_inlogic_arm8_def,
                             backend_asmTheory.each_inlogic_def,
                             arm8_config_fields,
                             inst_select_arm8_eq, word_alloc_inlogic_arm8_eq])
QED

Theorem word_to_word_inlogic_arm8_thm:
  ∀wc p col prog.
    backend_arm8$word_to_word_inlogic_arm8 wc p = SOME (col, prog) ⇒
    word_to_word$compile wc arm8_config p = (col, prog)
Proof
  rpt strip_tac
  \\ `backend_asm$word_to_word_inlogic arm8_config wc p = SOME (col, prog)` by
       fs [backend_arm8Theory.word_to_word_inlogic_arm8_def,
           backend_asmTheory.word_to_word_inlogic_def, each_inlogic_arm8_eq]
  \\ gvs [backend_asmTheory.word_to_word_inlogic_def, word_to_wordTheory.compile_def]
  \\ pairarg_tac \\ gvs [AllCaseEqs()] \\ rw []
  \\ qpat_x_assum `backend_asm$each_inlogic _ _ = _` mp_tac
  \\ qspec_tac (`ZIP (p, n_oracles)`, `xs`)
  \\ qid_spec_tac `prog`
  \\ Induct_on `xs`
  \\ gvs [backend_asmTheory.each_inlogic_def]
  \\ PairCases
  \\ gvs [backend_asmTheory.each_inlogic_def, AllCaseEqs(), backend_asmTheory.word_alloc_inlogic_def]
  \\ rpt strip_tac \\ gvs []
  \\ gvs [word_to_wordTheory.full_compile_single_def, word_to_wordTheory.compile_single_def]
  \\ rw [] \\ gvs [word_allocTheory.word_alloc_def]
QED

Theorem comp_arm8_eq[local]:
  ∀p perf bitmaps kf.
    backend_arm8$comp_arm8 perf p bitmaps kf =
    word_to_stack$comp arm8_config perf p bitmaps kf
Proof
  gen_tac \\ completeInduct_on `wordLang$prog_size p`
  \\ rpt strip_tac \\ gvs [PULL_FORALL]
  \\ simp [Once backend_arm8Theory.comp_arm8_def,
           Once (DefnBase.one_line_ify NONE word_to_stackTheory.comp_def),
           arm8_config_fields]
  \\ rpt (TOP_CASE_TAC \\ gvs [wordLangTheory.prog_size_def])
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem compile_prog_arm8_eq[local]:
  ∀perf prog arg_count reg_count bitmaps.
    backend_arm8$compile_prog_arm8 perf prog arg_count reg_count bitmaps =
    word_to_stack$compile_prog arm8_config perf prog arg_count reg_count bitmaps
Proof
  rw [backend_arm8Theory.compile_prog_arm8_def, word_to_stackTheory.compile_prog_def,
      arm8_config_fields, comp_arm8_eq]
QED

Theorem compile_word_to_stack_arm8_eq:
  ∀perf k ps bitmaps.
    backend_arm8$compile_word_to_stack_arm8 perf k ps bitmaps =
    word_to_stack$compile_word_to_stack arm8_config perf k ps bitmaps
Proof
  Induct_on `ps`
  >- simp [backend_arm8Theory.compile_word_to_stack_arm8_def,
           word_to_stackTheory.compile_word_to_stack_def]
  \\ PairCases \\ rw [backend_arm8Theory.compile_word_to_stack_arm8_def,
                      word_to_stackTheory.compile_word_to_stack_def,
                      compile_prog_arm8_eq]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Definition pan_word_to_stack_arm8_def:
  pan_word_to_stack_arm8 progs =
    let (progs, fs, bitmaps) =
      backend_arm8$compile_word_to_stack_arm8 F 24 progs (List [4n], 1n) in
    let sfs = fromAList (MAP (λ((i, _, _), n). (i, n)) (ZIP (progs, fs))) in
      (append (FST bitmaps),
       <| bitmaps_length := SND bitmaps; stack_frame_size := sfs |>,
       0::fs,
       (raise_stub_location, raise_stub F 24, Metadata (implode "_Raise") [Stub]) ::
       (store_consts_stub_location, store_consts_stub 24, Metadata (implode "_StoreConsts") [Stub]) ::
       progs)
End

val _ = cv_auto_trans (INST_TYPE [alpha |-> ``:64``] pan_word_to_stack_arm8_def);

Theorem pan_word_to_stack_arm8_eq:
  ∀progs.
    pan_word_to_stack_arm8 progs = word_to_stack$compile arm8_config F progs
Proof
  rw [pan_word_to_stack_arm8_def, word_to_stackTheory.compile_def,
      compile_word_to_stack_arm8_eq, arm8_config_fields]
QED

Theorem enc_line_arm8_eq[local]:
  ∀sl l. backend_arm8$enc_line_arm8 sl l = backend_asm$enc_line arm8_config sl l
Proof
  Cases_on `l`
  \\ simp [backend_arm8Theory.enc_line_arm8_def, backend_asmTheory.enc_line_def,
           arm8_config_fields]
QED

Theorem enc_sec_arm8_eq[local]:
  ∀sl s. backend_arm8$enc_sec_arm8 sl s = backend_asm$enc_sec arm8_config sl s
Proof
  Cases_on `s`
  \\ simp [backend_arm8Theory.enc_sec_arm8_def, backend_asmTheory.enc_sec_def,
           MAP_CONG, enc_line_arm8_eq]
QED

Theorem enc_sec_list_arm8_eq[local]:
  ∀xs. backend_arm8$enc_sec_list_arm8 xs = backend_asm$enc_sec_list arm8_config xs
Proof
  rw [backend_arm8Theory.enc_sec_list_arm8_def, backend_asmTheory.enc_sec_list_def,
      arm8_config_fields, MAP_CONG, enc_sec_arm8_eq]
QED

Theorem enc_lines_again_arm8_eq[local]:
  ∀labs ffis pos xs acc ok.
    backend_arm8$enc_lines_again_arm8 labs ffis pos xs (acc, ok) =
    backend_asm$enc_lines_again labs ffis pos arm8_config xs (acc, ok)
Proof
  Induct_on `xs`
  >- simp [backend_arm8Theory.enc_lines_again_arm8_def, backend_asmTheory.enc_lines_again_def]
  \\ Cases \\ simp [backend_arm8Theory.enc_lines_again_arm8_def, backend_asmTheory.enc_lines_again_def,
                    arm8_config_fields]
QED

Theorem enc_secs_again_arm8_eq[local]:
  ∀pos labs ffis xs.
    backend_arm8$enc_secs_again_arm8 pos labs ffis xs =
    backend_asm$enc_secs_again pos labs ffis arm8_config xs
Proof
  Induct_on `xs`
  >- simp [backend_arm8Theory.enc_secs_again_arm8_def, backend_asmTheory.enc_secs_again_def]
  \\ Cases \\ simp [backend_arm8Theory.enc_secs_again_arm8_def, backend_asmTheory.enc_secs_again_def,
                    enc_lines_again_arm8_eq]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem reg_ok_arm8_eq[local]:
  ∀r. backend_arm8$reg_ok_arm8 r = asm$reg_ok r arm8_config
Proof
  simp [backend_arm8Theory.reg_ok_arm8_def, asmTheory.reg_ok_def, arm8_config_fields]
QED

Theorem reg_imm_ok_arm8_eq[local]:
  ∀b r. backend_arm8$reg_imm_ok_arm8 b r = asm$reg_imm_ok b r arm8_config
Proof
  Cases_on `r` \\ simp [backend_arm8Theory.reg_imm_ok_arm8_def, asmTheory.reg_imm_ok_def,
                        arm8_config_fields, reg_ok_arm8_eq]
QED

Theorem arith_ok_arm8_eq[local]:
  ∀a. backend_arm8$arith_ok_arm8 a = asm$arith_ok a arm8_config
Proof
  Cases_on `a` \\ simp [backend_arm8Theory.arith_ok_arm8_def, asmTheory.arith_ok_def,
                        arm8_config_fields, reg_ok_arm8_eq, reg_imm_ok_arm8_eq]
QED

Theorem fp_reg_ok_arm8_eq[local]:
  ∀r. backend_arm8$fp_reg_ok_arm8 r = asm$fp_reg_ok r arm8_config
Proof
  simp [backend_arm8Theory.fp_reg_ok_arm8_def, asmTheory.fp_reg_ok_def, arm8_config_fields]
QED

Theorem fp_ok_arm8_eq[local]:
  ∀f. backend_arm8$fp_ok_arm8 f = asm$fp_ok f arm8_config
Proof
  Cases_on `f` \\ simp [backend_arm8Theory.fp_ok_arm8_def, asmTheory.fp_ok_def,
                        arm8_config_fields, reg_ok_arm8_eq, fp_reg_ok_arm8_eq]
QED

Theorem inst_ok_arm8_eq[local]:
  ∀i. backend_arm8$inst_ok_arm8 i = asm$inst_ok i arm8_config
Proof
  Cases_on `i`
  \\ simp [backend_arm8Theory.inst_ok_arm8_def, asmTheory.inst_ok_def,
           arm8_config_fields, reg_ok_arm8_eq, arith_ok_arm8_eq, fp_ok_arm8_eq]
  \\ TRY (rename1 `Mem m _ a` \\ Cases_on `a` \\ Cases_on `m`
          \\ simp [asmTheory.inst_ok_def,
                   arm8_config_fields, reg_ok_arm8_eq])
QED

Theorem cmp_ok_arm8_eq[local]:
  ∀c r ri. backend_arm8$cmp_ok_arm8 c r ri = asm$cmp_ok c r ri arm8_config
Proof
  simp [backend_arm8Theory.cmp_ok_arm8_def, asmTheory.cmp_ok_def,
        arm8_config_fields, reg_ok_arm8_eq, reg_imm_ok_arm8_eq]
QED

Theorem asm_ok_arm8_eq[local]:
  ∀a. backend_arm8$asm_ok_arm8 a = asm$asm_ok a arm8_config
Proof
  Cases_on `a`
  \\ simp [backend_arm8Theory.asm_ok_arm8_def, asmTheory.asm_ok_def,
           arm8_config_fields, reg_ok_arm8_eq, inst_ok_arm8_eq, cmp_ok_arm8_eq]
QED

Theorem line_ok_light_arm8_eq[local]:
  ∀l. backend_arm8$line_ok_light_arm8 l = lab_to_target$line_ok_light arm8_config l
Proof
  Cases_on `l`
  \\ simp [backend_arm8Theory.line_ok_light_arm8_def, lab_to_targetTheory.line_ok_light_def,
           arm8_config_fields, asm_ok_arm8_eq]
  \\ TRY (rename1 `LabAsm a _ _ _` \\ Cases_on `a`
          \\ simp [lab_to_targetTheory.line_ok_light_def, arm8_config_fields,
                   reg_ok_arm8_eq, cmp_ok_arm8_eq, asm_ok_arm8_eq])
QED

Theorem sec_ok_light_arm8_eq[local]:
  backend_arm8$sec_ok_light_arm8 = lab_to_target$sec_ok_light arm8_config
Proof
  rw [FUN_EQ_THM]
  \\ Cases_on `x`
  \\ simp [backend_arm8Theory.sec_ok_light_arm8_def, lab_to_targetTheory.sec_ok_light_def,
           EVERY_CONG, line_ok_light_arm8_eq]
QED

Theorem remove_labels_loop_arm8_eq[local]:
  ∀ck pos labs ffis xs.
    backend_arm8$remove_labels_loop_arm8 ck pos labs ffis xs =
    lab_to_target$remove_labels_loop ck arm8_config pos labs ffis xs
Proof
  Induct_on `ck`
  \\ rpt gen_tac
  \\ CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [backend_arm8Theory.remove_labels_loop_arm8_def])
               THENC RHS_CONV (ONCE_REWRITE_CONV [backend_asmTheory.remove_labels_loop_def]))
  \\ simp [enc_secs_again_arm8_eq, arm8_config_fields, sec_ok_light_arm8_eq]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem remove_labels_arm8_eq[local]:
  ∀ck pos labs ffis xs.
    backend_arm8$remove_labels_arm8 ck pos labs ffis xs =
    lab_to_target$remove_labels ck arm8_config pos labs ffis xs
Proof
  rw [backend_arm8Theory.remove_labels_arm8_def, backend_asmTheory.remove_labels_def,
      enc_sec_list_arm8_eq, remove_labels_loop_arm8_eq]
QED

Theorem compile_lab_arm8_eq[local]:
  ∀c xs.
    backend_arm8$compile_lab_arm8 c xs = backend_asm$compile_lab arm8_config c xs
Proof
  rw [backend_arm8Theory.compile_lab_arm8_def, backend_asmTheory.compile_lab_def,
      remove_labels_arm8_eq]
QED

Theorem lab_to_target_arm8_eq[local]:
  ∀c xs.
    backend_arm8$lab_to_target_arm8 c xs = backend_asm$lab_to_target arm8_config c xs
Proof
  rw [backend_arm8Theory.lab_to_target_arm8_def, backend_asmTheory.lab_to_target_def,
      compile_lab_arm8_eq]
QED

Theorem from_lab_arm8_eq[local]:
  ∀c p bm.
    backend_arm8$from_lab_arm8 c p bm = backend_asm$from_lab arm8_config c p bm
Proof
  rw [backend_arm8Theory.from_lab_arm8_def, backend_asmTheory.from_lab_def, lab_to_target_arm8_eq]
QED

Theorem from_stack_arm8_eq[local]:
  ∀c p bm.
    backend_arm8$from_stack_arm8 c p bm = backend_asm$from_stack arm8_config c p bm
Proof
  rw [backend_arm8Theory.from_stack_arm8_def, backend_asmTheory.from_stack_def,
      arm8_config_fields, from_lab_arm8_eq]
QED

Theorem from_stack_arm8_thm:
  ∀c p bm bytes bytes_len bm1 bm1_len ffi_names shmem_len syms conf_str.
    backend_arm8$from_stack_arm8 c p bm =
      SOME (bytes, bytes_len, bm1, bm1_len, ffi_names, shmem_len, syms, conf_str) ⇒
    ∃c1.
      backend$from_stack arm8_config c p bm = SOME (bytes, bm1, c1) ∧
      ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
      syms = c1.symbols ∧
      LENGTH bytes = bytes_len ∧
      LENGTH bm1 = bm1_len ∧
      LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
      conf_str = encode_backend_config c1
Proof
  rpt gen_tac \\ simp [from_stack_arm8_eq]
  \\ gvs [backend_asmTheory.from_stack_def, backendTheory.from_stack_def]
  \\ gvs [backend_asmTheory.from_lab_def, backendTheory.from_lab_def]
  \\ gvs [backend_asmTheory.attach_bitmaps_def |> DefnBase.one_line_ify NONE, AllCaseEqs()]
  \\ rpt strip_tac \\ gvs []
  \\ gvs [backend_asmTheory.compile_lab_def, backend_asmTheory.lab_to_target_def,
          lab_to_targetTheory.compile_def, lab_to_targetTheory.compile_lab_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ pop_assum kall_tac
  \\ gvs [AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [backendTheory.attach_bitmaps_def]
QED

Theorem compile_prog_max_from_arm8_cv:
  ∀c mc pan_code wprog0 col wprog bm c' fs p
   bytes bytes_len bm1 bm1_len ffi_names shmem_len syms conf_str smax.
    mc.target.config = arm8_config ∧
    add_metadata empty_metadata (pan_to_word$compile_prog ARMv8 pan_code) = wprog0 ∧
    backend_arm8$word_to_word_inlogic_arm8 c.word_to_word_conf wprog0 = SOME (col, wprog) ∧
    pan_word_to_stack_arm8 wprog = (bm, c', fs, p) ∧
    backend_arm8$from_stack_arm8 c p bm =
      SOME (bytes, bytes_len, bm1, bm1_len, ffi_names, shmem_len, syms, conf_str) ∧
    max_depth c'.stack_frame_size
      (full_call_graph InitGlobals_location (fromAList wprog)) = smax ⇒
    ∃c1.
      pan_to_targetProof$compile_prog_max c mc pan_code = (SOME (bytes, bm1, c1), smax) ∧
      ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
      LENGTH bytes = bytes_len ∧
      LENGTH bm1 = bm1_len ∧
      LENGTH c1.lab_conf.shmem_extra = shmem_len
Proof
  rpt strip_tac
  \\ drule word_to_word_inlogic_arm8_thm \\ strip_tac
  \\ drule from_stack_arm8_thm \\ strip_tac
  \\ `word_to_stack$compile arm8_config F wprog = (bm, c', fs, p)` by
       fs [pan_word_to_stack_arm8_eq]
  \\ qexists_tac `c1`
  \\ simp [pan_to_targetProofTheory.compile_prog_max_def, arm8_config_fields]
QED

Theorem extend_with_resource_limit_elim:
  ∀smax avail beh.
    smax < avail ⇒
    semanticsProps$extend_with_resource_limit'
      (pan_to_targetProof$option_lt (SOME smax) (SOME avail)) {beh} = {beh}
Proof
  rw [pan_to_targetProofTheory.option_lt_def,
      semanticsPropsTheory.extend_with_resource_limit'_def]
QED
