(*
  panShimSpec: Trusted Zero-GC Linux AArch64 16 KB Code-Slot Hardware,
  ELF Layout, Real ARMv8 EL0 Erasure & 3-Syscall Contract (SHA-256 Pinned).

  Contains ONLY trusted boundary definitions (zero proof tactics):
    1. Fixed RX code slot [0x400000..0x410000) enforcing LENGTH bytes <= 16,384,
       fixed _start = 0x420000, data slot [0x430000..0x440000), rx_tmp = 0x440000,
       pan_heap = 0x450000 (256 KiB), pan_stack = 0x490000..0x4D0000 (256 KiB).
    2. Parameterized 44-word ARM64 veneers (pan_slot_veneers) and exact 110-word
       raw Linux AArch64 syscall shims (pan_shim16_words, pan_shim64_words).
    3. Real ARMv8 EL0 processor-bit erasure (TBI0=T, TBI1=F, SA0=T, lo55).
    4. Explicit Linux AArch64 svc #0 contracts (read=63, write=64, exit_group=94)
       and whole-binary transition relation (whole_step).
    5. Parameterized initial ELF loaded predicate (pan_slot_loaded).
*)
Theory panShimSpec
Ancestors
  words arithmetic list pred_set alignment relation
  arm8 arm8_step arm8_target targetSem ffi misc
Libs
  preamble

(* ---- 1. Fixed Zero-GC Slot Virtual Addresses ---- *)

Definition PAN_VENEERS_BASE_def:
  PAN_VENEERS_BASE : word64 = 0x00400000w
End
Definition PAN_FFIRECV_VENEER_def:
  PAN_FFIRECV_VENEER : word64 = 0x00400070w
End
Definition PAN_FFISEND_VENEER_def:
  PAN_FFISEND_VENEER : word64 = 0x00400080w
End
Definition PAN_INSTALL_VENEER_def:
  PAN_INSTALL_VENEER : word64 = 0x00400090w
End
Definition PAN_EXIT_VENEER_def:
  PAN_EXIT_VENEER : word64 = 0x004000A0w
End
Definition PAN_CAKE_MAIN_def:
  PAN_CAKE_MAIN : word64 = 0x004000B0w
End
Definition PAN_SLOT_END_def:
  PAN_SLOT_END : word64 = 0x00410000w
End
Definition PAN_MAX_CODE_BYTES_def:
  PAN_MAX_CODE_BYTES : num = 16384
End
Definition PAN_SHIM_BASE_def:
  PAN_SHIM_BASE : word64 = 0x00420000w
End
Definition PAN_FFIRECV_def:
  PAN_FFIRECV : word64 = 0x00420040w
End
Definition PAN_FFISEND_def:
  PAN_FFISEND : word64 = 0x004200C0w
End
Definition PAN_CML_EXIT_def:
  PAN_CML_EXIT : word64 = 0x0042011Cw
End
Definition PAN_CML_INSTALL_def:
  PAN_CML_INSTALL : word64 = 0x00420130w
End
Definition PAN_SHIM_END_def:
  PAN_SHIM_END : word64 = 0x004201B8w
End
Definition PAN_CML_HEAP_def:
  PAN_CML_HEAP : word64 = 0x00430000w
End
Definition PAN_CML_STACK_def:
  PAN_CML_STACK : word64 = 0x00430008w
End
Definition PAN_CML_STACKEND_def:
  PAN_CML_STACKEND : word64 = 0x00430010w
End
Definition PAN_CAKE_BITMAPS_def:
  PAN_CAKE_BITMAPS : word64 = 0x00430018w
End
Definition PAN_DATA_SLOT_END_def:
  PAN_DATA_SLOT_END : word64 = 0x00440000w
End
Definition PAN_MAX_BITMAP_WORDS_def:
  PAN_MAX_BITMAP_WORDS : num = 8189
End
Definition PAN_RX_TMP_def:
  PAN_RX_TMP : word64 = 0x00440000w
End
Definition PAN_HEAP_def:
  PAN_HEAP : word64 = 0x00450000w
End
Definition PAN_STACK_def:
  PAN_STACK : word64 = 0x00490000w
End
Definition PAN_STACKEND_def:
  PAN_STACKEND : word64 = 0x004D0000w
End

Definition align_up_64k_def:
  align_up_64k (a:word64) : word64 = (a + 0xFFFFw) && 0xFFFFFFFFFFFF0000w
End

Definition slot_cb_begin_def:
  slot_cb_begin (code_len:num) : word64 = PAN_CAKE_MAIN + n2w code_len
End

Definition slot_cb_end_def:
  slot_cb_end (code_len:num) : word64 = align_up_64k (slot_cb_begin code_len)
End

Definition slot_cbspace_def:
  slot_cbspace (code_len:num) : num = w2n (slot_cb_end code_len - slot_cb_begin code_len)
End

Definition slot_bm_buf_end_def:
  slot_bm_buf_end (data_len:num) : word64 = PAN_CAKE_BITMAPS + n2w (8 * data_len)
End

Definition slot_layout_ok_def:
  slot_layout_ok (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) ⇔
    PAN_CAKE_MAIN <₊ cb_begin ∧ cb_begin ≤₊ cb_end ∧ cb_end ≤₊ PAN_SLOT_END ∧
    PAN_CAKE_BITMAPS ≤₊ bm_buf_end ∧ bm_buf_end ≤₊ PAN_DATA_SLOT_END
End

(* ---- 2. Parameterized ARM64 Veneers & Fixed 110-Word Syscall Shims ---- *)

Definition arm8_enc_adrp_x2_def:
  arm8_enc_adrp_x2 (pc:word64) (tgt:word64) : word32 =
    let delta : word64 = ((tgt && 0xFFFFFFFFFFFFF000w) - (pc && 0xFFFFFFFFFFFFF000w)) ≫ 12 in
    let immlo : word32 = w2w ((1 >< 0) delta : 2 word) in
    let immhi : word32 = w2w ((20 >< 2) delta : 19 word) in
      0x90000002w ‖ (immlo ≪ 29) ‖ (immhi ≪ 5)
End

Definition arm8_enc_add_x2_def:
  arm8_enc_add_x2 (tgt:word64) : word32 =
    let imm12 : word32 = w2w ((11 >< 0) tgt : 12 word) in
      0x91000042w ‖ (imm12 ≪ 10)
End

Definition pan_slot_veneers_def:
  pan_slot_veneers (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) : word32 list = [
    (* 0..7: x0 = cake_main (0x4000B0), x1 = [cml_heap (0x430000)], [x1] = cake_bitmaps (0x430018) *)
    0x90000000w; 0x9102C000w; 0x90000181w; 0x91000021w;
    0xF9400021w; 0x90000182w; 0x91006042w; 0xF9000022w;
    (* 8..10: [x1, #8] = cake_bitmaps_buffer_begin (bm_buf_end) *)
    arm8_enc_adrp_x2 0x00400020w bm_buf_end;
    arm8_enc_add_x2 bm_buf_end;
    0xF9000422w;
    (* 11..13: [x1, #16] = cake_bitmaps_buffer_end (bm_buf_end) *)
    arm8_enc_adrp_x2 0x0040002Cw bm_buf_end;
    arm8_enc_add_x2 bm_buf_end;
    0xF9000822w;
    (* 14..16: [x1, #24] = cake_codebuffer_begin (cb_begin) *)
    arm8_enc_adrp_x2 0x00400038w cb_begin;
    arm8_enc_add_x2 cb_begin;
    0xF9000C22w;
    (* 17..19: [x1, #32] = cake_codebuffer_end (cb_end) *)
    arm8_enc_adrp_x2 0x00400044w cb_end;
    arm8_enc_add_x2 cb_end;
    0xF9001022w;
    (* 20..27: x2 = [cml_stack (0x430008)], x3 = [cml_stackend (0x430010)], b cake_main, nop *)
    0x90000182w; 0x91002042w; 0xF9400042w; 0x90000183w;
    0x91004063w; 0xF9400063w; 0x14000012w; 0xD503201Fw;
    (* 28..43: b ffirecv (0x420040), b ffisend (0x4200C0), b cml_install (0x420130), b cml_exit (0x42011C) *)
    0x14007FF4w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x14008010w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x14008028w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x1400801Fw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw
  ]
End

Definition pan_shim16_words_def:
  pan_shim16_words : word32 list = [
    (* _start: 0x420000 .. 0x42003C (16 words) *)
    0x90000180w; 0x91000000w; 0x90000081w; 0x91000021w;
    0xF9000020w; 0x90000380w; 0x91000000w; 0x90000081w;
    0x91002021w; 0xF9000020w; 0x90000580w; 0x91000000w;
    0x90000081w; 0x91004021w; 0xF9000020w; 0x17FF7FF1w;
    (* ffirecv16: 0x420040 .. 0x4200BC (32 words) *)
    0xF100447Fw; 0x540003C3w; 0xAA0203E9w; 0x9000010Aw;
    0x9100014Aw; 0xD280020Bw; 0xB40001ABw; 0xD2800000w;
    0xAA0A03E1w; 0xAA0B03E2w; 0xD28007E8w; 0xD4000001w;
    0xB100101Fw; 0x54FFFF20w; 0xF100001Fw; 0x540001CDw;
    0x8B00014Aw; 0xCB00016Bw; 0x17FFFFF4w; 0x9000010Cw;
    0x9100018Cw; 0xD280000Bw; 0x386B698Aw; 0x9100056Bw;
    0x382B692Aw; 0xF100417Fw; 0x54FFFF83w; 0x3900013Fw;
    0xD65F03C0w; 0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
    (* ffisend16: 0x4200C0 .. 0x420118 (23 words) *)
    0xF100447Fw; 0x540002A3w; 0xAA0203E9w; 0x9100044Aw;
    0xD280020Bw; 0xB40001ABw; 0xD2800020w; 0xAA0A03E1w;
    0xAA0B03E2w; 0xD2800808w; 0xD4000001w; 0xB100101Fw;
    0x54FFFF20w; 0xF100001Fw; 0x540000CDw; 0x8B00014Aw;
    0xCB00016Bw; 0x17FFFFF4w; 0x3900013Fw; 0xD65F03C0w;
    0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
    (* cml_exit: 0x42011C .. 0x42012C (5 words) *)
    0xB4000040w; 0xD2800020w; 0xD2800BC8w; 0xD4000001w;
    0x14000000w;
    (* cml_install: 0x420130 .. 0x4201B4 (34 words, overlap-safe guarded copy, ZERO SVC #0) *)
    0xB4000401w; 0xD2A0080Cw; 0xD2A0084Dw; 0xCB000049w;
    0xEB01013Fw; 0x540001E3w; 0xD2800009w; 0x3869680Aw;
    0x8B09004Bw; 0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w;
    0xCB0D016Ew; 0xF10801DFw; 0x54000043w; 0x3900016Aw;
    0x91000529w; 0xEB01013Fw; 0x54FFFEA3w; 0x1400000Dw;
    0xAA0103E9w; 0xD1000529w; 0x3869680Aw; 0x8B09004Bw;
    0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w; 0xCB0D016Ew;
    0xF10801DFw; 0x54000043w; 0x3900016Aw; 0xB5FFFEC9w;
    0xAA0203E0w; 0xD65F03C0w
  ]
End

Definition pan_shim64_words_def:
  pan_shim64_words : word32 list = [
    (* _start: 0x420000 .. 0x42003C (16 words) *)
    0x90000180w; 0x91000000w; 0x90000081w; 0x91000021w;
    0xF9000020w; 0x90000380w; 0x91000000w; 0x90000081w;
    0x91002021w; 0xF9000020w; 0x90000580w; 0x91000000w;
    0x90000081w; 0x91004021w; 0xF9000020w; 0x17FF7FF1w;
    (* ffirecv64: 0x420040 .. 0x4200BC (32 words) *)
    0xF101047Fw; 0x540003C3w; 0xAA0203E9w; 0x9000010Aw;
    0x9100014Aw; 0xD280080Bw; 0xB40001ABw; 0xD2800000w;
    0xAA0A03E1w; 0xAA0B03E2w; 0xD28007E8w; 0xD4000001w;
    0xB100101Fw; 0x54FFFF20w; 0xF100001Fw; 0x540001CDw;
    0x8B00014Aw; 0xCB00016Bw; 0x17FFFFF4w; 0x9000010Cw;
    0x9100018Cw; 0xD280000Bw; 0x386B698Aw; 0x9100056Bw;
    0x382B692Aw; 0xF101017Fw; 0x54FFFF83w; 0x3900013Fw;
    0xD65F03C0w; 0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
    (* ffisend64: 0x4200C0 .. 0x420118 (23 words) *)
    0xF101047Fw; 0x540002A3w; 0xAA0203E9w; 0x9100044Aw;
    0xD280080Bw; 0xB40001ABw; 0xD2800020w; 0xAA0A03E1w;
    0xAA0B03E2w; 0xD2800808w; 0xD4000001w; 0xB100101Fw;
    0x54FFFF20w; 0xF100001Fw; 0x540000CDw; 0x8B00014Aw;
    0xCB00016Bw; 0x17FFFFF4w; 0x3900013Fw; 0xD65F03C0w;
    0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
    (* cml_exit: 0x42011C .. 0x42012C (5 words) *)
    0xB4000040w; 0xD2800020w; 0xD2800BC8w; 0xD4000001w;
    0x14000000w;
    (* cml_install: 0x420130 .. 0x4201B4 (34 words, overlap-safe guarded copy, ZERO SVC #0) *)
    0xB4000401w; 0xD2A0080Cw; 0xD2A0084Dw; 0xCB000049w;
    0xEB01013Fw; 0x540001E3w; 0xD2800009w; 0x3869680Aw;
    0x8B09004Bw; 0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w;
    0xCB0D016Ew; 0xF10801DFw; 0x54000043w; 0x3900016Aw;
    0x91000529w; 0xEB01013Fw; 0x54FFFEA3w; 0x1400000Dw;
    0xAA0103E9w; 0xD1000529w; 0x3869680Aw; 0x8B09004Bw;
    0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w; 0xCB0D016Ew;
    0xF10801DFw; 0x54000043w; 0x3900016Aw; 0xB5FFFEC9w;
    0xAA0203E0w; 0xD65F03C0w
  ]
End

Definition words32_in_mem_def:
  (words32_in_mem (base:word64) [] (mem:word64 -> word8) ⇔ T) ∧
  (words32_in_mem base (w::ws) mem ⇔
    mem base        = (7 >< 0) w ∧
    mem (base + 1w) = (15 >< 8) w ∧
    mem (base + 2w) = (23 >< 16) w ∧
    mem (base + 3w) = (31 >< 24) w ∧
    words32_in_mem (base + 4w) ws mem)
End

Definition shim_loaded_slot_def:
  shim_loaded_slot (shim_ws:word32 list) (cb_begin:word64) (cb_end:word64)
                   (bm_buf_end:word64) (mem:word64 -> word8) ⇔
    words32_in_mem PAN_VENEERS_BASE (pan_slot_veneers cb_begin cb_end bm_buf_end) mem ∧
    words32_in_mem PAN_SHIM_BASE shim_ws mem
End

(* ---- 3. Memory Regions ---- *)

Definition pan_code_region_slot_def:
  pan_code_region_slot (cb_end:word64) : word64 set =
    { a | PAN_CAKE_MAIN ≤₊ a ∧ a <₊ cb_end }
End

Definition pan_bitmaps_region_slot_def:
  pan_bitmaps_region_slot (bm_buf_end:word64) : word64 set =
    { a | PAN_CAKE_BITMAPS ≤₊ a ∧ a <₊ bm_buf_end }
End

Definition pan_heap_stack_region_def:
  pan_heap_stack_region : word64 set =
    { a | PAN_HEAP ≤₊ a ∧ a <₊ PAN_STACKEND }
End

Definition pan_prog_addresses_slot_def:
  pan_prog_addresses_slot (cb_end:word64) (bm_buf_end:word64) : word64 set =
    pan_code_region_slot cb_end ∪
    pan_bitmaps_region_slot bm_buf_end ∪
    pan_heap_stack_region
End

Definition pan_shim_code_region_def:
  pan_shim_code_region : word64 set =
    { a | PAN_VENEERS_BASE ≤₊ a ∧ a <₊ PAN_CAKE_MAIN } ∪
    { a | PAN_SHIM_BASE ≤₊ a ∧ a <₊ PAN_SHIM_END }
End

Definition pan_rx_tmp_region_def:
  pan_rx_tmp_region : word64 set =
    { a | PAN_RX_TMP ≤₊ a ∧ a <₊ PAN_RX_TMP + 64w }
End

Definition pan_cml_ptrs_region_def:
  pan_cml_ptrs_region : word64 set =
    { a | PAN_CML_HEAP ≤₊ a ∧ a <₊ PAN_CAKE_BITMAPS }
End

Definition pan_heap_hdr_region_def:
  pan_heap_hdr_region : word64 set =
    { a | PAN_HEAP ≤₊ a ∧ a <₊ PAN_HEAP + 40w }
End

(* ---- 4. Real ARMv8 EL0 Processor-Bit Target & Machine Configuration ---- *)

Definition erase_def:
  erase (s:arm8_state) =
    s with <| TCR_EL1   := s.TCR_EL1 with <| TBI0 := F; TBI1 := F |>;
              SCTLR_EL1 := s.SCTLR_EL1 with SA0 := F |>
End

Definition bits_of_def:
  bits_of (s:arm8_state) = (s.TCR_EL1.TBI0, s.TCR_EL1.TBI1, s.SCTLR_EL1.SA0)
End

Definition restore_def:
  restore (B:bool # bool # bool) (s:arm8_state) =
    s with <| TCR_EL1   := s.TCR_EL1 with <| TBI0 := FST B; TBI1 := FST (SND B) |>;
              SCTLR_EL1 := s.SCTLR_EL1 with SA0 := SND (SND B) |>
End

Definition untagged_def:
  untagged (a:word64) ⇔ ((63 >< 55) a = (0w:word9))
End

Definition sp_ok_def:
  sp_ok (s:arm8_state) ⇔
    s.PSTATE.EL = 0w ∧ (¬s.SCTLR_EL1.SA0 ∨ aligned 4 s.SP_EL0)
End

Definition lo55_def:
  lo55 (mc : (64, 'b, 'c) machine_config) ⇔
    ∀a. a ∈ mc.prog_addresses ∨ a = mc.halt_pc ∨ a = mc.install_pc ∨ MEM a mc.ffi_entry_pcs ⇒
        untagged a
End

Definition arm8_target_real_def:
  arm8_target_real (B : bool # bool # bool) =
    arm8_target with <|
      next := arm8$Next;
      state_ok := λms. arm8_ok (erase ms) ∧ bits_of ms = B ∧
                       (¬SND (SND B) ∨ aligned 4 ms.SP_EL0)
    |>
End

Definition real_mc_def:
  real_mc (B : bool # bool # bool) (mc : (64, arm8_state, 'c) machine_config) =
    mc with target := arm8_target_real B
End

Definition pan_mc_slot_def:
  pan_mc_slot (cb_end:word64) (bm_buf_end:word64) ffi_names_l ffi_if inst_if =
    <| prog_addresses    := pan_prog_addresses_slot cb_end bm_buf_end
     ; shared_addresses  := ∅
     ; ffi_entry_pcs     := [PAN_FFISEND_VENEER; PAN_FFIRECV_VENEER]
     ; ffi_names         := ffi_names_l
     ; ptr_reg           := 0
     ; len_reg           := 1
     ; ptr2_reg          := 2
     ; len2_reg          := 3
     ; ffi_interfer      := ffi_if
     ; callee_saved_regs := [19;20;21;22;23;24;25;26;27;28]
     ; next_interfer     := K I
     ; halt_pc           := PAN_EXIT_VENEER
     ; install_pc        := PAN_INSTALL_VENEER
     ; install_interfer  := inst_if
     ; target            := arm8_target
     ; mmio_info         := []
     |>
End

Definition real_interfer_ok_slot_def:
  real_interfer_ok_slot (cb_end:word64) (bm_buf_end:word64) (cbspace:num)
                        ffi_names_l B ffi_if inst_if ⇔
    let mc = pan_mc_slot cb_end bm_buf_end ffi_names_l
               (λk (i, bs, s). erase (ffi_if k (i, bs, restore B s)))
               (λk (bs, s). erase (inst_if k (bs, restore B s))) in
      ffi_interfer_ok PAN_CAKE_MAIN mc ∧
      install_interfer_ok PAN_CAKE_MAIN cbspace mc ∧
      (∀k i bs s. bits_of s = B ⇒
                  bits_of (ffi_if k (i, bs, s)) = B ∧
                  (ffi_if k (i, bs, s)).SP_EL0 = s.SP_EL0) ∧
      (∀k bs s. bits_of s = B ⇒
                bits_of (inst_if k (bs, s)) = B ∧
                (inst_if k (bs, s)).SP_EL0 = s.SP_EL0)
End

(* ---- 5. Explicit Linux AArch64 svc #0 Syscall Contracts & Whole-Binary Step ---- *)

Definition svc_frame_rel_def:
  svc_frame_rel (s:arm8_state) (s':arm8_state) ⇔
    s'.PC = s.PC + 4w ∧
    s'.exception = NoException ∧
    s'.PSTATE.EL = s.PSTATE.EL ∧
    s'.SCTLR_EL1 = s.SCTLR_EL1 ∧
    s'.TCR_EL1 = s.TCR_EL1 ∧
    s'.SP_EL0 = s.SP_EL0 ∧
    (∀r. r ≠ 0w ⇒ s'.REG r = s.REG r)
End

Definition svc_read_rel_def:
  svc_read_rel (inp:word8 list) (s:arm8_state) (s':arm8_state) (rest:word8 list) ⇔
    s.REG 8w = 63w ∧
    s.REG 0w = 0w ∧
    svc_frame_rel s s' ∧
    ( (s'.REG 0w = -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
      (s'.REG 0w = 0w ∧ inp = [] ∧ s'.MEM = s.MEM ∧ rest = []) ∨
      (word_msb (s'.REG 0w) ∧ s'.REG 0w ≠ -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
      (∃n. 1 ≤ n ∧ n ≤ w2n (s.REG 2w) ∧ n ≤ LENGTH inp ∧
           s'.REG 0w = n2w n ∧
           s'.MEM = asm_write_bytearray (s.REG 1w) (TAKE n inp) s.MEM ∧
           rest = DROP n inp) )
End

Definition svc_read_noerr_rel_def:
  svc_read_noerr_rel (inp:word8 list) (s:arm8_state) (s':arm8_state) (rest:word8 list) ⇔
    s.REG 8w = 63w ∧
    s.REG 0w = 0w ∧
    svc_frame_rel s s' ∧
    ( (s'.REG 0w = -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
      (s'.REG 0w = 0w ∧ inp = [] ∧ s'.MEM = s.MEM ∧ rest = []) ∨
      (∃n. 1 ≤ n ∧ n ≤ w2n (s.REG 2w) ∧ n ≤ LENGTH inp ∧
           s'.REG 0w = n2w n ∧
           s'.MEM = asm_write_bytearray (s.REG 1w) (TAKE n inp) s.MEM ∧
           rest = DROP n inp) )
End

Definition svc_write_rel_def:
  svc_write_rel (s:arm8_state) (s':arm8_state) (out:word8 list) ⇔
    s.REG 8w = 64w ∧
    s.REG 0w = 1w ∧
    svc_frame_rel s s' ∧
    s'.MEM = s.MEM ∧
    ( (s'.REG 0w = -4w ∧ out = []) ∨
      (∃n. 1 ≤ n ∧ n ≤ w2n (s.REG 2w) ∧
           s'.REG 0w = n2w n ∧
           out = GENLIST (λi. s.MEM (s.REG 1w + n2w i)) n) ∨
      ((s'.REG 0w = 0w ∨ (word_msb (s'.REG 0w) ∧ s'.REG 0w ≠ -4w)) ∧ out = []) )
End

Definition svc_write_noerr_rel_def:
  svc_write_noerr_rel (s:arm8_state) (s':arm8_state) (out:word8 list) ⇔
    s.REG 8w = 64w ∧
    s.REG 0w = 1w ∧
    svc_frame_rel s s' ∧
    s'.MEM = s.MEM ∧
    ( (s'.REG 0w = -4w ∧ out = []) ∨
      (∃n. 1 ≤ n ∧ n ≤ w2n (s.REG 2w) ∧
           s'.REG 0w = n2w n ∧
           out = GENLIST (λi. s.MEM (s.REG 1w + n2w i)) n) )
End

Definition svc_exit_group_rel_def:
  svc_exit_group_rel (exit_code:word64) (s:arm8_state) ⇔
    s.REG 8w = 94w ∧
    s.REG 0w = exit_code ∧
    s.MEM s.PC = 0x01w ∧
    s.MEM (s.PC + 1w) = 0x00w ∧
    s.MEM (s.PC + 2w) = 0x00w ∧
    s.MEM (s.PC + 3w) = 0xD4w
End

Definition is_svc0_at_def:
  is_svc0_at (s:arm8_state) ⇔
    s.MEM s.PC = 0x01w ∧
    s.MEM (s.PC + 1w) = 0x00w ∧
    s.MEM (s.PC + 2w) = 0x00w ∧
    s.MEM (s.PC + 3w) = 0xD4w
End

Definition whole_step_def:
  whole_step rrel wrel
    (inp:word8 list, out:word8 list, s:arm8_state)
    (inp':word8 list, out':word8 list, s':arm8_state) ⇔
    (¬is_svc0_at s ∧ NextStateARM8 s = SOME s' ∧ inp' = inp ∧ out' = out) ∨
    (is_svc0_at s ∧ s.REG 8w = 63w ∧ rrel inp s s' inp' ∧ out' = out) ∨
    (is_svc0_at s ∧ s.REG 8w = 64w ∧ ∃chunk. wrel s s' chunk ∧ inp' = inp ∧ out' = out ++ chunk)
End

Definition shim_step_def:
  shim_step = whole_step svc_read_rel svc_write_rel
End

(* ---- 6. Initial ELF Memory & CPU State Predicate (STRICT <= 16,384 B Zero-GC Cap) ---- *)

Definition pan_slot_loaded_def:
  pan_slot_loaded (shim_ws:word32 list) (bytes:word8 list) (bitmaps:num list) (ms0:arm8_state) ⇔
    let cb_begin = slot_cb_begin (LENGTH bytes) in
    let cb_end = slot_cb_end (LENGTH bytes) in
    let bm_buf_end = slot_bm_buf_end (LENGTH bitmaps) in
      0 < LENGTH bytes ∧
      LENGTH bytes ≤ PAN_MAX_CODE_BYTES ∧
      LENGTH bitmaps ≤ PAN_MAX_BITMAP_WORDS ∧
      arm8_ok (erase ms0) ∧
      sp_ok ms0 ∧
      ms0.PC = PAN_SHIM_BASE ∧
      shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end ms0.MEM ∧
      read_bytearray PAN_CAKE_MAIN (LENGTH bytes)
        (λa. if a ∈ pan_prog_addresses_slot cb_end bm_buf_end then SOME (ms0.MEM a) else NONE) = SOME bytes ∧
      (∀i. i < LENGTH bitmaps ⇒
        mem_dword ms0.MEM (PAN_CAKE_BITMAPS + n2w (8 * i)) = n2w (EL i bitmaps))
End
