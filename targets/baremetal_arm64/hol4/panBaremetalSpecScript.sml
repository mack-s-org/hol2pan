(*
  hol2pan Bare-Metal ARM64 EL1 Target: Pinned Hardware Memory Map,
  PL011 UART0 MMIO Step Semantics, Zero-SVC Reset Shim, and Initial State Contract.

  ZERO Linux kernel, ZERO SVC #0, ZERO libc, ZERO C, ZERO GC.
  Models real ARMv8 EL1h execution from CPU reset (PC = 0x40020000) on QEMU virt
  with ARM PL011 UART0 MMIO at physical address 0x09000000:
    - UARTDR (0x09000000): Data Register (read pops RX byte, write pushes TX byte)
    - UARTFR (0x09000018): Flag Register (bit 4 = RXFE, bit 5 = TXFF)
    - UARTCR (0x09000030): Control Register (0x0301 = UARTEN | TXE | RXE)
*)
Theory panBaremetalSpec
Ancestors
  words arm8 arm8_step targetSem arm8_target alignment list arithmetic pred_set misc
  ffi relation panShimSpec
Libs
  preamble

(* ---- 1. Physical Memory Map (QEMU virt RAM 0x40000000, PL011 UART0 0x09000000) ---- *)

Definition PL011_UART_BASE_def:
  PL011_UART_BASE : word64 = 0x09000000w
End
Definition PL011_UARTDR_def:
  PL011_UARTDR : word64 = 0x09000000w
End
Definition PL011_UARTFR_def:
  PL011_UARTFR : word64 = 0x09000018w
End
Definition PL011_UARTCR_def:
  PL011_UARTCR : word64 = 0x09000030w
End

Definition BM_VENEERS_BASE_def:
  BM_VENEERS_BASE : word64 = 0x40000000w
End
Definition BM_FFIRECV_VENEER_def:
  BM_FFIRECV_VENEER : word64 = 0x40000070w
End
Definition BM_FFISEND_VENEER_def:
  BM_FFISEND_VENEER : word64 = 0x40000080w
End
Definition BM_INSTALL_VENEER_def:
  BM_INSTALL_VENEER : word64 = 0x40000090w
End
Definition BM_EXIT_VENEER_def:
  BM_EXIT_VENEER : word64 = 0x400000A0w
End
Definition BM_CAKE_MAIN_def:
  BM_CAKE_MAIN : word64 = 0x400000B0w
End
Definition BM_SLOT_END_def:
  BM_SLOT_END : word64 = 0x40010000w
End
Definition BM_MAX_CODE_BYTES_def:
  BM_MAX_CODE_BYTES : num = 16384
End

Definition BM_SHIM_BASE_def:
  BM_SHIM_BASE : word64 = 0x40020000w
End
Definition BM_FFIRECV_ADDR_def:
  BM_FFIRECV_ADDR : word64 = 0x40020058w
End
Definition BM_FFISEND_ADDR_def:
  BM_FFISEND_ADDR : word64 = 0x40020090w
End
Definition BM_CML_EXIT_def:
  BM_CML_EXIT : word64 = 0x400200C8w
End
Definition BM_CML_INSTALL_def:
  BM_CML_INSTALL : word64 = 0x400200CCw
End
Definition BM_SHIM_END_def:
  BM_SHIM_END : word64 = 0x40020154w
End

Definition BM_CML_HEAP_def:
  BM_CML_HEAP : word64 = 0x40030000w
End
Definition BM_CML_STACK_def:
  BM_CML_STACK : word64 = 0x40030008w
End
Definition BM_CML_STACKEND_def:
  BM_CML_STACKEND : word64 = 0x40030010w
End
Definition BM_CAKE_BITMAPS_def:
  BM_CAKE_BITMAPS : word64 = 0x40030018w
End
Definition BM_DATA_SLOT_END_def:
  BM_DATA_SLOT_END : word64 = 0x40040000w
End
Definition BM_MAX_BITMAP_WORDS_def:
  BM_MAX_BITMAP_WORDS : num = 8189
End

Definition BM_HEAP_def:
  BM_HEAP : word64 = 0x40050000w
End
Definition BM_STACK_def:
  BM_STACK : word64 = 0x40090000w
End
Definition BM_STACKEND_def:
  BM_STACKEND : word64 = 0x400D0000w
End

Definition bm_cb_begin_def:
  bm_cb_begin (code_len:num) : word64 = BM_CAKE_MAIN + n2w code_len
End
Definition bm_cb_end_def:
  bm_cb_end (code_len:num) : word64 = align_up_64k (bm_cb_begin code_len)
End
Definition bm_cbspace_def:
  bm_cbspace (code_len:num) : num = w2n (bm_cb_end code_len - bm_cb_begin code_len)
End
Definition bm_bm_buf_end_def:
  bm_bm_buf_end (data_len:num) : word64 = BM_CAKE_BITMAPS + n2w (8 * data_len)
End

Definition bm_layout_ok_def:
  bm_layout_ok (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) ⇔
    BM_CAKE_MAIN <₊ cb_begin ∧ cb_begin ≤₊ cb_end ∧ cb_end ≤₊ BM_SLOT_END ∧
    BM_CAKE_BITMAPS ≤₊ bm_buf_end ∧ bm_buf_end ≤₊ BM_DATA_SLOT_END
End

(* ---- 2. Parameterized Bare-Metal Veneers & Exact 85-Word Zero-SVC UART Shim ---- *)

Definition bm_slot_veneers_def:
  bm_slot_veneers (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) : word32 list = [
    (* 0..7: x0 = cake_main (0x400000B0), x1 = [cml_heap (0x40030000)], [x1] = cake_bitmaps (0x40030018) *)
    0x90000000w; 0x9102C000w; 0x90000181w; 0x91000021w;
    0xF9400021w; 0x90000182w; 0x91006042w; 0xF9000022w;
    (* 8..10: [x1, #8] = cake_bitmaps_buffer_begin (bm_buf_end) *)
    arm8_enc_adrp_x2 0x40000020w bm_buf_end;
    arm8_enc_add_x2 bm_buf_end;
    0xF9000422w;
    (* 11..13: [x1, #16] = cake_bitmaps_buffer_end (bm_buf_end) *)
    arm8_enc_adrp_x2 0x4000002Cw bm_buf_end;
    arm8_enc_add_x2 bm_buf_end;
    0xF9000822w;
    (* 14..16: [x1, #24] = cake_codebuffer_begin (cb_begin) *)
    arm8_enc_adrp_x2 0x40000038w cb_begin;
    arm8_enc_add_x2 cb_begin;
    0xF9000C22w;
    (* 17..19: [x1, #32] = cake_codebuffer_end (cb_end) *)
    arm8_enc_adrp_x2 0x40000044w cb_end;
    arm8_enc_add_x2 cb_end;
    0xF9001022w;
    (* 20..27: x2 = [cml_stack], x3 = [cml_stackend], b cake_main, nop *)
    0x90000182w; 0x91002042w; 0xF9400042w; 0x90000183w;
    0x91004063w; 0xF9400063w; 0x14000012w; 0xD503201Fw;
    (* 28..43: b ffirecv64 (0x40020058), b ffisend64 (0x40020090), b cml_install (0x400200CC), b cml_exit (0x400200C8) *)
    0x14007FFAw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x14008004w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x1400800Fw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
    0x1400800Aw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw
  ]
End

Definition pan_baremetal_shim_words_def:
  pan_baremetal_shim_words : word32 list = [
    (* _start: 0x40020000 .. 0x40020054 (22 words, ZERO SVC #0) *)
    0x90000580w; 0x91000000w; 0x9100001Fw; 0xD2A12002w;
    0x52806023w; 0xB9003043w; 0x90000180w; 0x91000000w;
    0x90000081w; 0x91000021w; 0xF9000020w; 0x90000380w;
    0x91000000w; 0x90000081w; 0x91002021w; 0xF9000020w;
    0x90000580w; 0x91000000w; 0x90000081w; 0x91004021w;
    0xF9000020w; 0x17FF7FEBw;
    (* ffirecv64: 0x40020058 .. 0x4002008C (14 words, PL011 UART0 RX polling, ZERO SVC #0) *)
    0xF101047Fw; 0x54000183w; 0xAA0203E9w; 0xD2A1200Aw;
    0xD280002Bw; 0xB940194Cw; 0x3727FFECw; 0xB940014Cw;
    0x382B692Cw; 0x9100056Bw; 0xF101057Fw; 0x54FFFF43w;
    0x3900013Fw; 0xD65F03C0w;
    (* ffisend64: 0x40020090 .. 0x400200C4 (14 words, PL011 UART0 TX polling, ZERO SVC #0) *)
    0xF101047Fw; 0x54000183w; 0xAA0203E9w; 0xD2A1200Aw;
    0xD280002Bw; 0xB940194Cw; 0x372FFFECw; 0x386B692Cw;
    0xB900014Cw; 0x9100056Bw; 0xF101057Fw; 0x54FFFF43w;
    0x3900013Fw; 0xD65F03C0w;
    (* cml_exit: 0x400200C8 (1 word, deterministic halt, ZERO SVC #0) *)
    0x14000000w;
    (* cml_install: 0x400200CC .. 0x40020150 (34 words, overlap-safe guarded copy, ZERO SVC #0) *)
    0xB4000401w; 0xD2A8000Cw; 0xD2A8004Dw; 0xCB000049w;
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

Definition bm_shim_loaded_def:
  bm_shim_loaded (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) (mem:word64 -> word8) ⇔
    words32_in_mem BM_VENEERS_BASE (bm_slot_veneers cb_begin cb_end bm_buf_end) mem ∧
    words32_in_mem BM_SHIM_BASE pan_baremetal_shim_words mem
End

(* ---- 3. Bare-Metal Memory Regions & EL1h Erasure ---- *)

Definition bm_code_region_def:
  bm_code_region (cb_end:word64) : word64 set =
    { a | BM_CAKE_MAIN ≤₊ a ∧ a <₊ cb_end }
End

Definition bm_bitmaps_region_def:
  bm_bitmaps_region (bm_buf_end:word64) : word64 set =
    { a | BM_CAKE_BITMAPS ≤₊ a ∧ a <₊ bm_buf_end }
End

Definition bm_heap_stack_region_def:
  bm_heap_stack_region : word64 set =
    { a | BM_HEAP ≤₊ a ∧ a <₊ BM_STACKEND }
End

Definition bm_prog_addresses_def:
  bm_prog_addresses (cb_end:word64) (bm_buf_end:word64) : word64 set =
    bm_code_region cb_end ∪ bm_bitmaps_region bm_buf_end ∪ bm_heap_stack_region
End

(* EL1h -> EL0 erasure: maps active EL1h stack pointer SP_EL1 to CakeML's SP_EL0
   and clears hardware exception-level/TBI/SA bits while preserving all RAM/GPRs/PC. *)
Definition erase_el1_def:
  erase_el1 (s:arm8_state) : arm8_state =
    s with <|
      PSTATE    := s.PSTATE with <| EL := 0w; SPS := F |>;
      SP_EL0    := s.SP_EL1;
      SP_EL1    := 0w;
      TCR_EL1   := s.TCR_EL1 with <| TBI0 := F; TBI1 := F |>;
      SCTLR_EL1 := s.SCTLR_EL1 with <| A := F; SA0 := F; E0E := F; SA := F; EE := F |>
    |>
End

Definition el1_bits_of_def:
  el1_bits_of (s:arm8_state) : bool # bool # bool # bool # word64 =
    (s.TCR_EL1.TBI0, s.TCR_EL1.TBI1, s.SCTLR_EL1.SA, s.SCTLR_EL1.SA0, s.SP_EL0)
End

Definition restore_el1_def:
  restore_el1 ((t0, t1, sa, sa0, sp0) : bool # bool # bool # bool # word64) (s:arm8_state) : arm8_state =
    s with <|
      PSTATE    := s.PSTATE with <| EL := 1w; SPS := T |>;
      SP_EL1    := s.SP_EL0;
      SP_EL0    := sp0;
      TCR_EL1   := s.TCR_EL1 with <| TBI0 := t0; TBI1 := t1 |>;
      SCTLR_EL1 := s.SCTLR_EL1 with <| A := F; SA := sa; SA0 := sa0; E0E := F; EE := F |>
    |>
End

Definition el1_mode_ok_def:
  el1_mode_ok (s:arm8_state) ⇔
    s.PSTATE.EL = 1w ∧ s.PSTATE.SPS = T ∧ ¬s.SCTLR_EL1.EE ∧ ¬s.SCTLR_EL1.E0E ∧ ¬s.SCTLR_EL1.A
End

Definition el1_sp_ok_def:
  el1_sp_ok (s:arm8_state) ⇔
    el1_mode_ok s ∧ (¬s.SCTLR_EL1.SA ∨ aligned 4 s.SP_EL1)
End

Definition el1_state_ok_def:
  el1_state_ok (s:arm8_state) ⇔
    s.PSTATE.EL = 1w ∧
    s.PSTATE.SPS = T ∧
    ¬s.SCTLR_EL1.EE ∧
    ¬s.SCTLR_EL1.E0E ∧
    ¬s.SCTLR_EL1.A ∧
    s.exception = NoException ∧
    aligned 2 s.PC ∧
    (¬s.SCTLR_EL1.SA ∨ aligned 4 s.SP_EL1)
End

(* ---- 4. Bare-Metal PL011 UART0 MMIO Step Semantics (ZERO SVC #0!) ---- *)

(* Single-instruction MMIO hardware semantics at exact PL011 polling/IO PCs:
   - PC = 0x40020014: STR W3, [X2, #0x30] -> enable UARTCR (0x0301)
   - PC = 0x4002006C: LDR W12, [X10, #0x18] -> read UARTFR (RXFE=0 when inp <> [], or busy 0x10)
   - PC = 0x40020074: LDR W12, [X10, #0x00] -> pop HD inp from UARTDR into X12
   - PC = 0x400200A4: LDR W12, [X10, #0x18] -> read UARTFR (TXFF=0 ready, or busy 0x20)
   - PC = 0x400200B0: STR W12, [X10, #0x00] -> push low byte of X12 to UARTDR (out ++ [b])
   Every other PC executes standard L3 arm8$NextStateARM8 at EL1h with ZERO SVC #0! *)

Definition is_uart_mmio_pc_def:
  is_uart_mmio_pc (pc:word64) ⇔
    pc = 0x40020014w ∨
    pc = 0x4002006Cw ∨
    pc = 0x40020074w ∨
    pc = 0x400200A4w ∨
    pc = 0x400200B0w
End

Definition uart_step_rel_def:
  uart_step_rel
    (inp:word8 list, out:word8 list, s:arm8_state)
    (inp':word8 list, out':word8 list, s':arm8_state) ⇔
    ¬is_svc0_at s ∧
    ( (¬is_uart_mmio_pc s.PC ∧
       NextStateARM8 s = SOME s' ∧
       inp' = inp ∧ out' = out)
    ∨ (s.PC = 0x40020014w ∧
       s.REG 2w = PL011_UART_BASE ∧
       s' = s with PC := s.PC + 4w ∧
       inp' = inp ∧ out' = out)
    ∨ (s.PC = 0x4002006Cw ∧
       s.REG 10w = PL011_UART_BASE ∧
       ((inp ≠ [] ∧ s' = s with <| REG := (12w =+ 0x00w) s.REG; PC := s.PC + 4w |>) ∨
        (s' = s with <| REG := (12w =+ 0x10w) s.REG; PC := s.PC + 4w |>)) ∧
       inp' = inp ∧ out' = out)
    ∨ (s.PC = 0x40020074w ∧
       s.REG 10w = PL011_UART_BASE ∧
       ∃b rest. inp = b :: rest ∧
         s' = s with <| REG := (12w =+ w2w b) s.REG; PC := s.PC + 4w |> ∧
         inp' = rest ∧ out' = out)
    ∨ (s.PC = 0x400200A4w ∧
       s.REG 10w = PL011_UART_BASE ∧
       (s' = s with <| REG := (12w =+ 0x00w) s.REG; PC := s.PC + 4w |> ∨
        s' = s with <| REG := (12w =+ 0x20w) s.REG; PC := s.PC + 4w |>) ∧
       inp' = inp ∧ out' = out)
    ∨ (s.PC = 0x400200B0w ∧
       s.REG 10w = PL011_UART_BASE ∧
       s' = s with PC := s.PC + 4w ∧
       inp' = inp ∧ out' = out ++ [(7 >< 0) (s.REG 12w)]) )
End

Definition bm_det_run_def:
  (bm_det_run 0 (s:arm8_state) (s':arm8_state) ⇔ s' = s) ∧
  (bm_det_run (SUC k) s s' ⇔
     ∃s1. (∀inp out inp' out' t.
             uart_step_rel (inp, out, s) (inp', out', t) ⇔
             inp' = inp ∧ out' = out ∧ t = s1) ∧
          bm_det_run k s1 s')
End

(* ---- 5. Initial Bare-Metal Reset State Predicate (EL1h, PC = 0x40020000, <= 16 KB) ---- *)

Definition pan_bm_loaded_def:
  pan_bm_loaded (bytes:word8 list) (bitmaps:num list) (ms0:arm8_state) ⇔
    let cb_begin = bm_cb_begin (LENGTH bytes) in
    let cb_end = bm_cb_end (LENGTH bytes) in
    let bm_buf_end = bm_bm_buf_end (LENGTH bitmaps) in
      0 < LENGTH bytes ∧
      LENGTH bytes ≤ BM_MAX_CODE_BYTES ∧
      LENGTH bitmaps ≤ BM_MAX_BITMAP_WORDS ∧
      el1_state_ok ms0 ∧
      ms0.PC = BM_SHIM_BASE ∧
      bm_shim_loaded cb_begin cb_end bm_buf_end ms0.MEM ∧
      read_bytearray BM_CAKE_MAIN (LENGTH bytes)
        (λa. if a ∈ bm_prog_addresses cb_end bm_buf_end then SOME (ms0.MEM a) else NONE) = SOME bytes ∧
      (∀i. i < LENGTH bitmaps ⇒
        mem_dword ms0.MEM (BM_CAKE_BITMAPS + n2w (8 * i)) = n2w (EL i bitmaps))
End

(* Helper: Machine config for bare-metal EL1h execution of Pancake code at 0x40000000 *)
Definition bm_mc_slot_def:
  bm_mc_slot (cb_end:word64) (bm_buf_end:word64) ffi_names_l ffi_if inst_if =
    <| prog_addresses    := bm_prog_addresses cb_end bm_buf_end
     ; shared_addresses  := ∅
     ; ffi_entry_pcs     := [BM_FFISEND_VENEER; BM_FFIRECV_VENEER]
     ; ffi_names         := ffi_names_l
     ; ptr_reg           := 0
     ; len_reg           := 1
     ; ptr2_reg          := 2
     ; len2_reg          := 3
     ; ffi_interfer      := ffi_if
     ; callee_saved_regs := [19;20;21;22;23;24;25;26;27;28]
     ; next_interfer     := K I
     ; halt_pc           := BM_EXIT_VENEER
     ; install_pc        := BM_INSTALL_VENEER
     ; install_interfer  := inst_if
     ; target            := arm8_target
     ; mmio_info         := []
     |>
End

Definition arm8_target_el1_def:
  arm8_target_el1 (B : bool # bool # bool # bool # word64) =
    arm8_target with <|
      next     := arm8$Next;
      state_ok := λms. el1_state_ok ms ∧ el1_bits_of ms = B
    |>
End

Definition bm_el1_mc_def:
  bm_el1_mc B (mc : (64, arm8_state, 'c) machine_config) =
    mc with target := arm8_target_el1 B
End

Definition bm_interfer_ok_slot_def:
  bm_interfer_ok_slot (cb_end:word64) (bm_buf_end:word64) (cbspace:num)
                      ffi_names_l B ffi_if inst_if ⇔
    let mc = bm_mc_slot cb_end bm_buf_end ffi_names_l
               (λk (i, bs, s). erase_el1 (ffi_if k (i, bs, restore_el1 B s)))
               (λk (bs, s). erase_el1 (inst_if k (bs, restore_el1 B s))) in
      ffi_interfer_ok BM_CAKE_MAIN mc ∧
      install_interfer_ok BM_CAKE_MAIN cbspace mc ∧
      (∀k i bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
                  el1_sp_ok (ffi_if k (i, bs, s)) ∧
                  el1_bits_of (ffi_if k (i, bs, s)) = B ∧
                  (ffi_if k (i, bs, s)).SP_EL1 = s.SP_EL1) ∧
      (∀k bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
                el1_sp_ok (inst_if k (bs, s)) ∧
                el1_bits_of (inst_if k (bs, s)) = B ∧
                (inst_if k (bs, s)).SP_EL1 = s.SP_EL1)
End

Definition bm_ffi_return_ok_def:
  bm_ffi_return_ok (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64)
                   (bytes2':word8 list) (s:arm8_state) (s':arm8_state) ⇔
    el1_state_ok s' ∧
    el1_bits_of s' = el1_bits_of s ∧
    s'.SCTLR_EL1 = s.SCTLR_EL1 ∧
    s'.TCR_EL1 = s.TCR_EL1 ∧
    s'.PC = s.REG 30w ∧
    s'.SP_EL1 = s.SP_EL1 ∧
    (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ∧
         ¬(∃i. i < LENGTH bytes2' ∧ a = s.REG 2w + n2w i) ⇒ s'.MEM a = s.MEM a) ∧
    (∀i. i < LENGTH bytes2' ⇒ s'.MEM (s.REG 2w + n2w i) = EL i bytes2')
End

Definition bm_install_return_ok_def:
  bm_install_return_ok (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64)
                       (bytes:word8 list) (s:arm8_state) (s':arm8_state) ⇔
    el1_state_ok s' ∧
    el1_bits_of s' = el1_bits_of s ∧
    s'.SCTLR_EL1 = s.SCTLR_EL1 ∧
    s'.TCR_EL1 = s.TCR_EL1 ∧
    s'.PC = s.REG 30w ∧
    s'.REG 0w = s.REG 2w ∧
    s'.SP_EL1 = s.SP_EL1 ∧
    (∀r. r ∈ {19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w} ⇒ s'.REG r = s.REG r) ∧
    bm_shim_loaded cb_begin cb_end bm_buf_end s'.MEM ∧
    (∀a. a ∈ bm_prog_addresses cb_end bm_buf_end ⇒
         s'.MEM a = asm_write_bytearray (s.REG 2w) bytes s.MEM a)
End
