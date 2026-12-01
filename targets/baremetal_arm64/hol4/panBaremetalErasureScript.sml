(*
  hol2pan Bare-Metal ARM64 EL1h Erasure & Machine-Semantics Lift.

  Proves that real bare-metal ARMv8 EL1h execution (PSTATE.EL = 1w, PSTATE.SPS = T,
  SP_EL1 active, TBI0/TBI1/SA arbitrary, EE=F, E0E=F, A=F) simulates CakeML's
  proved EL0 `arm8_target_exact` semantics via `erase_el1` / `restore_el1`:
    1. `Next_frame_el1`: L3 `arm8$Next` preserves EL=1w, SPS=T, TCR_EL1, SCTLR_EL1, SP_EL0.
    2. `Next_erase_el1` / `NextStateARM8_el1_restore`: full L3 single-step EL1h erasure.
    3. `bm_el1_mc_evaluate_exact_eq` & `machine_sem_el1_eq_exact`: unconditional
       equivalence between `bm_el1_mc B mc` (EL1h) and `erase_el1_mc B mc`
       (`arm8_target_exact sa`, already proved target_ok in `panArm8ErasureTheory`).
*)
Theory panBaremetalErasure
Ancestors
  words arm8 arm8_step targetSem arm8_target arm8_targetProof asmProps alignment
  state_transformer bitstring panShimSpec panArm8Erasure panBaremetalSpec
Libs
  preamble wordsLib blastLib bitstringLib

(* ---- 1. Definitions & Field Round-Trip Lemmas ---- *)

Definition erase_el1_mc_def:
  erase_el1_mc (B : bool # bool # bool # bool # word64)
               (mc : (64, arm8_state, 'c) machine_config) =
    mc with <|
      target           := arm8_target_exact (FST (SND (SND B)));
      ffi_interfer     := λk (i, bs, s). erase_el1 (mc.ffi_interfer k (i, bs, restore_el1 B s));
      install_interfer := λk (bs, s). erase_el1 (mc.install_interfer k (bs, restore_el1 B s))
    |>
End

Theorem el1_state_ok_imp_sp_ok:
  ∀s. el1_state_ok s ⇒ el1_sp_ok s ∧ el1_mode_ok s
Proof
  simp [el1_state_ok_def, el1_sp_ok_def, el1_mode_ok_def]
QED

Theorem erase_el1_fields:
  ∀s.
    (erase_el1 s).PC = s.PC ∧
    (erase_el1 s).REG = s.REG ∧
    (erase_el1 s).MEM = s.MEM ∧
    (erase_el1 s).SP_EL0 = s.SP_EL1 ∧
    (erase_el1 s).SP_EL1 = 0w ∧
    (erase_el1 s).PSTATE.EL = 0w ∧
    (erase_el1 s).PSTATE.SPS = F ∧
    (erase_el1 s).PSTATE.N = s.PSTATE.N ∧
    (erase_el1 s).PSTATE.Z = s.PSTATE.Z ∧
    (erase_el1 s).PSTATE.C = s.PSTATE.C ∧
    (erase_el1 s).PSTATE.V = s.PSTATE.V ∧
    (erase_el1 s).exception = s.exception ∧
    (erase_el1 s).branch_hint = s.branch_hint ∧
    ¬(erase_el1 s).SCTLR_EL1.A ∧
    ¬(erase_el1 s).SCTLR_EL1.E0E ∧
    ¬(erase_el1 s).SCTLR_EL1.EE ∧
    ¬(erase_el1 s).SCTLR_EL1.SA ∧
    ¬(erase_el1 s).SCTLR_EL1.SA0 ∧
    ¬(erase_el1 s).TCR_EL1.TBI0 ∧
    ¬(erase_el1 s).TCR_EL1.TBI1
Proof
  simp [erase_el1_def]
QED

Theorem erase_el1_reads_all:
  ∀s.
    (erase_el1 s).MEM = s.MEM ∧ (erase_el1 s).PC = s.PC ∧
    (erase_el1 s).REG = s.REG ∧ (erase_el1 s).SCTLR_EL2 = s.SCTLR_EL2 ∧
    (erase_el1 s).SCTLR_EL3 = s.SCTLR_EL3 ∧ (erase_el1 s).SP_EL2 = s.SP_EL2 ∧
    (erase_el1 s).SP_EL3 = s.SP_EL3 ∧ (erase_el1 s).TCR_EL2 = s.TCR_EL2 ∧
    (erase_el1 s).TCR_EL3 = s.TCR_EL3 ∧ (erase_el1 s).branch_hint = s.branch_hint ∧
    (erase_el1 s).exception = s.exception
Proof
  simp [erase_el1_def]
QED

Theorem erase_el1_upds:
  (∀g s. (erase_el1 s) with MEM updated_by g = erase_el1 (s with MEM updated_by g)) ∧
  (∀g s. (erase_el1 s) with PC updated_by g = erase_el1 (s with PC updated_by g)) ∧
  (∀g s. (erase_el1 s) with REG updated_by g = erase_el1 (s with REG updated_by g)) ∧
  (∀g s. (erase_el1 s) with SCTLR_EL2 updated_by g = erase_el1 (s with SCTLR_EL2 updated_by g)) ∧
  (∀g s. (erase_el1 s) with SCTLR_EL3 updated_by g = erase_el1 (s with SCTLR_EL3 updated_by g)) ∧
  (∀g s. (erase_el1 s) with SP_EL2 updated_by g = erase_el1 (s with SP_EL2 updated_by g)) ∧
  (∀g s. (erase_el1 s) with SP_EL3 updated_by g = erase_el1 (s with SP_EL3 updated_by g)) ∧
  (∀g s. (erase_el1 s) with TCR_EL2 updated_by g = erase_el1 (s with TCR_EL2 updated_by g)) ∧
  (∀g s. (erase_el1 s) with TCR_EL3 updated_by g = erase_el1 (s with TCR_EL3 updated_by g)) ∧
  (∀g s. (erase_el1 s) with branch_hint updated_by g = erase_el1 (s with branch_hint updated_by g)) ∧
  (∀g s. (erase_el1 s) with exception updated_by g = erase_el1 (s with exception updated_by g))
Proof
  rpt conj_tac \\ rpt gen_tac \\ simp [erase_el1_def]
QED

Theorem restore_el1_erase_el1:
  ∀B s. el1_mode_ok s ∧ el1_bits_of s = B ⇒ restore_el1 B (erase_el1 s) = s
Proof
  rpt gen_tac \\ PairCases_on `B`
  \\ rw [el1_mode_ok_def, el1_bits_of_def, restore_el1_def, erase_el1_def]
  \\ simp [arm8_state_component_equality, ProcState_component_equality,
           TCR_EL1_component_equality, SCTLRType_component_equality]
QED

Theorem el1_bits_of_restore_el1:
  ∀B s. el1_bits_of (restore_el1 B s) = B
Proof
  PairCases \\ simp [el1_bits_of_def, restore_el1_def]
QED

Theorem arm8_ok_erase_el1:
  ∀s. arm8_ok (erase_el1 s) ⇔ s.exception = NoException ∧ aligned 2 s.PC
Proof
  simp [arm8_ok_def, erase_el1_def]
QED

Theorem el1_state_ok_restore_el1:
  ∀B0 B1 B2 B3 B4 ms.
    arm8_ok ms ∧ (¬B2 ∨ aligned 4 ms.SP_EL0) ⇒
    el1_state_ok (restore_el1 (B0,B1,B2,B3,B4) ms)
Proof
  simp [arm8_ok_def, el1_state_ok_def, restore_el1_def]
QED

Theorem el1_state_ok_iff_erased:
  ∀s.
    el1_mode_ok s ⇒
    (el1_state_ok s ⇔
      arm8_ok (erase_el1 s) ∧ (¬s.SCTLR_EL1.SA ∨ aligned 4 (erase_el1 s).SP_EL0))
Proof
  simp [el1_state_ok_def, el1_mode_ok_def, arm8_ok_erase_el1, erase_el1_fields]
  \\ metis_tac []
QED

Theorem SP_erase_el1:
  ∀s. el1_mode_ok s ⇒ SP (erase_el1 s) = SP s
Proof
  simp [el1_mode_ok_def, SP_def, erase_el1_def]
QED

Theorem write_SP_erase_el1:
  ∀v s. el1_mode_ok s ⇒ write'SP v (erase_el1 s) = erase_el1 (write'SP v s)
Proof
  simp [el1_mode_ok_def, write'SP_def, erase_el1_def]
QED

Theorem SetTheFlags_erase_el1:
  ∀x s. SetTheFlags x (erase_el1 s) = erase_el1 (SetTheFlags x s)
Proof
  gen_tac \\ PairCases_on `x` \\ Cases_on `x0`
  \\ simp [SetTheFlags_def, erase_el1_def, LET_THM,
           arm8_state_component_equality, ProcState_component_equality]
QED

Theorem ConditionHolds_erase_el1:
  ∀c s. ConditionHolds c (erase_el1 s) = ConditionHolds c s
Proof
  simp [ConditionHolds_def, ConditionTest_def, erase_el1_fields]
QED

Theorem SCTLR_erase_el1:
  ∀s. el1_mode_ok s ⇒
    (SCTLR (erase_el1 s)).A = (SCTLR s).A ∧
    ¬(SCTLR (erase_el1 s)).EE ∧ ¬(SCTLR (erase_el1 s)).E0E ∧
    ¬(SCTLR s).EE ∧ ¬(SCTLR s).E0E
Proof
  simp [el1_mode_ok_def, SCTLR_def, TranslationRegime_def, erase_el1_def]
QED

Theorem BigEndian_erase_el1:
  ∀s. el1_mode_ok s ⇒ BigEndian (erase_el1 s) = BigEndian s
Proof
  simp [el1_mode_ok_def, BigEndian_def, SCTLR_def, TranslationRegime_def, erase_el1_def]
QED

Theorem CheckAlignment_erase_el1:
  ∀x s. el1_mode_ok s ⇒ CheckAlignment x (erase_el1 s) = erase_el1 (CheckAlignment x s)
Proof
  rpt gen_tac \\ PairCases_on `x` \\ strip_tac
  \\ simp [CheckAlignment_def, Aligned, raise'exception_def, SCTLR_erase_el1, erase_el1_reads_all]
  \\ BasicProvers.every_case_tac \\ simp [erase_el1_def]
QED

Theorem CheckSPAlignment_erase_el1:
  ∀s. el1_sp_ok s ⇒ CheckSPAlignment (erase_el1 s) = erase_el1 (CheckSPAlignment s)
Proof
  rw [el1_sp_ok_def, el1_mode_ok_def, CheckSPAlignment_def, SP_def,
      SCTLR_def, TranslationRegime_def, erase_el1_def, Aligned] \\ fs []
QED

Theorem BranchTo_el1_pc:
  ∀s t bt. s.PSTATE.EL = 1w ⇒
    BranchTo (t, bt) s = s with <| branch_hint := SOME bt; PC := tbi_pc s.TCR_EL1 t |>
Proof
  rpt strip_tac
  \\ simp [BranchTo_def, Hint_Branch_def, tbi_pc_def, LET_THM, literal_case_THM]
QED

Theorem tbi_pc_erase_el1_state:
  ∀s t. tbi_pc (erase_el1 s).TCR_EL1 t = t
Proof
  simp [erase_el1_def, tbi_pc_def]
QED

Theorem FOR_erase_el1[local]:
  ∀i j (a:num -> arm8_state -> unit # arm8_state).
    (∀k s. el1_mode_ok s ⇒
       el1_mode_ok (SND (a k s)) ∧ SND (a k (erase_el1 s)) = erase_el1 (SND (a k s))) ⇒
    ∀s. el1_mode_ok s ⇒
      el1_mode_ok (SND (FOR (i,j,a) s)) ∧ SND (FOR (i,j,a) (erase_el1 s)) = erase_el1 (SND (FOR (i,j,a) s))
Proof
  recInduct FOR_ind \\ rpt strip_tac
  \\ once_rewrite_tac [FOR_def] \\ Cases_on `i = j`
  \\ asm_simp_tac (srw_ss()) [BIND_DEF, UNCURRY, o_THM]
  \\ first_x_assum (qspecl_then [`i`, `s`] mp_tac) \\ simp []
QED

Theorem FOR_erase_el1_pair[local]:
  ∀i j (a:num -> 'x # arm8_state -> unit # ('x # arm8_state)).
    (∀k x s. el1_mode_ok s ⇒
       el1_mode_ok (SND (SND (a k (x, s)))) ∧
       FST (SND (a k (x, erase_el1 s))) = FST (SND (a k (x, s))) ∧
       SND (SND (a k (x, erase_el1 s))) = erase_el1 (SND (SND (a k (x, s))))) ⇒
    ∀x s. el1_mode_ok s ⇒
      FST (SND (FOR (i,j,a) (x, erase_el1 s))) = FST (SND (FOR (i,j,a) (x, s))) ∧
      SND (SND (FOR (i,j,a) (x, erase_el1 s))) = erase_el1 (SND (SND (FOR (i,j,a) (x, s))))
Proof
  recInduct FOR_ind \\ rpt strip_tac
  \\ once_rewrite_tac [FOR_def] \\ Cases_on `i = j`
  \\ asm_simp_tac (srw_ss()) [BIND_DEF, UNCURRY, o_THM]
  \\ `el1_mode_ok (SND (SND (a i (x, s)))) ∧
      SND (a i (x, erase_el1 s)) = (FST (SND (a i (x, s))), erase_el1 (SND (SND (a i (x, s)))))` by
       (Cases_on `SND (a i (x, erase_el1 s))` \\ first_x_assum (qspecl_then [`i`, `x`, `s`] mp_tac) \\ simp [])
  \\ `SND (a i (x, s)) = (FST (SND (a i (x, s))), SND (SND (a i (x, s))))` by simp []
  \\ simp []
QED

Theorem Mem_erase_el1:
  ∀x s. el1_mode_ok s ⇒
    FST (arm8$Mem x (erase_el1 s) : 'N word # arm8_state) = FST (arm8$Mem x s) ∧
    SND (arm8$Mem x (erase_el1 s) : 'N word # arm8_state) = erase_el1 (SND (arm8$Mem x s))
Proof
  rpt gen_tac \\ PairCases_on `x` \\ strip_tac
  \\ simp [Mem_def, LET_THM, UNCURRY, CheckAlignment_erase_el1]
  \\ qabbrev_tac `s1 = CheckAlignment (x0, x1, x2, F) s`
  \\ `el1_mode_ok s1` by
       (simp [Abbr `s1`, CheckAlignment_def, Aligned, raise'exception_def]
        \\ BasicProvers.every_case_tac \\ fs [el1_mode_ok_def])
  \\ qmatch_goalsub_abbrev_tac `FOR (0, x1 − 1, body)`
  \\ `∀k (acc:bool list) st. el1_mode_ok st ⇒
        el1_mode_ok (SND (SND (body k (acc, st)))) ∧
        FST (SND (body k (acc, erase_el1 st))) = FST (SND (body k (acc, st))) ∧
        SND (SND (body k (acc, erase_el1 st))) = erase_el1 (SND (SND (body k (acc, st))))` by
       simp [Abbr `body`, erase_el1_fields]
  \\ `∀i j acc st. el1_mode_ok st ⇒
        FST (SND (FOR (i, j, body) (acc, erase_el1 st))) = FST (SND (FOR (i, j, body) (acc, st))) ∧
        SND (SND (FOR (i, j, body) (acc, erase_el1 st))) = erase_el1 (SND (SND (FOR (i, j, body) (acc, st))))` by
       (rpt strip_tac \\ qspecl_then [`i`, `j`, `body`] mp_tac FOR_erase_el1_pair \\ simp [])
  \\ `SND (SND (FOR (0, x1 − 1, body) ([], s1))) = s1` by
       (qspecl_then [`0`, `x1 − 1`, `body`] mp_tac FOR_snd_const
        \\ impl_tac >- simp [Abbr `body`]
        \\ disch_then (qspec_then `([], s1)` mp_tac) \\ simp [])
  \\ simp [BigEndian_erase_el1]
QED

Theorem write_Mem_erase_el1:
  ∀x s. el1_mode_ok s ⇒ arm8$write'Mem x (erase_el1 s) = erase_el1 (arm8$write'Mem x s)
Proof
  rpt gen_tac \\ PairCases_on `x` \\ strip_tac
  \\ simp [write'Mem_def, LET_THM, UNCURRY, CheckAlignment_erase_el1]
  \\ qabbrev_tac `s1 = CheckAlignment (x1, x2, x3, T) s`
  \\ `el1_mode_ok s1` by
       (simp [Abbr `s1`, CheckAlignment_def, Aligned, raise'exception_def]
        \\ BasicProvers.every_case_tac \\ fs [el1_mode_ok_def])
  \\ simp [BigEndian_erase_el1]
  \\ qmatch_goalsub_abbrev_tac `FOR (0, x2 − 1, body)`
  \\ `∀k st. el1_mode_ok st ⇒
        el1_mode_ok (SND (body k st)) ∧ SND (body k (erase_el1 st)) = erase_el1 (SND (body k st))` by
       simp [Abbr `body`, erase_el1_def, el1_mode_ok_def]
  \\ `∀i j st. el1_mode_ok st ⇒
        el1_mode_ok (SND (FOR (i, j, body) st)) ∧
        SND (FOR (i, j, body) (erase_el1 st)) = erase_el1 (SND (FOR (i, j, body) st))` by
       (rpt strip_tac \\ qspecl_then [`i`, `j`, `body`] mp_tac FOR_erase_el1 \\ simp [])
  \\ simp []
QED

(* ---- 2. Automated Frame & EL1h Erasure Across All L3 ARMv8 Definitions ---- *)

local
  val st_ty = ``:arm8_state``
  val s_v = mk_var ("s", st_ty)
  val TCRsel = rator ``(s:arm8_state).TCR_EL1``
  val SCsel  = rator ``(s:arm8_state).SCTLR_EL1``
  val PSsel  = rator ``(s:arm8_state).PSTATE``
  val ELsel  = rator ``(p:ProcState).EL``
  val SPSsel = rator ``(p:ProcState).SPS``
  val SP0sel = rator ``(s:arm8_state).SP_EL0``
  val SNDsel = ``SND : 'p # 'q -> 'q``
  val FSTsel = ``FST : 'p # 'q -> 'p``
  val ERsel  = ``erase_el1``
  fun inst_rand sel th =
    let val th0 = SPEC_ALL th
        val f = rator (lhs (concl th0))
    in INST_TY_TERM (match_term f sel) th0 end
  val arm8_tys =
    List.mapPartial (fn (n, a) => if a = 0 then SOME (mk_thy_type {Thy = "arm8", Tyop = n, Args = []}) else NONE)
      (Theory.types "arm8")
  val case_rands = List.mapPartial (fn ty => total TypeBase.case_rand_of ty) (``:'a option`` :: arm8_tys)
  val ret_ty = mk_vartype "'ret"
  val case_consts = List.mapPartial (fn ty =>
    total (fn ty =>
      let
        val c_th = TypeBase.case_def_of ty
        val lhs0 = lhs (snd (strip_forall (concl (hd (CONJUNCTS c_th)))))
        val case_c0 = fst (strip_comb lhs0)
        val (_, res_ty) = strip_fun (type_of case_c0)
        val case_c = inst [res_ty |-> ret_ty] case_c0
        val (arg_tys, _) = strip_fun (type_of case_c)
        val x_v = mk_var ("x", hd arg_tys)
        val c_v = mk_var ("c", ret_ty)
        val branch_args = map (fn bty =>
          let val (vtys, _) = strip_fun bty
              val vs = List.tabulate (length vtys, fn i => mk_var ("a" ^ Int.toString i, List.nth (vtys, i)))
          in list_mk_abs (vs, c_v) end) (tl arg_tys)
        val goal = mk_forall (x_v, mk_forall (c_v, mk_eq (list_mk_comb (case_c, x_v :: branch_args), c_v)))
      in prove (goal, Cases >> simp []) end) ty) (``:'a option`` :: arm8_tys)
  fun rand_rules sel = List.mapPartial (fn th => total (inst_rand sel) th) (boolTheory.COND_RAND :: case_rands)
  val FR_RAND = List.concat (map rand_rules [TCRsel, SCsel, PSsel, ELsel, SPSsel, SP0sel, SNDsel])
  val ER_OUT  = List.mapPartial (fn th => total (fn t => GSYM (inst_rand ERsel t)) th)
                  (boolTheory.COND_RAND :: case_rands)
  val ER_PAIR = rand_rules FSTsel @ rand_rules SNDsel
  val FOR_proj_inst = List.mapPartial (fn sel => total (ISPEC sel) FOR_proj) [TCRsel, SCsel, PSsel, SP0sel]

  val def_names =
   ["raise'exception_def", "X_def", "write'X_def", "SP_def", "write'SP_def",
    "TranslationRegime_def", "SCTLR_def", "Hint_Branch_def", "BranchTo_def",
    "Align_def", "Aligned_def", "CheckSPAlignment_def", "CheckAlignment_def",
    "BigEndian_def", "ByteList_def", "BigEndianReverse_def", "Mem_def", "write'Mem_def",
    "ConditionTest_def", "ConditionHolds_def", "Ones_def", "Zeros_def", "Replicate_def",
    "HighestSetBit_def", "CountLeadingZeroBits_def", "CountLeadingSignBits_def",
    "Poly32Mod2_loop_def", "Poly32Mod2_def", "AddWithCarry_def", "SetTheFlags_def",
    "DecodeShift_def", "ShiftValue_def", "ShiftReg_def", "ExtendWord_def", "Extend_def",
    "DecodeRegExtend_def", "ExtendValue_def", "ExtendReg_def", "DecodeBitMasks_def",
    "dfn'Address_def", "dfn'AddSubCarry_def", "dfn'AddSubExtendRegister_def",
    "dfn'AddSubImmediate_def", "dfn'AddSubShiftedRegister_def", "dfn'LogicalImmediate_def",
    "dfn'LogicalShiftedRegister_def", "dfn'Shift_def", "dfn'MoveWide_def", "dfn'BitfieldMove_def",
    "dfn'ConditionalCompareImmediate_def", "dfn'ConditionalCompareRegister_def",
    "dfn'ConditionalSelect_def", "dfn'CountLeading_def", "dfn'ExtractRegister_def",
    "dfn'Division_def", "dfn'MultiplyAddSub_def", "dfn'MultiplyAddSubLong_def",
    "dfn'MultiplyHigh_def", "dfn'Reverse_def", "dfn'CRC_def",
    "dfn'BranchConditional_def", "dfn'BranchImmediate_def", "dfn'BranchRegister_def",
    "dfn'CompareAndBranch_def", "dfn'TestBitAndBranch_def",
    "LoadStoreSingle_def", "dfn'LoadStoreImmediate_def", "dfn'LoadStoreRegister_def",
    "dfn'LoadStorePair_def", "ExclusiveMonitorPass_def", "SetExclusiveMonitors_def",
    "ExclusiveMonitorStatus_def", "dfn'LoadStoreAcquire_def", "dfn'LoadStoreAcquirePair_def",
    "dfn'LoadLiteral_def", "dfn'MemoryBarrier_def", "dfn'ClearExclusive_def", "dfn'Hint_def",
    "dfn'Breakpoint_def", "dfn'DebugSwitch_def", "dfn'DebugRestore_def", "dfn'Halt_def",
    "dfn'SystemInstruction_def", "dfn'MoveSystemRegister_def", "dfn'MoveImmediateProcState_def",
    "dfn'SupervisorCall_def", "dfn'HypervisorCall_def", "dfn'SecureMonitorCall_def",
    "dfn'ExceptionReturn_def", "dfn'Unallocated_def", "dfn'Reserved_def",
    "Run_def", "Fetch_def"]

  datatype kind = ST | PR | RD
  fun occ ty = ty = st_ty orelse (not (is_vartype ty) andalso List.exists occ (snd (dest_type ty)))
  fun is_pair_st ty = not (is_vartype ty) andalso
    (case dest_type ty of ("prod", [a, b]) => b = st_ty andalso not (occ a) | _ => false)
  fun res_kind r = if r = st_ty then SOME ST else if is_pair_st r then SOME PR else if occ r then NONE else SOME RD
  fun classify c =
    case total dom_rng (type_of c) of
      NONE => NONE
    | SOME (d, r) =>
        if d = st_ty then Option.map (fn k => (false, k)) (res_kind r)
        else if occ d then NONE
        else (case total dom_rng r of
                SOME (d2, r2) => if d2 = st_ty then Option.map (fn k => (true, k)) (res_kind r2) else NONE
              | NONE => NONE)
  fun cname_of dname = String.substring (dname, 0, size dname - 4)
  fun lookup dname =
    let val cn = cname_of dname
    in case (total prim_mk_const {Thy = "arm8", Name = cn}, total (DB.fetch "arm8") dname) of
         (SOME c, SOME d) => SOME (cn, c, d)
       | _ => NONE
    end
  fun app_of c hasArg = if hasArg then mk_comb (c, mk_var ("x", fst (dom_rng (type_of c)))) else c
  fun vars_of f hasArg = (if hasArg then [rand f] else []) @ [s_v]
  fun out_of k t = if k = PR then pairSyntax.mk_snd t else t
  fun frame_body t =
    list_mk_conj [mk_eq (mk_comb (TCRsel, t), mk_comb (TCRsel, s_v)),
                  mk_eq (mk_comb (SCsel, t), mk_comb (SCsel, s_v)),
                  mk_eq (mk_comb (ELsel, mk_comb (PSsel, t)), mk_comb (ELsel, mk_comb (PSsel, s_v))),
                  mk_eq (mk_comb (SPSsel, mk_comb (PSsel, t)), mk_comb (SPSsel, mk_comb (PSsel, s_v))),
                  mk_imp (mk_conj (mk_eq (mk_comb (ELsel, mk_comb (PSsel, s_v)), ``1w:word2``),
                                   mk_comb (SPSsel, mk_comb (PSsel, s_v))),
                          mk_eq (mk_comb (SP0sel, t), mk_comb (SP0sel, s_v)))]
  fun frame_goal c hasArg k =
    let val f = app_of c hasArg in list_mk_forall (vars_of f hasArg, frame_body (out_of k (mk_comb (f, s_v)))) end

  val frames = ref ([] : thm list)
  fun FRset () = [boolTheory.LET_THM, pairTheory.UNCURRY, pairTheory.pair_CASE_def,
                  boolTheory.literal_case_THM, FOR_proj, FOR_snd_const, Mem_state] @
                 case_consts @ FOR_proj_inst @ FR_RAND @ !frames
  val PC_x = TRY (PairCases_on `x`)
  fun try_tacs goal [] = raise Fail ("tactic failed: " ^ term_to_string goal)
    | try_tacs goal (t::ts) = Tactical.TAC_PROOF (([], goal), t) handle _ => try_tacs goal ts

  fun generic_fr d =
    [rpt gen_tac >> PC_x >> rpt conj_tac >> rpt strip_tac >> simp (d :: FRset ()),
     rpt gen_tac >> PC_x >> rpt conj_tac >> rpt strip_tac >> simp (d :: FRset ()) >> BasicProvers.every_case_tac >> simp (FRset ())]
  fun el_fr d =
    [rpt gen_tac >> PC_x >> qspec_then `s.PSTATE.EL` strip_assume_tac word2_cases >>
       simp (d :: Hint_Branch_def :: FRset ())]
  fun run_fr d =
    [rpt gen_tac >> simp [d] >> BasicProvers.every_case_tac >> simp (FRset ())]
  fun frame_tacs cn d =
    if cn = "write'SP" orelse cn = "BranchTo" then el_fr d
    else if cn = "Run" then run_fr d
    else generic_fr d

  val _ = List.app (fn dname =>
    case lookup dname of
      NONE => ()
    | SOME (cn, c, d) =>
        (case classify c of
           SOME (hasArg, ST) =>
             let val th = try_tacs (frame_goal c hasArg ST) (frame_tacs cn d)
             in frames := th :: !frames end
         | SOME (hasArg, PR) =>
             let val th = try_tacs (frame_goal c hasArg PR) (frame_tacs cn d)
             in frames := th :: !frames end
         | _ => ())) def_names

  val next_frame_el1_th =
    try_tacs
      ``∀s.
          (arm8$Next s).TCR_EL1 = s.TCR_EL1 ∧
          (arm8$Next s).SCTLR_EL1 = s.SCTLR_EL1 ∧
          (arm8$Next s).PSTATE.EL = s.PSTATE.EL ∧
          (arm8$Next s).PSTATE.SPS = s.PSTATE.SPS ∧
          (s.PSTATE.EL = 1w ∧ s.PSTATE.SPS ⇒ (arm8$Next s).SP_EL0 = s.SP_EL0)``
      [gen_tac >> simp (Next_def :: FRset ())]

  (* Mode preservation derived directly from frames *)
  val mode_pres = ref ([] : thm list)
  val el1_mode_of_frame = try_tacs
    ``∀s s'.
        el1_mode_ok s ∧
        s'.SCTLR_EL1 = s.SCTLR_EL1 ∧
        s'.PSTATE.EL = s.PSTATE.EL ∧
        s'.PSTATE.SPS = s.PSTATE.SPS ⇒
        el1_mode_ok s'``
    [simp [el1_mode_ok_def]]

  val el1_sp_ok_imp_mode = try_tacs
    ``∀s. el1_sp_ok s ⇒ el1_mode_ok s``
    [simp [el1_sp_ok_def]]
  val el1_mode_EL = try_tacs
    ``∀s. el1_mode_ok s ⇒ s.PSTATE.EL = 1w ∧ s.PSTATE.SPS = T ∧ ¬s.SCTLR_EL1.EE ∧ ¬s.SCTLR_EL1.E0E ∧ ¬s.SCTLR_EL1.A``
    [simp [el1_mode_ok_def]]
  val el1_sp_ok_CheckSP = try_tacs
    ``∀s. el1_sp_ok s ⇒ el1_sp_ok (CheckSPAlignment s)``
    [rw [el1_sp_ok_def, el1_mode_ok_def, CheckSPAlignment_def, SP_def,
         SCTLR_def, TranslationRegime_def, Aligned, raise'exception_def] >> fs []]
  val el1_sp_ok_CheckAlign = try_tacs
    ``∀x s. el1_sp_ok (CheckAlignment x s) ⇔ el1_sp_ok s``
    [rpt gen_tac >> PairCases_on `x` >>
     rw [el1_sp_ok_def, el1_mode_ok_def, CheckAlignment_def, Aligned, raise'exception_def]]
  val el1_sp_ok_Fetch = try_tacs
    ``∀s. el1_sp_ok (SND (Fetch s)) ⇔ el1_sp_ok s``
    [gen_tac >> simp [Fetch_def, LET_THM, UNCURRY, Mem_state, el1_sp_ok_CheckAlign]]
  val el1_mode_ok_CheckSP = try_tacs
    ``∀s. el1_mode_ok (CheckSPAlignment s) ⇔ el1_mode_ok s``
    [gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]
  val el1_mode_ok_CheckAlign = try_tacs
    ``∀x s. el1_mode_ok (CheckAlignment x s) ⇔ el1_mode_ok s``
    [rpt gen_tac >> PairCases_on `x` >>
     rw [el1_mode_ok_def, CheckAlignment_def, Aligned, raise'exception_def]]
  val el1_mode_ok_Mem = try_tacs
    ``∀x s. el1_mode_ok (SND (arm8$Mem x s : 'N word # arm8_state)) ⇔ el1_mode_ok s``
    [rpt gen_tac >> PairCases_on `x` >> simp [Mem_state, el1_mode_ok_CheckAlign]]
  val el1_mode_ok_writeMem = try_tacs
    ``∀x s. el1_mode_ok (arm8$write'Mem x s) ⇔ el1_mode_ok s``
    [rpt gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]
  val el1_mode_ok_writeX = try_tacs
    ``∀x s. el1_mode_ok (arm8$write'X x s) ⇔ el1_mode_ok s``
    [rpt gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]
  val el1_mode_ok_writeSP = try_tacs
    ``∀x s. el1_mode_ok (arm8$write'SP x s) ⇔ el1_mode_ok s``
    [rpt gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]
  val el1_mode_ok_SetFlags = try_tacs
    ``∀x s. el1_mode_ok (arm8$SetTheFlags x s) ⇔ el1_mode_ok s``
    [rpt gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]
  val el1_mode_ok_raise = try_tacs
    ``∀x s. el1_mode_ok (SND (arm8$raise'exception x s)) ⇔ el1_mode_ok s``
    [rpt gen_tac >> simp ([el1_mode_ok_def] @ FRset ())]

  val Mem_erase_el1_pair = try_tacs
    ``∀x s. el1_mode_ok s ⇒
        (arm8$Mem x (erase_el1 s) : 'N word # arm8_state) =
        (FST (arm8$Mem x s), erase_el1 (SND (arm8$Mem x s)))``
    [rpt strip_tac >>
     CONV_TAC (LAND_CONV (REWR_CONV (GSYM pairTheory.PAIR))) >>
     simp [Mem_erase_el1]]

  val branch_fns = ["BranchTo", "dfn'BranchConditional", "dfn'BranchImmediate",
                    "dfn'BranchRegister", "dfn'CompareAndBranch", "dfn'TestBitAndBranch",
                    "Run", "Fetch"]
  val is_branch = fn cn => List.exists (fn b => b = cn) branch_fns
  val skip_er = ["CheckSPAlignment", "SCTLR", "CheckAlignment", "BigEndian",
                 "Mem", "write'Mem", "SP", "write'SP", "SetTheFlags", "ConditionHolds"]
  val sp_needed = ["LoadStoreSingle", "dfn'LoadStoreImmediate", "dfn'LoadStoreRegister",
                   "dfn'LoadStorePair", "dfn'LoadStoreAcquire", "dfn'LoadStoreAcquirePair"]
  val needs_sp = fn cn => List.exists (fn x => x = cn) sp_needed

  val ER_MODE_RAND = rand_rules ``el1_mode_ok`` @ rand_rules ``el1_sp_ok``

  val erases = ref ([erase_el1_fields, erase_el1_reads_all, erase_el1_upds,
                     SP_erase_el1, write_SP_erase_el1, SetTheFlags_erase_el1,
                     ConditionHolds_erase_el1, SCTLR_erase_el1, BigEndian_erase_el1,
                     CheckAlignment_erase_el1, CheckSPAlignment_erase_el1,
                     Mem_erase_el1, write_Mem_erase_el1, Mem_erase_el1_pair,
                     el1_sp_ok_imp_mode, el1_mode_EL, el1_sp_ok_CheckSP,
                     el1_mode_ok_CheckSP, el1_sp_ok_CheckAlign, el1_mode_ok_CheckAlign, el1_mode_ok_Mem,
                     el1_mode_ok_writeMem, el1_mode_ok_writeX, el1_mode_ok_writeSP,
                     el1_mode_ok_SetFlags, el1_mode_ok_raise] : thm list)

  fun ERset () = [boolTheory.LET_THM, pairTheory.UNCURRY, pairTheory.pair_CASE_def,
                  boolTheory.literal_case_THM, FOR_erase_el1, FOR_erase_el1_pair,
                  Mem_state] @ case_consts @ ER_MODE_RAND @ ER_OUT @ ER_PAIR @ !frames @ !erases

  fun erase_goal cn c hasArg k =
    let val f = app_of c hasArg
        val lhs_tm = mk_comb (f, mk_comb (ERsel, s_v))
        val rhs_tm = mk_comb (f, s_v)
        val body =
          case k of
            RD => mk_eq (lhs_tm, rhs_tm)
          | ST => mk_eq (lhs_tm, mk_comb (ERsel, rhs_tm))
          | PR => mk_conj (mk_eq (pairSyntax.mk_fst lhs_tm, pairSyntax.mk_fst rhs_tm),
                           mk_eq (pairSyntax.mk_snd lhs_tm, mk_comb (ERsel, pairSyntax.mk_snd rhs_tm)))
        val pre_tm = if needs_sp cn then ``el1_sp_ok ^s_v`` else ``el1_mode_ok ^s_v``
    in list_mk_forall (vars_of f hasArg, mk_imp (pre_tm, body)) end

  val _ = List.app (fn dname =>
    case lookup dname of
      NONE => ()
    | SOME (cn, c, d) =>
        if is_branch cn orelse List.exists (fn x => x = cn) skip_er then ()
        else
          (case classify c of
             SOME (hasArg, k) =>
               let val g = erase_goal cn c hasArg k
                   val pre = rpt gen_tac >> PC_x >> DISCH_TAC
                   val th = try_tacs g
                     [pre >> simp (d :: ERset ()) >> TRY (simp [erase_el1_def]),
                      pre >> simp (d :: ERset ()) >> BasicProvers.every_case_tac >>
                        simp (ERset ()) >> TRY (simp [erase_el1_def]),
                      pre >> simp (d :: el1_mode_ok_def :: ERset ()) >>
                        TRY (BasicProvers.every_case_tac >> simp (ERset ())) >>
                        TRY (simp [erase_el1_def, arm8_state_component_equality,
                                   ProcState_component_equality])]
               in erases := th :: !erases end
           | NONE => ())) def_names

  val fetch_er = try_tacs
    ``∀s. el1_mode_ok s ⇒
        FST (Fetch (erase_el1 s)) = FST (Fetch s) ∧
        SND (Fetch (erase_el1 s)) = erase_el1 (SND (Fetch s))``
    [rpt strip_tac >> simp (Fetch_def :: ERset ())]
  val _ = erases := fetch_er :: !erases

  fun branch_goal c =
    let val xv = mk_var ("x", fst (dom_rng (type_of c)))
        val f = mk_comb (c, xv)
        val lhs_tm = mk_comb (f, mk_comb (ERsel, s_v))
        val rhs_tm = mk_comb (f, s_v)
    in list_mk_forall ([xv, s_v],
         mk_imp (mk_conj (``el1_sp_ok ^s_v``, ``untagged (^lhs_tm).PC``),
                 mk_eq (lhs_tm, mk_comb (ERsel, rhs_tm)))) end

  fun branch_exc_goal c =
    let val xv = mk_var ("x", fst (dom_rng (type_of c)))
        val f = mk_comb (c, xv)
        val lhs_tm = mk_comb (f, mk_comb (ERsel, s_v))
        val rhs_tm = mk_comb (f, s_v)
    in list_mk_forall ([xv, s_v],
         mk_imp (``el1_sp_ok ^s_v``,
                 mk_eq (``(^lhs_tm).exception``, ``(^rhs_tm).exception``))) end

  fun branch_nohint_goal c =
    let val xv = mk_var ("x", fst (dom_rng (type_of c)))
        val f = mk_comb (c, xv)
        val lhs_tm = mk_comb (f, mk_comb (ERsel, s_v))
        val rhs_tm = mk_comb (f, s_v)
    in list_mk_forall ([xv, s_v],
         mk_imp (mk_conj (``el1_sp_ok ^s_v``, ``¬IS_SOME (^lhs_tm).branch_hint``),
                 mk_eq (lhs_tm, mk_comb (ERsel, rhs_tm)))) end

  val br_erases = ref ([] : thm list)
  val br_excs = ref ([] : thm list)
  val br_nohints = ref ([] : thm list)
  val _ = List.app (fn dname =>
    case lookup dname of
      NONE => ()
    | SOME (cn, c, d) =>
        let val br_rules = [BranchTo_EL0_pc, BranchTo_el1_pc, tbi_pc_erase_el1_state,
                            tbi_pc_erased, tbi_pc_untagged]
            val g = branch_goal c
            val th = try_tacs g
              [rpt gen_tac >> strip_tac >> PC_x >>
               qpat_x_assum `untagged _` mp_tac >>
               simp (d :: br_rules @ ERset ()) >>
               TRY (BasicProvers.every_case_tac >> simp (br_rules @ ERset ())) >>
               rpt strip_tac >>
               simp (br_rules @ ERset ()) >>
               TRY (simp [erase_el1_def])]
            val ge = branch_exc_goal c
            val the = try_tacs ge
              [rpt gen_tac >> strip_tac >> PC_x >>
               simp (d :: br_rules @ ERset ()) >>
               TRY (BasicProvers.every_case_tac >> simp (br_rules @ ERset ()))]
            val gh = branch_nohint_goal c
            val thh = try_tacs gh
              [rpt gen_tac >> strip_tac >> PC_x >>
               qpat_x_assum `¬IS_SOME _` mp_tac >>
               simp (d :: br_rules @ ERset ()) >>
               TRY (BasicProvers.every_case_tac >> simp (br_rules @ ERset ()))]
        in br_erases := th :: !br_erases;
           br_excs := the :: !br_excs;
           br_nohints := thh :: !br_nohints end)
    ["dfn'BranchConditional_def", "dfn'BranchImmediate_def", "dfn'BranchRegister_def",
     "dfn'CompareAndBranch_def", "dfn'TestBitAndBranch_def"]

  val run_erase_el1_th = try_tacs
    ``∀ins s. el1_sp_ok s ∧ untagged (Run ins (erase_el1 s)).PC ⇒
        Run ins (erase_el1 s) = erase_el1 (Run ins s)``
    [rpt strip_tac >> Cases_on `ins` >>
     fs (Run_def :: !br_erases @ !erases) >>
     BasicProvers.every_case_tac >>
     fs (Run_def :: !br_erases @ !erases)]

  val run_exc_el1_th = try_tacs
    ``∀ins s. el1_sp_ok s ⇒
        (Run ins (erase_el1 s)).exception = (Run ins s).exception``
    [rpt strip_tac >> Cases_on `ins` >>
     fs (Run_def :: !br_excs @ !erases) >>
     BasicProvers.every_case_tac >>
     fs (Run_def :: !br_excs @ !erases)]

  val run_nohint_el1_th = try_tacs
    ``∀ins s. el1_sp_ok s ∧ ¬IS_SOME (Run ins (erase_el1 s)).branch_hint ⇒
        Run ins (erase_el1 s) = erase_el1 (Run ins s)``
    [rpt strip_tac >> Cases_on `ins` >>
     fs (Run_def :: !br_nohints @ !erases) >>
     BasicProvers.every_case_tac >>
     fs (Run_def :: !br_nohints @ !erases)]
in
  val Next_frame_el1 = save_thm ("Next_frame_el1", next_frame_el1_th)
  val Fetch_erase_el1 = save_thm ("Fetch_erase_el1", fetch_er)
  val el1_sp_ok_Fetch = save_thm ("el1_sp_ok_Fetch", el1_sp_ok_Fetch)
  val Run_erase_el1 = save_thm ("Run_erase_el1", run_erase_el1_th)
  val Run_exception_erase_el1 = save_thm ("Run_exception_erase_el1", run_exc_el1_th)
  val Run_nonbranch_hint_el1 = save_thm ("Run_nonbranch_hint_el1", run_nohint_el1_th)
end;

(* ---- 3. Full L3 Step & NextStateARM8 EL1h Erasure ---- *)

Theorem Next_erase_el1:
  ∀s. el1_sp_ok s ∧ untagged (arm8$Next (erase_el1 s)).PC ⇒
      arm8$Next (erase_el1 s) = erase_el1 (arm8$Next s)
Proof
  rpt strip_tac
  \\ qpat_x_assum `untagged _` mp_tac
  \\ simp [Next_def, LET_THM]
  \\ `(erase_el1 s) with branch_hint := NONE = erase_el1 (s with branch_hint := NONE)` by
       simp [erase_el1_def]
  \\ `el1_sp_ok (s with branch_hint := NONE)` by fs [el1_sp_ok_def, el1_mode_ok_def]
  \\ `el1_mode_ok (s with branch_hint := NONE)` by fs [el1_sp_ok_def]
  \\ Cases_on `Fetch (s with branch_hint := NONE)`
  \\ rename1 `Fetch (s with branch_hint := NONE) = (v, s1)`
  \\ `Fetch (erase_el1 (s with branch_hint := NONE)) = (v, erase_el1 s1)` by
       (qspec_then `s with branch_hint := NONE` mp_tac Fetch_erase_el1
        \\ simp [] \\ Cases_on `Fetch (erase_el1 (s with branch_hint := NONE))` \\ fs [])
  \\ `el1_sp_ok s1` by
       (mp_tac (Q.SPEC `s with branch_hint := NONE` el1_sp_ok_Fetch) \\ simp [])
  \\ simp [UNCURRY]
  \\ Cases_on `(Run (Decode v) (erase_el1 s1)).branch_hint = NONE` \\ simp []
  >- (
    strip_tac
    \\ `¬IS_SOME (Run (Decode v) (erase_el1 s1)).branch_hint` by simp []
    \\ drule_all Run_nonbranch_hint_el1 \\ strip_tac
    \\ `(Run (Decode v) s1).branch_hint = NONE` by metis_tac [erase_el1_fields]
    \\ simp [erase_el1_def])
  \\ strip_tac
  \\ drule_all Run_erase_el1 \\ strip_tac
  \\ `(Run (Decode v) s1).branch_hint ≠ NONE` by metis_tac [erase_el1_fields]
  \\ simp []
QED

Theorem Next_exception_erase_el1:
  ∀s. el1_sp_ok s ⇒
      (arm8$Next (erase_el1 s)).exception = (arm8$Next s).exception
Proof
  rpt strip_tac
  \\ simp [Next_def, LET_THM]
  \\ `(erase_el1 s) with branch_hint := NONE = erase_el1 (s with branch_hint := NONE)` by
       simp [erase_el1_def]
  \\ `el1_sp_ok (s with branch_hint := NONE)` by fs [el1_sp_ok_def, el1_mode_ok_def]
  \\ `el1_mode_ok (s with branch_hint := NONE)` by fs [el1_sp_ok_def]
  \\ Cases_on `Fetch (s with branch_hint := NONE)`
  \\ rename1 `Fetch (s with branch_hint := NONE) = (v, s1)`
  \\ `Fetch (erase_el1 (s with branch_hint := NONE)) = (v, erase_el1 s1)` by
       (qspec_then `s with branch_hint := NONE` mp_tac Fetch_erase_el1
        \\ simp [] \\ Cases_on `Fetch (erase_el1 (s with branch_hint := NONE))` \\ fs [])
  \\ `el1_sp_ok s1` by
       (mp_tac (Q.SPEC `s with branch_hint := NONE` el1_sp_ok_Fetch) \\ simp [])
  \\ simp [UNCURRY]
  \\ drule_all Run_exception_erase_el1 \\ strip_tac
  \\ Cases_on `(Run (Decode v) (erase_el1 s1)).branch_hint = NONE`
  \\ Cases_on `(Run (Decode v) s1).branch_hint = NONE` \\ simp []
QED

Theorem NextStateARM8_el1_frame:
  ∀s t. NextStateARM8 s = SOME t ⇒
    t.TCR_EL1 = s.TCR_EL1 ∧ t.SCTLR_EL1 = s.SCTLR_EL1 ∧
    t.PSTATE.EL = s.PSTATE.EL ∧ t.PSTATE.SPS = s.PSTATE.SPS ∧
    (s.PSTATE.EL = 1w ∧ s.PSTATE.SPS ⇒ t.SP_EL0 = s.SP_EL0 ∧ el1_bits_of t = el1_bits_of s)
Proof
  rpt strip_tac \\ gvs [NextStateARM8_def, Next_frame_el1, el1_bits_of_def]
QED

Theorem NextStateARM8_el1_restore:
  ∀s t.
    el1_sp_ok s ∧ NextStateARM8 (erase_el1 s) = SOME t ∧ untagged t.PC ⇒
    NextStateARM8 s = SOME (restore_el1 (el1_bits_of s) t)
Proof
  rpt strip_tac
  \\ gvs [NextStateARM8_def]
  \\ drule_all Next_erase_el1 \\ strip_tac
  \\ `(Next s).exception = NoException` by metis_tac [erase_el1_fields]
  \\ simp []
  \\ `el1_mode_ok (Next s)` by fs [el1_sp_ok_def, el1_mode_ok_def, Next_frame_el1]
  \\ `el1_bits_of (Next s) = el1_bits_of s` by
       fs [el1_sp_ok_def, el1_mode_ok_def, el1_bits_of_def, Next_frame_el1]
  \\ metis_tac [restore_el1_erase_el1]
QED

(* ---- 4. Unconditional EL1h Machine-Semantics Equivalence ---- *)

Theorem shift_seq_1_bm[local]:
  ∀f. misc$shift_seq 1 f = (λk. f (k + 1))
Proof
  simp [FUN_EQ_THM, miscTheory.shift_seq_def]
QED

Theorem el1_erase_mc_next_K_I[local]:
  ∀B mc. mc.next_interfer = K I ⇒
    (erase_el1_mc B mc with next_interfer := shift_seq 1 (K I)) = erase_el1_mc B mc ∧
    (erase_el1_mc B mc with next_interfer := shift_seq 1 (erase_el1_mc B mc).next_interfer) =
    erase_el1_mc B mc ∧
    (bm_el1_mc B mc with next_interfer := shift_seq 1 (K I)) = bm_el1_mc B mc ∧
    (bm_el1_mc B mc with next_interfer := shift_seq 1 (bm_el1_mc B mc).next_interfer) =
    bm_el1_mc B mc
Proof
  rpt strip_tac
  \\ simp [erase_el1_mc_def, bm_el1_mc_def, shift_seq_1_bm, FUN_EQ_THM,
           targetSemTheory.machine_config_component_equality]
QED

Theorem el1_erase_mc_fields[local]:
  ∀B mc.
    (bm_el1_mc B mc).prog_addresses = mc.prog_addresses ∧
    (bm_el1_mc B mc).ffi_entry_pcs = mc.ffi_entry_pcs ∧
    (bm_el1_mc B mc).ffi_names = mc.ffi_names ∧
    (bm_el1_mc B mc).halt_pc = mc.halt_pc ∧
    (bm_el1_mc B mc).install_pc = mc.install_pc ∧
    (bm_el1_mc B mc).ptr_reg = mc.ptr_reg ∧
    (bm_el1_mc B mc).len_reg = mc.len_reg ∧
    (bm_el1_mc B mc).ptr2_reg = mc.ptr2_reg ∧
    (bm_el1_mc B mc).len2_reg = mc.len2_reg ∧
    (bm_el1_mc B mc).mmio_info = mc.mmio_info ∧
    (bm_el1_mc B mc).next_interfer = mc.next_interfer ∧
    (bm_el1_mc B mc).ffi_interfer = mc.ffi_interfer ∧
    (bm_el1_mc B mc).install_interfer = mc.install_interfer ∧
    (bm_el1_mc B mc).target = arm8_target_el1 B ∧
    (erase_el1_mc B mc).prog_addresses = mc.prog_addresses ∧
    (erase_el1_mc B mc).ffi_entry_pcs = mc.ffi_entry_pcs ∧
    (erase_el1_mc B mc).ffi_names = mc.ffi_names ∧
    (erase_el1_mc B mc).halt_pc = mc.halt_pc ∧
    (erase_el1_mc B mc).install_pc = mc.install_pc ∧
    (erase_el1_mc B mc).ptr_reg = mc.ptr_reg ∧
    (erase_el1_mc B mc).len_reg = mc.len_reg ∧
    (erase_el1_mc B mc).ptr2_reg = mc.ptr2_reg ∧
    (erase_el1_mc B mc).len2_reg = mc.len2_reg ∧
    (erase_el1_mc B mc).mmio_info = mc.mmio_info ∧
    (erase_el1_mc B mc).next_interfer = mc.next_interfer ∧
    (erase_el1_mc B mc).ffi_interfer = (λk (i,bs,s). erase_el1 (mc.ffi_interfer k (i,bs,restore_el1 B s))) ∧
    (erase_el1_mc B mc).install_interfer = (λk (bs,s). erase_el1 (mc.install_interfer k (bs,restore_el1 B s))) ∧
    (erase_el1_mc B mc).target = arm8_target_exact (FST (SND (SND B)))
Proof
  simp [bm_el1_mc_def, erase_el1_mc_def]
QED

Theorem el1_erase_mc_shift_install[local]:
  ∀B mc.
    (bm_el1_mc B mc with install_interfer := shift_seq 1 mc.install_interfer) =
    bm_el1_mc B (mc with install_interfer := shift_seq 1 mc.install_interfer) ∧
    (erase_el1_mc B mc with install_interfer :=
       shift_seq 1 (λk (bs,s). erase_el1 (mc.install_interfer k (bs,restore_el1 B s)))) =
    erase_el1_mc B (mc with install_interfer := shift_seq 1 mc.install_interfer) ∧
    (erase_el1_mc B mc with install_interfer := shift_seq 1 (erase_el1_mc B mc).install_interfer) =
    erase_el1_mc B (mc with install_interfer := shift_seq 1 mc.install_interfer)
Proof
  simp [bm_el1_mc_def, erase_el1_mc_def, shift_seq_1_bm, FUN_EQ_THM,
        targetSemTheory.machine_config_component_equality]
QED

Theorem el1_erase_mc_shift_ffi[local]:
  ∀B mc.
    (bm_el1_mc B mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) =
    bm_el1_mc B (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) ∧
    (erase_el1_mc B mc with ffi_interfer :=
       shift_seq 1 (λk (i,bs,s). erase_el1 (mc.ffi_interfer k (i,bs,restore_el1 B s)))) =
    erase_el1_mc B (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) ∧
    (erase_el1_mc B mc with ffi_interfer := shift_seq 1 (erase_el1_mc B mc).ffi_interfer) =
    erase_el1_mc B (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer)
Proof
  simp [bm_el1_mc_def, erase_el1_mc_def, shift_seq_1_bm, FUN_EQ_THM,
        targetSemTheory.machine_config_component_equality]
QED

Theorem evaluate_el1_non_error_pc_valid[local]:
  ∀mc B ffi ms.
    FST (evaluate (erase_el1_mc B mc) ffi 1 ms) ≠ Error ⇒
    ms.PC ∈ mc.prog_addresses ∨ ms.PC = mc.halt_pc ∨
    ms.PC = mc.install_pc ∨ MEM ms.PC mc.ffi_entry_pcs
Proof
  rpt strip_tac
  \\ qpat_x_assum `FST _ ≠ Error` mp_tac
  \\ simp [Once evaluate_def, erase_el1_mc_def, arm8_target_exact_def, arm8_target_def]
  \\ Cases_on `ms.PC ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs` \\ fs []
  \\ Cases_on `ms.PC = mc.halt_pc` \\ fs []
  \\ Cases_on `ms.PC = mc.install_pc` \\ fs []
  \\ Cases_on `find_index ms.PC mc.ffi_entry_pcs 0` \\ fs []
  \\ imp_res_tac miscTheory.find_index_is_MEM \\ fs []
QED

Theorem uncurry3_el1_eq[local]:
  (∀P x. (let (a, b, c) = x in P a b c) ⇔ P (FST x) (FST (SND x)) (SND (SND x))) ∧
  (∀P x. UNCURRY (λa. UNCURRY (P a)) x ⇔ P (FST x) (FST (SND x)) (SND (SND x)))
Proof
  conj_tac \\ gen_tac \\ PairCases \\ simp []
QED

Theorem bm_el1_mc_evaluate_exact_eq:
  ∀k mc B ffi ms.
    mc.mmio_info = [] ∧
    mc.next_interfer = K I ∧
    lo55 mc ∧
    el1_sp_ok ms ∧
    el1_bits_of ms = B ∧
    (∀k i bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
                el1_sp_ok (mc.ffi_interfer k (i, bs, s)) ∧
                el1_bits_of (mc.ffi_interfer k (i, bs, s)) = B ∧
                (mc.ffi_interfer k (i, bs, s)).SP_EL1 = s.SP_EL1) ∧
    (∀k bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
              el1_sp_ok (mc.install_interfer k (bs, s)) ∧
              el1_bits_of (mc.install_interfer k (bs, s)) = B ∧
              (mc.install_interfer k (bs, s)).SP_EL1 = s.SP_EL1) ∧
    (∀j. FST (evaluate (erase_el1_mc B mc) ffi j (erase_el1 ms)) ≠ Error) ⇒
    let (res, ms', ffi') = evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms) in
    ∃rms'.
      evaluate (bm_el1_mc B mc) ffi k ms = (res, rms', ffi') ∧
      erase_el1 rms' = ms' ∧ el1_bits_of rms' = B ∧ el1_sp_ok rms'
Proof
  Induct_on `k`
  >- (rpt gen_tac \\ strip_tac \\ once_rewrite_tac [evaluate_def] \\ simp [] \\ qexists_tac `ms` \\ simp [])
  \\ rpt gen_tac \\ disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
  \\ PairCases_on `B`
  \\ `FST (evaluate (erase_el1_mc (B0,B1,B2,B3,B4) mc) ffi (SUC k) (erase_el1 ms)) ≠ Error` by fs []
  \\ once_rewrite_tac [evaluate_def]
  \\ simp [apply_oracle_def, el1_erase_mc_next_K_I, el1_erase_mc_shift_install,
           el1_erase_mc_shift_ffi, el1_erase_mc_fields,
           arm8_target_el1_def, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
  \\ Cases_on `ms.PC ∈ mc.prog_addresses ∧ ¬MEM ms.PC mc.ffi_entry_pcs` \\ simp []
  >- (
    Cases_on `encoded_bytes_in_mem arm8_config ms.PC ms.MEM mc.prog_addresses`
    >- (
      `arm8_ok (erase_el1 ms) ∧
       arm8_ok (arm8$Next (erase_el1 ms)) ∧
       (B2 ⇒ aligned 4 (arm8$Next (erase_el1 ms)).SP_EL0) ∧
       (∀x. x ∉ mc.prog_addresses ⇒ (arm8$Next (erase_el1 ms)).MEM x = ms.MEM x) ∧
       (∀j. FST (evaluate (erase_el1_mc (B0,B1,B2,B3,B4) mc) ffi j (arm8$Next (erase_el1 ms))) ≠ Error)` by
        (rpt conj_tac
         >- (qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `1` mp_tac)
             \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_next_K_I,
                      el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
             \\ IF_CASES_TAC \\ fs [])
         >- (qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `1` mp_tac)
             \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_next_K_I,
                      el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
             \\ IF_CASES_TAC \\ fs [])
         >- (qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `1` mp_tac)
             \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_next_K_I,
                      el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
             \\ IF_CASES_TAC \\ fs [])
         >- (qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `1` mp_tac)
             \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_next_K_I,
                      el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
             \\ IF_CASES_TAC \\ fs [])
         \\ gen_tac \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC j` mp_tac)
         \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_next_K_I,
                  el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
         \\ IF_CASES_TAC \\ fs [])
      \\ `el1_mode_ok ms` by fs [el1_sp_ok_def]
      \\ `el1_state_ok ms` by (
           fs [el1_state_ok_iff_erased, el1_sp_ok_def, erase_el1_fields])
      \\ `untagged (arm8$Next (erase_el1 ms)).PC` by
           (qspecl_then [`mc`, `(B0,B1,B2,B3,B4)`, `ffi`, `arm8$Next (erase_el1 ms)`] mp_tac
              evaluate_el1_non_error_pc_valid
            \\ simp [] \\ strip_tac \\ fs [lo55_def])
      \\ `arm8$Next (erase_el1 ms) = erase_el1 (arm8$Next ms)` by (drule_all Next_erase_el1 \\ simp [])
      \\ `el1_bits_of (arm8$Next ms) = (B0,B1,B2,B3,B4)` by
           fs [el1_mode_ok_def, el1_bits_of_def, Next_frame_el1]
      \\ `el1_state_ok (arm8$Next ms)` by (
           fs [el1_state_ok_def, el1_mode_ok_def, Next_frame_el1, el1_bits_of_def]
           \\ `arm8_ok (erase_el1 (arm8$Next ms))` by metis_tac []
           \\ `(arm8$Next ms).SP_EL1 = (erase_el1 (arm8$Next ms)).SP_EL0` by simp [erase_el1_fields]
           \\ fs [arm8_ok_erase_el1] \\ metis_tac [])
      \\ `el1_sp_ok (arm8$Next ms)` by imp_res_tac el1_state_ok_imp_sp_ok
      \\ `∀x. x ∉ mc.prog_addresses ⇒ (arm8$Next ms).MEM x = ms.MEM x` by
           (rpt strip_tac
            \\ `(arm8$Next ms).MEM x = (erase_el1 (arm8$Next ms)).MEM x` by simp [erase_el1_fields]
            \\ pop_assum SUBST1_TAC
            \\ qpat_x_assum `Next (erase_el1 ms) = erase_el1 (Next ms)` (fn th => SUBST1_TAC (SYM th))
            \\ simp [])
      \\ `B2 ⇒ aligned 4 ms.SP_EL1` by fs [el1_sp_ok_def, el1_bits_of_def]
      \\ first_x_assum (qspecl_then [`mc`, `(B0,B1,B2,B3,B4)`, `ffi`, `arm8$Next ms`] mp_tac)
      \\ impl_tac >- gvs []
      \\ Cases_on `B2` \\ simp [uncurry3_el1_eq] \\ gvs [])
    \\ qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
    \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields])
  \\ Cases_on `ms.PC = mc.halt_pc` \\ simp [erase_el1_fields]
  \\ Cases_on `ms.PC = mc.install_pc` \\ simp []
  >- (
    `read_ffi_bytearray (bm_el1_mc (B0,B1,B2,B3,B4) mc) mc.ptr_reg mc.len_reg ms =
     read_ffi_bytearray (erase_el1_mc (B0,B1,B2,B3,B4) mc) mc.ptr_reg mc.len_reg (erase_el1 ms)` by
      simp [read_ffi_bytearray_def, el1_erase_mc_fields, arm8_target_el1_def,
            arm8_target_exact_def, arm8_target_def, erase_el1_fields]
    \\ Cases_on `read_ffi_bytearray (erase_el1_mc (B0,B1,B2,B3,B4) mc) mc.ptr_reg mc.len_reg (erase_el1 ms)`
    >- (qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
        \\ qpat_x_assum `¬(_ ∧ _)` mp_tac \\ qpat_x_assum `ms.PC ≠ mc.halt_pc` mp_tac
        \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
        \\ rw [])
    \\ simp []
    \\ `el1_mode_ok ms` by fs [el1_sp_ok_def]
    \\ `restore_el1 (B0,B1,B2,B3,B4) (erase_el1 ms) = ms` by (irule restore_el1_erase_el1 \\ simp [])
    \\ qabbrev_tac `mc1 = mc with install_interfer := shift_seq 1 mc.install_interfer`
    \\ qabbrev_tac `rms1 = mc.install_interfer 0 (x, ms)`
    \\ `el1_sp_ok rms1 ∧ el1_bits_of rms1 = (B0,B1,B2,B3,B4) ∧ rms1.SP_EL1 = ms.SP_EL1` by
         (simp [Abbr `rms1`] \\ metis_tac [])
    \\ `∀j. FST (evaluate (erase_el1_mc (B0,B1,B2,B3,B4) mc1) ffi j (erase_el1 rms1)) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC j` mp_tac)
          \\ qpat_x_assum `¬(_ ∧ _)` mp_tac \\ qpat_x_assum `ms.PC ≠ mc.halt_pc` mp_tac
          \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_shift_install,
                   el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def,
                   erase_el1_fields, Abbr `mc1`, Abbr `rms1`]
          \\ rw [])
    \\ first_x_assum (qspecl_then [`mc1`, `(B0,B1,B2,B3,B4)`, `ffi`, `rms1`] mp_tac)
    \\ impl_tac >- (gvs [Abbr `mc1`, shift_seq_1_bm, lo55_def] \\ metis_tac [])
    \\ simp [uncurry3_el1_eq, Abbr `rms1`] \\ gvs [])
  \\ Cases_on `find_index ms.PC mc.ffi_entry_pcs 0`
  >- (qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
      \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
      \\ rw [])
  \\ simp []
  \\ Cases_on `EL x mc.ffi_names` \\ simp []
  >- (
    rename1 `EL x mc.ffi_names = ExtCall fnm`
    \\ `read_ffi_bytearrays (bm_el1_mc (B0,B1,B2,B3,B4) mc) ms =
        read_ffi_bytearrays (erase_el1_mc (B0,B1,B2,B3,B4) mc) (erase_el1 ms)` by
         simp [read_ffi_bytearrays_def, read_ffi_bytearray_def, el1_erase_mc_fields,
               arm8_target_el1_def, arm8_target_exact_def, arm8_target_def, erase_el1_fields]
    \\ Cases_on `read_ffi_bytearrays (erase_el1_mc (B0,B1,B2,B3,B4) mc) (erase_el1 ms)`
    \\ Cases_on `q` \\ Cases_on `r`
    >- (qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
        \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields] \\ rw [])
    >- (qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
        \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields] \\ rw [])
    >- (qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
        \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields] \\ rw [])
    \\ simp []
    \\ Cases_on `call_FFI ffi (ExtCall fnm) x' x''` \\ simp []
    \\ rename1 `call_FFI ffi (ExtCall fnm) x' x'' = FFI_return ffi1 new_bs`
    \\ `el1_mode_ok ms` by fs [el1_sp_ok_def]
    \\ `restore_el1 (B0,B1,B2,B3,B4) (erase_el1 ms) = ms` by (irule restore_el1_erase_el1 \\ simp [])
    \\ qabbrev_tac `mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer`
    \\ qabbrev_tac `rms1 = mc.ffi_interfer 0 (x, new_bs, ms)`
    \\ `el1_sp_ok rms1 ∧ el1_bits_of rms1 = (B0,B1,B2,B3,B4) ∧ rms1.SP_EL1 = ms.SP_EL1` by
         (simp [Abbr `rms1`] \\ metis_tac [])
    \\ `∀j. FST (evaluate (erase_el1_mc (B0,B1,B2,B3,B4) mc1) ffi1 j (erase_el1 rms1)) ≠ Error` by
         (gen_tac \\ qpat_x_assum `∀j. FST _ ≠ Error` (qspec_then `SUC j` mp_tac)
          \\ simp [Once evaluate_def, apply_oracle_def, el1_erase_mc_shift_ffi,
                   el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def,
                   erase_el1_fields, Abbr `mc1`, Abbr `rms1`]
          \\ rw [])
    \\ first_x_assum (qspecl_then [`mc1`, `(B0,B1,B2,B3,B4)`, `ffi1`, `rms1`] mp_tac)
    \\ impl_tac >- (gvs [Abbr `mc1`, shift_seq_1_bm, lo55_def] \\ metis_tac [])
    \\ simp [uncurry3_el1_eq, Abbr `rms1`] \\ gvs [])
  \\ qpat_x_assum `FST (evaluate _ _ (SUC k) _) ≠ Error` mp_tac
  \\ simp [Once evaluate_def, el1_erase_mc_fields, arm8_target_exact_def, arm8_target_def, erase_el1_fields] \\ rw []
QED

Theorem machine_sem_el1_eq_exact:
  ∀mc B ffi ms.
    mc.mmio_info = [] ∧
    mc.next_interfer = K I ∧
    lo55 mc ∧
    el1_sp_ok ms ∧
    el1_bits_of ms = B ∧
    (∀k i bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
                el1_sp_ok (mc.ffi_interfer k (i, bs, s)) ∧
                el1_bits_of (mc.ffi_interfer k (i, bs, s)) = B ∧
                (mc.ffi_interfer k (i, bs, s)).SP_EL1 = s.SP_EL1) ∧
    (∀k bs s. el1_sp_ok s ∧ el1_bits_of s = B ⇒
              el1_sp_ok (mc.install_interfer k (bs, s)) ∧
              el1_bits_of (mc.install_interfer k (bs, s)) = B ∧
              (mc.install_interfer k (bs, s)).SP_EL1 = s.SP_EL1) ∧
    ¬machine_sem (erase_el1_mc B mc) ffi (erase_el1 ms) Fail ⇒
    machine_sem (bm_el1_mc B mc) ffi ms = machine_sem (erase_el1_mc B mc) ffi (erase_el1 ms)
Proof
  rpt gen_tac \\ disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
  \\ `∀j. FST (evaluate (erase_el1_mc B mc) ffi j (erase_el1 ms)) ≠ Error` by
       (qpat_x_assum `¬machine_sem _ _ _ _` mp_tac \\ simp [machine_sem_def])
  \\ `∀k. ∃rms'.
        evaluate (bm_el1_mc B mc) ffi k ms =
          (FST (evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms)), rms',
           SND (SND (evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms))))` by
       (gen_tac
        \\ qspecl_then [`k`, `mc`, `B`, `ffi`, `ms`] mp_tac bm_el1_mc_evaluate_exact_eq
        \\ impl_tac >- (rpt conj_tac \\ first_assum ACCEPT_TAC)
        \\ Cases_on `evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms)` \\ Cases_on `r`
        \\ simp [] \\ disch_then strip_assume_tac
        \\ qexists_tac `rms'` \\ simp [])
  \\ simp [FUN_EQ_THM] \\ gen_tac
  \\ Cases_on `x` \\ simp [machine_sem_def]
  >- (
    `∀k. (∃ms' st'. evaluate (bm_el1_mc B mc) ffi k ms = (TimeOut, ms', st')) ⇔
         (∃ms' st'. evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms) = (TimeOut, ms', st'))` by
      (gen_tac \\ qpat_x_assum `∀k. ∃rms'. _` (qspec_then `k` strip_assume_tac)
       \\ Cases_on `evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms)` \\ Cases_on `r` \\ fs []
       \\ eq_tac \\ disch_then strip_assume_tac \\ fs [])
    \\ `∀k. (SND (SND (evaluate (bm_el1_mc B mc) ffi k ms))).io_events =
            (SND (SND (evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms)))).io_events` by
      (gen_tac \\ qpat_x_assum `∀k. ∃rms'. _` (qspec_then `k` strip_assume_tac) \\ simp [])
    \\ simp [])
  >- (
    eq_tac \\ disch_then strip_assume_tac
    >- (
      qpat_x_assum `∀k. ∃rms'. _` (qspec_then `k` strip_assume_tac)
      \\ Cases_on `evaluate (erase_el1_mc B mc) ffi k (erase_el1 ms)` \\ Cases_on `r`
      \\ qpat_x_assum `evaluate (bm_el1_mc _ _) _ _ _ = (Halt _, _, _)` mp_tac
      \\ simp [] \\ strip_tac
      \\ qexists_tac `k` \\ qexists_tac `q'` \\ qexists_tac `r'` \\ simp [])
    >- (
      qpat_x_assum `∀k. ∃rms'. _` (qspec_then `k` strip_assume_tac)
      \\ qpat_x_assum `evaluate (bm_el1_mc _ _) _ _ _ = _` mp_tac
      \\ simp [] \\ strip_tac
      \\ qexists_tac `k` \\ qexists_tac `rms'` \\ qexists_tac `st'` \\ simp []))
  \\ gen_tac
  \\ qpat_x_assum `∀k. ∃rms'. _` (qspec_then `k` strip_assume_tac)
  \\ qpat_x_assum `∀j. FST (evaluate _ _ _ _) ≠ Error` (qspec_then `k` mp_tac)
  \\ simp []
QED
