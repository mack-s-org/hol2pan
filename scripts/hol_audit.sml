(*
  hol2pan Iron Law — Gate-Owned HOL4 Kernel Auditor
  (Zero-GC 16 KB Slot + Exact Term.aconv + Mandatory WCET Certificate Audit).

  Invoked by scripts/iron_law.py AFTER Holmake completes and AFTER pinned spec
  files pass SHA-256 verification.

  Verifies directly against the HOL4 LCF kernel:
    1. Loads ONLY SHA-256 pinned spec/contract theories + standard HOL4 theories
       FIRST (BEFORE loading prog/compile/final theories).
    2. Snapshots a clean computeLib compset BEFORE loading prover-authored
       theories, preventing parser/overload/fixity/compset hijacking.
    3. Resolves pinned spec constants (spec_run, spec_step) and builds the EXACT
       expected conclusion templates BEFORE loading prover theories, then
       substitutes compile_thy$<prefix>code and compile_thy$<prefix>data via
       kernel Term.subst.
    4. Enforces MANDATORY EXACT WCET CERTIFICATE on prog_thy.wcet_thm:
         ∀args s. s.clock ≥ K ∧ ... ⇒
           ∃s'. panSem$evaluate (body, s) = (SOME (Return (to_val (spec_step args))), s') ∧
                s'.clock ≥ s.clock - K ∧ hol2panCore$same_non_locals s' s
       with concrete numeral K ≥ 1 (bans res ≠ SOME Error and s.clock = 0 escapes).
    5. Enforces EXACT kernel alpha-equivalence:
         - Term.aconv (Thm.concl final_th) expected_kernel_correct
         - Term.aconv (Thm.concl nonvac_th) expected_nonvacuous
    6. Audits 0 hypotheses, 0 direct axioms, DISK_THM-only oracles across ALL
       pan*/hol2pan* theories AND 0 direct axioms / DISK_THM-only oracles across
       the ENTIRE transitive ancestry closure, with ONLY the 4 bool axioms.
    7. Enforces zero-GC code footprint ceiling (code_bytes <= 16,384) and dumps
       exact proved machine-code bytes, bitmaps, veneers, shim, and layout.
*)

open HolKernel Parse boolLib bossLib wordsLib;

fun die msg = (TextIO.output (TextIO.stdErr, "HOL_AUDIT_FAIL: " ^ msg ^ "\n");
               OS.Process.exit OS.Process.failure);

fun req_env k =
  case OS.Process.getEnv k of
    SOME v => if size v > 0 then v else die ("empty env " ^ k)
  | NONE => die ("missing env " ^ k);

val target_mode       = req_env "HOL2PAN_AUDIT_TARGET";
val final_thy_name    = req_env "HOL2PAN_AUDIT_THEORY";
val final_thm_name    = req_env "HOL2PAN_AUDIT_THEOREM";
val nonvac_thm_name   = req_env "HOL2PAN_AUDIT_NONVAC_THEOREM";
val spec_thy_name     = req_env "HOL2PAN_AUDIT_SPEC_THY";
val spec_run_name     = req_env "HOL2PAN_AUDIT_SPEC_RUN";
val spec_step_name    = req_env "HOL2PAN_AUDIT_SPEC_STEP";
val prog_thy_name     = req_env "HOL2PAN_AUDIT_PROG_THY";
val wcet_thm_name     = req_env "HOL2PAN_AUDIT_WCET_THEOREM";
val contract_thy_name = req_env "HOL2PAN_AUDIT_CONTRACT_THY";
val compile_thy_name  = req_env "HOL2PAN_AUDIT_COMPILE_THY";
val code_prefix       = req_env "HOL2PAN_AUDIT_CODE_PREFIX";
val shim_thy_name     = req_env "HOL2PAN_AUDIT_SHIM_THY";
val out_dir           = req_env "HOL2PAN_AUDIT_OUT_DIR";
val audit_nonce       =
  case OS.Process.getEnv "HOL2PAN_AUDIT_NONCE" of
    SOME v => v
  | NONE => "";

val (is_baremetal, frame_bytes_str, shim_words_const_name, shim_words_def_name,
     send_nm_str, recv_nm_str, ffi_fn_name) =
  if target_mode = "linux_arm64_16" then (
    if contract_thy_name <> "panShimSpec" then die ("UNSUPPORTED_CONTRACT_THY: " ^ contract_thy_name) else ();
    if shim_thy_name <> "panShimProof" then die ("UNSUPPORTED_SHIM_THY: " ^ shim_thy_name) else ();
    (false, "16", "pan_shim16_words", "pan_shim16_words_def", "send16", "recv16", "frame16_ffi")
  ) else if target_mode = "linux_arm64_64" then (
    if contract_thy_name <> "panShimSpec" then die ("UNSUPPORTED_CONTRACT_THY: " ^ contract_thy_name) else ();
    if shim_thy_name <> "panShimProof" then die ("UNSUPPORTED_SHIM_THY: " ^ shim_thy_name) else ();
    (false, "64", "pan_shim64_words", "pan_shim64_words_def", "send64", "recv64", "frame64_ffi")
  ) else if target_mode = "baremetal_arm64_64" then (
    if contract_thy_name <> "panBaremetalSpec" then die ("UNSUPPORTED_CONTRACT_THY: " ^ contract_thy_name) else ();
    if shim_thy_name <> "panBaremetalShimProof" then die ("UNSUPPORTED_SHIM_THY: " ^ shim_thy_name) else ();
    (true, "64", "pan_baremetal_shim_words", "pan_baremetal_shim_words_def", "send64", "recv64", "frame64_ffi")
  ) else
    die ("UNSUPPORTED_TARGET_MODE: " ^ target_mode);

(* 1. Load ONLY trusted pinned theories + standard HOL4 theories FIRST *)
val _ = List.app (fn t =>
  (load (t ^ "Theory"))
  handle e => die ("cannot load trusted dependency " ^ t ^ "Theory: " ^ General.exnMessage e)
) ([spec_thy_name, "panFrameSpec", "panShimSpec"] @
   (if is_baremetal then ["panBaremetalSpec"] else []) @
   ["hol2panCore", "hol2panLoop",
    "panLang", "panSem", "targetSem", "ffi", "relation", "arm8", "alignment",
    "list", "mlstring", "cv", "cv_type"]);

fun check_tag ctx th =
  let
    val (ors, axs) = Tag.dest_tag (Thm.tag th)
  in
    if not (null (Thm.hyp th)) then
      die ("non-empty hypotheses in " ^ ctx)
    else if not (null axs) then
      die ("direct axiom tags in " ^ ctx ^ ": " ^ String.concatWith "," axs)
    else if not (List.all (fn x => x = "DISK_THM") ors) then
      die ("forbidden oracle tag in " ^ ctx ^ ": " ^ String.concatWith "," ors)
    else ()
  end;

fun check_oracle_and_axioms ctx th =
  let
    val (ors, axs) = Tag.dest_tag (Thm.tag th)
  in
    if not (null axs) then
      die ("direct axiom tags in " ^ ctx ^ ": " ^ String.concatWith "," axs)
    else if not (List.all (fn x => x = "DISK_THM") ors) then
      die ("forbidden oracle tag in " ^ ctx ^ ": " ^ String.concatWith "," ors)
    else ()
  end;

(* Snapshot clean compset BEFORE loading prover-authored prog/compile/final theories *)
val clean_compset = computeLib.copy (computeLib.the_compset ());

fun eval_tm tm =
  let
    val th = computeLib.CBV_CONV clean_compset tm
      handle e => die ("clean_eval failed on " ^ term_to_string tm ^ ": " ^ General.exnMessage e)
    val _ = check_tag "eval_tm" th
  in
    rhs (concl th)
  end;

fun eval_word64_tm tm =
  Arbnum.toString (wordsSyntax.dest_word_literal (eval_tm tm))
  handle _ => die ("word64 term did not evaluate to literal: " ^ term_to_string tm);

fun eval_num_tm tm =
  Arbnum.toString (numSyntax.dest_numeral (eval_tm tm))
  handle _ => die ("num term did not evaluate to numeral: " ^ term_to_string tm);

fun is_thy_const thy nm tm =
  is_const tm andalso
  let val {Thy, Name, ...} = dest_thy_const tm
  in Thy = thy andalso Name = nm end;

fun check_def_lhs ctx thy cname th =
  let
    val c = Thm.concl th
    val _ = if is_eq c then () else die (ctx ^ "_NOT_EQ")
    val expected_lhs = prim_mk_const {Thy = thy, Name = cname}
      handle _ => die (ctx ^ "_MISSING_CONST (" ^ thy ^ "$" ^ cname ^ ")")
  in
    if Term.aconv (lhs c) expected_lhs then ()
    else die (ctx ^ "_LHS_MISMATCH (expected " ^ thy ^ "$" ^ cname ^ ")")
  end;

fun eval_word64_def thy cname def_name =
  let
    val th = DB.fetch thy def_name
      handle e => die ("missing layout def " ^ thy ^ "." ^ def_name)
    val _ = check_tag (thy ^ "." ^ def_name) th
    val _ = check_def_lhs ("LAYOUT_" ^ cname) thy cname th
  in
    eval_word64_tm (rhs (concl th))
  end;

val word8_list_ty = ``:word8 list``;
val num_list_ty = ``:num list``;
val expected_to_word_ty = Type.mk_type ("fun", [Type.mk_thy_type {Thy="cv", Tyop="cv", Args=[]}, ``:word8``]);
val expected_c2n_ty = Type.mk_type ("fun", [Type.mk_thy_type {Thy="cv", Tyop="cv", Args=[]}, ``:num``]);

fun cv_num_list tm acc =
  let val (f, args) = strip_comb tm in
    if is_thy_const "cv" "Pair" f andalso length args = 2 then
      let val (nf, nargs) = strip_comb (hd args) in
        if is_thy_const "cv" "Num" nf andalso length nargs = 1 then
          cv_num_list (el 2 args) (numSyntax.dest_numeral (hd nargs) :: acc)
        else die "malformed cv$Pair element (expected cv$Num)"
      end
    else if is_thy_const "cv" "Num" f andalso length args = 1
            andalso Arbnum.compare (numSyntax.dest_numeral (hd args), Arbnum.zero) = EQUAL then
      rev acc
    else die ("malformed cv list tail (expected cv$Pair or cv$Num 0): " ^ term_to_string f)
  end;

fun word8_list_to_bytes tm =
  let val (f, args) = strip_comb tm in
    if is_thy_const "cv_type" "to_list" f andalso length args = 2
       andalso is_thy_const "cv_type" "to_word" (hd args)
       andalso type_of (hd args) = expected_to_word_ty then
      let
        val nums = cv_num_list (el 2 args) []
        fun one_num n =
          let val i = Arbnum.toInt n in
            if i >= 0 andalso i < 256 then Word8.fromInt i
            else die ("cv byte out of range: " ^ Int.toString i)
          end
      in Word8Vector.fromList (map one_num nums) end
    else
      ((let
          val (elems, _) = listSyntax.dest_list tm
          fun one_byte t =
            let val n = Arbnum.toInt (wordsSyntax.dest_word_literal t)
            in if n >= 0 andalso n < 256 then Word8.fromInt n
               else die ("byte out of range: " ^ Int.toString n) end
        in Word8Vector.fromList (map one_byte elems) end)
       handle HOL_ERR _ =>
         die "CODE_BYTES_MALFORMED (expected cv_type$to_list cv_type$to_word or word8 list literal)")
  end;

val u64_limit = Arbnum.pow (Arbnum.two, Arbnum.fromInt 64);

fun split_u64_le n =
  let
    val _ = if Arbnum.< (n, u64_limit) then ()
            else die ("u64 bitmap word out of range: " ^ Arbnum.toString n)
    fun split 0 _ acc = rev acc
      | split k m acc =
          let val b = Arbnum.toInt (Arbnum.mod (m, Arbnum.fromInt 256))
          in split (k - 1) (Arbnum.div (m, Arbnum.fromInt 256)) (Word8.fromInt b :: acc) end
  in split 8 n [] end;

fun word64_list_to_le_bytes tm =
  let val (f, args) = strip_comb tm in
    if is_thy_const "cv_type" "to_list" f andalso length args = 2
       andalso is_thy_const "cv" "c2n" (hd args)
       andalso type_of (hd args) = expected_c2n_ty then
      Word8Vector.fromList (List.concat (map split_u64_le (cv_num_list (el 2 args) [])))
    else
      ((let val (elems, _) = listSyntax.dest_list tm
        in Word8Vector.fromList (List.concat (map (split_u64_le o numSyntax.dest_numeral) elems)) end)
       handle HOL_ERR _ =>
         die "DATA_WORDS_MALFORMED (expected cv_type$to_list cv$c2n or num list literal)")
  end;

fun word32_list_to_le_bytes tm =
  let
    val (elems, _) = listSyntax.dest_list tm
    fun split_u32_le t =
      let
        val n = wordsSyntax.dest_word_literal t
        fun split 0 _ acc = rev acc
          | split k m acc =
              let val b = Arbnum.toInt (Arbnum.mod (m, Arbnum.fromInt 256))
              in split (k - 1) (Arbnum.div (m, Arbnum.fromInt 256)) (Word8.fromInt b :: acc) end
      in split 4 n [] end
  in Word8Vector.fromList (List.concat (map split_u32_le elems)) end
  handle HOL_ERR _ => die "WORD32_LIST_MALFORMED";

fun write_bin path vec =
  let val os = BinIO.openOut path
  in BinIO.output (os, vec); BinIO.closeOut os end;

(* 2. Resolve pinned spec constants & build exact Term.aconv templates BEFORE loading prover theories *)
val spec_run_c = prim_mk_const {Thy = spec_thy_name, Name = spec_run_name}
  handle _ => die ("SPEC_RUN_CONST_MISSING: " ^ spec_thy_name ^ "$" ^ spec_run_name);
val _ =
  if type_of spec_run_c = ``:word8 list -> word8 list`` then ()
  else die ("SPEC_RUN_TYPE_MISMATCH (expected :word8 list -> word8 list)");

val spec_step_c = prim_mk_const {Thy = spec_thy_name, Name = spec_step_name}
  handle _ => die ("SPEC_STEP_CONST_MISSING: " ^ spec_thy_name ^ "$" ^ spec_step_name);

val shim_ws_c = prim_mk_const {Thy = contract_thy_name, Name = shim_words_const_name}
  handle _ => die ("SHIM_WORDS_CONST_MISSING: " ^ contract_thy_name ^ "$" ^ shim_words_const_name);

val ffi_fn_c = prim_mk_const {Thy = "panFrameSpec", Name = ffi_fn_name}
  handle _ => die ("FFI_FN_CONST_MISSING: panFrameSpec$" ^ ffi_fn_name);

val frame_n_tm = numSyntax.term_of_int (valOf (Int.fromString frame_bytes_str));
val strlit_c = rator ``«»``;
val state_clock_c = rator ``(s:(64, 'a) panSem$state).clock``;
val snl_base_c = rator (rator ``hol2panCore$same_non_locals (s1:(64, 'a) panSem$state) (s2:(64, 'a) panSem$state)``);
val send_ml_tm = mk_comb (strlit_c, stringSyntax.fromMLstring send_nm_str);
val recv_ml_tm = mk_comb (strlit_c, stringSyntax.fromMLstring recv_nm_str);

val (expected_nonvacuous_tpl, expected_kernel_correct_tpl) =
  if is_baremetal then
    let
      val nv =
        ``∃ms0:arm8$arm8_state.
            panBaremetalSpec$pan_bm_loaded
              (pan_code_v:word8 list) (pan_data_v:num list) ms0 ∧
            ms0.PSTATE.EL = 1w ∧
            ms0.PSTATE.SPS = T ∧
            ms0.TCR_EL1.TBI0 ∧
            ¬ms0.TCR_EL1.TBI1 ∧
            ms0.SCTLR_EL1.SA ∧
            alignment$aligned 4 ms0.SP_EL1``
      val kc =
        ``∀ms0:arm8$arm8_state.
            panBaremetalSpec$pan_bm_loaded
              (pan_code_v:word8 list) (pan_data_v:num list) ms0 ⇒
              let cb_end = panBaremetalSpec$bm_cb_end (list$LENGTH (pan_code_v:word8 list)) in
              let bm_end = panBaremetalSpec$bm_bm_buf_end (list$LENGTH (pan_data_v:num list)) in
              let cbsp = panBaremetalSpec$bm_cbspace (list$LENGTH (pan_code_v:word8 list)) in
              (∃ms1.
                 panBaremetalSpec$bm_det_run 49 ms0 ms1 ∧
                 ms1.PC = panBaremetalSpec$BM_CAKE_MAIN ∧
                 panBaremetalSpec$el1_state_ok ms1 ∧
                 (∀(io:panFrameSpec$frame_io) ffi_if inst_if.
                    io.outputs = [] ∧ list$EVERY (λf. list$LENGTH f = ^(frame_n_tm)) io.inputs ∧
                    panBaremetalSpec$bm_interfer_ok_slot cb_end bm_end cbsp
                      [ffi$ExtCall ^(send_ml_tm); ffi$ExtCall ^(recv_ml_tm)]
                      (panBaremetalSpec$el1_bits_of ms1) ffi_if inst_if ⇒
                      let rmc = panBaremetalSpec$bm_el1_mc (panBaremetalSpec$el1_bits_of ms1)
                                  (panBaremetalSpec$bm_mc_slot cb_end bm_end
                                     [ffi$ExtCall ^(send_ml_tm); ffi$ExtCall ^(recv_ml_tm)]
                                     ffi_if inst_if) in
                        rmc.target = panBaremetalSpec$arm8_target_el1 (panBaremetalSpec$el1_bits_of ms1) ∧
                        ¬targetSem$machine_sem rmc (^(ffi_fn_c) io) ms1 ffi$Fail)) ∧
              (∀(inp:word8 list) inp_f out_f ms_f.
                 relation$RTC panBaremetalSpec$uart_step_rel (inp, [], ms0) (inp_f, out_f, ms_f) ⇒
                   list$isPREFIX out_f (^(spec_run_c) inp)) ∧
              (∀fs:word8 list list.
                 list$EVERY (λf. list$LENGTH f = ^(frame_n_tm)) fs ⇒
                   ∃ms_wait.
                     relation$RTC panBaremetalSpec$uart_step_rel
                       (list$FLAT fs, [], ms0)
                       ([], ^(spec_run_c) (list$FLAT fs), ms_wait) ∧
                     panBaremetalSpec$el1_state_ok ms_wait)``
    in
      (nv, kc)
    end
  else
    let
      val nv =
        ``∃ms0:arm8$arm8_state.
            panShimSpec$pan_slot_loaded ^(shim_ws_c)
              (pan_code_v:word8 list) (pan_data_v:num list) ms0 ∧
            ms0.TCR_EL1.TBI0 ∧
            ¬ms0.TCR_EL1.TBI1 ∧
            ms0.SCTLR_EL1.SA0 ∧
            alignment$aligned 4 ms0.SP_EL0``
      val kc =
        ``∀ms0:arm8$arm8_state.
            panShimSpec$pan_slot_loaded ^(shim_ws_c)
              (pan_code_v:word8 list) (pan_data_v:num list) ms0 ⇒
              let ms1 = arithmetic$FUNPOW arm8$Next 43 ms0 in
              let cb_end = panShimSpec$slot_cb_end (list$LENGTH (pan_code_v:word8 list)) in
              let bm_end = panShimSpec$slot_bm_buf_end (list$LENGTH (pan_data_v:num list)) in
              let cbsp = panShimSpec$slot_cbspace (list$LENGTH (pan_code_v:word8 list)) in
              (∀(io:panFrameSpec$frame_io) ffi_if inst_if.
                 io.outputs = [] ∧ list$EVERY (λf. list$LENGTH f = ^(frame_n_tm)) io.inputs ∧
                 panShimSpec$real_interfer_ok_slot cb_end bm_end cbsp
                   [ffi$ExtCall ^(send_ml_tm); ffi$ExtCall ^(recv_ml_tm)]
                   (panShimSpec$bits_of ms0) ffi_if inst_if ⇒
                   let rmc = panShimSpec$real_mc (panShimSpec$bits_of ms0)
                               (panShimSpec$pan_mc_slot cb_end bm_end
                                  [ffi$ExtCall ^(send_ml_tm); ffi$ExtCall ^(recv_ml_tm)]
                                  ffi_if inst_if) in
                     rmc.target = panShimSpec$arm8_target_real (panShimSpec$bits_of ms0) ∧
                     ¬targetSem$machine_sem rmc (^(ffi_fn_c) io) ms1 ffi$Fail) ∧
              (∀inp:word8 list.
                 ∃inp_f out_f ms_f exit_code.
                   relation$RTC
                     (panShimSpec$whole_step panShimSpec$svc_read_noerr_rel panShimSpec$svc_write_noerr_rel)
                     (inp, [], ms0) (inp_f, out_f, ms_f) ∧
                   panShimSpec$svc_exit_group_rel exit_code ms_f) ∧
              (∀(inp:word8 list) inp_f out_f ms_f exit_code.
                 relation$RTC
                   (panShimSpec$whole_step panShimSpec$svc_read_rel panShimSpec$svc_write_rel)
                   (inp, [], ms0) (inp_f, out_f, ms_f) ∧
                 panShimSpec$svc_exit_group_rel exit_code ms_f ⇒
                   (exit_code = 0w ∨ exit_code = 1w ∨ exit_code = 2w) ∧
                   list$isPREFIX out_f (^(spec_run_c) inp)) ∧
              (∀(inp:word8 list) inp_f out_f ms_f exit_code.
                 relation$RTC
                   (panShimSpec$whole_step panShimSpec$svc_read_noerr_rel panShimSpec$svc_write_noerr_rel)
                   (inp, [], ms0) (inp_f, out_f, ms_f) ∧
                 panShimSpec$svc_exit_group_rel exit_code ms_f ∧
                 exit_code = 0w ⇒
                   out_f = ^(spec_run_c) inp)``
    in
      (nv, kc)
    end;

(* 2b. Evaluate fixed layout constants & shim bytes BEFORE loading prover theories *)
val (shim_vec, fixed_layout_lines, cb_begin_c, cb_end_c, bm_end_c, cbspace_c, veneers_c) =
  if is_baremetal then
    let
      val shim_def = DB.fetch "panBaremetalSpec" shim_words_def_name
        handle _ => die ("missing panBaremetalSpec." ^ shim_words_def_name)
      val _ = check_tag shim_words_def_name shim_def
      val _ = check_def_lhs "SHIM_DEF" "panBaremetalSpec" shim_words_const_name shim_def
      val s_vec = word32_list_to_le_bytes (eval_tm (rhs (concl shim_def)))
      val fixed_w64_fields = [
        ("veneers_base",   "panBaremetalSpec", "BM_VENEERS_BASE",   "BM_VENEERS_BASE_def"),
        ("ffirecv_veneer", "panBaremetalSpec", "BM_FFIRECV_VENEER", "BM_FFIRECV_VENEER_def"),
        ("ffisend_veneer", "panBaremetalSpec", "BM_FFISEND_VENEER", "BM_FFISEND_VENEER_def"),
        ("install_veneer", "panBaremetalSpec", "BM_INSTALL_VENEER", "BM_INSTALL_VENEER_def"),
        ("exit_veneer",    "panBaremetalSpec", "BM_EXIT_VENEER",    "BM_EXIT_VENEER_def"),
        ("cake_main",      "panBaremetalSpec", "BM_CAKE_MAIN",      "BM_CAKE_MAIN_def"),
        ("slot_end",       "panBaremetalSpec", "BM_SLOT_END",       "BM_SLOT_END_def"),
        ("shim_base",      "panBaremetalSpec", "BM_SHIM_BASE",      "BM_SHIM_BASE_def"),
        ("ffirecv",        "panBaremetalSpec", "BM_FFIRECV_ADDR",   "BM_FFIRECV_ADDR_def"),
        ("ffisend",        "panBaremetalSpec", "BM_FFISEND_ADDR",   "BM_FFISEND_ADDR_def"),
        ("cml_exit",       "panBaremetalSpec", "BM_CML_EXIT",       "BM_CML_EXIT_def"),
        ("cml_install",    "panBaremetalSpec", "BM_CML_INSTALL",    "BM_CML_INSTALL_def"),
        ("shim_end",       "panBaremetalSpec", "BM_SHIM_END",       "BM_SHIM_END_def"),
        ("cml_heap",       "panBaremetalSpec", "BM_CML_HEAP",       "BM_CML_HEAP_def"),
        ("cml_stack",      "panBaremetalSpec", "BM_CML_STACK",      "BM_CML_STACK_def"),
        ("cml_stackend",   "panBaremetalSpec", "BM_CML_STACKEND",   "BM_CML_STACKEND_def"),
        ("cake_bitmaps",   "panBaremetalSpec", "BM_CAKE_BITMAPS",   "BM_CAKE_BITMAPS_def"),
        ("pan_heap",       "panBaremetalSpec", "BM_HEAP",           "BM_HEAP_def"),
        ("pan_stack",      "panBaremetalSpec", "BM_STACK",          "BM_STACK_def"),
        ("pan_stackend",   "panBaremetalSpec", "BM_STACKEND",       "BM_STACKEND_def"),
        ("uart_base",      "panBaremetalSpec", "PL011_UART_BASE",   "PL011_UART_BASE_def")
      ]
      val fixed_lines =
        map (fn (k, thy, c, d) => k ^ "=" ^ eval_word64_def thy c d ^ "\n") fixed_w64_fields
      val cb_b = prim_mk_const {Thy = "panBaremetalSpec", Name = "bm_cb_begin"}
      val cb_e = prim_mk_const {Thy = "panBaremetalSpec", Name = "bm_cb_end"}
      val bm_e = prim_mk_const {Thy = "panBaremetalSpec", Name = "bm_bm_buf_end"}
      val cbsp = prim_mk_const {Thy = "panBaremetalSpec", Name = "bm_cbspace"}
      val ven  = prim_mk_const {Thy = "panBaremetalSpec", Name = "bm_slot_veneers"}
    in
      (s_vec, fixed_lines, cb_b, cb_e, bm_e, cbsp, ven)
    end
  else
    let
      val shim_def = DB.fetch "panShimSpec" shim_words_def_name
        handle _ => die ("missing panShimSpec." ^ shim_words_def_name)
      val _ = check_tag shim_words_def_name shim_def
      val _ = check_def_lhs "SHIM_DEF" "panShimSpec" shim_words_const_name shim_def
      val s_vec = word32_list_to_le_bytes (eval_tm (rhs (concl shim_def)))
      val fixed_w64_fields = [
        ("veneers_base",   "panShimSpec", "PAN_VENEERS_BASE",   "PAN_VENEERS_BASE_def"),
        ("ffirecv_veneer", "panShimSpec", "PAN_FFIRECV_VENEER", "PAN_FFIRECV_VENEER_def"),
        ("ffisend_veneer", "panShimSpec", "PAN_FFISEND_VENEER", "PAN_FFISEND_VENEER_def"),
        ("install_veneer", "panShimSpec", "PAN_INSTALL_VENEER", "PAN_INSTALL_VENEER_def"),
        ("exit_veneer",    "panShimSpec", "PAN_EXIT_VENEER",    "PAN_EXIT_VENEER_def"),
        ("cake_main",      "panShimSpec", "PAN_CAKE_MAIN",      "PAN_CAKE_MAIN_def"),
        ("slot_end",       "panShimSpec", "PAN_SLOT_END",       "PAN_SLOT_END_def"),
        ("shim_base",      "panShimSpec", "PAN_SHIM_BASE",      "PAN_SHIM_BASE_def"),
        ("ffirecv",        "panShimSpec", "PAN_FFIRECV",        "PAN_FFIRECV_def"),
        ("ffisend",        "panShimSpec", "PAN_FFISEND",        "PAN_FFISEND_def"),
        ("cml_exit",       "panShimSpec", "PAN_CML_EXIT",       "PAN_CML_EXIT_def"),
        ("cml_install",    "panShimSpec", "PAN_CML_INSTALL",    "PAN_CML_INSTALL_def"),
        ("shim_end",       "panShimSpec", "PAN_SHIM_END",       "PAN_SHIM_END_def"),
        ("cml_heap",       "panShimSpec", "PAN_CML_HEAP",       "PAN_CML_HEAP_def"),
        ("cml_stack",      "panShimSpec", "PAN_CML_STACK",      "PAN_CML_STACK_def"),
        ("cml_stackend",   "panShimSpec", "PAN_CML_STACKEND",   "PAN_CML_STACKEND_def"),
        ("cake_bitmaps",   "panShimSpec", "PAN_CAKE_BITMAPS",   "PAN_CAKE_BITMAPS_def"),
        ("rx_tmp",         "panShimSpec", "PAN_RX_TMP",         "PAN_RX_TMP_def"),
        ("pan_heap",       "panShimSpec", "PAN_HEAP",           "PAN_HEAP_def"),
        ("pan_stack",      "panShimSpec", "PAN_STACK",          "PAN_STACK_def"),
        ("pan_stackend",   "panShimSpec", "PAN_STACKEND",       "PAN_STACKEND_def")
      ]
      val fixed_lines =
        map (fn (k, thy, c, d) => k ^ "=" ^ eval_word64_def thy c d ^ "\n") fixed_w64_fields
      val cb_b = prim_mk_const {Thy = "panShimSpec", Name = "slot_cb_begin"}
      val cb_e = prim_mk_const {Thy = "panShimSpec", Name = "slot_cb_end"}
      val bm_e = prim_mk_const {Thy = "panShimSpec", Name = "slot_bm_buf_end"}
      val cbsp = prim_mk_const {Thy = "panShimSpec", Name = "slot_cbspace"}
      val ven  = prim_mk_const {Thy = "panShimSpec", Name = "pan_slot_veneers"}
    in
      (s_vec, fixed_lines, cb_b, cb_e, bm_e, cbsp, ven)
    end;

(* 3. Load prog_thy and strictly audit MANDATORY EXACT WCET CERTIFICATE *)
val _ = (load (prog_thy_name ^ "Theory"))
  handle e => die ("cannot load prog theory " ^ prog_thy_name ^ "Theory: " ^ General.exnMessage e);

val wcet_ticks_int = let
  val wcet_th = DB.fetch prog_thy_name wcet_thm_name
    handle e => die ("missing WCET theorem " ^ prog_thy_name ^ "." ^ wcet_thm_name)
  val _ = check_tag (prog_thy_name ^ "." ^ wcet_thm_name) wcet_th
  val (bvars, body_imp) = strip_forall (Thm.concl wcet_th)
  val _ = if length bvars >= 2 then () else die "WCET_TOO_FEW_QUANTIFIERS"
  val s_var = List.last bvars
  val arg_vars = List.take (bvars, length bvars - 1)
  val _ =
    case total dest_thy_type (type_of s_var) of
      SOME {Thy = "panSem", Tyop = "state", Args = [wty, _]} =>
        if wty = ``:64`` then () else die "WCET_STATE_NOT_64BIT"
    | _ => die "WCET_LAST_VAR_NOT_PANSEM_STATE"
  val (ant_tm, ex_tm) = dest_imp body_imp
    handle HOL_ERR _ => die "WCET_NOT_IMPLICATION"
  val ants = strip_conj ant_tm
  val s_clk_tm = mk_comb (inst [alpha |-> el 2 (#Args (dest_thy_type (type_of s_var)))] state_clock_c,
                          s_var)
  val ge_c = prim_mk_const {Thy = "arithmetic", Name = ">="}
  fun find_clock_lb [] = die "WCET_MISSING_CONCRETE_CLOCK_BOUND (s.clock >= K with concrete K >= 1 required)"
    | find_clock_lb (a::rest) =
        let val (f, args) = strip_comb a in
          if same_const f ge_c andalso length args = 2 andalso Term.aconv (el 1 args) s_clk_tm then
            let
              val k_tm = el 2 args
              val k_num = numSyntax.dest_numeral k_tm
                handle HOL_ERR _ => die "WCET_CLOCK_BOUND_NOT_CONCRETE_NUMERAL"
              val k_int = Arbnum.toInt k_num
            in
              if k_int >= 1 then (k_tm, k_int)
              else die "WCET_CLOCK_BOUND_ZERO (K must be >= 1; s.clock = 0 escape banned)"
            end
          else find_clock_lb rest
        end
  val (k_tm, k_int) = find_clock_lb ants
  val (s'_var, ex_body) = dest_exists ex_tm
    handle HOL_ERR _ => die "WCET_CONCL_NOT_EXISTS_S'"
  val ex_conjs = strip_conj ex_body
  val _ = if length ex_conjs = 3 then ()
          else die ("WCET_CONCL_MUST_HAVE_3_CONJUNCTS (got " ^ Int.toString (length ex_conjs) ^ ")")
  val c1 = el 1 ex_conjs
  val c2 = el 2 ex_conjs
  val c3 = el 3 ex_conjs
  (* c1: panSem$evaluate (pan_body, s) = (SOME (panSem$Return ret_v), s') *)
  val (c1_l, c1_r) = dest_eq c1
    handle HOL_ERR _ => die "WCET_CONJ1_NOT_EQ (res <> SOME Error escape banned)"
  val (ev_f, ev_args) = strip_comb c1_l
  val _ = if is_thy_const "panSem" "evaluate" ev_f andalso length ev_args = 1 then ()
          else die "WCET_CONJ1_LHS_NOT_PANSEM_EVALUATE"
  val (_, ev_st) = pairSyntax.dest_pair (hd ev_args)
    handle HOL_ERR _ => die "WCET_CONJ1_LHS_NOT_PAIR"
  val _ = if Term.aconv ev_st s_var then () else die "WCET_CONJ1_STATE_MISMATCH"
  val (res_opt, res_st) = pairSyntax.dest_pair c1_r
    handle HOL_ERR _ => die "WCET_CONJ1_RHS_NOT_PAIR"
  val _ = if Term.aconv res_st s'_var then () else die "WCET_CONJ1_POSTSTATE_MISMATCH"
  val ret_ctor = optionSyntax.dest_some res_opt
    handle HOL_ERR _ => die "WCET_CONJ1_RES_NOT_SOME"
  val (ret_f, ret_args) = strip_comb ret_ctor
  val _ = if is_thy_const "panSem" "Return" ret_f andalso length ret_args = 1 then ()
          else die "WCET_CONJ1_RES_NOT_RETURN"
  val ret_val = hd ret_args
  val expected_call = list_mk_comb (spec_step_c, arg_vars)
    handle HOL_ERR _ => die "WCET_SPEC_STEP_ARITY_MISMATCH"
  val (rep_fn, applied_arg) = dest_comb ret_val
    handle HOL_ERR _ => die "WCET_RETURN_VALUE_NOT_REP_OF_SPEC"
  val _ = if Term.aconv applied_arg expected_call then ()
          else die "WCET_SPEC_STEP_MISMATCH (return value is not to_val (pinned_spec_step args))"
  (* Verify rep_fn is injective/non-constant: cannot be combin$K or an abstraction ignoring its arg *)
  val _ =
    if is_abs rep_fn andalso not (free_in (fst (dest_abs rep_fn)) (snd (dest_abs rep_fn))) then
      die "WCET_REP_FN_CONSTANT_ESCAPE"
    else if is_comb rep_fn andalso is_thy_const "combin" "K" (fst (strip_comb rep_fn)) then
      die "WCET_REP_FN_K_ESCAPE"
    else ()
  (* c2: s'.clock >= s.clock - K *)
  val s'_clk_tm = mk_comb (inst [alpha |-> el 2 (#Args (dest_thy_type (type_of s'_var)))] state_clock_c,
                           s'_var)
  val expected_c2 = ``^(s'_clk_tm) >= ^(s_clk_tm) - ^(k_tm)``
  val _ = if Term.aconv c2 expected_c2 then ()
          else die "WCET_CONJ2_CLOCK_BOUND_MISMATCH"
  (* c3: hol2panCore$same_non_locals s' s *)
  val snl_c = inst [alpha |-> el 2 (#Args (dest_thy_type (type_of s_var)))] snl_base_c
  val expected_c3 = list_mk_comb (snl_c, [s'_var, s_var])
  val _ = if Term.aconv c3 expected_c3 then ()
          else die "WCET_CONJ3_SAME_NON_LOCALS_MISMATCH"
in
  k_int
end;

(* 4. Load compile_thy_name, substitute code/data via kernel Term.subst, enforce code_bytes <= 16384 *)
val _ = (load (compile_thy_name ^ "Theory"))
  handle e => die ("cannot load compile theory " ^ compile_thy_name ^ "Theory: " ^ General.exnMessage e);

val code_cname = code_prefix ^ "code";
val data_cname = code_prefix ^ "data";
val ffis_cname = code_prefix ^ "ffis";

val (expected_nonvacuous, expected_kernel_correct, code_vec, data_vec) = let
  val code_def = DB.fetch compile_thy_name (code_cname ^ "_def")
    handle _ => die ("missing " ^ compile_thy_name ^ "." ^ code_cname ^ "_def")
  val data_def = DB.fetch compile_thy_name (data_cname ^ "_def")
    handle _ => die ("missing " ^ compile_thy_name ^ "." ^ data_cname ^ "_def")
  val ffis_def = DB.fetch compile_thy_name (ffis_cname ^ "_def")
    handle _ => die ("missing " ^ compile_thy_name ^ "." ^ ffis_cname ^ "_def")
  val _ = (check_tag "code_def" code_def; check_tag "data_def" data_def; check_tag "ffis_def" ffis_def)
  val _ = check_def_lhs "CODE_DEF" compile_thy_name code_cname code_def
  val _ = check_def_lhs "DATA_DEF" compile_thy_name data_cname data_def
  val _ = check_def_lhs "FFIS_DEF" compile_thy_name ffis_cname ffis_def
  val code_const = prim_mk_const {Thy = compile_thy_name, Name = code_cname}
    handle _ => die ("CODE_DEF_MISSING_CONST (" ^ compile_thy_name ^ "$" ^ code_cname ^ ")")
  val data_const = prim_mk_const {Thy = compile_thy_name, Name = data_cname}
    handle _ => die ("DATA_DEF_MISSING_CONST (" ^ compile_thy_name ^ "$" ^ data_cname ^ ")")
  val _ = if type_of code_const = word8_list_ty then () else die "CODE_TYPE_MISMATCH"
  val _ = if type_of data_const = num_list_ty then () else die "DATA_TYPE_MISMATCH"
  val sub = [mk_var ("pan_code_v", word8_list_ty) |-> code_const,
             mk_var ("pan_data_v", num_list_ty)   |-> data_const]
  val c_vec = word8_list_to_bytes (rhs (concl code_def))
  val d_vec = word64_list_to_le_bytes (rhs (concl data_def))
  val _ = if Word8Vector.length c_vec > 0 andalso Word8Vector.length c_vec <= 16384 then ()
          else die ("ZERO_GC_CODE_LIMIT_EXCEEDED: code_bytes=" ^
                    Int.toString (Word8Vector.length c_vec) ^ " (max 16384)")
in
  (Term.subst sub expected_nonvacuous_tpl,
   Term.subst sub expected_kernel_correct_tpl,
   c_vec,
   d_vec)
end;

(* 5. Evaluate size-dependent layout/veneers using pre-compile clean_compset *)
val (cb_begin_tm, cb_end_tm, bm_end_tm, cbspace_str, veneers_vec) = let
  val code_len_tm = numSyntax.term_of_int (Word8Vector.length code_vec)
  val data_words_tm = numSyntax.term_of_int (Word8Vector.length data_vec div 8)
  val cb_b_tm = eval_tm (mk_comb (cb_begin_c, code_len_tm))
  val cb_e_tm = eval_tm (mk_comb (cb_end_c, code_len_tm))
  val bm_e_tm = eval_tm (mk_comb (bm_end_c, data_words_tm))
  val cbsp_s  = eval_num_tm (mk_comb (cbspace_c, code_len_tm))
  val ven_tm  = eval_tm (list_mk_comb (veneers_c, [cb_b_tm, cb_e_tm, bm_e_tm]))
in
  (cb_b_tm, cb_e_tm, bm_e_tm, cbsp_s, word32_list_to_le_bytes ven_tm)
end;

(* 6. Load prover's final theory & enforce EXACT kernel Term.aconv *)
val _ = (load (final_thy_name ^ "Theory"))
  handle e => die ("cannot load " ^ final_thy_name ^ "Theory: " ^ General.exnMessage e);

val final_th = DB.fetch final_thy_name final_thm_name
  handle e => die ("missing theorem " ^ final_thy_name ^ "." ^ final_thm_name);
val _ = check_tag (final_thy_name ^ "." ^ final_thm_name) final_th;

val nonvac_th = DB.fetch final_thy_name nonvac_thm_name
  handle e => die ("missing non-vacuity theorem " ^ final_thy_name ^ "." ^ nonvac_thm_name);
val _ = check_tag (final_thy_name ^ "." ^ nonvac_thm_name) nonvac_th;

val _ =
  if Term.aconv (Thm.concl final_th) expected_kernel_correct then ()
  else die ("EXACT_TERM_MISMATCH on " ^ final_thy_name ^ "." ^ final_thm_name ^
            " (Thm.concl is not alpha-equivalent to the pinned expected theorem)");

val _ =
  if Term.aconv (Thm.concl nonvac_th) expected_nonvacuous then ()
  else die ("EXACT_TERM_MISMATCH on " ^ final_thy_name ^ "." ^ nonvac_thm_name ^
            " (Thm.concl is not alpha-equivalent to the pinned expected non-vacuity theorem)");

(* 7. Transitive ancestry audit: required theories, 4 bool axioms ONLY, all pan*/hol2pan* + ALL closure *)
val closure = final_thy_name :: Theory.ancestry final_thy_name;
fun mem s xs = List.exists (fn x => x = s) xs;

val _ = List.app (fn t =>
  if mem t closure then ()
  else die ("required theory not in closure: " ^ t)
) ([spec_thy_name, prog_thy_name, contract_thy_name, compile_thy_name, shim_thy_name,
    "panFrameSpec", "hol2panCore"] @
   (if is_baremetal then ["panBaremetalErasure", "panBaremetalCompose"]
    else ["panCompileLift", "panCompose"]));

val all_axioms =
  List.concat (map (fn thy => map (fn (nm, _) => thy ^ "." ^ nm) (DB.axioms thy)) closure);

val allowed_axioms =
  ["bool.BOOL_CASES_AX", "bool.ETA_AX", "bool.INFINITY_AX", "bool.SELECT_AX"];

val extra_axioms = List.filter (fn a => not (mem a allowed_axioms)) all_axioms;
val _ = if null extra_axioms then ()
        else die ("unexpected axioms in closure: " ^ String.concatWith "," extra_axioms);
val _ = if length all_axioms = 4 then ()
        else die ("expected 4 bool axioms, got " ^ Int.toString (length all_axioms));

val project_thys =
  List.filter (fn t => String.isPrefix "pan" t orelse String.isPrefix "hol2pan" t) closure;
val _ = if length project_thys >= 8 then ()
        else die ("unexpectedly few hol2pan/pan theories in closure: " ^ Int.toString (length project_thys));

val _ = List.app (fn thy =>
  List.app (fn (nm, th) => check_tag (thy ^ "." ^ nm) th)
    (DB.theorems thy @ DB.definitions thy)
) project_thys;

val _ = List.app (fn thy =>
  List.app (fn (nm, th) => check_oracle_and_axioms (thy ^ "." ^ nm) th)
    (DB.theorems thy @ DB.definitions thy)
) closure;

(* 8. Write verified code, bitmaps, veneers, shim, and layout *)
val _ = let
  val _ = write_bin (OS.Path.concat (out_dir, "theorem_code.bin")) code_vec
  val _ = write_bin (OS.Path.concat (out_dir, "theorem_data.bin")) data_vec
  val _ = write_bin (OS.Path.concat (out_dir, "theorem_veneers.bin")) veneers_vec
  val _ = write_bin (OS.Path.concat (out_dir, "theorem_shim.bin")) shim_vec

  val layout_lines =
    fixed_layout_lines @
    ["cb_begin=" ^ eval_word64_tm cb_begin_tm ^ "\n",
     "cb_end=" ^ eval_word64_tm cb_end_tm ^ "\n",
     "bm_buf_end=" ^ eval_word64_tm bm_end_tm ^ "\n",
     "cbspace=" ^ cbspace_str ^ "\n",
     "frame_bytes=" ^ frame_bytes_str ^ "\n",
     "wcet_ticks=" ^ Int.toString wcet_ticks_int ^ "\n",
     "closure_nodes=" ^ Int.toString (length closure) ^ "\n",
     "project_theories=" ^ Int.toString (length project_thys) ^ "\n",
     "axioms=" ^ Int.toString (length all_axioms) ^ "\n",
     "code_bytes=" ^ Int.toString (Word8Vector.length code_vec) ^ "\n",
     "data_bytes=" ^ Int.toString (Word8Vector.length data_vec) ^ "\n",
     "veneers_bytes=" ^ Int.toString (Word8Vector.length veneers_vec) ^ "\n",
     "shim_bytes=" ^ Int.toString (Word8Vector.length shim_vec) ^ "\n"]

  val layout_os = TextIO.openOut (OS.Path.concat (out_dir, "theorem_layout.txt"))
  val _ = TextIO.output (layout_os, String.concat layout_lines)
  val _ = TextIO.closeOut layout_os
in
  print ("AUDIT_OK" ^
         (if size audit_nonce > 0 then " nonce=" ^ audit_nonce else "") ^
         " aconv=exact target=" ^ target_mode ^
         " spec=" ^ spec_thy_name ^
         " wcet=" ^ Int.toString wcet_ticks_int ^
         " frame_bytes=" ^ frame_bytes_str ^
         " closure_nodes=" ^ Int.toString (length closure) ^
         " project_theories=" ^ Int.toString (length project_thys) ^
         " axioms=4 code_bytes=" ^ Int.toString (Word8Vector.length code_vec) ^
         " data_bytes=" ^ Int.toString (Word8Vector.length data_vec) ^
         " veneers_bytes=" ^ Int.toString (Word8Vector.length veneers_vec) ^
         " shim_bytes=" ^ Int.toString (Word8Vector.length shim_vec) ^ "\n")
end;
val _ = OS.Process.exit OS.Process.success;
