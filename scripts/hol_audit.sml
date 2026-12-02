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
val audit_compiler    =
  case OS.Process.getEnv "HOL2PAN_AUDIT_COMPILER" of
    SOME "1" => true
  | _ => false;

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
) ([spec_thy_name, "panFrameSpec", "panFrameRunner", "panShimSpec",
    "panCompileCv", "panCompileLift"] @
   (if is_baremetal then ["panBaremetalSpec"] else []) @
   (if audit_compiler then ["hol2panV2Core", "hol2panArena"] else []) @
   ["hol2panCore", "hol2panLoop",
    "ast", "panLang", "panSem", "pan_globals", "pan_to_wordProof", "pan_to_targetProof",
    "backend", "arm8_config", "data_to_word",
    "targetSem", "ffi", "relation",
    "arm8", "arm8_step", "arm8_target", "misc", "words", "alignment",
    "list", "finite_map", "mlstring", "option", "integer", "pred_set", "combin", "cv", "cv_type"]);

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

fun verify_pinned_def thy def_name expected_tm =
  let
    val th = DB.fetch thy def_name
      handle _ => die ("PINNED_DEF_MISSING (" ^ thy ^ "." ^ def_name ^ ")")
    val _ = check_tag (thy ^ "." ^ def_name) th
  in
    if Term.aconv (Thm.concl th) expected_tm then ()
    else die ("PINNED_DEF_MISMATCH (" ^ thy ^ "." ^ def_name ^ ")")
  end;

(* 1b. Pre-load kernel Term.aconv verification of the COMPLETE shared boundary
   definition set (closes backdated .dat spoofing on all pinned TCB theories). *)
val _ = (
  (* hol2panCore *)
  verify_pinned_def "hol2panCore" "w64_v_def"
    ``∀w:word64. hol2panCore$w64_v w = panSem$Val (panSem$Word w)``;
  verify_pinned_def "hol2panCore" "w8_v_def"
    ``∀b:word8. hol2panCore$w8_v b = panSem$Val (panSem$Word (words$w2w b : word64))``;
  verify_pinned_def "hol2panCore" "bool_v_def"
    ``∀b:bool. hol2panCore$bool_v b = panSem$Val (panSem$Word (if b then 1w else 0w))``;
  verify_pinned_def "hol2panCore" "pair_v_def"
    ``∀(fa:'a -> 64 panSem$v) (fb:'b -> 64 panSem$v) x y.
        hol2panCore$pair_v fa fb (x, y) = panSem$RStruct [fa x; fb y]``;
  verify_pinned_def "hol2panCore" "same_non_locals_def"
    ``∀(s1:(64,'ffi) panSem$state) (s2:(64,'ffi) panSem$state).
        hol2panCore$same_non_locals s1 s2 ⇔
          s1.globals = s2.globals ∧ s1.structs = s2.structs ∧
          s1.code = s2.code ∧ s1.eshapes = s2.eshapes ∧
          s1.memory = s2.memory ∧ s1.memaddrs = s2.memaddrs ∧
          s1.sh_memaddrs = s2.sh_memaddrs ∧ s1.be = s2.be ∧
          s1.ffi = s2.ffi ∧ s1.base_addr = s2.base_addr ∧
          s1.top_addr = s2.top_addr``;
  (* hol2panLoop *)
  verify_pinned_def "hol2panLoop" "w64_to_le8_def"
    ``∀w:word64. hol2panLoop$w64_to_le8 w =
        [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w;
         (39 >< 32) w; (47 >< 40) w; (55 >< 48) w; (63 >< 56) w]``;
  verify_pinned_def "hol2panLoop" "le8_to_w64_def"
    ``∀(b0:word8) (b1:word8) (b2:word8) (b3:word8) (b4:word8) (b5:word8) (b6:word8) (b7:word8).
        hol2panLoop$le8_to_w64 b0 b1 b2 b3 b4 b5 b6 b7 =
          (words$w2w b0 : word64) ‖ ((words$w2w b1 : word64) ≪ 8) ‖
          ((words$w2w b2 : word64) ≪ 16) ‖ ((words$w2w b3 : word64) ≪ 24) ‖
          ((words$w2w b4 : word64) ≪ 32) ‖ ((words$w2w b5 : word64) ≪ 40) ‖
          ((words$w2w b6 : word64) ≪ 48) ‖ ((words$w2w b7 : word64) ≪ 56)``;
  (* hol2panV2Core & hol2panArena (pinned only when HOL2PAN_AUDIT_COMPILER=1) *)
  if audit_compiler then (
    verify_pinned_def "hol2panV2Core" "w16_v_def"
      (Parse.Term [QUOTE "∀w:word16. hol2panV2Core$w16_v w = panSem$Val (panSem$Word (words$w2w w : word64))"]);
    verify_pinned_def "hol2panV2Core" "w32_v_def"
      (Parse.Term [QUOTE "∀w:word32. hol2panV2Core$w32_v w = panSem$Val (panSem$Word (words$w2w w : word64))"]);
    verify_pinned_def "hol2panArena" "arena_status_v_def"
      (Parse.Term [QUOTE "hol2panArena$arena_status_v hol2panArena$ArenaOk = hol2panCore$w64_v 0w ∧ hol2panArena$arena_status_v hol2panArena$ArenaDuplicate = hol2panCore$w64_v 1w ∧ hol2panArena$arena_status_v hol2panArena$CapacityFull = hol2panCore$w64_v 2w"])
  ) else ();
  (* panFrameSpec *)
  verify_pinned_def "panFrameSpec" "frame16_encode_def"
    ``∀(w0:word64) (w1:word64).
        panFrameSpec$frame16_encode (w0, w1) = hol2panLoop$w64_to_le8 w0 ++ hol2panLoop$w64_to_le8 w1``;
  verify_pinned_def "panFrameSpec" "frame16_decode_def"
    ``∀bs:word8 list.
        panFrameSpec$frame16_decode bs =
          (hol2panLoop$le8_to_w64 (list$EL 0 bs) (list$EL 1 bs) (list$EL 2 bs) (list$EL 3 bs)
                                  (list$EL 4 bs) (list$EL 5 bs) (list$EL 6 bs) (list$EL 7 bs),
           hol2panLoop$le8_to_w64 (list$EL 8 bs) (list$EL 9 bs) (list$EL 10 bs) (list$EL 11 bs)
                                  (list$EL 12 bs) (list$EL 13 bs) (list$EL 14 bs) (list$EL 15 bs))``;
  verify_pinned_def "panFrameSpec" "pan_frame64_encode_def"
    ``∀f:panFrameSpec$pan_frame64.
        panFrameSpec$pan_frame64_encode f =
          hol2panLoop$w64_to_le8 f.w0 ++ hol2panLoop$w64_to_le8 f.w1 ++
          hol2panLoop$w64_to_le8 f.w2 ++ hol2panLoop$w64_to_le8 f.w3 ++
          hol2panLoop$w64_to_le8 f.w4 ++ hol2panLoop$w64_to_le8 f.w5 ++
          hol2panLoop$w64_to_le8 f.w6 ++ hol2panLoop$w64_to_le8 f.w7``;
  verify_pinned_def "panFrameSpec" "pan_frame64_decode_def"
    ``∀bs:word8 list.
        panFrameSpec$pan_frame64_decode bs =
          <| w0 := hol2panLoop$le8_to_w64 (list$EL 0 bs) (list$EL 1 bs) (list$EL 2 bs) (list$EL 3 bs)
                                          (list$EL 4 bs) (list$EL 5 bs) (list$EL 6 bs) (list$EL 7 bs);
             w1 := hol2panLoop$le8_to_w64 (list$EL 8 bs) (list$EL 9 bs) (list$EL 10 bs) (list$EL 11 bs)
                                          (list$EL 12 bs) (list$EL 13 bs) (list$EL 14 bs) (list$EL 15 bs);
             w2 := hol2panLoop$le8_to_w64 (list$EL 16 bs) (list$EL 17 bs) (list$EL 18 bs) (list$EL 19 bs)
                                          (list$EL 20 bs) (list$EL 21 bs) (list$EL 22 bs) (list$EL 23 bs);
             w3 := hol2panLoop$le8_to_w64 (list$EL 24 bs) (list$EL 25 bs) (list$EL 26 bs) (list$EL 27 bs)
                                          (list$EL 28 bs) (list$EL 29 bs) (list$EL 30 bs) (list$EL 31 bs);
             w4 := hol2panLoop$le8_to_w64 (list$EL 32 bs) (list$EL 33 bs) (list$EL 34 bs) (list$EL 35 bs)
                                          (list$EL 36 bs) (list$EL 37 bs) (list$EL 38 bs) (list$EL 39 bs);
             w5 := hol2panLoop$le8_to_w64 (list$EL 40 bs) (list$EL 41 bs) (list$EL 42 bs) (list$EL 43 bs)
                                          (list$EL 44 bs) (list$EL 45 bs) (list$EL 46 bs) (list$EL 47 bs);
             w6 := hol2panLoop$le8_to_w64 (list$EL 48 bs) (list$EL 49 bs) (list$EL 50 bs) (list$EL 51 bs)
                                          (list$EL 52 bs) (list$EL 53 bs) (list$EL 54 bs) (list$EL 55 bs);
             w7 := hol2panLoop$le8_to_w64 (list$EL 56 bs) (list$EL 57 bs) (list$EL 58 bs) (list$EL 59 bs)
                                          (list$EL 60 bs) (list$EL 61 bs) (list$EL 62 bs) (list$EL 63 bs) |>``;
  verify_pinned_def "panFrameSpec" "chunks_n_def"
    ``∀(n:num) (bs:word8 list).
        panFrameSpec$chunks_n n bs =
          if n = 0 ∨ list$LENGTH bs < n then []
          else list$TAKE n bs :: panFrameSpec$chunks_n n (list$DROP n bs)``;
  verify_pinned_def "panFrameSpec" "chunks16_def"
    ``∀bs:word8 list. panFrameSpec$chunks16 bs = panFrameSpec$chunks_n 16 bs``;
  verify_pinned_def "panFrameSpec" "chunks64_def"
    ``∀bs:word8 list. panFrameSpec$chunks64 bs = panFrameSpec$chunks_n 64 bs``;
  verify_pinned_def "panFrameSpec" "frame_run_def"
    ``(∀(dec:word8 list -> 'req) (enc:'resp -> word8 list) (stepf:'st -> 'req -> 'st # 'resp) (st:'st).
         panFrameSpec$frame_run dec enc stepf st [] = (st, [])) ∧
      (∀(dec:word8 list -> 'req) (enc:'resp -> word8 list) (stepf:'st -> 'req -> 'st # 'resp) (st:'st) f fs.
         panFrameSpec$frame_run dec enc stepf st (f::fs) =
           let (st', resp) = stepf st (dec f) in
           let (st_f, outs) = panFrameSpec$frame_run dec enc stepf st' fs in
             (st_f, enc resp :: outs))``;
  verify_pinned_def "panFrameSpec" "frame16_run_def"
    ``∀(stepf:'a -> word64 # word64 -> 'a # (word64 # word64)) (st:'a) fs.
        panFrameSpec$frame16_run stepf st fs =
          panFrameSpec$frame_run panFrameSpec$frame16_decode panFrameSpec$frame16_encode stepf st fs``;
  verify_pinned_def "panFrameSpec" "frame64_run_def"
    ``∀(stepf:'a -> panFrameSpec$pan_frame64 -> 'a # panFrameSpec$pan_frame64) (st:'a) fs.
        panFrameSpec$frame64_run stepf st fs =
          panFrameSpec$frame_run panFrameSpec$pan_frame64_decode panFrameSpec$pan_frame64_encode stepf st fs``;
  verify_pinned_def "panFrameSpec" "frame_ffi_oracle_def"
    ``∀(n:num) (recv_nm:mlstring$mlstring) (send_nm:mlstring$mlstring)
       (name:ffi$ffiname) (io:panFrameSpec$frame_io) (conf:word8 list) (bytes:word8 list).
        panFrameSpec$frame_ffi_oracle n recv_nm send_nm name io conf bytes =
          if name = ffi$ExtCall recv_nm then
            if list$LENGTH bytes < n + 1 then ffi$Oracle_return io bytes
            else
              case io.inputs of
                [] => ffi$Oracle_return io (1w :: list$DROP 1 bytes)
              | f::fs =>
                  if list$LENGTH f = n then
                    ffi$Oracle_return (io with inputs := fs) (0w :: f ++ list$DROP (n + 1) bytes)
                  else
                    ffi$Oracle_return (io with inputs := fs) (1w :: list$DROP 1 bytes)
          else if name = ffi$ExtCall send_nm then
            if list$LENGTH bytes < n + 1 then ffi$Oracle_return io bytes
            else
              let frame = list$TAKE n (list$DROP 1 bytes) in
              case io.write_limit of
                NONE =>
                  ffi$Oracle_return (io with outputs := io.outputs ++ [frame]) (0w :: list$DROP 1 bytes)
              | SOME 0 =>
                  ffi$Oracle_return (io with outputs := io.outputs ++ [frame]) (1w :: list$DROP 1 bytes)
              | SOME (SUC k) =>
                  ffi$Oracle_return (io with <| outputs := io.outputs ++ [frame]; write_limit := SOME k |>)
                    (0w :: list$DROP 1 bytes)
          else ffi$Oracle_final ffi$FFI_failed``;
  verify_pinned_def "panFrameSpec" "frame16_ffi_def"
    ``∀io:panFrameSpec$frame_io.
        panFrameSpec$frame16_ffi io =
          ffi$initial_ffi_state (panFrameSpec$frame_ffi_oracle 16 «recv16» «send16») io``;
  verify_pinned_def "panFrameSpec" "frame64_ffi_def"
    ``∀io:panFrameSpec$frame_io.
        panFrameSpec$frame64_ffi io =
          ffi$initial_ffi_state (panFrameSpec$frame_ffi_oracle 64 «recv64» «send64») io``;
  (* panFrameRunner: canonical «main» and byte-codec definitions *)
  verify_pinned_def "panFrameRunner" "pan_load_le64_exp_def"
    ``∀off:num.
        panFrameRunner$pan_load_le64_exp off =
          panLang$Op asm$Or [
            panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&off)]);
            panLang$Op asm$Or [
              panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 1))])) (panLang$Const 8);
              panLang$Op asm$Or [
                panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 2))])) (panLang$Const 16);
                panLang$Op asm$Or [
                  panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 3))])) (panLang$Const 24);
                  panLang$Op asm$Or [
                    panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 4))])) (panLang$Const 32);
                    panLang$Op asm$Or [
                      panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 5))])) (panLang$Const 40);
                      panLang$Op asm$Or [
                        panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 6))])) (panLang$Const 48);
                        panLang$Shift ast$Lsl (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 7))])) (panLang$Const 56)
                      ]]]]]]]``;
  verify_pinned_def "panFrameRunner" "pan_store_le64_prog_def"
    ``∀(off:num) (vnm:panLang$varname).
        panFrameRunner$pan_store_le64_prog off vnm =
          panLang$nested_seq [
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&off)])       (panLang$Var panLang$Local vnm);
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 1))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 8));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 2))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 16));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 3))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 24));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 4))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 32));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 5))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 40));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 6))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 48));
            panLang$StoreByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const (&(off + 7))]) (panLang$Shift ast$Lsr (panLang$Var panLang$Local vnm) (panLang$Const 56))
          ]``;
  verify_pinned_def "panFrameRunner" "pan_frame16_main_decl_def"
    ``∀step_nm:panLang$funname.
        panFrameRunner$pan_frame16_main_decl step_nm =
          panLang$Function <|
            name   := «main»;
            inline := F;
            export := F;
            params := [];
            body   := panFrameRunner$pan_frame16_body step_nm;
            return := panLang$One
          |>``;
  verify_pinned_def "panFrameRunner" "pan_frame64_main_decl_def"
    ``∀(step_nm:panLang$funname) (sh_st:panLang$shape) (init_exp:panLang$exp).
        panFrameRunner$pan_frame64_main_decl step_nm sh_st init_exp =
          panLang$Function <|
            name   := «main»;
            inline := F;
            export := F;
            params := [];
            body   := panFrameRunner$pan_frame64_body step_nm sh_st init_exp;
            return := panLang$One
          |>``;
  verify_pinned_def "panFrameRunner" "pan_frame16_body_def"
    ``∀step_nm:panLang$funname.
        panFrameRunner$pan_frame16_body step_nm =
          panLang$Dec «_res» (panLang$Comb [panLang$One; panLang$One]) (panLang$RStruct [panLang$Const 0; panLang$Const 0])
           (panLang$Dec «_w0» panLang$One (panLang$Const 0)
            (panLang$Dec «_w1» panLang$One (panLang$Const 0)
             (panLang$Seq
               (panLang$While (panLang$Const 1)
                 (panLang$nested_seq [
                   panLang$ExtCall «recv16» panLang$BaseAddr (panLang$Const 0) (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64]) (panLang$Const 17);
                   panLang$If (panLang$Cmp asm$NotEqual (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64])) (panLang$Const 0))
                     panLang$Break
                     (panLang$nested_seq [
                       panLang$Assign panLang$Local «_w0» (panFrameRunner$pan_load_le64_exp 65);
                       panLang$Assign panLang$Local «_w1» (panFrameRunner$pan_load_le64_exp 73);
                       panLang$Call (SOME (SOME (panLang$Local, «_res»), NONE)) step_nm
                         [panLang$Var panLang$Local «_w0»; panLang$Var panLang$Local «_w1»];
                       panLang$Assign panLang$Local «_w0» (panLang$RField 0 (panLang$Var panLang$Local «_res»));
                       panLang$Assign panLang$Local «_w1» (panLang$RField 1 (panLang$Var panLang$Local «_res»));
                       panFrameRunner$pan_store_le64_prog 65 «_w0»;
                       panFrameRunner$pan_store_le64_prog 73 «_w1»;
                       panLang$ExtCall «send16» panLang$BaseAddr (panLang$Const 0) (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64]) (panLang$Const 17);
                       panLang$If (panLang$Cmp asm$NotEqual (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64])) (panLang$Const 0))
                         panLang$Break
                         panLang$Skip
                     ])
                 ]))
               (panLang$Return (panLang$Const 0)))))``;
  verify_pinned_def "panFrameRunner" "pan_frame64_body_def"
    ``∀(step_nm:panLang$funname) (sh_st:panLang$shape) (init_exp:panLang$exp).
        panFrameRunner$pan_frame64_body step_nm sh_st init_exp =
          panLang$Dec «_st» sh_st init_exp
           (panLang$Dec «_res» (panLang$Comb [sh_st; panLang$Comb [panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One]])
             (panLang$RStruct [panLang$shape_val sh_st; panLang$shape_val (panLang$Comb [panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One; panLang$One])])
            (panLang$Dec «_w0» panLang$One (panLang$Const 0)
             (panLang$Dec «_w1» panLang$One (panLang$Const 0)
              (panLang$Dec «_w2» panLang$One (panLang$Const 0)
               (panLang$Dec «_w3» panLang$One (panLang$Const 0)
                (panLang$Dec «_w4» panLang$One (panLang$Const 0)
                 (panLang$Dec «_w5» panLang$One (panLang$Const 0)
                  (panLang$Dec «_w6» panLang$One (panLang$Const 0)
                   (panLang$Dec «_w7» panLang$One (panLang$Const 0)
                    (panLang$Seq
                      (panLang$While (panLang$Const 1)
                        (panLang$nested_seq [
                          panLang$ExtCall «recv64» panLang$BaseAddr (panLang$Const 0) (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64]) (panLang$Const 65);
                          panLang$If (panLang$Cmp asm$NotEqual (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64])) (panLang$Const 0))
                            panLang$Break
                            (panLang$nested_seq [
                              panLang$Assign panLang$Local «_w0» (panFrameRunner$pan_load_le64_exp 65);
                              panLang$Assign panLang$Local «_w1» (panFrameRunner$pan_load_le64_exp 73);
                              panLang$Assign panLang$Local «_w2» (panFrameRunner$pan_load_le64_exp 81);
                              panLang$Assign panLang$Local «_w3» (panFrameRunner$pan_load_le64_exp 89);
                              panLang$Assign panLang$Local «_w4» (panFrameRunner$pan_load_le64_exp 97);
                              panLang$Assign panLang$Local «_w5» (panFrameRunner$pan_load_le64_exp 105);
                              panLang$Assign panLang$Local «_w6» (panFrameRunner$pan_load_le64_exp 113);
                              panLang$Assign panLang$Local «_w7» (panFrameRunner$pan_load_le64_exp 121);
                              panLang$Call (SOME (SOME (panLang$Local, «_res»), NONE)) step_nm
                                [panLang$Var panLang$Local «_st»;
                                 panLang$RStruct [panLang$Var panLang$Local «_w0»; panLang$Var panLang$Local «_w1»; panLang$Var panLang$Local «_w2»; panLang$Var panLang$Local «_w3»;
                                                  panLang$Var panLang$Local «_w4»; panLang$Var panLang$Local «_w5»; panLang$Var panLang$Local «_w6»; panLang$Var panLang$Local «_w7»]];
                              panLang$Assign panLang$Local «_st» (panLang$RField 0 (panLang$Var panLang$Local «_res»));
                              panLang$Assign panLang$Local «_w0» (panLang$RField 0 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w1» (panLang$RField 1 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w2» (panLang$RField 2 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w3» (panLang$RField 3 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w4» (panLang$RField 4 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w5» (panLang$RField 5 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w6» (panLang$RField 6 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panLang$Assign panLang$Local «_w7» (panLang$RField 7 (panLang$RField 1 (panLang$Var panLang$Local «_res»)));
                              panFrameRunner$pan_store_le64_prog 65 «_w0»;
                              panFrameRunner$pan_store_le64_prog 73 «_w1»;
                              panFrameRunner$pan_store_le64_prog 81 «_w2»;
                              panFrameRunner$pan_store_le64_prog 89 «_w3»;
                              panFrameRunner$pan_store_le64_prog 97 «_w4»;
                              panFrameRunner$pan_store_le64_prog 105 «_w5»;
                              panFrameRunner$pan_store_le64_prog 113 «_w6»;
                              panFrameRunner$pan_store_le64_prog 121 «_w7»;
                              panLang$ExtCall «send64» panLang$BaseAddr (panLang$Const 0) (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64]) (panLang$Const 65);
                              panLang$If (panLang$Cmp asm$NotEqual (panLang$LoadByte (panLang$Op asm$Add [panLang$BaseAddr; panLang$Const 64])) (panLang$Const 0))
                                panLang$Break
                                panLang$Skip
                            ])
                        ]))
                      (panLang$Return (panLang$Const 0))))))))))))``;
  (* panCompileCv & panCompileLift *)
  verify_pinned_def "panCompileCv" "pan_arm8_config_def"
    ``panCompileCv$pan_arm8_config =
        arm8_config$arm8_backend_config with data_conf updated_by (λd. d with gc_kind := data_to_word$None)``;
  verify_pinned_def "panCompileLift" "pan_compiled_slot_ok_def"
    ``∀(sn:mlstring$mlstring) (rn:mlstring$mlstring) pan_code code data info smax oracle
       (mc0:('a, 'b, 'c) targetSem$machine_config).
        panCompileLift$pan_compiled_slot_ok sn rn pan_code code data info smax oracle mc0 ⇔
          mc0.target.config = arm8_target$arm8_config ∧
          pan_to_targetProof$compile_prog_max (backend$set_oracle panCompileCv$pan_arm8_config oracle) mc0 pan_code =
            (SOME (code, data, info), SOME smax) ∧
          smax < 32000 ∧
          pan_to_targetProof$pancake_good_code pan_code ∧
          pan_to_wordProof$distinct_params (panLang$functions pan_code) ∧
          list$ALL_DISTINCT (list$MAP pair$FST (panLang$functions pan_code)) ∧
          panLang$size_of_eids pan_code < words$dimword (:64) ∧
          pan_globals$dec_shapes pan_code = [] ∧
          panSem$decs_stcnames [] pan_code = SOME [] ∧
          info.lab_conf.shmem_extra = [] ∧
          backend$ffinames_to_string_list (misc$the [] info.lab_conf.ffi_names) = [sn; rn]``;
  (* panShimSpec: complete layout, veneers, shim words, erasure, and syscall contracts *)
  verify_pinned_def "panShimSpec" "PAN_VENEERS_BASE_def"    ``panShimSpec$PAN_VENEERS_BASE = 0x00400000w``;
  verify_pinned_def "panShimSpec" "PAN_FFIRECV_VENEER_def"  ``panShimSpec$PAN_FFIRECV_VENEER = 0x00400070w``;
  verify_pinned_def "panShimSpec" "PAN_FFISEND_VENEER_def"  ``panShimSpec$PAN_FFISEND_VENEER = 0x00400080w``;
  verify_pinned_def "panShimSpec" "PAN_INSTALL_VENEER_def"  ``panShimSpec$PAN_INSTALL_VENEER = 0x00400090w``;
  verify_pinned_def "panShimSpec" "PAN_EXIT_VENEER_def"     ``panShimSpec$PAN_EXIT_VENEER = 0x004000A0w``;
  verify_pinned_def "panShimSpec" "PAN_CAKE_MAIN_def"       ``panShimSpec$PAN_CAKE_MAIN = 0x004000B0w``;
  verify_pinned_def "panShimSpec" "PAN_SLOT_END_def"        ``panShimSpec$PAN_SLOT_END = 0x00410000w``;
  verify_pinned_def "panShimSpec" "PAN_MAX_CODE_BYTES_def"  ``panShimSpec$PAN_MAX_CODE_BYTES = 16384``;
  verify_pinned_def "panShimSpec" "PAN_SHIM_BASE_def"       ``panShimSpec$PAN_SHIM_BASE = 0x00420000w``;
  verify_pinned_def "panShimSpec" "PAN_SHIM_END_def"        ``panShimSpec$PAN_SHIM_END = 0x004201B8w``;
  verify_pinned_def "panShimSpec" "PAN_CML_HEAP_def"        ``panShimSpec$PAN_CML_HEAP = 0x00430000w``;
  verify_pinned_def "panShimSpec" "PAN_CML_STACK_def"       ``panShimSpec$PAN_CML_STACK = 0x00430008w``;
  verify_pinned_def "panShimSpec" "PAN_CML_STACKEND_def"    ``panShimSpec$PAN_CML_STACKEND = 0x00430010w``;
  verify_pinned_def "panShimSpec" "PAN_CAKE_BITMAPS_def"    ``panShimSpec$PAN_CAKE_BITMAPS = 0x00430018w``;
  verify_pinned_def "panShimSpec" "PAN_DATA_SLOT_END_def"   ``panShimSpec$PAN_DATA_SLOT_END = 0x00440000w``;
  verify_pinned_def "panShimSpec" "PAN_MAX_BITMAP_WORDS_def" ``panShimSpec$PAN_MAX_BITMAP_WORDS = 8189``;
  verify_pinned_def "panShimSpec" "PAN_RX_TMP_def"          ``panShimSpec$PAN_RX_TMP = 0x00440000w``;
  verify_pinned_def "panShimSpec" "PAN_HEAP_def"            ``panShimSpec$PAN_HEAP = 0x00450000w``;
  verify_pinned_def "panShimSpec" "PAN_STACK_def"           ``panShimSpec$PAN_STACK = 0x00490000w``;
  verify_pinned_def "panShimSpec" "PAN_STACKEND_def"        ``panShimSpec$PAN_STACKEND = 0x004D0000w``;
  verify_pinned_def "panShimSpec" "align_up_64k_def"
    ``∀a:word64. panShimSpec$align_up_64k a = (a + 0xFFFFw) && 0xFFFFFFFFFFFF0000w``;
  verify_pinned_def "panShimSpec" "slot_cb_begin_def"
    ``∀code_len:num. panShimSpec$slot_cb_begin code_len = panShimSpec$PAN_CAKE_MAIN + words$n2w code_len``;
  verify_pinned_def "panShimSpec" "slot_cb_end_def"
    ``∀code_len:num. panShimSpec$slot_cb_end code_len = panShimSpec$align_up_64k (panShimSpec$slot_cb_begin code_len)``;
  verify_pinned_def "panShimSpec" "slot_cbspace_def"
    ``∀code_len:num. panShimSpec$slot_cbspace code_len = words$w2n (panShimSpec$slot_cb_end code_len - panShimSpec$slot_cb_begin code_len)``;
  verify_pinned_def "panShimSpec" "slot_bm_buf_end_def"
    ``∀data_len:num. panShimSpec$slot_bm_buf_end data_len = panShimSpec$PAN_CAKE_BITMAPS + words$n2w (8 * data_len)``;
  verify_pinned_def "panShimSpec" "arm8_enc_adrp_x2_def"
    ``∀(pc:word64) (tgt:word64).
        panShimSpec$arm8_enc_adrp_x2 pc tgt =
          let delta : word64 = ((tgt && 0xFFFFFFFFFFFFF000w) - (pc && 0xFFFFFFFFFFFFF000w)) ≫ 12 in
          let immlo : word32 = words$w2w ((1 >< 0) delta : 2 word) in
          let immhi : word32 = words$w2w ((20 >< 2) delta : 19 word) in
            0x90000002w ‖ (immlo ≪ 29) ‖ (immhi ≪ 5)``;
  verify_pinned_def "panShimSpec" "arm8_enc_add_x2_def"
    ``∀tgt:word64.
        panShimSpec$arm8_enc_add_x2 tgt =
          let imm12 : word32 = words$w2w ((11 >< 0) tgt : 12 word) in
            0x91000042w ‖ (imm12 ≪ 10)``;
  verify_pinned_def "panShimSpec" "pan_slot_veneers_def"
    ``∀(cb_begin:word64) (cb_end:word64) (bm_buf_end:word64).
        panShimSpec$pan_slot_veneers cb_begin cb_end bm_buf_end = [
          0x90000000w; 0x9102C000w; 0x90000181w; 0x91000021w;
          0xF9400021w; 0x90000182w; 0x91006042w; 0xF9000022w;
          panShimSpec$arm8_enc_adrp_x2 0x00400020w bm_buf_end;
          panShimSpec$arm8_enc_add_x2 bm_buf_end;
          0xF9000422w;
          panShimSpec$arm8_enc_adrp_x2 0x0040002Cw bm_buf_end;
          panShimSpec$arm8_enc_add_x2 bm_buf_end;
          0xF9000822w;
          panShimSpec$arm8_enc_adrp_x2 0x00400038w cb_begin;
          panShimSpec$arm8_enc_add_x2 cb_begin;
          0xF9000C22w;
          panShimSpec$arm8_enc_adrp_x2 0x00400044w cb_end;
          panShimSpec$arm8_enc_add_x2 cb_end;
          0xF9001022w;
          0x90000182w; 0x91002042w; 0xF9400042w; 0x90000183w;
          0x91004063w; 0xF9400063w; 0x14000012w; 0xD503201Fw;
          0x14007FF4w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
          0x14008010w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
          0x14008028w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
          0x1400801Fw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw
        ]``;
  verify_pinned_def "panShimSpec" "pan_shim16_words_def"
    ``panShimSpec$pan_shim16_words = [
        0x90000180w; 0x91000000w; 0x90000081w; 0x91000021w;
        0xF9000020w; 0x90000380w; 0x91000000w; 0x90000081w;
        0x91002021w; 0xF9000020w; 0x90000580w; 0x91000000w;
        0x90000081w; 0x91004021w; 0xF9000020w; 0x17FF7FF1w;
        0xF100447Fw; 0x540003C3w; 0xAA0203E9w; 0x9000010Aw;
        0x9100014Aw; 0xD280020Bw; 0xB40001ABw; 0xD2800000w;
        0xAA0A03E1w; 0xAA0B03E2w; 0xD28007E8w; 0xD4000001w;
        0xB100101Fw; 0x54FFFF20w; 0xF100001Fw; 0x540001CDw;
        0x8B00014Aw; 0xCB00016Bw; 0x17FFFFF4w; 0x9000010Cw;
        0x9100018Cw; 0xD280000Bw; 0x386B698Aw; 0x9100056Bw;
        0x382B692Aw; 0xF100417Fw; 0x54FFFF83w; 0x3900013Fw;
        0xD65F03C0w; 0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
        0xF100447Fw; 0x540002A3w; 0xAA0203E9w; 0x9100044Aw;
        0xD280020Bw; 0xB40001ABw; 0xD2800020w; 0xAA0A03E1w;
        0xAA0B03E2w; 0xD2800808w; 0xD4000001w; 0xB100101Fw;
        0x54FFFF20w; 0xF100001Fw; 0x540000CDw; 0x8B00014Aw;
        0xCB00016Bw; 0x17FFFFF4w; 0x3900013Fw; 0xD65F03C0w;
        0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
        0xB4000040w; 0xD2800020w; 0xD2800BC8w; 0xD4000001w;
        0x14000000w;
        0xB4000401w; 0xD2A0080Cw; 0xD2A0084Dw; 0xCB000049w;
        0xEB01013Fw; 0x540001E3w; 0xD2800009w; 0x3869680Aw;
        0x8B09004Bw; 0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w;
        0xCB0D016Ew; 0xF10801DFw; 0x54000043w; 0x3900016Aw;
        0x91000529w; 0xEB01013Fw; 0x54FFFEA3w; 0x1400000Dw;
        0xAA0103E9w; 0xD1000529w; 0x3869680Aw; 0x8B09004Bw;
        0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w; 0xCB0D016Ew;
        0xF10801DFw; 0x54000043w; 0x3900016Aw; 0xB5FFFEC9w;
        0xAA0203E0w; 0xD65F03C0w
      ]``;
  verify_pinned_def "panShimSpec" "pan_shim64_words_def"
    ``panShimSpec$pan_shim64_words = [
        0x90000180w; 0x91000000w; 0x90000081w; 0x91000021w;
        0xF9000020w; 0x90000380w; 0x91000000w; 0x90000081w;
        0x91002021w; 0xF9000020w; 0x90000580w; 0x91000000w;
        0x90000081w; 0x91004021w; 0xF9000020w; 0x17FF7FF1w;
        0xF101047Fw; 0x540003C3w; 0xAA0203E9w; 0x9000010Aw;
        0x9100014Aw; 0xD280080Bw; 0xB40001ABw; 0xD2800000w;
        0xAA0A03E1w; 0xAA0B03E2w; 0xD28007E8w; 0xD4000001w;
        0xB100101Fw; 0x54FFFF20w; 0xF100001Fw; 0x540001CDw;
        0x8B00014Aw; 0xCB00016Bw; 0x17FFFFF4w; 0x9000010Cw;
        0x9100018Cw; 0xD280000Bw; 0x386B698Aw; 0x9100056Bw;
        0x382B692Aw; 0xF101017Fw; 0x54FFFF83w; 0x3900013Fw;
        0xD65F03C0w; 0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
        0xF101047Fw; 0x540002A3w; 0xAA0203E9w; 0x9100044Aw;
        0xD280080Bw; 0xB40001ABw; 0xD2800020w; 0xAA0A03E1w;
        0xAA0B03E2w; 0xD2800808w; 0xD4000001w; 0xB100101Fw;
        0x54FFFF20w; 0xF100001Fw; 0x540000CDw; 0x8B00014Aw;
        0xCB00016Bw; 0x17FFFFF4w; 0x3900013Fw; 0xD65F03C0w;
        0x5280002Cw; 0x3900012Cw; 0xD65F03C0w;
        0xB4000040w; 0xD2800020w; 0xD2800BC8w; 0xD4000001w;
        0x14000000w;
        0xB4000401w; 0xD2A0080Cw; 0xD2A0084Dw; 0xCB000049w;
        0xEB01013Fw; 0x540001E3w; 0xD2800009w; 0x3869680Aw;
        0x8B09004Bw; 0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w;
        0xCB0D016Ew; 0xF10801DFw; 0x54000043w; 0x3900016Aw;
        0x91000529w; 0xEB01013Fw; 0x54FFFEA3w; 0x1400000Dw;
        0xAA0103E9w; 0xD1000529w; 0x3869680Aw; 0x8B09004Bw;
        0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w; 0xCB0D016Ew;
        0xF10801DFw; 0x54000043w; 0x3900016Aw; 0xB5FFFEC9w;
        0xAA0203E0w; 0xD65F03C0w
      ]``;
  verify_pinned_def "panShimSpec" "words32_in_mem_def"
    ``(∀(base:word64) (mem:word64 -> word8). panShimSpec$words32_in_mem base ([]:'a word list) mem ⇔ T) ∧
      (∀(base:word64) (w:'a word) ws (mem:word64 -> word8).
         panShimSpec$words32_in_mem base (w::ws) mem ⇔
           mem base = (7 >< 0) w ∧
           mem (base + 1w) = (15 >< 8) w ∧
           mem (base + 2w) = (23 >< 16) w ∧
           mem (base + 3w) = (31 >< 24) w ∧
           panShimSpec$words32_in_mem (base + 4w) ws mem)``;
  verify_pinned_def "panShimSpec" "shim_loaded_slot_def"
    ``∀(shim_ws:word32 list) (cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) (mem:word64 -> word8).
        panShimSpec$shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end mem ⇔
          panShimSpec$words32_in_mem panShimSpec$PAN_VENEERS_BASE (panShimSpec$pan_slot_veneers cb_begin cb_end bm_buf_end) mem ∧
          panShimSpec$words32_in_mem panShimSpec$PAN_SHIM_BASE shim_ws mem``;
  verify_pinned_def "panShimSpec" "pan_code_region_slot_def"
    ``∀cb_end:word64. panShimSpec$pan_code_region_slot cb_end = { a | panShimSpec$PAN_CAKE_MAIN ≤₊ a ∧ a <₊ cb_end }``;
  verify_pinned_def "panShimSpec" "pan_bitmaps_region_slot_def"
    ``∀bm_buf_end:word64. panShimSpec$pan_bitmaps_region_slot bm_buf_end = { a | panShimSpec$PAN_CAKE_BITMAPS ≤₊ a ∧ a <₊ bm_buf_end }``;
  verify_pinned_def "panShimSpec" "pan_heap_stack_region_def"
    ``panShimSpec$pan_heap_stack_region = { a | panShimSpec$PAN_HEAP ≤₊ a ∧ a <₊ panShimSpec$PAN_STACKEND }``;
  verify_pinned_def "panShimSpec" "pan_prog_addresses_slot_def"
    ``∀(cb_end:word64) (bm_buf_end:word64).
        panShimSpec$pan_prog_addresses_slot cb_end bm_buf_end =
          panShimSpec$pan_code_region_slot cb_end ∪
          panShimSpec$pan_bitmaps_region_slot bm_buf_end ∪
          panShimSpec$pan_heap_stack_region``;
  verify_pinned_def "panShimSpec" "erase_def"
    ``∀s:arm8$arm8_state.
        panShimSpec$erase s =
          s with <| TCR_EL1 := s.TCR_EL1 with <| TBI0 := F; TBI1 := F |>;
                    SCTLR_EL1 := s.SCTLR_EL1 with SA0 := F |>``;
  verify_pinned_def "panShimSpec" "bits_of_def"
    ``∀s:arm8$arm8_state.
        panShimSpec$bits_of s = (s.TCR_EL1.TBI0, s.TCR_EL1.TBI1, s.SCTLR_EL1.SA0)``;
  verify_pinned_def "panShimSpec" "restore_def"
    ``∀(B:bool # bool # bool) (s:arm8$arm8_state).
        panShimSpec$restore B s =
          s with <| TCR_EL1 := s.TCR_EL1 with <| TBI0 := pair$FST B; TBI1 := pair$FST (pair$SND B) |>;
                    SCTLR_EL1 := s.SCTLR_EL1 with SA0 := pair$SND (pair$SND B) |>``;
  verify_pinned_def "panShimSpec" "sp_ok_def"
    ``∀s:arm8$arm8_state.
        panShimSpec$sp_ok s ⇔ s.PSTATE.EL = 0w ∧ (¬s.SCTLR_EL1.SA0 ∨ alignment$aligned 4 s.SP_EL0)``;
  verify_pinned_def "panShimSpec" "arm8_target_real_def"
    ``∀B:bool # bool # bool.
        panShimSpec$arm8_target_real B =
          arm8_target$arm8_target with <|
            next := arm8$Next;
            state_ok := λms. arm8_target$arm8_ok (panShimSpec$erase ms) ∧ panShimSpec$bits_of ms = B ∧
                             (¬pair$SND (pair$SND B) ∨ alignment$aligned 4 ms.SP_EL0)
          |>``;
  verify_pinned_def "panShimSpec" "real_mc_def"
    ``∀(B:bool # bool # bool) (mc:(64, arm8$arm8_state, 'c) targetSem$machine_config).
        panShimSpec$real_mc B mc = mc with target := panShimSpec$arm8_target_real B``;
  verify_pinned_def "panShimSpec" "pan_mc_slot_def"
    ``∀(cb_end:word64) (bm_buf_end:word64) ffi_names_l ffi_if inst_if.
        panShimSpec$pan_mc_slot cb_end bm_buf_end ffi_names_l ffi_if inst_if =
          <| prog_addresses    := panShimSpec$pan_prog_addresses_slot cb_end bm_buf_end
           ; shared_addresses  := ∅
           ; ffi_entry_pcs     := [panShimSpec$PAN_FFISEND_VENEER; panShimSpec$PAN_FFIRECV_VENEER]
           ; ffi_names         := ffi_names_l
           ; ptr_reg           := 0
           ; len_reg           := 1
           ; ptr2_reg          := 2
           ; len2_reg          := 3
           ; ffi_interfer      := ffi_if
           ; callee_saved_regs := [19;20;21;22;23;24;25;26;27;28]
           ; next_interfer     := combin$K combin$I
           ; halt_pc           := panShimSpec$PAN_EXIT_VENEER
           ; install_pc        := panShimSpec$PAN_INSTALL_VENEER
           ; install_interfer  := inst_if
           ; target            := arm8_target$arm8_target
           ; mmio_info         := []
           |>``;
  verify_pinned_def "panShimSpec" "real_interfer_ok_slot_def"
    ``∀(cb_end:word64) (bm_buf_end:word64) (cbspace:num) ffi_names_l B ffi_if inst_if.
        panShimSpec$real_interfer_ok_slot cb_end bm_buf_end cbspace ffi_names_l B ffi_if inst_if ⇔
          let mc = panShimSpec$pan_mc_slot cb_end bm_buf_end ffi_names_l
                     (λk (i, bs, s). panShimSpec$erase (ffi_if k (i, bs, panShimSpec$restore B s)))
                     (λk (bs, s). panShimSpec$erase (inst_if k (bs, panShimSpec$restore B s))) in
            targetSem$ffi_interfer_ok panShimSpec$PAN_CAKE_MAIN mc ∧
            targetSem$install_interfer_ok panShimSpec$PAN_CAKE_MAIN cbspace mc ∧
            (∀k i bs s. panShimSpec$bits_of s = B ⇒
                        panShimSpec$bits_of (ffi_if k (i, bs, s)) = B ∧
                        (ffi_if k (i, bs, s)).SP_EL0 = s.SP_EL0) ∧
            (∀k bs s. panShimSpec$bits_of s = B ⇒
                      panShimSpec$bits_of (inst_if k (bs, s)) = B ∧
                      (inst_if k (bs, s)).SP_EL0 = s.SP_EL0)``;
  verify_pinned_def "panShimSpec" "svc_frame_rel_def"
    ``∀(s:arm8$arm8_state) (s':arm8$arm8_state).
        panShimSpec$svc_frame_rel s s' ⇔
          s'.PC = s.PC + 4w ∧
          s'.exception = arm8$NoException ∧
          s'.PSTATE.EL = s.PSTATE.EL ∧
          s'.SCTLR_EL1 = s.SCTLR_EL1 ∧
          s'.TCR_EL1 = s.TCR_EL1 ∧
          s'.SP_EL0 = s.SP_EL0 ∧
          (∀r. r ≠ 0w ⇒ s'.REG r = s.REG r)``;
  verify_pinned_def "panShimSpec" "svc_read_rel_def"
    ``∀(inp:word8 list) (s:arm8$arm8_state) (s':arm8$arm8_state) (rest:word8 list).
        panShimSpec$svc_read_rel inp s s' rest ⇔
          s.REG 8w = 63w ∧
          s.REG 0w = 0w ∧
          panShimSpec$svc_frame_rel s s' ∧
          ((s'.REG 0w = -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
           (s'.REG 0w = 0w ∧ inp = [] ∧ s'.MEM = s.MEM ∧ rest = []) ∨
           (words$word_msb (s'.REG 0w) ∧ s'.REG 0w ≠ -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
           (∃n. 1 ≤ n ∧ n ≤ words$w2n (s.REG 2w) ∧ n ≤ list$LENGTH inp ∧
                s'.REG 0w = words$n2w n ∧
                s'.MEM = misc$asm_write_bytearray (s.REG 1w) (list$TAKE n inp) s.MEM ∧
                rest = list$DROP n inp))``;
  verify_pinned_def "panShimSpec" "svc_read_noerr_rel_def"
    ``∀(inp:word8 list) (s:arm8$arm8_state) (s':arm8$arm8_state) (rest:word8 list).
        panShimSpec$svc_read_noerr_rel inp s s' rest ⇔
          s.REG 8w = 63w ∧
          s.REG 0w = 0w ∧
          panShimSpec$svc_frame_rel s s' ∧
          ((s'.REG 0w = -4w ∧ s'.MEM = s.MEM ∧ rest = inp) ∨
           (s'.REG 0w = 0w ∧ inp = [] ∧ s'.MEM = s.MEM ∧ rest = []) ∨
           (∃n. 1 ≤ n ∧ n ≤ words$w2n (s.REG 2w) ∧ n ≤ list$LENGTH inp ∧
                s'.REG 0w = words$n2w n ∧
                s'.MEM = misc$asm_write_bytearray (s.REG 1w) (list$TAKE n inp) s.MEM ∧
                rest = list$DROP n inp))``;
  verify_pinned_def "panShimSpec" "svc_write_rel_def"
    ``∀(s:arm8$arm8_state) (s':arm8$arm8_state) (out:word8 list).
        panShimSpec$svc_write_rel s s' out ⇔
          s.REG 8w = 64w ∧
          s.REG 0w = 1w ∧
          panShimSpec$svc_frame_rel s s' ∧
          s'.MEM = s.MEM ∧
          ((s'.REG 0w = -4w ∧ out = []) ∨
           (∃n. 1 ≤ n ∧ n ≤ words$w2n (s.REG 2w) ∧
                s'.REG 0w = words$n2w n ∧
                out = list$GENLIST (λi. s.MEM (s.REG 1w + words$n2w i)) n) ∨
           ((s'.REG 0w = 0w ∨ (words$word_msb (s'.REG 0w) ∧ s'.REG 0w ≠ -4w)) ∧ out = []))``;
  verify_pinned_def "panShimSpec" "svc_write_noerr_rel_def"
    ``∀(s:arm8$arm8_state) (s':arm8$arm8_state) (out:word8 list).
        panShimSpec$svc_write_noerr_rel s s' out ⇔
          s.REG 8w = 64w ∧
          s.REG 0w = 1w ∧
          panShimSpec$svc_frame_rel s s' ∧
          s'.MEM = s.MEM ∧
          ((s'.REG 0w = -4w ∧ out = []) ∨
           (∃n. 1 ≤ n ∧ n ≤ words$w2n (s.REG 2w) ∧
                s'.REG 0w = words$n2w n ∧
                out = list$GENLIST (λi. s.MEM (s.REG 1w + words$n2w i)) n))``;
  verify_pinned_def "panShimSpec" "is_svc0_at_def"
    ``∀s:arm8$arm8_state.
        panShimSpec$is_svc0_at s ⇔
          s.MEM s.PC = 0x01w ∧ s.MEM (s.PC + 1w) = 0x00w ∧
          s.MEM (s.PC + 2w) = 0x00w ∧ s.MEM (s.PC + 3w) = 0xD4w``;
  verify_pinned_def "panShimSpec" "svc_exit_group_rel_def"
    ``∀(exit_code:word64) (s:arm8$arm8_state).
        panShimSpec$svc_exit_group_rel exit_code s ⇔
          s.REG 8w = 94w ∧ s.REG 0w = exit_code ∧
          s.MEM s.PC = 0x01w ∧ s.MEM (s.PC + 1w) = 0x00w ∧
          s.MEM (s.PC + 2w) = 0x00w ∧ s.MEM (s.PC + 3w) = 0xD4w``;
  verify_pinned_def "panShimSpec" "whole_step_def"
    ``∀rrel wrel (inp:word8 list) (out:word8 list) (s:arm8$arm8_state)
       (inp':word8 list) (out':word8 list) (s':arm8$arm8_state).
        panShimSpec$whole_step rrel wrel (inp, out, s) (inp', out', s') ⇔
          (¬panShimSpec$is_svc0_at s ∧ arm8_step$NextStateARM8 s = SOME s' ∧ inp' = inp ∧ out' = out) ∨
          (panShimSpec$is_svc0_at s ∧ s.REG 8w = 63w ∧ rrel inp s s' inp' ∧ out' = out) ∨
          (panShimSpec$is_svc0_at s ∧ s.REG 8w = 64w ∧ ∃chunk. wrel s s' chunk ∧ inp' = inp ∧ out' = out ++ chunk)``;
  verify_pinned_def "panShimSpec" "pan_slot_loaded_def"
    ``∀(shim_ws:word32 list) (bytes:word8 list) (bitmaps:num list) (ms0:arm8$arm8_state).
        panShimSpec$pan_slot_loaded shim_ws bytes bitmaps ms0 ⇔
          let cb_begin = panShimSpec$slot_cb_begin (list$LENGTH bytes) in
          let cb_end = panShimSpec$slot_cb_end (list$LENGTH bytes) in
          let bm_buf_end = panShimSpec$slot_bm_buf_end (list$LENGTH bitmaps) in
            0 < list$LENGTH bytes ∧
            list$LENGTH bytes ≤ panShimSpec$PAN_MAX_CODE_BYTES ∧
            list$LENGTH bitmaps ≤ panShimSpec$PAN_MAX_BITMAP_WORDS ∧
            arm8_target$arm8_ok (panShimSpec$erase ms0) ∧
            panShimSpec$sp_ok ms0 ∧
            ms0.PC = panShimSpec$PAN_SHIM_BASE ∧
            panShimSpec$shim_loaded_slot shim_ws cb_begin cb_end bm_buf_end ms0.MEM ∧
            misc$read_bytearray panShimSpec$PAN_CAKE_MAIN (list$LENGTH bytes)
              (λa. if a ∈ panShimSpec$pan_prog_addresses_slot cb_end bm_buf_end then SOME (ms0.MEM a) else NONE) = SOME bytes ∧
            (∀i. i < list$LENGTH bitmaps ⇒
              arm8_step$mem_dword ms0.MEM (panShimSpec$PAN_CAKE_BITMAPS + words$n2w (8 * i)) = words$n2w (list$EL i bitmaps))``;
  (* panBaremetalSpec: complete layout, veneers, shim words, EL1 erasure, and UART MMIO contracts *)
  if is_baremetal then (
    verify_pinned_def "panBaremetalSpec" "PL011_UART_BASE_def"     ``panBaremetalSpec$PL011_UART_BASE = 0x09000000w``;
    verify_pinned_def "panBaremetalSpec" "BM_VENEERS_BASE_def"     ``panBaremetalSpec$BM_VENEERS_BASE = 0x40000000w``;
    verify_pinned_def "panBaremetalSpec" "BM_FFIRECV_VENEER_def"   ``panBaremetalSpec$BM_FFIRECV_VENEER = 0x40000070w``;
    verify_pinned_def "panBaremetalSpec" "BM_FFISEND_VENEER_def"   ``panBaremetalSpec$BM_FFISEND_VENEER = 0x40000080w``;
    verify_pinned_def "panBaremetalSpec" "BM_INSTALL_VENEER_def"   ``panBaremetalSpec$BM_INSTALL_VENEER = 0x40000090w``;
    verify_pinned_def "panBaremetalSpec" "BM_EXIT_VENEER_def"      ``panBaremetalSpec$BM_EXIT_VENEER = 0x400000A0w``;
    verify_pinned_def "panBaremetalSpec" "BM_CAKE_MAIN_def"        ``panBaremetalSpec$BM_CAKE_MAIN = 0x400000B0w``;
    verify_pinned_def "panBaremetalSpec" "BM_SLOT_END_def"         ``panBaremetalSpec$BM_SLOT_END = 0x40010000w``;
    verify_pinned_def "panBaremetalSpec" "BM_MAX_CODE_BYTES_def"   ``panBaremetalSpec$BM_MAX_CODE_BYTES = 16384``;
    verify_pinned_def "panBaremetalSpec" "BM_SHIM_BASE_def"        ``panBaremetalSpec$BM_SHIM_BASE = 0x40020000w``;
    verify_pinned_def "panBaremetalSpec" "BM_SHIM_END_def"         ``panBaremetalSpec$BM_SHIM_END = 0x40020154w``;
    verify_pinned_def "panBaremetalSpec" "BM_CML_HEAP_def"         ``panBaremetalSpec$BM_CML_HEAP = 0x40030000w``;
    verify_pinned_def "panBaremetalSpec" "BM_CML_STACK_def"        ``panBaremetalSpec$BM_CML_STACK = 0x40030008w``;
    verify_pinned_def "panBaremetalSpec" "BM_CML_STACKEND_def"     ``panBaremetalSpec$BM_CML_STACKEND = 0x40030010w``;
    verify_pinned_def "panBaremetalSpec" "BM_CAKE_BITMAPS_def"     ``panBaremetalSpec$BM_CAKE_BITMAPS = 0x40030018w``;
    verify_pinned_def "panBaremetalSpec" "BM_DATA_SLOT_END_def"    ``panBaremetalSpec$BM_DATA_SLOT_END = 0x40040000w``;
    verify_pinned_def "panBaremetalSpec" "BM_MAX_BITMAP_WORDS_def" ``panBaremetalSpec$BM_MAX_BITMAP_WORDS = 8189``;
    verify_pinned_def "panBaremetalSpec" "BM_HEAP_def"             ``panBaremetalSpec$BM_HEAP = 0x40050000w``;
    verify_pinned_def "panBaremetalSpec" "BM_STACK_def"            ``panBaremetalSpec$BM_STACK = 0x40090000w``;
    verify_pinned_def "panBaremetalSpec" "BM_STACKEND_def"         ``panBaremetalSpec$BM_STACKEND = 0x400D0000w``;
    verify_pinned_def "panBaremetalSpec" "bm_cb_begin_def"
      ``∀code_len:num. panBaremetalSpec$bm_cb_begin code_len = panBaremetalSpec$BM_CAKE_MAIN + words$n2w code_len``;
    verify_pinned_def "panBaremetalSpec" "bm_cb_end_def"
      ``∀code_len:num. panBaremetalSpec$bm_cb_end code_len = panShimSpec$align_up_64k (panBaremetalSpec$bm_cb_begin code_len)``;
    verify_pinned_def "panBaremetalSpec" "bm_cbspace_def"
      ``∀code_len:num. panBaremetalSpec$bm_cbspace code_len = words$w2n (panBaremetalSpec$bm_cb_end code_len - panBaremetalSpec$bm_cb_begin code_len)``;
    verify_pinned_def "panBaremetalSpec" "bm_bm_buf_end_def"
      ``∀data_len:num. panBaremetalSpec$bm_bm_buf_end data_len = panBaremetalSpec$BM_CAKE_BITMAPS + words$n2w (8 * data_len)``;
    verify_pinned_def "panBaremetalSpec" "bm_slot_veneers_def"
      ``∀(cb_begin:word64) (cb_end:word64) (bm_buf_end:word64).
          panBaremetalSpec$bm_slot_veneers cb_begin cb_end bm_buf_end = [
            0x90000000w; 0x9102C000w; 0x90000181w; 0x91000021w;
            0xF9400021w; 0x90000182w; 0x91006042w; 0xF9000022w;
            panShimSpec$arm8_enc_adrp_x2 0x40000020w bm_buf_end;
            panShimSpec$arm8_enc_add_x2 bm_buf_end;
            0xF9000422w;
            panShimSpec$arm8_enc_adrp_x2 0x4000002Cw bm_buf_end;
            panShimSpec$arm8_enc_add_x2 bm_buf_end;
            0xF9000822w;
            panShimSpec$arm8_enc_adrp_x2 0x40000038w cb_begin;
            panShimSpec$arm8_enc_add_x2 cb_begin;
            0xF9000C22w;
            panShimSpec$arm8_enc_adrp_x2 0x40000044w cb_end;
            panShimSpec$arm8_enc_add_x2 cb_end;
            0xF9001022w;
            0x90000182w; 0x91002042w; 0xF9400042w; 0x90000183w;
            0x91004063w; 0xF9400063w; 0x14000012w; 0xD503201Fw;
            0x14007FFAw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
            0x14008004w; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
            0x1400800Fw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw;
            0x1400800Aw; 0xD503201Fw; 0xD503201Fw; 0xD503201Fw
          ]``;
    verify_pinned_def "panBaremetalSpec" "pan_baremetal_shim_words_def"
      ``panBaremetalSpec$pan_baremetal_shim_words = [
          0x90000580w; 0x91000000w; 0x9100001Fw; 0xD2A12002w;
          0x52806023w; 0xB9003043w; 0x90000180w; 0x91000000w;
          0x90000081w; 0x91000021w; 0xF9000020w; 0x90000380w;
          0x91000000w; 0x90000081w; 0x91002021w; 0xF9000020w;
          0x90000580w; 0x91000000w; 0x90000081w; 0x91004021w;
          0xF9000020w; 0x17FF7FEBw;
          0xF101047Fw; 0x54000183w; 0xAA0203E9w; 0xD2A1200Aw;
          0xD280002Bw; 0xB940194Cw; 0x3727FFECw; 0xB940014Cw;
          0x382B692Cw; 0x9100056Bw; 0xF101057Fw; 0x54FFFF43w;
          0x3900013Fw; 0xD65F03C0w;
          0xF101047Fw; 0x54000183w; 0xAA0203E9w; 0xD2A1200Aw;
          0xD280002Bw; 0xB940194Cw; 0x372FFFECw; 0x386B692Cw;
          0xB900014Cw; 0x9100056Bw; 0xF101057Fw; 0x54FFFF43w;
          0x3900013Fw; 0xD65F03C0w;
          0x14000000w;
          0xB4000401w; 0xD2A8000Cw; 0xD2A8004Dw; 0xCB000049w;
          0xEB01013Fw; 0x540001E3w; 0xD2800009w; 0x3869680Aw;
          0x8B09004Bw; 0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w;
          0xCB0D016Ew; 0xF10801DFw; 0x54000043w; 0x3900016Aw;
          0x91000529w; 0xEB01013Fw; 0x54FFFEA3w; 0x1400000Dw;
          0xAA0103E9w; 0xD1000529w; 0x3869680Aw; 0x8B09004Bw;
          0xCB0C016Ew; 0xF102C1DFw; 0x540000A3w; 0xCB0D016Ew;
          0xF10801DFw; 0x54000043w; 0x3900016Aw; 0xB5FFFEC9w;
          0xAA0203E0w; 0xD65F03C0w
        ]``;
    verify_pinned_def "panBaremetalSpec" "bm_shim_loaded_def"
      ``∀(cb_begin:word64) (cb_end:word64) (bm_buf_end:word64) (mem:word64 -> word8).
          panBaremetalSpec$bm_shim_loaded cb_begin cb_end bm_buf_end mem ⇔
            panShimSpec$words32_in_mem panBaremetalSpec$BM_VENEERS_BASE (panBaremetalSpec$bm_slot_veneers cb_begin cb_end bm_buf_end) mem ∧
            panShimSpec$words32_in_mem panBaremetalSpec$BM_SHIM_BASE panBaremetalSpec$pan_baremetal_shim_words mem``;
    verify_pinned_def "panBaremetalSpec" "bm_code_region_def"
      ``∀cb_end:word64. panBaremetalSpec$bm_code_region cb_end = { a | panBaremetalSpec$BM_CAKE_MAIN ≤₊ a ∧ a <₊ cb_end }``;
    verify_pinned_def "panBaremetalSpec" "bm_bitmaps_region_def"
      ``∀bm_buf_end:word64. panBaremetalSpec$bm_bitmaps_region bm_buf_end = { a | panBaremetalSpec$BM_CAKE_BITMAPS ≤₊ a ∧ a <₊ bm_buf_end }``;
    verify_pinned_def "panBaremetalSpec" "bm_heap_stack_region_def"
      ``panBaremetalSpec$bm_heap_stack_region = { a | panBaremetalSpec$BM_HEAP ≤₊ a ∧ a <₊ panBaremetalSpec$BM_STACKEND }``;
    verify_pinned_def "panBaremetalSpec" "bm_prog_addresses_def"
      ``∀(cb_end:word64) (bm_buf_end:word64).
          panBaremetalSpec$bm_prog_addresses cb_end bm_buf_end =
            panBaremetalSpec$bm_code_region cb_end ∪
            panBaremetalSpec$bm_bitmaps_region bm_buf_end ∪
            panBaremetalSpec$bm_heap_stack_region``;
    verify_pinned_def "panBaremetalSpec" "erase_el1_def"
      ``∀s:arm8$arm8_state.
          panBaremetalSpec$erase_el1 s =
            s with <|
              PSTATE    := s.PSTATE with <| EL := 0w; SPS := F |>;
              SP_EL0    := s.SP_EL1;
              SP_EL1    := 0w;
              TCR_EL1   := s.TCR_EL1 with <| TBI0 := F; TBI1 := F |>;
              SCTLR_EL1 := s.SCTLR_EL1 with <| A := F; SA0 := F; E0E := F; SA := F; EE := F |>
            |>``;
    verify_pinned_def "panBaremetalSpec" "el1_bits_of_def"
      ``∀s:arm8$arm8_state.
          panBaremetalSpec$el1_bits_of s =
            (s.TCR_EL1.TBI0, s.TCR_EL1.TBI1, s.SCTLR_EL1.SA, s.SCTLR_EL1.SA0, s.SP_EL0)``;
    verify_pinned_def "panBaremetalSpec" "restore_el1_def"
      ``∀(t0:bool) (t1:bool) (sa:bool) (sa0:bool) (sp0:word64) (s:arm8$arm8_state).
          panBaremetalSpec$restore_el1 (t0, t1, sa, sa0, sp0) s =
            s with <|
              PSTATE    := s.PSTATE with <| EL := 1w; SPS := T |>;
              SP_EL1    := s.SP_EL0;
              SP_EL0    := sp0;
              TCR_EL1   := s.TCR_EL1 with <| TBI0 := t0; TBI1 := t1 |>;
              SCTLR_EL1 := s.SCTLR_EL1 with <| A := F; SA := sa; SA0 := sa0; E0E := F; EE := F |>
            |>``;
    verify_pinned_def "panBaremetalSpec" "el1_mode_ok_def"
      ``∀s:arm8$arm8_state.
          panBaremetalSpec$el1_mode_ok s ⇔
            s.PSTATE.EL = 1w ∧ s.PSTATE.SPS = T ∧ ¬s.SCTLR_EL1.EE ∧ ¬s.SCTLR_EL1.E0E ∧ ¬s.SCTLR_EL1.A``;
    verify_pinned_def "panBaremetalSpec" "el1_sp_ok_def"
      ``∀s:arm8$arm8_state.
          panBaremetalSpec$el1_sp_ok s ⇔
            panBaremetalSpec$el1_mode_ok s ∧ (¬s.SCTLR_EL1.SA ∨ alignment$aligned 4 s.SP_EL1)``;
    verify_pinned_def "panBaremetalSpec" "el1_state_ok_def"
      ``∀s:arm8$arm8_state.
          panBaremetalSpec$el1_state_ok s ⇔
            s.PSTATE.EL = 1w ∧ s.PSTATE.SPS = T ∧
            ¬s.SCTLR_EL1.EE ∧ ¬s.SCTLR_EL1.E0E ∧ ¬s.SCTLR_EL1.A ∧
            s.exception = arm8$NoException ∧
            alignment$aligned 2 s.PC ∧
            (¬s.SCTLR_EL1.SA ∨ alignment$aligned 4 s.SP_EL1)``;
    verify_pinned_def "panBaremetalSpec" "is_uart_mmio_pc_def"
      ``∀pc:word64.
          panBaremetalSpec$is_uart_mmio_pc pc ⇔
            pc = 0x40020014w ∨ pc = 0x4002006Cw ∨ pc = 0x40020074w ∨
            pc = 0x400200A4w ∨ pc = 0x400200B0w``;
    verify_pinned_def "panBaremetalSpec" "uart_step_rel_def"
      ``∀(inp:word8 list) (out:word8 list) (s:arm8$arm8_state)
         (inp':word8 list) (out':word8 list) (s':arm8$arm8_state).
          panBaremetalSpec$uart_step_rel (inp, out, s) (inp', out', s') ⇔
            ¬panShimSpec$is_svc0_at s ∧
            ((¬panBaremetalSpec$is_uart_mmio_pc s.PC ∧
              arm8_step$NextStateARM8 s = SOME s' ∧
              inp' = inp ∧ out' = out)
             ∨ (s.PC = 0x40020014w ∧
                s.REG 2w = panBaremetalSpec$PL011_UART_BASE ∧
                s' = s with PC := s.PC + 4w ∧
                inp' = inp ∧ out' = out)
             ∨ (s.PC = 0x4002006Cw ∧
                s.REG 10w = panBaremetalSpec$PL011_UART_BASE ∧
                ((inp ≠ [] ∧ s' = s with <| REG := (12w =+ 0x00w) s.REG; PC := s.PC + 4w |>) ∨
                 (s' = s with <| REG := (12w =+ 0x10w) s.REG; PC := s.PC + 4w |>)) ∧
                inp' = inp ∧ out' = out)
             ∨ (s.PC = 0x40020074w ∧
                s.REG 10w = panBaremetalSpec$PL011_UART_BASE ∧
                ∃b rest. inp = b :: rest ∧
                  s' = s with <| REG := (12w =+ words$w2w b) s.REG; PC := s.PC + 4w |> ∧
                  inp' = rest ∧ out' = out)
             ∨ (s.PC = 0x400200A4w ∧
                s.REG 10w = panBaremetalSpec$PL011_UART_BASE ∧
                (s' = s with <| REG := (12w =+ 0x00w) s.REG; PC := s.PC + 4w |> ∨
                 s' = s with <| REG := (12w =+ 0x20w) s.REG; PC := s.PC + 4w |>) ∧
                inp' = inp ∧ out' = out)
             ∨ (s.PC = 0x400200B0w ∧
                s.REG 10w = panBaremetalSpec$PL011_UART_BASE ∧
                s' = s with PC := s.PC + 4w ∧
                inp' = inp ∧ out' = out ++ [(7 >< 0) (s.REG 12w)]))``;
    verify_pinned_def "panBaremetalSpec" "bm_det_run_def"
      ``(∀(s:arm8$arm8_state) (s':arm8$arm8_state).
           panBaremetalSpec$bm_det_run 0 s s' ⇔ s' = s) ∧
        (∀k (s:arm8$arm8_state) (s':arm8$arm8_state).
           panBaremetalSpec$bm_det_run (SUC k) s s' ⇔
             ∃s1. (∀inp out inp' out' t.
                     panBaremetalSpec$uart_step_rel (inp, out, s) (inp', out', t) ⇔
                     inp' = inp ∧ out' = out ∧ t = s1) ∧
                  panBaremetalSpec$bm_det_run k s1 s')``;
    verify_pinned_def "panBaremetalSpec" "pan_bm_loaded_def"
      ``∀(bytes:word8 list) (bitmaps:num list) (ms0:arm8$arm8_state).
          panBaremetalSpec$pan_bm_loaded bytes bitmaps ms0 ⇔
            let cb_begin = panBaremetalSpec$bm_cb_begin (list$LENGTH bytes) in
            let cb_end = panBaremetalSpec$bm_cb_end (list$LENGTH bytes) in
            let bm_buf_end = panBaremetalSpec$bm_bm_buf_end (list$LENGTH bitmaps) in
              0 < list$LENGTH bytes ∧
              list$LENGTH bytes ≤ panBaremetalSpec$BM_MAX_CODE_BYTES ∧
              list$LENGTH bitmaps ≤ panBaremetalSpec$BM_MAX_BITMAP_WORDS ∧
              panBaremetalSpec$el1_state_ok ms0 ∧
              ms0.PC = panBaremetalSpec$BM_SHIM_BASE ∧
              panBaremetalSpec$bm_shim_loaded cb_begin cb_end bm_buf_end ms0.MEM ∧
              misc$read_bytearray panBaremetalSpec$BM_CAKE_MAIN (list$LENGTH bytes)
                (λa. if a ∈ panBaremetalSpec$bm_prog_addresses cb_end bm_buf_end then SOME (ms0.MEM a) else NONE) = SOME bytes ∧
              (∀i. i < list$LENGTH bitmaps ⇒
                arm8_step$mem_dword ms0.MEM (panBaremetalSpec$BM_CAKE_BITMAPS + words$n2w (8 * i)) = words$n2w (list$EL i bitmaps))``;
    verify_pinned_def "panBaremetalSpec" "bm_mc_slot_def"
      ``∀(cb_end:word64) (bm_buf_end:word64) ffi_names_l ffi_if inst_if.
          panBaremetalSpec$bm_mc_slot cb_end bm_buf_end ffi_names_l ffi_if inst_if =
            <| prog_addresses    := panBaremetalSpec$bm_prog_addresses cb_end bm_buf_end
             ; shared_addresses  := ∅
             ; ffi_entry_pcs     := [panBaremetalSpec$BM_FFISEND_VENEER; panBaremetalSpec$BM_FFIRECV_VENEER]
             ; ffi_names         := ffi_names_l
             ; ptr_reg           := 0
             ; len_reg           := 1
             ; ptr2_reg          := 2
             ; len2_reg          := 3
             ; ffi_interfer      := ffi_if
             ; callee_saved_regs := [19;20;21;22;23;24;25;26;27;28]
             ; next_interfer     := combin$K combin$I
             ; halt_pc           := panBaremetalSpec$BM_EXIT_VENEER
             ; install_pc        := panBaremetalSpec$BM_INSTALL_VENEER
             ; install_interfer  := inst_if
             ; target            := arm8_target$arm8_target
             ; mmio_info         := []
             |>``;
    verify_pinned_def "panBaremetalSpec" "arm8_target_el1_def"
      ``∀B:bool # bool # bool # bool # word64.
          panBaremetalSpec$arm8_target_el1 B =
            arm8_target$arm8_target with <|
              next     := arm8$Next;
              state_ok := λms. panBaremetalSpec$el1_state_ok ms ∧ panBaremetalSpec$el1_bits_of ms = B
            |>``;
    verify_pinned_def "panBaremetalSpec" "bm_el1_mc_def"
      ``∀B (mc:(64, arm8$arm8_state, 'c) targetSem$machine_config).
          panBaremetalSpec$bm_el1_mc B mc = mc with target := panBaremetalSpec$arm8_target_el1 B``;
    verify_pinned_def "panBaremetalSpec" "bm_interfer_ok_slot_def"
      ``∀(cb_end:word64) (bm_buf_end:word64) (cbspace:num) ffi_names_l B ffi_if inst_if.
          panBaremetalSpec$bm_interfer_ok_slot cb_end bm_buf_end cbspace ffi_names_l B ffi_if inst_if ⇔
            let mc = panBaremetalSpec$bm_mc_slot cb_end bm_buf_end ffi_names_l
                       (λk (i, bs, s). panBaremetalSpec$erase_el1 (ffi_if k (i, bs, panBaremetalSpec$restore_el1 B s)))
                       (λk (bs, s). panBaremetalSpec$erase_el1 (inst_if k (bs, panBaremetalSpec$restore_el1 B s))) in
              targetSem$ffi_interfer_ok panBaremetalSpec$BM_CAKE_MAIN mc ∧
              targetSem$install_interfer_ok panBaremetalSpec$BM_CAKE_MAIN cbspace mc ∧
              (∀k i bs s. panBaremetalSpec$el1_sp_ok s ∧ panBaremetalSpec$el1_bits_of s = B ⇒
                          panBaremetalSpec$el1_sp_ok (ffi_if k (i, bs, s)) ∧
                          panBaremetalSpec$el1_bits_of (ffi_if k (i, bs, s)) = B ∧
                          (ffi_if k (i, bs, s)).SP_EL1 = s.SP_EL1) ∧
              (∀k bs s. panBaremetalSpec$el1_sp_ok s ∧ panBaremetalSpec$el1_bits_of s = B ⇒
                        panBaremetalSpec$el1_sp_ok (inst_if k (bs, s)) ∧
                        panBaremetalSpec$el1_bits_of (inst_if k (bs, s)) = B ∧
                        (inst_if k (bs, s)).SP_EL1 = s.SP_EL1)``
  ) else ()
);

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
val state_locals_c = rator ``(s:(64, 'a) panSem$state).locals``;
val state_code_c   = rator ``(s:(64, 'a) panSem$state).code``;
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
                 ∃inp_f out_f ms_f.
                   relation$RTC
                     (panShimSpec$whole_step panShimSpec$svc_read_noerr_rel panShimSpec$svc_write_noerr_rel)
                     (inp, [], ms0) (inp_f, out_f, ms_f) ∧
                   panShimSpec$svc_exit_group_rel 0w ms_f ∧
                   out_f = ^(spec_run_c) inp) ∧
              (∀(inp:word8 list) inp_f out_f ms_f exit_code.
                 relation$RTC
                   (panShimSpec$whole_step panShimSpec$svc_read_rel panShimSpec$svc_write_rel)
                   (inp, [], ms0) (inp_f, out_f, ms_f) ∧
                 panShimSpec$svc_exit_group_rel exit_code ms_f ⇒
                   (exit_code = 0w ∨ exit_code = 1w) ∧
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

(* 3. Load prog_thy and compile_thy, verify code/data <= 16384, and extract compiled panLang$Function decls *)
val _ = (load (prog_thy_name ^ "Theory"))
  handle e => die ("cannot load prog theory " ^ prog_thy_name ^ "Theory: " ^ General.exnMessage e);

val _ = (load (compile_thy_name ^ "Theory"))
  handle e => die ("cannot load compile theory " ^ compile_thy_name ^ "Theory: " ^ General.exnMessage e);

val code_cname = code_prefix ^ "code";
val data_cname = code_prefix ^ "data";
val ffis_cname = code_prefix ^ "ffis";

val (expected_nonvacuous, expected_kernel_correct, code_vec, data_vec,
     pan_code_thy, main_callee_tm, compiled_fns) = let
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

  (* Enforce EXACT kernel Term.aconv on <prefix>compiled_slot_ok (no vacuous F => ... escape!) *)
  val slot_ok_nm = code_prefix ^ "compiled_slot_ok"
  val slot_ok_th = DB.fetch compile_thy_name slot_ok_nm
    handle _ => die ("COMPILED_SLOT_OK_MISSING (" ^ compile_thy_name ^ "." ^ slot_ok_nm ^ ")")
  val _ = check_tag (compile_thy_name ^ "." ^ slot_ok_nm) slot_ok_th
  val (mc0_vars, slot_imp) = strip_forall (Thm.concl slot_ok_th)
  val _ = if length mc0_vars = 1 then ()
          else die "COMPILED_SLOT_OK_EXACT_MISMATCH (expected single forall mc0)"
  val mc0_var = hd mc0_vars
  val mc0_b_ty =
    case total dest_thy_type (type_of mc0_var) of
      SOME {Thy = "targetSem", Tyop = "machine_config", Args = [wty, sty, bty]} =>
        if wty = ``:64`` andalso sty = ``:arm8$arm8_state`` then bty
        else die "COMPILED_SLOT_OK_EXACT_MISMATCH (bad mc0 type)"
    | _ => die "COMPILED_SLOT_OK_EXACT_MISMATCH (mc0 not machine_config)"
  val (_, slot_ex) = dest_imp slot_imp
    handle HOL_ERR _ => die "COMPILED_SLOT_OK_EXACT_MISMATCH (not implication)"
  val (ex_vars, slot_body) = strip_exists slot_ex
  val _ = if length ex_vars = 2 then ()
          else die "COMPILED_SLOT_OK_EXACT_MISMATCH (expected 2 existentials info, smax)"
  val slot_c1 = hd (strip_conj slot_body)
  val (slot_f, slot_args) = strip_comb slot_c1
  val _ =
    if is_thy_const "panCompileLift" "pan_compiled_slot_ok" slot_f andalso length slot_args = 9
    then ()
    else die "COMPILED_SLOT_OK_EXACT_MISMATCH (head not pan_compiled_slot_ok/9)"
  val pan_code_c = el 3 slot_args
  val oracle_c = el 8 slot_args
  val _ = if is_const oracle_c then () else die "COMPILED_SLOT_OK_ORACLE_NOT_CONST"
  val expected_slot_ok =
    Term.inst [beta |-> mc0_b_ty]
      ``∀(mc0:(64, arm8$arm8_state, 'b) targetSem$machine_config).
          mc0.target.config = arm8_target$arm8_config ⇒
          ∃info smax.
            panCompileLift$pan_compiled_slot_ok ^(send_ml_tm) ^(recv_ml_tm)
              ^(pan_code_c) ^(code_const) ^(data_const) info smax ^(oracle_c) mc0 ∧
            0 < list$LENGTH ^(code_const) ∧
            list$LENGTH ^(code_const) ≤ panShimSpec$PAN_MAX_CODE_BYTES ∧
            list$LENGTH ^(data_const) ≤ panShimSpec$PAN_MAX_BITMAP_WORDS``
  val _ = if Term.aconv (Thm.concl slot_ok_th) expected_slot_ok then ()
          else die "COMPILED_SLOT_OK_EXACT_MISMATCH"

  (* Extract canonical «main» callee + all compiled panLang$Function declarations *)
  val {Thy = pc_thy, Name = pc_nm, ...} =
    dest_thy_const pan_code_c handle HOL_ERR _ => die "PAN_CODE_NOT_CONST"
  val pan_code_def = DB.fetch pc_thy (pc_nm ^ "_def")
    handle _ => die ("PAN_CODE_DEF_MISSING (" ^ pc_thy ^ "." ^ pc_nm ^ "_def)")
  val _ = check_tag (pc_thy ^ "." ^ pc_nm ^ "_def") pan_code_def
  val _ = check_def_lhs "PAN_CODE_DEF" pc_thy pc_nm pan_code_def
  val (decl_tms, _) = listSyntax.dest_list (rhs (concl pan_code_def))
    handle HOL_ERR _ => die "PAN_CODE_DEF_NOT_LIST"
  val _ = if length decl_tms >= 2 then () else die "PAN_CODE_TOO_FEW_DECLS"
  val main_decl_tm = hd decl_tms
  val (md_f, md_args) = strip_comb main_decl_tm
  val main_callee =
    if frame_bytes_str = "16" then
      if is_thy_const "panFrameRunner" "pan_frame16_main_decl" md_f andalso length md_args = 1
      then el 1 md_args
      else die "PAN_CODE_MAIN_NOT_CANONICAL_FRAME16"
    else
      if is_thy_const "panFrameRunner" "pan_frame64_main_decl" md_f andalso length md_args = 3
      then el 1 md_args
      else die "PAN_CODE_MAIN_NOT_CANONICAL_FRAME64"
  val main_ml_tm = mk_comb (strlit_c, stringSyntax.fromMLstring "main")
  fun unfold_0arg tm =
    if is_const tm then
      let val {Thy, Name, ...} = dest_thy_const tm in
        if Thy = pc_thy orelse Thy = prog_thy_name then
          let
            val dth = DB.fetch Thy (Name ^ "_def")
            val _ = check_tag (Thy ^ "." ^ Name ^ "_def") dth
            val _ = check_def_lhs ("UNFOLD_" ^ Name) Thy Name dth
          in rhs (concl dth) end
          handle HOL_ERR _ => tm
        else tm
      end
    else tm
  fun extract_fn decl_tm =
    let
      val d1 = unfold_0arg decl_tm
      val (df, dargs) = strip_comb d1
    in
      if is_thy_const "panLang" "Function" df andalso length dargs = 1 then
        let
          val rec_tm = hd dargs
          val rec_opt = SOME (TypeBase.dest_record rec_tm) handle HOL_ERR _ => NONE
        in
          case rec_opt of
            SOME (_, fields) =>
              let
                fun lk k = Option.map snd (List.find (fn (fk, _) => fk = k) fields)
              in
                case (lk "name", lk "params", lk "body", lk "return") of
                  (SOME nm, SOME ps, SOME bd, SOME rt) => SOME (nm, ps, bd, rt)
                | _ => NONE
              end
          | NONE =>
              let val (rf, rargs) = strip_comb rec_tm in
                if is_thy_const "panLang" "fun_decl" rf andalso length rargs = 6 then
                  SOME (el 1 rargs, el 4 rargs, el 5 rargs, el 6 rargs)
                else NONE
              end
        end
      else NONE
    end
  val c_fns = map (fn d =>
    case extract_fn d of
      SOME entry => entry
    | NONE => die "PAN_CODE_NON_FUNCTION_DECL"
  ) (tl decl_tms)
  val seen_fn_nms : term list ref = ref [main_ml_tm]
  val _ = List.app (fn (fn_nm, _, _, _) =>
    if List.exists (fn s => Term.aconv s fn_nm) (!seen_fn_nms) then
      die ("PAN_CODE_DUPLICATE_OR_SHADOWED_FN: " ^ term_to_string fn_nm)
    else seen_fn_nms := fn_nm :: (!seen_fn_nms)
  ) c_fns
in
  (Term.subst sub expected_nonvacuous_tpl,
   Term.subst sub expected_kernel_correct_tpl,
   c_vec,
   d_vec,
   pc_thy,
   main_callee,
   c_fns)
end;

(* 4. Strictly audit MANDATORY EXACT WCET CERTIFICATE bound to compiled pan_code *)
val wcet_ticks_int = let
  fun unfold_prog_const tm =
    if is_const tm then
      let val {Thy, Name, ...} = dest_thy_const tm in
        if Thy = pan_code_thy orelse Thy = prog_thy_name then
          let
            val dth = DB.fetch Thy (Name ^ "_def")
            val _ = check_tag (Thy ^ "." ^ Name ^ "_def") dth
            val _ = check_def_lhs ("WCET_UNFOLD_" ^ Name) Thy Name dth
          in rhs (concl dth) end
          handle HOL_ERR _ => tm
        else tm
      end
    else tm

  fun is_mlstr_lit tm =
    is_comb tm andalso same_const (rator tm) strlit_c andalso
    stringSyntax.is_string_literal (rand tm)

  fun is_trusted_rep_fn tm =
    if is_thy_const "hol2panCore" "w64_v" tm then true
    else if is_thy_const "hol2panCore" "w8_v" tm then true
    else if is_thy_const "hol2panCore" "bool_v" tm then true
    else if audit_compiler andalso is_thy_const "hol2panV2Core" "w16_v" tm then true
    else if audit_compiler andalso is_thy_const "hol2panV2Core" "w32_v" tm then true
    else if audit_compiler andalso is_thy_const "hol2panArena" "arena_status_v" tm then true
    else if is_comb tm then
      let val (f, args) = strip_comb tm in
        is_thy_const "hol2panCore" "pair_v" f andalso length args = 2 andalso
        is_trusted_rep_fn (el 1 args) andalso is_trusted_rep_fn (el 2 args)
      end
    else if is_abs tm then
      let
        val (r_var, body) = dest_abs tm
        val r_ty = type_of r_var
        val ctors = TypeBase.constructors_of r_ty handle HOL_ERR _ => []
        val acc_defs = TypeBase.accessors_of r_ty handle HOL_ERR _ => []
      in
        if length ctors = 1 andalso not (null acc_defs) andalso is_comb body andalso
           is_thy_const "panSem" "RStruct" (rator body) then
          (let
             val (elems, _) = listSyntax.dest_list (rand body)
             val acc_consts = map (fn th => rator (lhs (snd (strip_forall (concl th))))) acc_defs
           in
             length elems = length acc_consts andalso
             ListPair.all (fn (el_tm, acc_c) =>
               is_comb el_tm andalso
               let val (ef, ea) = dest_comb el_tm in
                 is_trusted_rep_fn ef andalso is_comb ea andalso
                 same_const (rator ea) acc_c andalso Term.aconv (rand ea) r_var
               end) (elems, acc_consts)
           end handle HOL_ERR _ => false)
        else if audit_compiler andalso length ctors >= 2 andalso
                List.all (fn c => type_of c = r_ty) ctors andalso
                is_comb body andalso is_thy_const "panSem" "Val" (rator body) then
          (let
             val inner = rand body
             val _ = if is_comb inner andalso is_thy_const "panSem" "Word" (rator inner)
                     then () else raise mk_HOL_ERR "" "" ""
             val (cf, cargs) = strip_comb (rand inner)
             val case_c = TypeBase.case_const_of r_ty
             val tag_tms = tl cargs
             fun check_tags _ [] = true
               | check_tags i (t::ts) =
                   type_of t = ``:word64`` andalso
                   (Arbnum.toInt (wordsSyntax.dest_word_literal t) = i handle _ => false) andalso
                   check_tags (i + 1) ts
           in
             same_const cf case_c andalso length cargs = 1 + length ctors andalso
             Term.aconv (hd cargs) r_var andalso check_tags 0 tag_tms
           end handle HOL_ERR _ => false)
        else false
      end
    else false

  val wcet_th = DB.fetch prog_thy_name wcet_thm_name
    handle e => die ("missing WCET theorem " ^ prog_thy_name ^ "." ^ wcet_thm_name)
  val _ = check_tag (prog_thy_name ^ "." ^ wcet_thm_name) wcet_th
  val (bvars, body_imp) = strip_forall (Thm.concl wcet_th)
  val _ = if length bvars >= 2 then () else die "WCET_TOO_FEW_QUANTIFIERS"
  val s_var = List.last bvars
  val arg_vars = List.take (bvars, length bvars - 1)
  val ffi_ty =
    case total dest_thy_type (type_of s_var) of
      SOME {Thy = "panSem", Tyop = "state", Args = [wty, fty]} =>
        if wty = ``:64`` then fty else die "WCET_STATE_NOT_64BIT"
    | _ => die "WCET_LAST_VAR_NOT_PANSEM_STATE"
  val (ant_tm, ex_tm) = dest_imp body_imp
    handle HOL_ERR _ => die "WCET_NOT_IMPLICATION"
  val ants = strip_conj ant_tm
  val s_clk_tm    = mk_comb (inst [alpha |-> ffi_ty] state_clock_c, s_var)
  val s_locals_tm = mk_comb (inst [alpha |-> ffi_ty] state_locals_c, s_var)
  val s_code_tm   = mk_comb (inst [alpha |-> ffi_ty] state_code_c, s_var)
  val ge_c = prim_mk_const {Thy = "arithmetic", Name = ">="}

  fun is_arg_var v = List.exists (fn a => Term.aconv a v) arg_vars

  fun check_local_val val_tm =
    if is_comb val_tm then
      let val (ef, ea) = dest_comb val_tm in
        if is_trusted_rep_fn ef andalso is_arg_var ea then true
        else if is_thy_const "panSem" "RStruct" ef orelse
                (audit_compiler andalso is_thy_const "panSem" "Val" ef) then
          List.exists (fn a => is_trusted_rep_fn (mk_abs (a, val_tm))) arg_vars
        else false
      end
    else false

  val clock_opt  : (term * int) option ref = ref NONE
  val local_keys : term list ref = ref []
  val code_keys  : term list ref = ref []
  val code_reqs  : (term * term * term * term) list ref = ref []

  fun check_ant a =
    let val (f, args) = strip_comb a in
      if same_const f ge_c andalso length args = 2 andalso Term.aconv (el 1 args) s_clk_tm then
        let
          val _ = case !clock_opt of SOME _ => die "WCET_DUPLICATE_CLOCK_BOUND" | NONE => ()
          val k_tm = el 2 args
          val k_num = numSyntax.dest_numeral k_tm
            handle HOL_ERR _ => die "WCET_CLOCK_BOUND_NOT_CONCRETE_NUMERAL"
          val k_int = Arbnum.toInt k_num
        in
          if k_int >= 1 then clock_opt := SOME (k_tm, k_int)
          else die "WCET_CLOCK_BOUND_ZERO (K must be >= 1; s.clock = 0 escape banned)"
        end
      else if is_eq a then
        let
          val (l, r) = dest_eq a
          val (lf, largs) = strip_comb l
        in
          if is_thy_const "finite_map" "FLOOKUP" lf andalso length largs = 2
             andalso Term.aconv (el 1 largs) s_locals_tm then
            let
              val key_tm = el 2 largs
              val _ = if is_mlstr_lit key_tm then () else die "WCET_LOCAL_KEY_NOT_LITERAL"
              val _ = if List.exists (fn k => Term.aconv k key_tm) (!local_keys)
                      then die "WCET_DUPLICATE_LOCAL_KEY" else ()
              val val_tm = optionSyntax.dest_some r
                handle HOL_ERR _ => die "WCET_LOCAL_RHS_NOT_SOME"
              val _ = if check_local_val val_tm then () else die "WCET_UNTRUSTED_LOCAL_ENC"
            in
              local_keys := key_tm :: (!local_keys)
            end
          else if is_thy_const "finite_map" "FLOOKUP" lf andalso length largs = 2
                  andalso Term.aconv (el 1 largs) s_code_tm then
            let
              val fn_tm = el 2 largs
              val _ = if is_mlstr_lit fn_tm then () else die "WCET_CODE_KEY_NOT_LITERAL"
              val _ = if List.exists (fn k => Term.aconv k fn_tm) (!code_keys)
                      then die "WCET_DUPLICATE_CODE_KEY" else ()
              val triple_tm = optionSyntax.dest_some r
                handle HOL_ERR _ => die "WCET_CODE_RHS_NOT_SOME"
              val (ps_tm, rest_p) = pairSyntax.dest_pair triple_tm
                handle HOL_ERR _ => die "WCET_CODE_RHS_NOT_TRIPLE"
              val (b_tm, rsh_tm) = pairSyntax.dest_pair rest_p
                handle HOL_ERR _ => die "WCET_CODE_RHS_NOT_TRIPLE"
            in
              code_keys := fn_tm :: (!code_keys);
              code_reqs := (fn_tm, ps_tm, b_tm, rsh_tm) :: (!code_reqs)
            end
          else die ("WCET_UNEXPECTED_ANTECEDENT: " ^ term_to_string a)
        end
      else die ("WCET_UNEXPECTED_ANTECEDENT: " ^ term_to_string a)
    end
  val _ = List.app check_ant ants
  val (k_tm, k_int) =
    case !clock_opt of
      SOME p => p
    | NONE => die "WCET_MISSING_CONCRETE_CLOCK_BOUND (s.clock >= K with concrete K >= 1 required)"

  val (s'_var, ex_body) = dest_exists ex_tm
    handle HOL_ERR _ => die "WCET_CONCL_NOT_EXISTS_S'"
  val ex_conjs = strip_conj ex_body
  val _ = if length ex_conjs = 3 then ()
          else die ("WCET_CONCL_CONJUNCT_COUNT_MISMATCH (expected 3, got " ^
                    Int.toString (length ex_conjs) ^ ")")
  val c1 = el 1 ex_conjs
  val c2 = el 2 ex_conjs
  val c3 = el 3 ex_conjs
  (* c1: panSem$evaluate (pan_body, s) = (SOME (panSem$Return ret_v), s') *)
  val (c1_l, c1_r) = dest_eq c1
    handle HOL_ERR _ => die "WCET_CONJ1_NOT_EQ (res <> SOME Error escape banned)"
  val (ev_f, ev_args) = strip_comb c1_l
  val _ = if is_thy_const "panSem" "evaluate" ev_f andalso length ev_args = 1 then ()
          else die "WCET_CONJ1_LHS_NOT_PANSEM_EVALUATE"
  val (ev_body, ev_st) = pairSyntax.dest_pair (hd ev_args)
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
  (* Strict allowlist for trusted injective value encoders (bans named constants / K / partial records) *)
  val _ = if is_trusted_rep_fn rep_fn then ()
          else die "WCET_UNTRUSTED_REP_FN"
  (* c2: s'.clock >= s.clock - K *)
  val s'_clk_tm = mk_comb (inst [alpha |-> el 2 (#Args (dest_thy_type (type_of s'_var)))] state_clock_c,
                           s'_var)
  val expected_c2 = ``^(s'_clk_tm) >= ^(s_clk_tm) - ^(k_tm)``
  val _ = if Term.aconv c2 expected_c2 then ()
          else die "WCET_CONJ2_CLOCK_BOUND_MISMATCH"
  (* c3: hol2panCore$same_non_locals s' s *)
  val snl_c = inst [alpha |-> ffi_ty] snl_base_c
  val expected_c3 = list_mk_comb (snl_c, [s'_var, s_var])
  val _ = if Term.aconv c3 expected_c3 then ()
          else die "WCET_CONJ3_SAME_NON_LOCALS_MISMATCH"

  (* Compile-time binding: ev_body and EVERY FLOOKUP s.code callee MUST match compiled pan_code! *)
  fun body_matches b1 b2 =
    Term.aconv b1 b2 orelse Term.aconv (unfold_prog_const b1) (unfold_prog_const b2)
  val matching_fn =
    List.find (fn (_, _, c_body, _) => body_matches ev_body c_body) compiled_fns
  val (matched_fn_nm, matched_ps_tm, _, _) =
    case matching_fn of
      SOME entry => entry
    | NONE => die "WCET_BODY_NOT_COMPILED"
  val _ = if Term.aconv matched_fn_nm main_callee_tm then ()
          else die "WCET_MAIN_CALLEE_MISMATCH (canonical main does not call WCET-certified step function)"
  val matched_param_keys =
    map (fst o pairSyntax.dest_pair) (fst (listSyntax.dest_list matched_ps_tm))
    handle HOL_ERR _ => die "WCET_COMPILED_PARAMS_MALFORMED"
  val _ = List.app (fn lk =>
    if List.exists (fn pk => Term.aconv lk pk) matched_param_keys then ()
    else die ("WCET_LOCAL_NOT_PARAM: " ^ term_to_string lk)
  ) (!local_keys)
  val _ = List.app (fn (fn_tm, ps_tm, b_tm, rsh_tm) =>
    if List.exists (fn (c_nm, c_ps, c_body, c_rsh) =>
         Term.aconv fn_tm c_nm andalso Term.aconv ps_tm c_ps andalso
         body_matches b_tm c_body andalso Term.aconv rsh_tm c_rsh) compiled_fns
    then ()
    else die ("WCET_CALLEE_NOT_COMPILED: " ^ term_to_string fn_tm)
  ) (!code_reqs)
in
  k_int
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
