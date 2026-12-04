Theory packetHeader
Ancestors
  releaseExamples panLang panSem
Libs
  preamble hol2panTransLib

Definition vlan_identifier_def:
  vlan_identifier (hi:word8) (lo:word8) =
    (releaseExamples$read_be16 hi lo) && (0x0FFFw:word16)
End

(* Register the original decoder in this translation session. Its declaration
   in packetHeader is exactly the one installed into the caller's code map. *)
val helper = hol2panTransLib.translate_def releaseExamplesTheory.read_be16_def;
val caller = hol2panTransLib.translate_def vlan_identifier_def;

fun certificate (r : hol2panTransLib.trans_result) = (#entry_thm r, #wcet_thm r);
val _ = hol2panTransLib.linked_declarations (map certificate [helper, caller]);
val _ = (hol2panTransLib.linked_declarations [certificate caller]; raise Fail "accepted missing decoder")
        handle hol2panTransLib.Hol2PanReject "hol2panTransLib rejected input: missing Pancake helper: read_be16" => ();

Definition vlan_state_def:
  vlan_state hi lo (s:(64,'ffi) panSem$state) =
    s with <| clock := 3;
              locals := FEMPTY |+ («p0_hi»,w8_v hi) |+ («p1_lo»,w8_v lo);
              code := FEMPTY |++ panLang$functions [packetHeader$read_be16_pan_decl] |>
End

Theorem decoder_installed:
  ∀hi lo s.
    FLOOKUP (vlan_state hi lo s).code «read_be16» =
      SOME ([(«p0_hi»,One); («p1_lo»,One)], packetHeader$read_be16_pan_body, One)
Proof
  simp [vlan_state_def, #entry_thm helper, FUPDATE_LIST_THM, FLOOKUP_UPDATE]
QED

Theorem vlan_identifier_returns:
  ∀hi lo (s:(64,'ffi) panSem$state).
    FST (panSem$evaluate (vlan_identifier_pan_body, vlan_state hi lo s)) =
      SOME (panSem$Return (w16_v (vlan_identifier hi lo)))
Proof
  rpt gen_tac
  \\ qspecl_then [`hi`, `lo`, `vlan_state hi lo s`] mp_tac (#wcet_thm caller)
  \\ simp [decoder_installed, vlan_state_def, #entry_thm helper,
           FUPDATE_LIST_THM, FLOOKUP_UPDATE]
  \\ metis_tac [pairTheory.FST]
QED

Theorem tagged_boundary:
  ∀s:(64,'ffi) panSem$state.
    FST (panSem$evaluate (vlan_identifier_pan_body, vlan_state 0xBFw 0xFFw s)) =
      SOME (panSem$Return (w16_v 0x0FFFw))
Proof
  simp [vlan_identifier_returns, vlan_identifier_def, releaseExamplesTheory.read_be16_def]
  \\ EVAL_TAC
QED

(* Independently execute the actual AST with the declared helper installed.
   Removing it from the very same state must produce the modeled call error. *)
val _ = computeLib.add_funs [#body_def helper, #decl_def helper, #body_def caller];
val sample = ``vlan_state 0xBFw 0xFFw (ARB:(64,unit) panSem$state)``;
fun run_sample s = EVAL ``FST (panSem$evaluate (vlan_identifier_pan_body,^s))``;
val execution = run_sample sample;
val expected = EVAL ``SOME (panSem$Return (w16_v 0x0FFFw)) : 64 panSem$result option``;
val _ = if aconv (rhs (concl execution)) (rhs (concl expected)) then ()
        else raise Fail "incorrect packet-header result";
val _ = save_thm ("tagged_model_evaluation", execution);
val missing = run_sample ``^sample with code := FEMPTY``;
val _ = if aconv (rhs (concl missing)) ``SOME panSem$Error : 64 panSem$result option`` then ()
        else raise Fail "missing packet decoder did not produce Error";
val _ = save_thm ("missing_decoder_evaluation", missing);

val _ = case OS.Process.getEnv "HOL2PAN_PACKET_OUT" of NONE => ()
  | SOME path => let
      val out = TextIO.openOut path
      val facts = [vlan_identifier_def, #body_def helper, #entry_thm helper,
                   #body_def caller, #decl_def caller, #wcet_thm caller, vlan_state_def,
                   decoder_installed, vlan_identifier_returns, tagged_boundary, execution, missing]
    in
      List.app (fn th => TextIO.output (out, Parse.thm_to_string th ^ "\n")) facts;
      TextIO.closeOut out
    end;
