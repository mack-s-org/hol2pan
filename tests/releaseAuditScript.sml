Theory releaseAudit
Ancestors
  packetHeader releaseExamples panSem hol2panCore
Libs
  preamble hol2panTransLib

(* A second specification of the certificate at the consumer boundary. *)
val expected = ``∀(x:word8) (s:(64,'ffi) panSem$state).
  s.clock ≥ 1 ∧ FLOOKUP s.locals «p0_x» = SOME (w8_v x) ⇒
  ∃s'. panSem$evaluate (releaseExamples$bump8_pan_body,s) =
       (SOME (panSem$Return (w8_v (releaseExamples$bump8 x))),s') ∧
       s'.clock ≥ s.clock - 1 ∧ same_non_locals s' s``;
val cert = releaseExamplesTheory.bump8_pan_wcet;
fun matches goal th = null (hyp th) andalso Term.aconv goal (concl th);
fun require msg b = if b then () else raise Fail msg;
val _ = require "wrong bump8 theorem" (matches expected cert);

val packet_goal = ``∀(hi:word8) (lo:word8) (s:(64,'ffi) panSem$state).
  s.clock ≥ 3 ∧ FLOOKUP s.locals «p0_hi» = SOME (w8_v hi) ∧
  FLOOKUP s.locals «p1_lo» = SOME (w8_v lo) ∧
  FLOOKUP s.code «read_be16» = SOME ([(«p0_hi»,One); («p1_lo»,One)],
                                     packetHeader$read_be16_pan_body, One) ⇒
  ∃s'. panSem$evaluate (packetHeader$vlan_identifier_pan_body,s) =
       (SOME (panSem$Return (w16_v (packetHeader$vlan_identifier hi lo))),s') ∧
       s'.clock ≥ s.clock - 3 ∧ same_non_locals s' s``;
val packet_cert = packetHeaderTheory.vlan_identifier_pan_wcet;
val _ = require "wrong VLAN caller certificate" (matches packet_goal packet_cert);
val wrong_helper = Term.subst
  [``packetHeader$read_be16_pan_body`` |-> ``releaseExamples$read_be16_pan_body``] packet_goal;
val _ = require "accepted a different installed helper body" (not (matches wrong_helper packet_cert));

(* Plausible but invalid certificates must fail the same consumer check. *)
val _ = require "accepted an extra premise"
  (not (matches expected (DISCH F cert)));
val _ = require "accepted an open theorem"
  (not (matches expected (ADD_ASSUM F cert)));
val changed_body = Term.subst
  [Parse.Term [QUOTE "releaseExamples$bump8_pan_body"] |->
   Parse.Term [QUOTE "panLang$Return (panLang$Const 1)"]] expected;
val _ = require "accepted another target body" (not (matches changed_body cert));

Definition skip_byte_def:
  skip_byte (x:word8) = x
End
val changed_source = Term.subst
  [Parse.Term [QUOTE "releaseExamples$bump8"] |-> Parse.Term [QUOTE "skip_byte"]] expected;
val _ = require "accepted same-typed source substitution" (not (matches changed_source cert));

(* A concrete counterexample to removing the byte mask. *)
Theorem unmasked_add_disagrees:
  ∀s:(64,'ffi) panSem$state.
    FST (panSem$evaluate
      (panLang$Return (Op Add [Var Local «p0_x»; Const 1]), bump8_state 255w s)) =
      SOME (panSem$Return (w64_v 256w)) ∧
    w64_v 256w ≠ w8_v (bump8 255w)
Proof
  gen_tac
  \\ simp [bump8_state_def, bump8_def, panSemTheory.evaluate_def,
        panSemTheory.eval_def, w8_v_def, w64_v_def,
        FLOOKUP_UPDATE, wordSemTheory.word_op_def]
  \\ EVAL_TAC
QED

Definition bad_list_def:
  bad_list (xs:word8 list) = xs
End
Definition bad_shift_def:
  bad_shift (w:word8) = w ≪ 1
End
Definition bad_wide_shift_def:
  bad_wide_shift (w:word64) = w ≪ 64
End
Definition bad_fuel_def:
  bad_fuel (n:num) (x:word64) = FUNPOW (λa. a + 1w) n x
End
Definition bad_rec_def:
  (bad_rec 0 = (0w:word64)) ∧ (bad_rec (SUC n) = bad_rec n + 1w)
End

fun rejected th =
  ((ignore (hol2panTransLib.translate_def th); false)
   handle hol2panTransLib.Hol2PanReject _ => true);
val _ = List.app (fn th => require "accepted unsupported equation" (rejected th))
  [bad_list_def, bad_fuel_def, bad_rec_def, bad_shift_def, bad_wide_shift_def,
   ADD_ASSUM F releaseExamplesTheory.bump8_def,
   SPECL [Parse.Term [QUOTE "x:word64"], Parse.Term [QUOTE "x:word64"]]
         releaseExamplesTheory.choose_word_def];

(* Same short name in two theories, with different definitions. *)
Definition identity_word_def:
  identity_word (x:word64) = x + 1w
End
val _ = hol2panTransLib.translate_def releaseExamplesTheory.identity_word_def;
val _ = require "accepted ambiguous helper name" (rejected identity_word_def);
val _ = require "accepted another source function"
  (not (matches expected releaseExamplesTheory.identity_word_pan_wcet));

(* The two theories generated separate decoder bodies under the same name. *)
val foreign_decoder = (releaseExamplesTheory.read_be16_pan_entry,
                       releaseExamplesTheory.read_be16_pan_wcet);
val packet_decoder = (packetHeaderTheory.read_be16_pan_entry, packetHeaderTheory.read_be16_pan_wcet);
val packet_caller = (packetHeaderTheory.vlan_identifier_pan_entry, packet_cert);
val _ = hol2panTransLib.linked_declarations [packet_decoder, packet_caller];
val _ = List.app (fn bundle =>
  (hol2panTransLib.linked_declarations bundle; raise Fail "accepted conflicting decoder")
  handle hol2panTransLib.Hol2PanReject "hol2panTransLib rejected input: conflicting Pancake entry: read_be16" => ())
  [[foreign_decoder, packet_decoder], [foreign_decoder, packet_caller]];

val _ = (hol2panTransLib.linked_declarations [(#1 foreign_decoder, #2 packet_decoder)];
         raise Fail "accepted mismatched certificate")
        handle hol2panTransLib.Hol2PanReject
          "hol2panTransLib rejected input: entry and certificate must identify the same generated body" => ();

Definition typed_echo_def:
  typed_echo (x:'a) = x
End
val echo_byte = INST_TYPE [“:'a” |-> “:word8”] typed_echo_def;
val echo_pair = INST_TYPE [“:'a” |-> “:word8 # word8”] typed_echo_def;
val _ = hol2panTransLib.translate_def echo_byte;
val _ = (hol2panTransLib.translate_def echo_pair; raise Fail "accepted conflicting specialization")
        handle hol2panTransLib.Hol2PanReject "hol2panTransLib rejected input: ambiguous Pancake function name: typed_echo" => ();

Definition audit_bias_def:
  audit_bias = (3w:word64)
End
Definition audit_uses_bias_def:
  audit_uses_bias (x:word64) = x + audit_bias
End
val _ = hol2panTransLib.translate_def audit_bias_def;
val _ = (hol2panTransLib.translate_def audit_uses_bias_def; raise Fail "accepted nullary helper")
        handle hol2panTransLib.Hol2PanReject msg =>
          require "wrong nullary helper diagnostic" (String.isSubstring "zero-argument helper" msg);

Definition audit_difference_def:
  audit_difference (x:word64) y = x - y
End
val diff_eq = SPEC_ALL audit_difference_def;
val (_, diff_args) = strip_comb (lhs (concl diff_eq));
val _ = hol2panTransLib.translate_def (GENL (rev diff_args) diff_eq);

(* Reconstruct each complete public contract without translator metadata.
   Arguments, result encoders and bounds in this table are review inputs. *)
local
  val contracts = [
    ("bump8", [("x",8)], 8, 1),
    ("choose_word", [("x",64),("limit",64)], 64, 1),
    ("iterate4", [("x",64)], 64, 5),
    ("iterate16", [("x",64)], 64, 17),
    ("read_be16", [("hi",8),("lo",8)], 16, 1),
    ("advance", [("x",64)], 64, 5),
    ("identity_word", [("x",64)], 64, 1)
  ];

  fun encoding 8 = "hol2panCore$w8_v"
    | encoding 16 = "hol2panV2Core$w16_v"
    | encoding 64 = "hol2panCore$w64_v"
    | encoding _ = raise Fail "unexpected encoder in the review table";

  fun agrees (name, args, resultWidth, ticks) =
    let
      val source = "releaseExamples$" ^ name
      val typedArgs = map (fn (x,w) => "(" ^ x ^ ":word" ^ Int.toString w ^ ")") args
      fun localLookup (i,(x,w)) =
        "FLOOKUP s.locals «p" ^ Int.toString i ^ "_" ^ x ^ "» = SOME (" ^
        encoding w ^ " " ^ x ^ ")"
      val lookups = ListPair.map localLookup (List.tabulate (length args, fn i => i), args)
      val bound = Int.toString ticks
      val application = String.concatWith " " (source :: map fst args)
      val text = "∀" ^ String.concatWith " " typedArgs ^ " (s:(64,'ffi) panSem$state). " ^
        String.concatWith " ∧ " (("s.clock ≥ " ^ bound) :: lookups) ^
        " ⇒ ∃s'. panSem$evaluate (" ^ source ^ "_pan_body,s) = (SOME (panSem$Return (" ^
        encoding resultWidth ^ " (" ^ application ^ "))),s') ∧ s'.clock ≥ s.clock - " ^
        bound ^ " ∧ hol2panCore$same_non_locals s' s"
      val th = DB.fetch "releaseExamples" (name ^ "_pan_wcet")
    in matches (Parse.Term [QUOTE text]) th end;
in
  val _ = List.app (fn row as (name,_,_,_) =>
    require ("certificate mismatch for " ^ name) (agrees row)) contracts;
  val _ = require "accepted the wrong iteration bound"
    (not (agrees ("iterate4", [("x",64)], 64, 6)));
end;
