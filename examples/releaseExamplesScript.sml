Theory releaseExamples
Ancestors
  hol2panCore hol2panLoop hol2panV2Core hol2panArena panSem panLang
Libs
  preamble hol2panTransLib

(* Each equation is the actual input to translate_def. *)
Definition bump8_def:
  bump8 (x:word8) = x + 1w
End

Definition choose_word_def:
  choose_word (x:word64) (limit:word64) = if x <₊ limit then x else limit
End

Definition iterate4_def:
  iterate4 (x:word64) = FUNPOW (λa. a + 3w) 4 x
End

(* The same step at a second bound permits a size and replay comparison. *)
Definition iterate16_def:
  iterate16 (x:word64) = FUNPOW (λa. a + 3w) 16 x
End

Definition read_be16_def:
  read_be16 (hi:word8) (lo:word8) : word16 =
    ((w2w hi : word16) ≪ 8) ‖ w2w lo
End

Definition count_until_def:
  (count_until 0 (x:word64) = x) ∧
  (count_until (SUC n) x = if x <₊ 10w then count_until n (x + 1w) else x)
End

Definition advance_def:
  advance (x:word64) = count_until 4 x
End

Definition identity_word_def:
  identity_word (x:word64) = x
End

val _ = hol2panTransLib.register_tailrec_def count_until_def;
val examples =
  [(bump8_def, [``255w:word8``], ``0w:word8``),
   (choose_word_def, [``11w:word64``, ``8w:word64``], ``8w:word64``),
   (iterate4_def, [``2w:word64``], ``14w:word64``),
   (iterate16_def, [``2w:word64``], ``50w:word64``),
   (read_be16_def, [``0xABw:word8``, ``0xCDw:word8``], ``0xABCDw:word16``),
   (advance_def, [``8w:word64``], ``10w:word64``),
   (identity_word_def, [``17w:word64``], ``17w:word64``)];

fun timed f x =
  let val start = Time.now ()
      val v = f x
  in (v, Time.toMicroseconds (Time.- (Time.now (), start))) end;

(* Evaluate the AST directly with a concrete clock and locals. The model
   leaves unrelated fields arbitrary. Compare both evaluations to a fixed
   expected value. This check is independent of the generated certificate. *)
fun sample (r : hol2panTransLib.trans_result) args want =
  let
    fun bind ((nm, info : hol2panTransLib.ty_info), arg) =
      pairSyntax.mk_pair (hol2panTransLib.mk_mlstr nm, mk_comb (#to_val_tm info, arg))
    val entries = ListPair.map bind (ListPair.zip (#param_names r, #param_infos r), args)
    val locals = finite_mapSyntax.list_mk_fupdate
      (``FEMPTY : mlstring |-> 64 panSem$v``, entries)
    val fuel = numSyntax.term_of_int (#wcet r)
    val state = ``(ARB:(64,unit) panSem$state) with <| clock := ^fuel; locals := ^locals |>``
    val _ = computeLib.add_funs [#body_def r]
    val body = #body_const r
    val (model, model_us) = timed EVAL ``FST (panSem$evaluate (^body, ^state))``
    val encoded = mk_comb (#to_val_tm (#ret_info r), want)
    val expected = rhs (concl (EVAL ``SOME (panSem$Return ^encoded)``))
    val source = EVAL (list_mk_comb (#hol_const r, args))
    val _ = if aconv (rhs (concl model)) expected andalso
               aconv (rhs (concl source)) (rhs (concl (EVAL want))) then ()
            else raise Fail ("model/source sample mismatch: " ^ #name r ^
                             " " ^ Parse.thm_to_string model)
  in (source, model, model_us) end;

fun translate (th, args, expected) =
  let
    val (_, check_us) = timed (hol2panTransLib.check_v2_def false) th
    val (r, generate_us) = timed hol2panTransLib.translate_def th
    val ast = rhs (concl (#body_def r))
    val (source, model, model_us) = sample r args expected
  in (th, r, check_us, generate_us, Term.term_size ast, source, model, model_us) end;

val products = map translate examples;

(* The witness works for every setting of memory and the other non-local fields. *)
Definition bump8_state_def:
  bump8_state (x:word8) (s:(64,'ffi) panSem$state) =
    s with <| clock := 1; locals := FEMPTY |+ («p0_x», w8_v x) |>
End

Theorem bump8_wrap:
  ∀s:(64,'ffi) panSem$state.
    FST (panSem$evaluate (bump8_pan_body, bump8_state 255w s)) =
      SOME (panSem$Return (w8_v 0w))
Proof
  gen_tac
  \\ qspecl_then [`255w`, `bump8_state 255w s`] mp_tac (theorem "bump8_pan_wcet")
  \\ simp [bump8_state_def, FLOOKUP_UPDATE, bump8_def]
  \\ metis_tac [pairTheory.FST]
QED

fun output_file key f =
  case OS.Process.getEnv key of NONE => ()
  | SOME path => let val out = TextIO.openOut path
                 in f (fn line => TextIO.output (out, line ^ "\n")); TextIO.closeOut out end;

val _ = output_file "HOL2PAN_DEMO_OUT" (fn emit =>
  (List.app (fn (th, r : hol2panTransLib.trans_result, _, _, _, source, model, _) =>
      List.app (emit o Parse.thm_to_string)
        [th, #body_def r, #decl_def r, #entry_thm r, #wcet_thm r, source, model]) products;
   emit (Parse.thm_to_string bump8_wrap)));

val _ = output_file "HOL2PAN_TIMINGS_OUT" (fn emit =>
  (emit "function,precheck_us,translate_including_proof_us,body_term_nodes,clock_bound,target_eval_us";
   List.app (fn (_, r : hol2panTransLib.trans_result, c, t, n, _, _, m) =>
      emit (String.concatWith "," [#name r, LargeInt.toString c, LargeInt.toString t,
                                   Int.toString n, Int.toString (#wcet r), LargeInt.toString m])) products));
