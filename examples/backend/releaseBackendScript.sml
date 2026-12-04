Theory releaseBackend
Ancestors
  releaseExamples panSem pan_to_word
Libs
  preamble

(* A public Pancake entry convention. The second declaration is precisely the
   one generated for bump8 in the source-level demonstration. *)
Definition main_decl_def:
  main_decl = panLang$Function <|name := «main»; inline := F; export := F;
    params := []; body := panLang$Call NONE «bump8» [panLang$Const 255];
    return := One|>
End

Definition byte_program_def:
  byte_program = [main_decl; releaseExamples$bump8_pan_decl]
End

(* Use the declaration installer, then make the same initial call used by
   panSem$semantics. Three ticks pay for two calls and the generated Tick.
   The caller may choose every other field of the initial state. *)
Definition entry_result_def:
  entry_result (s:(64,'ffi) panSem$state) k =
    case panSem$evaluate_decls
           (s with <|code := FEMPTY; structs := []; clock := k|>) byte_program of
      NONE => NONE
    | SOME t => FST (panSem$evaluate (panLang$Call NONE «main» [],t))
End

val generated_defs = [releaseExamplesTheory.bump8_pan_decl_def,
                      releaseExamplesTheory.bump8_pan_body_def,
                      releaseExamplesTheory.bump8_def];
val _ = computeLib.add_funs generated_defs;

Theorem entry_returns_bump8:
  ∀s:(64,'ffi) panSem$state.
    entry_result s 3 = SOME (panSem$Return (w8_v (releaseExamples$bump8 255w)))
Proof
  Cases >> EVAL_TAC
QED

(* Keep the left side in terms of byte_program. The saved equality binds the
   evaluated compiler result to the declaration in the example theory. *)
val compile_call = “pan_to_word$compile_prog asm$ARMv8 byte_program”;
val compilation = save_thm ("byte_program_to_word", EVAL compile_call);
val compiled = rhs (concl compilation);
val (functions, _) = listSyntax.dest_list compiled;
val _ = if length functions = 3 then ()
        else raise Fail "expected three wordLang function bodies";
val _ = if null (hyp compilation) then () else raise Fail "open compiler equation";

(* Removing the entry point causes compile_top to discard the input. This
   prevents a vacuous "compiled successfully" demonstration with empty code. *)
Theorem no_entry_no_functions:
  pan_to_word$compile_prog asm$ARMv8 [releaseExamples$bump8_pan_decl] = []
Proof
  EVAL_TAC
QED

val _ = case OS.Process.getEnv "HOL2PAN_BACKEND_OUT" of
  NONE => ()
| SOME path => let
    val out = TextIO.openOut path
    fun emit th = TextIO.output (out, Parse.thm_to_string th ^ "\n")
  in
    List.app emit [byte_program_def, main_decl_def, entry_result_def, entry_returns_bump8,
                   compilation, no_entry_no_functions];
    TextIO.closeOut out
  end;
