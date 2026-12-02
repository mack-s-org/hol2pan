(*
  hol2pan — Automated Kernel-Verified Theorem Catalog Exporter.

  Loads all compiled hol2pan theories directly from HOL4 `.dat` theory files,
  audits every theorem and definition tag against the HOL4 kernel
  (HYP_COUNT=0, ORACLES=[DISK_THM], DIRECT_AXIOMS=[], exact 4 bool axioms),
  and emits a deterministic Markdown catalog to `HOL2PAN_CATALOG_OUT`
  (default: `docs/THEOREM_CATALOG.md`).
*)

open HolKernel Parse boolLib bossLib;

val _ = Parse.current_backend := PPBackEnd.raw_terminal;
val _ = Globals.linewidth := 100;
val _ = Globals.show_tags := false;
val _ = Globals.show_types := false;
val _ = Globals.show_assums := false;

fun die msg = (
  TextIO.output (TextIO.stdErr, "CATALOG_EXPORT_FAIL: " ^ msg ^ "\n");
  OS.Process.exit OS.Process.failure
);

val _ =
  case OS.Process.getEnv "HOL2PAN_CATALOG_LOADPATHS" of
    SOME s =>
      let val ps = String.tokens (fn c => c = #":") s
      in loadPath := ps @ (!loadPath) end
  | NONE => ();

val out_path =
  case OS.Process.getEnv "HOL2PAN_CATALOG_OUT" of
    SOME p => if size p > 0 then p else "docs/THEOREM_CATALOG.md"
  | NONE => "docs/THEOREM_CATALOG.md";

val roots_env =
  case OS.Process.getEnv "HOL2PAN_CATALOG_THEORIES" of
    SOME s => String.tokens (fn c => c = #"," orelse c = #" ") s
  | NONE =>
      (case OS.Process.getEnv "HOL2PAN_AUDIT_THEORY" of
         SOME t => if size t > 0 then [t] else ["hol2panCore", "hol2panLoop"]
       | NONE => ["hol2panCore", "hol2panLoop"]);

fun mem s xs = List.exists (fn x => x = s) xs;
fun add_unique x xs = if mem x xs then xs else x :: xs;

fun sort_strings xs =
  let
    fun insert x [] = [x]
      | insert x (y::ys) = if String.compare (x, y) <> GREATER then x::y::ys else y::insert x ys
  in List.foldl (fn (x, acc) => insert x acc) [] xs end;

fun sort_named_thms xs =
  let
    fun insert (p as (k, _)) [] = [p]
      | insert (p as (k, _)) ((q as (k', _))::ys) =
          if String.compare (k, k') <> GREATER then p::q::ys else q::insert p ys
  in List.foldl (fn (p, acc) => insert p acc) [] xs end;

val _ = List.app (fn t =>
  (load (t ^ "Theory"))
  handle e => die ("cannot load " ^ t ^ "Theory: " ^ General.exnMessage e)
) roots_env;

val closure =
  List.foldl (fn (root, acc) =>
    List.foldl (fn (t, a) => add_unique t a) acc (root :: Theory.ancestry root)
  ) [] roots_env;

val upstream_pancake_thys = [
  "pan_common", "pan_commonProps",
  "pan_globals", "pan_globalsProof",
  "pan_simp", "pan_simpProof",
  "pan_structs", "pan_structsProof",
  "pan_to_crep", "pan_to_crepProof",
  "pan_to_target", "pan_to_targetProof",
  "pan_to_word", "pan_to_wordProof",
  "pan_itree", "pan_itreeProps", "pan_itreeSem"
];

fun is_hol2pan_thy t =
  not (mem t upstream_pancake_thys) andalso
  (String.isPrefix "hol2pan" t orelse String.isPrefix "pan_" t orelse
   t = "panShimSpec" orelse t = "panFrameSpec" orelse t = "panCompileCv" orelse
   t = "panFrameRunner" orelse t = "panFrame16Runner" orelse t = "panFrame64Runner" orelse
   t = "panArm8Erasure" orelse t = "panShimProof" orelse t = "panSlotUtil" orelse
   t = "panCompileLift" orelse t = "panCompose" orelse
   t = "panBaremetalSpec" orelse t = "panBaremetalErasure" orelse
   t = "panBaremetalShimProof" orelse t = "panBaremetalCompose");

val owned_theories = sort_strings (List.filter is_hol2pan_thy closure);
val _ = if null owned_theories then die "no hol2pan theories in closure" else ();

val all_axioms =
  sort_strings (List.concat (map (fn thy => map (fn (nm, _) => thy ^ "." ^ nm) (DB.axioms thy)) closure));

val allowed_axioms =
  ["bool.BOOL_CASES_AX", "bool.ETA_AX", "bool.INFINITY_AX", "bool.SELECT_AX"];

val _ =
  if all_axioms = allowed_axioms then ()
  else die ("unexpected transitive axioms: " ^ String.concatWith ", " all_axioms);

val max_hyps = ref 0;
val all_oracles = ref ([] : string list);
val all_direct_axioms = ref ([] : string list);
val total_defs = ref 0;
val total_thms = ref 0;

fun inspect_thm ctx th =
  let
    val hcount = length (Thm.hyp th)
    val (ors, axs) = Tag.dest_tag (Thm.tag th)
    val ors_sorted = sort_strings ors
    val axs_sorted = sort_strings axs
  in
    if hcount > !max_hyps then max_hyps := hcount else ();
    List.app (fn o_nm => all_oracles := add_unique o_nm (!all_oracles)) ors_sorted;
    List.app (fn a_nm => all_direct_axioms := add_unique a_nm (!all_direct_axioms)) axs_sorted;
    if hcount <> 0 then die ("non-empty hypotheses in " ^ ctx)
    else if not (null axs_sorted) then die ("direct axiom tag in " ^ ctx ^ ": " ^ String.concatWith "," axs_sorted)
    else if not (List.all (fn x => x = "DISK_THM") ors_sorted) then
      die ("forbidden oracle tag in " ^ ctx ^ ": " ^ String.concatWith "," ors_sorted)
    else (hcount, ors_sorted, axs_sorted)
  end;

val _ = List.app (fn thy =>
  List.app (fn (nm, th) =>
    let
      val (ors, axs) = Tag.dest_tag (Thm.tag th)
    in
      if not (null axs) then die ("transitive direct axiom in " ^ thy ^ "." ^ nm)
      else if not (List.all (fn x => x = "DISK_THM") ors) then
        die ("transitive forbidden oracle in " ^ thy ^ "." ^ nm ^ ": " ^ String.concatWith "," ors)
      else ()
    end) (DB.definitions thy @ DB.theorems thy)
) closure;

fun fmt_list [] = "[]"
  | fmt_list xs = "[" ^ String.concatWith ", " xs ^ "]";

val summary_rows = ref ([] : string list);
val detail_blocks = ref ([] : string list);

val _ = List.app (fn thy =>
  let
    val defs = sort_named_thms (DB.definitions thy)
    val thms = sort_named_thms (DB.theorems thy)
    val nd = length defs
    val nt = length thms
    val _ = total_defs := !total_defs + nd
    val _ = total_thms := !total_thms + nt
    val _ = List.app (fn (nm, th) => ignore (inspect_thm (thy ^ "." ^ nm) th)) defs
    val _ = List.app (fn (nm, th) => ignore (inspect_thm (thy ^ "." ^ nm) th)) thms
    val row = "| `" ^ thy ^ "` | " ^ Int.toString nd ^ " | " ^ Int.toString nt ^ " | 0 | `[DISK_THM]` | `[]` |"
    val _ = summary_rows := !summary_rows @ [row]
    val thm_lines = map (fn (nm, _) => "- `" ^ nm ^ "`") thms
    val block =
      "### `" ^ thy ^ "` (" ^ Int.toString nd ^ " defs, " ^ Int.toString nt ^ " theorems)\n\n" ^
      String.concatWith "\n" thm_lines ^ "\n"
    val _ = detail_blocks := !detail_blocks @ [block]
  in () end
) owned_theories;

val md =
  "# hol2pan Theorem Catalog\n\n" ^
  "Auto-exported directly from compiled HOL4 `.dat` theory files.\n\n" ^
  "- **Root theories:** `" ^ String.concatWith "`, `" roots_env ^ "`\n" ^
  "- **Owned theories audited:** `" ^ Int.toString (length owned_theories) ^ "`\n" ^
  "- **Total definitions:** `" ^ Int.toString (!total_defs) ^ "`\n" ^
  "- **Total theorems:** `" ^ Int.toString (!total_thms) ^ "`\n" ^
  "- **Max hypotheses:** `" ^ Int.toString (!max_hyps) ^ "`\n" ^
  "- **Oracles:** `" ^ fmt_list (sort_strings (!all_oracles)) ^ "`\n" ^
  "- **Direct axioms:** `" ^ fmt_list (sort_strings (!all_direct_axioms)) ^ "`\n" ^
  "- **Transitive axioms:** `" ^ fmt_list all_axioms ^ "`\n\n" ^
  "## Theory Summary\n\n" ^
  "| Theory | Defs | Theorems | Max Hyps | Oracles | Direct Axioms |\n" ^
  "| --- | ---: | ---: | ---: | --- | --- |\n" ^
  String.concatWith "\n" (!summary_rows) ^ "\n\n" ^
  "## Exported Theorems\n\n" ^
  String.concatWith "\n" (!detail_blocks);

val os = TextIO.openOut out_path;
val _ = TextIO.output (os, md);
val _ = TextIO.closeOut os;
val _ = print ("CATALOG_EXPORT_OK theories=" ^ Int.toString (length owned_theories) ^
               " defs=" ^ Int.toString (!total_defs) ^
               " thms=" ^ Int.toString (!total_thms) ^ "\n");
val _ = OS.Process.exit OS.Process.success;
