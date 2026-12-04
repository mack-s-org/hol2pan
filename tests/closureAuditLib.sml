structure closureAuditLib =
struct
open HolKernel;

fun require msg b = if b then () else raise Fail msg;
val allowed = ["bool.BOOL_CASES_AX", "bool.ETA_AX", "bool.INFINITY_AX", "bool.SELECT_AX"];
val owned = ["releaseAudit", "releaseBackend", "packetHeader", "releaseExamples",
             "hol2panCore", "hol2panLoop", "hol2panV2Core", "hol2panArena"];

fun same_set xs ys = List.all (fn x => Lib.mem x ys) xs andalso
                     List.all (fn y => Lib.mem y xs) ys;
fun tags_ok (oracles, direct) =
  null direct andalso List.all (fn tag => tag = "DISK_THM") oracles;

val _ = require "accepted additional axiom" (not (same_set ("extra" :: allowed) allowed));
val _ = require "accepted extra proof tag" (not (tags_ok (["unapproved"], [])));
val _ = require "accepted directly tagged axiom" (not (tags_ok ([], ["extra"])));

fun check_theory thy =
  let fun check (name, th) =
        (require ("unexpected tag on " ^ thy ^ "." ^ name) (tags_ok (Tag.dest_tag (Thm.tag th)));
         if Lib.mem thy owned then
           require ("open theorem " ^ thy ^ "." ^ name) (null (hyp th))
         else ())
  in List.app check (DB.theorems thy @ DB.definitions thy) end;

fun audit final_roots =
  let
    val roots = Lib.mk_set (List.concat (map (fn r => r :: Theory.ancestry r) final_roots))
    val axioms = List.concat (map (fn thy =>
      map (fn (nm, _) => thy ^ "." ^ nm) (DB.axioms thy)) roots)
    val _ = require "unexpected ancestor axioms" (same_set axioms allowed)
    val _ = List.app check_theory roots
  in
    case OS.Process.getEnv "HOL2PAN_ANCESTRY_OUT" of NONE => ()
    | SOME path =>
        let val out = TextIO.openOut path
            val names = Lib.sort (fn a => fn b => String.compare (a, b) = LESS) roots
        in List.app (fn name => TextIO.output (out, name ^ "\n")) names;
           TextIO.closeOut out end
  end;
end
