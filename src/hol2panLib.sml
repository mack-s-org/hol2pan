(*
  hol2panLib: Public 1-Line Certifying HOL4 -> Pancake Developer API.

  Usage:
    val res = hol2panLib.pan_translate f_def;
*)
structure hol2panLib =
struct

exception Hol2PanReject = hol2panCheck.Hol2PanReject;

type pan_result = hol2panProg.pan_result;

val pan_check     = hol2panCheck.check_def hol2panExp.is_registered_helper;
val pan_translate = hol2panProg.pan_translate;
val get_ty_info   = hol2panType.get_ty_info;

end;
