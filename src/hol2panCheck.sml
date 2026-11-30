(*
  hol2panCheck: Fast (<0.01s) Bounded-Subset Pre-Checker for hol2pan.

  Validates that a HOL4 function definition lies strictly inside the zero-GC
  bounded Pancake fragment BEFORE any proof synthesis runs, emitting clear
  human-readable diagnostics on unsupported types or constructs.
*)
structure hol2panCheck =
struct

open HolKernel boolLib;

exception Hol2PanReject of string;

val word64_ty = wordsSyntax.mk_int_word_type 64;
val word8_ty  = wordsSyntax.mk_int_word_type 8;
val max_shape_words = 32;

fun ty_str ty = PP.pp_to_string 100 Parse.pp_type ty;
fun tm_str tm = PP.pp_to_string 100 Parse.pp_term tm;

fun reject msg = raise Hol2PanReject ("hol2pan subset check failed: " ^ msg);

(* Check whether a type is a supported flat zero-GC value type, returning its word count. *)
fun check_value_type seen ty =
  if ty = word64_ty orelse ty = word8_ty orelse ty = bool then 1
  else if can pairSyntax.dest_prod ty then
    let
      val (t1, t2) = pairSyntax.dest_prod ty
      val n1 = check_value_type seen t1
      val n2 = check_value_type seen t2
    in n1 + n2 end
  else if is_vartype ty then
    reject ("polymorphic type variable '" ^ dest_vartype ty ^ "' is not allowed; instantiate to concrete word64/word8/bool/record types")
  else
    let
      val {Thy, Tyop, Args} = dest_thy_type ty
      val key = Thy ^ "$" ^ Tyop
    in
      if Thy = "min" andalso Tyop = "fun" then
        reject ("higher-order function/closure type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake")
      else if Thy = "list" andalso Tyop = "list" then
        reject ("dynamic list type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake; choose fixed-size tuples/records or static BaseAddr buffers")
      else if Thy = "option" andalso Tyop = "option" then
        reject ("option type (" ^ ty_str ty ^ ") is not in the flat zero-GC fragment; choose a (bool # value) pair or flat record")
      else if Thy = "num" andalso Tyop = "num" then
        reject ("unbounded :num type is forbidden as a runtime value; choose :word64/:word8 (concrete :num literals are allowed only in FUNPOW/shift counts)")
      else if Thy = "integer" orelse Thy = "realax" orelse Thy = "string" orelse Thy = "mlstring" then
        reject ("unbounded type (" ^ ty_str ty ^ ") is forbidden in zero-GC Pancake")
      else if List.exists (fn k => k = key) seen then
        reject ("recursive datatype (" ^ key ^ ") is forbidden in zero-GC Pancake")
      else if not (null Args) then
        reject ("parameterized datatype (" ^ ty_str ty ^ ") is unsupported; choose monomorphic flat Datatype records")
      else
        let
          val ctors = TypeBase.constructors_of ty
            handle HOL_ERR _ =>
              reject ("unsupported non-record type (" ^ ty_str ty ^ ")")
          val flds = TypeBase.fields_of ty
            handle HOL_ERR _ => []
        in
          if length ctors <> 1 orelse null flds then
            reject ("sum/enum/non-record datatype (" ^ ty_str ty ^ ") is unsupported; choose a single-constructor flat Datatype record or word64/word8/bool")
          else
            let
              val seen' = key :: seen
              val sz = List.foldl (fn ((_, fi : TypeBase.rcd_fieldinfo), acc) =>
                                     acc + check_value_type seen' (#ty fi)) 0 flds
            in
              sz
            end
        end
    end;

fun check_return_type ty =
  let
    val sz = check_value_type [] ty
  in
    if sz > max_shape_words then
      reject ("return type (" ^ ty_str ty ^ ") has " ^ Int.toString sz ^
              " words, exceeding Pancake's 32-word return limit")
    else sz
  end;

fun is_record_accessor c =
  let
    val (dom, rng) = dom_rng (type_of c)
    val accs = TypeBase.accessors_of dom handle HOL_ERR _ => []
  in
    List.exists (fn th =>
      let val l = lhs (snd (strip_forall (concl th)))
      in is_comb l andalso same_const (rator l) c end) accs
  end handle HOL_ERR _ => false;

fun is_record_updater c =
  let
    val (ft, rest) = dom_rng (type_of c)
    val (dom, rng) = dom_rng rest
    val _ = if dom = rng then () else raise mk_HOL_ERR "" "" ""
    val upds = TypeBase.updates_of dom handle HOL_ERR _ => []
  in
    List.exists (fn th =>
      let val l = lhs (snd (strip_forall (concl th)))
      in is_comb l andalso is_comb (rator l) andalso same_const (rator (rator l)) c end) upds
  end handle HOL_ERR _ => false;

fun is_record_ctor c =
  let
    val (_, rng) = strip_fun (type_of c)
    val ctors = TypeBase.constructors_of rng handle HOL_ERR _ => []
    val flds = TypeBase.fields_of rng handle HOL_ERR _ => []
  in
    length ctors = 1 andalso not (null flds) andalso same_const (hd ctors) c
  end handle HOL_ERR _ => false;

val allowed_word_ops = [
  ("words", "word_add"), ("words", "word_sub"), ("words", "word_mul"),
  ("words", "word_2comp"), ("words", "word_and"), ("words", "word_or"),
  ("words", "word_xor"), ("words", "word_1comp"),
  ("words", "word_lsl"), ("words", "word_lsr"), ("words", "word_asr"), ("words", "word_ror"),
  ("words", "word_lo"), ("words", "word_ls"), ("words", "word_hi"), ("words", "word_hs"),
  ("words", "word_lt"), ("words", "word_le"), ("words", "word_gt"), ("words", "word_ge"),
  ("words", "w2w"), ("words", "word_extract"), ("words", "word_bits")
];

fun mem_thy_name lst {Thy, Name, ...} =
  List.exists (fn (t, n) => t = Thy andalso n = Name) lst;

fun check_term helper_known bound tm =
  if is_var tm then
    if List.exists (fn v => aconv v tm) bound then
      ignore (check_value_type [] (type_of tm))
    else
      reject ("free variable '" ^ fst (dest_var tm) ^ "' is not bound by parameters or let")
  else if wordsSyntax.is_word_literal tm then
    let val ty = type_of tm in
      if ty = word64_ty orelse ty = word8_ty then ()
      else reject ("word literal of unsupported width (" ^ ty_str ty ^ "): " ^ tm_str tm ^ "; only :word64 and :word8 are supported")
    end
  else if aconv tm T orelse aconv tm F then ()
  else if boolSyntax.is_let tm then
    let
      val (f, arg) = boolSyntax.dest_let tm
      val _ = check_term helper_known bound arg
      fun walk_abs bnd t =
        if is_abs t then
          let val (v, body) = dest_abs t
              val _ = check_value_type [] (type_of v)
          in check_term helper_known (v :: bnd) body end
        else if pairSyntax.is_pabs t then
          let val (p, body) = pairSyntax.dest_pabs t
              val vs = free_vars p
              val _ = List.app (fn v => ignore (check_value_type [] (type_of v))) vs
          in check_term helper_known (vs @ bnd) body end
        else
          reject ("unsupported let form: " ^ tm_str tm)
    in walk_abs bound f end
  else if boolSyntax.is_cond tm then
    let val (c, t1, t2) = boolSyntax.dest_cond tm in
      check_term helper_known bound c;
      check_term helper_known bound t1;
      check_term helper_known bound t2;
      ignore (check_value_type [] (type_of tm))
    end
  else if pairSyntax.is_pair tm then
    let val (a, b) = pairSyntax.dest_pair tm in
      check_term helper_known bound a;
      check_term helper_known bound b
    end
  else if pairSyntax.is_fst tm orelse pairSyntax.is_snd tm then
    check_term helper_known bound (rand tm)
  else if boolSyntax.is_neg tm then
    check_term helper_known bound (boolSyntax.dest_neg tm)
  else if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm then
    let val (a, b) = if boolSyntax.is_conj tm then boolSyntax.dest_conj tm else boolSyntax.dest_disj tm in
      check_term helper_known bound a;
      check_term helper_known bound b
    end
  else if is_eq tm then
    let val (a, b) = dest_eq tm in
      ignore (check_value_type [] (type_of a));
      check_term helper_known bound a;
      check_term helper_known bound b
    end
  else if is_comb tm then
    let
      val (f, args) = strip_comb tm
    in
      if is_const f then
        let val info as {Thy, Name, ...} = dest_thy_const f in
          if Thy = "arithmetic" andalso Name = "FUNPOW" then
            (case args of
               [step_tm, k_tm, init_tm] =>
                 let
                   val k = numSyntax.int_of_term k_tm
                     handle HOL_ERR _ =>
                       reject ("FUNPOW iteration count must be a concrete numeric literal, got: " ^ tm_str k_tm)
                   val _ = if k < 0 then reject "negative FUNPOW count" else ()
                   val _ = check_value_type [] (type_of init_tm)
                   val _ = check_term helper_known bound init_tm
                 in
                   if is_abs step_tm then
                     let val (v, body) = dest_abs step_tm in
                       ignore (check_value_type [] (type_of v));
                       check_term helper_known (v :: bound) body
                     end
                   else if pairSyntax.is_pabs step_tm then
                     let val (p, body) = pairSyntax.dest_pabs step_tm
                         val vs = free_vars p
                     in
                       List.app (fn v => ignore (check_value_type [] (type_of v))) vs;
                       check_term helper_known (vs @ bound) body
                     end
                   else if is_const step_tm andalso helper_known step_tm then
                     ()
                   else
                     reject ("FUNPOW step must be a lambda or previously translated helper, got: " ^ tm_str step_tm)
                 end
             | _ => reject ("FUNPOW requires 3 arguments (step, count, init): " ^ tm_str tm))
          else if Thy = "words" andalso (Name = "word_lsl" orelse Name = "word_lsr"
                                         orelse Name = "word_asr" orelse Name = "word_ror") then
            (case args of
               [w_tm, n_tm] =>
                 (ignore (check_value_type [] (type_of w_tm));
                  check_term helper_known bound w_tm;
                  (ignore (numSyntax.int_of_term n_tm))
                  handle HOL_ERR _ =>
                    reject ("shift/rotate amount must be a concrete numeric literal: " ^ tm_str n_tm))
             | _ => reject ("shift/rotate requires 2 arguments: " ^ tm_str tm))
          else if Thy = "words" andalso Name = "w2w" then
            (case args of
               [w_tm] =>
                 let val src_ty = type_of w_tm
                     val dst_ty = type_of tm
                 in
                   if (src_ty = word8_ty orelse src_ty = word64_ty) andalso
                      (dst_ty = word8_ty orelse dst_ty = word64_ty) then
                     check_term helper_known bound w_tm
                   else
                     reject ("w2w only supports conversions between :word8 and :word64, got " ^
                             ty_str src_ty ^ " -> " ^ ty_str dst_ty)
                 end
             | _ => reject ("w2w expects 1 argument"))
          else if Thy = "words" andalso Name = "word_extract" then
            (case args of
               [hi_tm, lo_tm, w_tm] =>
                 (ignore (numSyntax.int_of_term hi_tm);
                  ignore (numSyntax.int_of_term lo_tm);
                  if type_of w_tm = word64_ty andalso (type_of tm = word8_ty orelse type_of tm = word64_ty) then
                    check_term helper_known bound w_tm
                  else
                    reject ("word_extract only supports :word64 -> :word8/:word64: " ^ tm_str tm))
             | _ => reject ("word_extract expects 3 arguments"))
          else if mem_thy_name allowed_word_ops info then
            (ignore (check_value_type [] (type_of tm));
             List.app (check_term helper_known bound) args)
          else if Thy = "pair" andalso Name = "UNCURRY" then
            let
              val (p, body) = pairSyntax.dest_pabs (hd args)
              val vs = free_vars p
            in
              List.app (fn v => ignore (check_value_type [] (type_of v))) vs;
              List.app (check_term helper_known bound) (tl args);
              check_term helper_known (vs @ bound) body
            end
          else if is_record_ctor f orelse is_record_accessor f then
            (ignore (check_value_type [] (type_of tm));
             List.app (check_term helper_known bound) args)
          else if is_record_updater f then
            let
              val rty = type_of tm
              val _ = check_value_type [] rty
              fun peel acc t =
                if is_comb t then
                  let val (hd_c, targs) = strip_comb t in
                    if is_const hd_c andalso is_record_updater hd_c then
                      (case targs of
                         [k_fn, r_tm] =>
                           if is_comb k_fn andalso same_const combinSyntax.K_tm (rator k_fn) then
                             peel ((hd_c, rand k_fn) :: acc) r_tm
                           else
                             reject ("record update requires `with field := val` (K val), got: " ^ tm_str t)
                       | _ => reject ("record update expects 2 arguments: " ^ tm_str t))
                    else (rev acc, t)
                  end
                else (rev acc, t)
              val (upds, base_tm) = peel [] tm
              val _ = List.app (fn (_, v_tm) => check_term helper_known bound v_tm) upds
            in
              if is_const base_tm andalso
                 let val {Thy = bt, Name = bn, ...} = dest_thy_const base_tm
                 in bt = "bool" andalso bn = "ARB" end then
                let
                  val req_upds = map (fn th => rator (rator (lhs (snd (strip_forall (concl th))))))
                                     (TypeBase.updates_of rty)
                  val all_set = List.all (fn rc => List.exists (fn (uc, _) => same_const uc rc) upds) req_upds
                in
                  if all_set then ()
                  else reject ("incomplete record literal (some fields left as ARB): " ^ tm_str tm)
                end
              else
                check_term helper_known bound base_tm
            end
          else if helper_known f then
            (ignore (check_value_type [] (type_of tm));
             List.app (check_term helper_known bound) args)
          else
            reject ("unsupported constant '" ^ Thy ^ "$" ^ Name ^ "' in: " ^ tm_str tm ^
                    " (translate helper functions first via hol2panLib.pan_translate, or stay within bounded word64/word8/bool/record/FUNPOW ops)")
        end
      else if is_abs f then
        reject ("unapplied/beta-unreduced lambda abstraction is forbidden (closures disallowed): " ^ tm_str tm)
      else
        reject ("higher-order application is forbidden in zero-GC Pancake: " ^ tm_str tm)
    end
  else
    reject ("unsupported lambda/closure term: " ^ tm_str tm);

fun check_def helper_known def_thm =
  let
    val eq_tm = snd (strip_forall (concl def_thm))
    val (lhs_tm, rhs_tm) = dest_eq eq_tm
      handle HOL_ERR _ => reject ("definition is not an equation: " ^ tm_str (concl def_thm))
    val (f_const, params) = strip_comb lhs_tm
    val _ = if is_const f_const then () else reject ("LHS head is not a constant: " ^ tm_str lhs_tm)
    val _ = if List.all is_var params then ()
            else reject ("function parameters must be plain variables (no pattern matching on LHS): " ^ tm_str lhs_tm)
    val _ = List.app (fn v => ignore (check_value_type [] (type_of v))) params
    val _ = check_return_type (type_of rhs_tm)
    val _ =
      if List.exists (fn c => same_const c f_const) (find_terms is_const rhs_tm) then
        reject ("recursive function '" ^ fst (dest_const f_const) ^
                "' is forbidden in bounded WCET Pancake; replace with bounded FUNPOW k loops instead")
      else ()
    val _ = check_term helper_known params rhs_tm
  in
    (f_const, params, rhs_tm)
  end;

end;
