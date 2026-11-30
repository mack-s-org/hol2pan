(*
  hol2panProg: Top-Level Function Translation, WCET Certificate Generation,
  and Pancake Function Declaration Synthesis.
*)
structure hol2panProg =
struct

open HolKernel Parse boolLib bossLib;
open panLangTheory panSemTheory hol2panCoreTheory hol2panLoopTheory;

type pan_result = {
  name        : string,
  hol_const   : term,
  body_const  : term,
  decl_const  : term,
  body_def    : thm,
  decl_def    : thm,
  wcet        : int,
  wcet_thm    : thm,
  param_types : hol_type list,
  ret_type    : hol_type,
  code_deps   : (string * term) list
};

val state_ty = hol2panExp.state_ty;

fun collect_code_deps s_tm hyps =
  let
    val flookup_code_c =
      ``finite_map$FLOOKUP : (panLang$funname |-> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape)) -> panLang$funname -> ((panLang$varname # panLang$shape) list # panLang$prog # panLang$shape) option``
    fun extract h =
      if is_eq h then
        let val l = lhs h in
          if is_comb l andalso is_comb (rator l) andalso
             same_const (rator (rator l)) flookup_code_c andalso
             aconv (rand (rator l)) ``^(s_tm).code``
          then
            let
              val fn_mlstr = rand l
              val fn_str = stringSyntax.fromHOLstring (rand fn_mlstr)
            in SOME (fn_str, rhs h, h) end
          else NONE
        end
      else NONE
  in
    List.mapPartial extract hyps
  end;

fun pan_translate (def_thm : thm) : pan_result =
  let
    val (f_const, params, rhs_tm) =
      hol2panCheck.check_def hol2panExp.is_registered_helper def_thm
    val fn_name = fst (dest_const f_const)
    val _ = hol2panExp.reset_fresh ()
    val norm_eq = hol2panExp.norm_term_conv rhs_tm
    val norm_rhs = rhs (concl norm_eq)

    val param_infos = map (hol2panType.get_ty_info o type_of) params
    val ret_info = hol2panType.get_ty_info (type_of rhs_tm)

    (* Distinct Pancake local parameter names ("p0_...", "p1_...") *)
    val param_names =
      List.tabulate (length params, fn i =>
        "p" ^ Int.toString i ^ "_" ^ fst (dest_var (List.nth (params, i))))
    val env =
      List.tabulate (length params, fn i =>
        (List.nth (params, i), List.nth (param_names, i), List.nth (param_infos, i)))

    val out_str = "_ret"
    val used_names = map (fst o dest_var) (params @ all_vars norm_rhs)
    fun fresh_typed_var base ty =
      let fun go n =
            let val nm = if n = 0 then base else base ^ Int.toString n in
              if List.exists (fn u => u = nm) used_names then go (n + 1)
              else mk_var (nm, ty)
            end
      in go 0 end
    val s_var = fresh_typed_var "s" state_ty
    val d_var = fresh_typed_var "_d_ret" ``:64 panSem$v``
    val s_dec_out =
      ``^(s_var) with <| clock := ^(s_var).clock - 1; locals := ^(s_var).locals |+ (^(hol2panExp.mk_mlstr out_str), ^(d_var)) |>``

    (* Translate normalized RHS on fresh state var s0 writing to out_str *)
    val s0_var = fresh_typed_var "_s0" state_ty
    val (k_body, p_body, th_body_raw) = hol2panExp.trans_prog s0_var env out_str norm_rhs
    val th_body_inst = INST [s0_var |-> s_dec_out] th_body_raw

    (* Rewrite param lookups from s_dec_out to s_var *)
    fun discharge_param (v_tm, nm_str, info : hol2panType.ty_info) t =
      let
        val val_tm = mk_comb (#to_val_tm info, v_tm)
        val old_h = hol2panExp.mk_flookup_local s_var nm_str val_tm
        val new_h = hol2panExp.mk_flookup_local s_dec_out nm_str val_tm
      in
        if List.exists (aconv new_h) (hyp t) then
          let
            val neq_th = hol2panExp.prove_str_neq nm_str out_str
            val eq_th = prove (mk_imp (old_h, new_h),
              simp [finite_mapTheory.FLOOKUP_UPDATE, neq_th])
          in PROVE_HYP (UNDISCH eq_th) t end
        else t
      end
    val th_body_a = List.foldl (fn (e, t) => discharge_param e t) th_body_inst env
    val same_dec = prove (list_mk_icomb (``hol2panCore$same_non_locals``, [s_dec_out, s_var]),
      simp [hol2panCoreTheory.same_non_locals_def])
    val th_body_b = PROVE_HYP same_dec (hol2panExp.discharge_frame_code s_var s_dec_out (concl same_dec) th_body_a)
    val th_body_gen = GEN d_var (DISCH (mk_eq (mk_icomb (``panSem$shape_of``, d_var), #shape_tm ret_info)) th_body_b)

    val k_total = k_body + 1
    val clk_hyp = ``^(s_var).clock >= ^(numSyntax.term_of_int k_body) + 1``
    val ret_sh_th = ISPEC norm_rhs (#shape_of_thm ret_info)
    val th_ret0 = MATCH_MP hol2panCoreTheory.prog_return_body
      (LIST_CONJ [#no_named_thm ret_info, ret_sh_th, #size_le_thm ret_info, th_body_gen, ASSUME clk_hyp])

    (* Fold norm_rhs back to rhs_tm and then to f params (single TRANS avoids REFL loop!) *)
    val app_eq = TRANS (SYM norm_eq) (SYM (SPECL params def_thm))
    val th_ret1 = PURE_ONCE_REWRITE_RULE [app_eq] th_ret0

    (* Reduce K + 1 to concrete numeral *)
    val k_plus_1_eq = numLib.REDUCE_CONV ``^(numSyntax.term_of_int k_body) + 1``
    val th_ret2 = PURE_REWRITE_RULE [k_plus_1_eq] th_ret1
    val clk_hyp_num = ``^(s_var).clock >= ^(numSyntax.term_of_int k_total)``
    val th_ret3 = PROVE_HYP (PURE_ONCE_REWRITE_RULE [SYM k_plus_1_eq] (ASSUME clk_hyp_num)) th_ret2

    (* Extract exact pan_body term and define f_pan_body & f_pan_decl in current theory *)
    val raw_body_tm =
      let
        val (_, ex_body) = dest_exists (concl th_ret3)
        val eval_eq = hd (strip_conj ex_body)
      in fst (pairSyntax.dest_pair (rand (lhs eval_eq))) end

    val body_name = fn_name ^ "_pan_body"
    val decl_name = fn_name ^ "_pan_decl"
    val body_def = Definition.new_definition (body_name ^ "_def",
      mk_eq (mk_var (body_name, ``:panLang$prog``), raw_body_tm))
    val body_const = lhs (concl body_def)

    val params_list_tm =
      listSyntax.mk_list (
        ListPair.map (fn (nm, info : hol2panType.ty_info) =>
          pairSyntax.mk_pair (hol2panExp.mk_mlstr nm, #shape_tm info))
          (param_names, param_infos),
        ``:panLang$varname # panLang$shape``)

    val fun_decl_tm =
      ``panLang$Function <|
          name   := ^(hol2panExp.mk_mlstr fn_name);
          inline := F;
          export := F;
          params := ^(params_list_tm);
          body   := ^(body_const);
          return := ^(#shape_tm ret_info)
        |>``
    val decl_def = Definition.new_definition (decl_name ^ "_def",
      mk_eq (mk_var (decl_name, ``:panLang$decl``), fun_decl_tm))
    val decl_const = lhs (concl decl_def)

    (* Substitute body_const into theorem *)
    val th_with_const = REWRITE_RULE [SYM body_def] th_ret3

    (* Collect ALL remaining hypotheses (param lookups + helper code lookups) in clean canonical order *)
    val param_hyps =
      List.tabulate (length params, fn i =>
        let
          val v = List.nth (params, i)
          val nm = List.nth (param_names, i)
          val info = List.nth (param_infos, i)
        in hol2panExp.mk_flookup_local s_var nm (mk_comb (#to_val_tm info, v)) end)
    val code_dep_triples = collect_code_deps s_var (hyp th_with_const)
    val code_hyps = map #3 code_dep_triples
    val all_ants = clk_hyp_num :: param_hyps @ code_hyps
    val ant_conj = list_mk_conj all_ants
    val ant_cs = CONJUNCTS (ASSUME ant_conj)
    val th_discharged =
      DISCH ant_conj
        (List.foldl (fn (c_th, acc) =>
           if List.exists (aconv (concl c_th)) (hyp acc) then PROVE_HYP c_th acc else acc)
           th_with_const ant_cs)
    val wcet_thm = GENL (params @ [s_var]) th_discharged
    val _ =
      if null (hyp wcet_thm) then ()
      else failwith ("hol2panProg: unexpected undischarged hypotheses in " ^ fn_name ^ ": " ^
                     String.concatWith "; " (map hol2panCheck.tm_str (hyp wcet_thm)))
    val saved_thm = save_thm (fn_name ^ "_pan_wcet", wcet_thm)

    val code_deps = map (fn (n, v, _) => (n, v)) code_dep_triples
    val _ = hol2panExp.register_helper {
      hol_const = f_const,
      pan_name = fn_name,
      params_tm = params_list_tm,
      body_tm = body_const,
      ret_sh_tm = #shape_tm ret_info,
      param_infos = param_infos,
      ret_info = ret_info,
      wcet = k_total,
      body_thm = saved_thm,
      code_deps = code_deps
    }
  in {
    name = fn_name,
    hol_const = f_const,
    body_const = body_const,
    decl_const = decl_const,
    body_def = body_def,
    decl_def = decl_def,
    wcet = k_total,
    wcet_thm = saved_thm,
    param_types = map type_of params,
    ret_type = type_of rhs_tm,
    code_deps = code_deps
  } end;

end;
