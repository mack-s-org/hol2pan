(*
  panCompileArm8Lib: Fast (<15s) In-Logic Zero-GC ARM64 Pancake Compiler.

  Evaluates `pan_to_word` + CakeML's `backend_arm8_cvTheory` (`gc_kind := None`)
  via HOL4 `cv_compute` / `cv_eval_raw` and stitches all passes through
  `panCompileCvTheory.compile_prog_max_from_arm8_cv` to produce:
    - `<prefix>code_def` (exact machine-code bytes) & `<prefix>data_def` (bitmaps)
    - `<prefix>oracle_def` (IRC register-allocation oracle)
    - Proved `compile_prog_max` theorem with exact `LENGTH code`, `LENGTH data`,
      `ffi_names`, `shmem_extra`, and concrete `SOME smax` (zero `Resource_limit_hit`!)
    - Exported ARM64 assembly file ready for `targets/linux_arm64/shim/build_elf.sh`
*)
structure panCompileArm8Lib =
struct

open preamble cv_transLib;
open panLangTheory pan_to_wordTheory pan_to_targetProofTheory;
open backend_arm8Theory backend_arm8_cvTheory panCompileCvTheory;

fun allowing_rebind f = Feedback.trace ("Theory.allow_rebinds", 1) f;

fun write_cv_char_list_to_file filename cv_char_list_tm =
  let
    val f = TextIO.openOut filename
    fun loop tm =
      if can cvSyntax.dest_cv_pair tm then
        let
          val (n, rest) = cvSyntax.dest_cv_pair tm
          val c = cvSyntax.dest_cv_num n |> numSyntax.int_of_term |> chr
        in
          TextIO.output1 (f, c);
          loop rest
        end
      else ()
  in
    loop cv_char_list_tm;
    TextIO.closeOut f
  end;

fun compile_pan_to_arm8 { prefix : string, pan_code_def : thm, output_filename : string } =
  let
    fun report s =
      print (String.concat ["hol2pan_arm8: ", s, " --- ",
                            Date.toString (Date.fromTimeLocal (Time.now ())), "\n"])
    fun define_abbrev name tm =
      allowing_rebind (mk_abbrev (prefix ^ name)) tm

    val pan_code_const = pan_code_def |> concl |> lhs
    val c_eq = panCompileCvTheory.pan_arm8_config_def |> CONV_RULE (RAND_CONV EVAL)
    val c_rhs = c_eq |> concl |> rhs
    val _ = report "config EVAL-ed"

    (* 1. pan_to_word + add_metadata in logic *)
    val pan_code_thy = #Thy (dest_thy_const pan_code_const)
    val pan_thy_defs = map snd (DB.definitions pan_code_thy)
    val wprog0_tm =
      ``backend_common$add_metadata backend_common$empty_metadata
          (pan_to_word$compile_prog asm$ARMv8 ^(pan_code_const))``
    val wprog0_eval =
      (RAND_CONV (RAND_CONV (REWRITE_CONV (pan_code_def :: pan_thy_defs))) THENC EVAL) wprog0_tm
    val wprog0_def = define_abbrev "wprog0" (rhs (concl wprog0_eval))
    val wprog0_eq = TRANS wprog0_eval (SYM wprog0_def)
    val wprog0_const = lhs (concl wprog0_def)
    val _ = allowing_rebind (cv_trans_deep_embedding EVAL) wprog0_def
    val _ = report "pan_to_word + cv_trans_deep_embedding finished"

    (* 2. Register allocation oracle via to_livesets_0_arm8 *)
    val to_livesets_0_tm =
      ``FST (backend_arm8$to_livesets_0_arm8 (^(c_rhs), ^(wprog0_const)))``
    val graphs_raw = cv_eval_raw to_livesets_0_tm |> rconc
    val oracles = reg_allocComputeLib.get_oracle_raw reg_alloc.Irc graphs_raw
    val oracle_def = define_abbrev "oracle" oracles
    val _ = allowing_rebind (cv_trans_deep_embedding EVAL) oracle_def
    val oracle_tm = oracle_def |> concl |> lhs
    val c_oracle_rhs_tm =
      ``backend$set_oracle ^(c_rhs) ^(oracle_tm)``
    val c_oracle_pan_tm =
      ``backend$set_oracle panCompileCv$pan_arm8_config ^(oracle_tm)``
    val _ = report "external IRC register allocation finished"

    (* 3. word_to_word_inlogic_arm8 via cv_eval *)
    val w2w_conf_eq =
      (RAND_CONV (REWR_CONV backendTheory.set_oracle_def)
       THENC EVAL) ``(^(c_oracle_rhs_tm)).word_to_word_conf``
    val w2w_conf_pan_eq =
      CONV_RULE (LAND_CONV (RAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (SYM c_eq)))))) w2w_conf_eq
    val w2w_input =
      ``backend_arm8$word_to_word_inlogic_arm8 ^(rhs (concl w2w_conf_eq)) ^(wprog0_const)``
    val w2w_th0 = cv_eval w2w_input
    val w2w_rhs = rhs (concl w2w_th0)
    val (col_tm, wprog_tm) =
      pairSyntax.dest_pair (optionSyntax.dest_some w2w_rhs)
      handle HOL_ERR _ => failwith "hol2pan_arm8: word_to_word_inlogic_arm8 returned NONE"
    val wprog_def = define_abbrev "wprog" wprog_tm
    val wprog_const = lhs (concl wprog_def)
    val _ = allowing_rebind (cv_trans_deep_embedding EVAL) wprog_def
    val w2w_eq =
      w2w_th0
      |> CONV_RULE (LAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (SYM w2w_conf_pan_eq)))))
      |> CONV_RULE (RAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV (SYM wprog_def)))))
    val _ = report "word_to_word_inlogic_arm8 finished"

    (* 4. pan_word_to_stack_arm8 via cv_eval *)
    val w2s_th0 = cv_eval ``panCompileCv$pan_word_to_stack_arm8 ^(wprog_const)``
    val [bm_tm, c'_tm, fs_tm, p_tm] = pairSyntax.strip_pair (rhs (concl w2s_th0))
    val p_def = define_abbrev "sprog" p_tm
    val p_const = lhs (concl p_def)
    val _ = allowing_rebind (cv_trans_deep_embedding EVAL) p_def
    val bm_def = define_abbrev "bm0" bm_tm
    val bm_const = lhs (concl bm_def)
    val _ = allowing_rebind (cv_trans_deep_embedding EVAL) bm_def
    val w2s_th =
      w2s_th0
      |> CONV_RULE (RAND_CONV (LAND_CONV (REWR_CONV (SYM bm_def))
                               THENC RAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV (SYM p_def))))))
    val _ = report "pan_word_to_stack_arm8 finished"

    (* 5. max_depth static stack bound *)
    val smax_tm =
      ``word_depth$max_depth (^(c'_tm)).stack_frame_size
          (word_depth$full_call_graph bvl_to_bvi$InitGlobals_location (sptree$fromAList ^(wprog_const)))``
    val smax_th =
      (RAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV wprog_def))) THENC EVAL) smax_tm
    val _ = report ("static stack_max = " ^ term_to_string (rhs (concl smax_th)))

    (* 6. from_stack_arm8 via cv_eval_raw *)
    val fstk_input =
      ``backend_arm8$from_stack_arm8 ^(c_oracle_rhs_tm) ^(p_const) ^(bm_const)``
    val th1 =
      cv_eval_raw fstk_input
      |> CONV_RULE (LAND_CONV (ONCE_REWRITE_CONV [GSYM c_eq]))
    val to_option_some = cv_typeTheory.to_option_def |> cj 2
    val to_pair = cv_typeTheory.to_pair_def |> cj 1
    val c2n_Num = cvTheory.c2n_def |> cj 1
    val th2 =
      th1 |> CONV_RULE (PATH_CONV "r" (REWR_CONV to_option_some))
      handle HOL_ERR _ => failwith "hol2pan_arm8: from_stack_arm8 returned NONE"
    val th3 =
      th2 |> CONV_RULE (PATH_CONV "rr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrrrlr" (REWR_CONV c2n_Num))
    fun abbrev_inside name path th =
      let
        val tm = dest_path path (concl th)
        val def = define_abbrev name tm
      in (def, CONV_RULE (PATH_CONV path (REWR_CONV (SYM def))) th) end
    val (code_def, th) = abbrev_inside "code" "rrlr" th3
    val (data_def, th) = abbrev_inside "data" "rrrrlr" th
    val (ffis_def, th) = abbrev_inside "ffis" "rrrrrrlr" th
    val (syms_def, th) = abbrev_inside "syms" "rrrrrrrrlr" th
    val (conf_def, th) = abbrev_inside "conf" "rrrrrrrrr" th
    val ffis_eval =
      ffis_def |> CONV_RULE (RAND_CONV EVAL)
    val fstk_th =
      th |> CONV_RULE (PATH_CONV "rrrrrrlr" (REWR_CONV ffis_eval))
    val _ = report "from_stack_arm8 cv_eval_raw finished"

    (* 7. Stitch all passes via compile_prog_max_from_arm8_cv *)
    val mc_var = mk_var ("mc", ``:(64, arm8$arm8_state, 'a) targetSem$machine_config``)
    val mc_assm = ASSUME ``^(mc_var).target.config = arm8_target$arm8_config``
    val compiled_thm =
      MATCH_MP panCompileCvTheory.compile_prog_max_from_arm8_cv
        (LIST_CONJ [mc_assm, wprog0_eq, w2w_eq, w2s_th, fstk_th, smax_th])
      |> DISCH (concl mc_assm)
      |> GEN mc_var
    val _ = report "compile_prog_max theorem proved in logic"

    (* 8. Export ARM64 assembly .S via cv_compute *)
    val e = backend_arm8_cvTheory.cv_arm8_export_def |> concl |> strip_forall |> snd |> lhs
    fun get_one_subst name abbrev_def =
      mk_var (name, cvSyntax.cv) |-> (abbrev_def |> concl |> rhs |> rand)
    fun cv_explode x = SPEC x basis_cvTheory.cv_mlstring_explode_def |> concl |> lhs
    fun cv_concat x = SPEC x basis_cvTheory.cv_mlstring_concat_def |> concl |> lhs
    fun cv_append x = SPEC x basis_cvTheory.cv_misc_append_def |> concl |> lhs
    val export_tm =
      e |> cv_append |> cv_concat |> cv_explode |> subst [
        get_one_subst "cv_ffi_names" ffis_def,
        get_one_subst "cv_data" data_def,
        get_one_subst "cv_bytes" code_def,
        get_one_subst "cv_syms" syms_def,
        mk_var ("cv_exp", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
        mk_var ("cv_ret", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
        mk_var ("cv_pk",  cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm
      ]
    val l = cv_computeLib.cv_compute (cv_transLib.cv_eqs_for export_tm) export_tm
            |> concl |> rhs
    val _ = write_cv_char_list_to_file output_filename l
    val _ = report ("wrote " ^ output_filename)
  in
    { code_def     = code_def
    , data_def     = data_def
    , ffis_def     = ffis_def
    , oracle_def   = oracle_def
    , smax_th      = smax_th
    , compiled_thm = compiled_thm }
  end;

end;
