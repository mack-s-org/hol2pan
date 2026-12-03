(* HOL4 term recognizers used by the Pancake function translator. *)
structure hol2panCheck =
struct

open HolKernel boolLib;

exception Hol2PanReject of string;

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

fun mem_thy_name lst {Thy, Name, Ty} =
  List.exists (fn (t, n) => t = Thy andalso n = Name) lst;

end;
