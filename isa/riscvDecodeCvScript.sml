Theory riscvDecodeCv
Ancestors riscvFetchCv riscv_next riscv
Libs riscvCvLib bitstringSyntax wordsLib cv_transLib

fun normalize_decode width def boolify_v2w inverse pack_defs immediates =
  let
    val vec = bitstringSyntax.mk_vec width 0
    val unfolded = def
      |> SPEC vec
      |> RIGHT_CONV_RULE
           (REWRITE_CONV (boolify_v2w :: immediates)
            THENC DEPTH_CONV PairedLambda.let_CONV
            THENC EVAL)
    val repack = SPEC_ALL inverse
      |> (CONV_RULE o LHS_CONV)
           (REWRITE_CONV pack_defs THENC DEPTH_CONV PairRules.PBETA_CONV)
    val bits = fst (match_term vec (lhs (concl repack)))
  in
    TRANS (AP_TERM (rator (lhs (concl unfolded))) (SYM repack))
      (INST bits unfolded)
  end;

val decode = normalize_decode 32 Decode_def boolify32_v2w
  bitify32boolify32 [bitify32_def,boolify32_def]
  [asImm12_def,asImm20_def,asSImm12_def];

val _ = riscvCvLib.cv_auto_trans decode;

val decode_rvc = normalize_decode 16 DecodeRVC_def boolify16_v2w
  bitify16boolify16 [bitify16_def,boolify16_def] [];

val _ = riscvCvLib.cv_auto_trans decode_rvc;

val _ = riscvCvLib.cv_auto_trans step_inst_def;
