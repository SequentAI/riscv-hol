structure riscvReplayLib :> riscvReplayLib =
struct

open HolKernel boolLib bossLib riscvReplayBaseTheory riscvNextCvTheory
     riscvStateCvTheory sptreeTheory cv_computeLib cv_transLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

fun unmarshal enc =
  (MATCH_MP (MATCH_MP decoded_value
      (cv_typeLib.from_to_thm_for (type_of (rand (lhs (concl enc)))))) enc)
  |> CONV_RULE (RAND_CONV EVAL);

val encode_sparse = REWRITE_CONV [sparse_zero_memory, update_fun, encode_constant_map,
                      ucsr_encoding, scsr_encoding, mcsr_encoding, wordsTheory.dimword_def]
  THENC REWRITE_CONV [cvTheory.b2c_def]
  THENC computeLib.RESTR_EVAL_CONV [“cv_fill”, “cv_write”]
  THENC SIMP_CONV (srw_ss()) [cvTheory.b2c_def]
  THENC cv_compute (cv_fill_eq :: cv_eqs_for “cv_write v1 v2 v3” @
    cv_eqs_for “cv_insert v1 v2 v3”);


fun encode prepare state =
  (prepare THENC encode_sparse) (mk_comb (“from_riscv_riscv_riscv_state”, state));

fun eval_cv head =
  let val x = mk_var ("cv_input", “:cv”)
      val convert = cv_compute (cv_eqs_for (mk_comb (head,x)))
  in fn input => convert (mk_comb (head,input)) end;

fun compute_with_state head evaluator state =
  TRANS (AP_TERM head state) (evaluator (rhs (concl state)));

val eval_next = eval_cv “cv_Next”;

fun advance state =
  let
    val unpacked = rand (lhs (concl state))
    val equation = Q.INST [`s` |-> ‘^unpacked’] cv_Next_thm
  in
    TRANS equation (compute_with_state “cv_Next” eval_next state)
  end;

end
