Theory riscvFpInst
Ancestors riscvCsrAccess riscvFcvt riscvFma64 riscv machine_ieee binary_ieee binary64
Libs riscvCvLib cv_transLib wordsLib

Theorem canonical_pair_elim:
  ∀p canon k.
    UNCURRY (λf v. k f (canon v)) p = UNCURRY k ((I ## canon) p)
Proof
  Cases >> simp[pairTheory.PAIR_MAP]
QED

fun canonical_let_conv canon representation tm =
  let
    val (pattern, operands, body) = pairSyntax.dest_plet tm
    val (flags, result) = pairSyntax.dest_pair pattern
    val replacement = variant (free_vars body) result
    val canonical = mk_comb (canon, result)
    val _ = find_term (aconv canonical) body
    val new_body = subst [canonical |-> replacement] body
    val _ = if free_in result new_body then
              raise mk_HOL_ERR "riscvFpInst" "canonical_let_conv"
                "raw floating-point result remains in the continuation"
            else ()
    val continuation = list_mk_abs ([flags, replacement], new_body)
    val map_result = ISPECL [operands, canon, continuation] canonical_pair_elim
      |> CONV_RULE (LHS_CONV (DEPTH_CONV BETA_CONV))
      |> RIGHT_CONV_RULE (RAND_CONV (REWR_CONV (GSYM representation)))
  in
    TRANS (REWR_CONV LET_THM tm) map_result
  end;

val fmadd_equation = riscvCvLib.normalize dfn'FMADD_D_def
  |> RIGHT_CONV_RULE (DEPTH_CONV (canonical_let_conv “canonD” fma64_canon_def));
val _ =
  if can (find_term (fn tm => is_const tm andalso same_const “fma64_canon” tm)) (rhs (concl fmadd_equation))
    then ()
    else raise Fail "FMADD.D canonical pair rewrite did not apply";
Theorem fp64_inf_bits[cv_inline]:
  fp64_posInf = 0x7ff0000000000000w ∧
  fp64_negInf = 0xfff0000000000000w
Proof
  simp[fp64_posInf_def,fp64_negInf_def,float_to_fp64_def,float_negate_def,
       float_plus_infinity_def,float_minus_infinity_def] >> EVAL_TAC
QED

Theorem fp64_zero_inline[cv_inline]:
  fp64_isZero w = f64_is_zero w
Proof
  simp[fp64_isZero_def, f64_decode_classification]
QED

val _ = riscvCvLib.cv_auto_trans fmadd_equation;

val fcvt_equation = riscvCvLib.normalize dfn'FCVT_S_D_def
  |> RIGHT_CONV_RULE (DEPTH_CONV (canonical_let_conv “canonS” fcvtsd_canon_def));
val _ =
  if can (find_term (fn tm => is_const tm andalso same_const “fcvtsd_canon” tm))
         (rhs (concl fcvt_equation))
    then ()
    else raise Fail "FCVT.S.D canonical pair rewrite did not apply";
val _ = riscvCvLib.cv_auto_trans fcvt_equation;
