Theory riscvFpInst
Ancestors riscvCsrAccess riscvFcvt riscvFma64 riscv machine_ieee binary_ieee binary64
Libs riscvCvLib cv_transLib wordsLib

Theorem canonical_pair_elim:
  ∀p canon k.
    UNCURRY (λf v. k f (canon v)) p = UNCURRY k ((I ## canon) p)
Proof
  Cases >> simp[pairTheory.PAIR_MAP]
QED

val fmadd_equation = riscvCvLib.normalize dfn'FMADD_D_def
  |> RIGHT_CONV_RULE (DEPTH_CONV (riscvCvLib.canonical_let_conv canonical_pair_elim “canonD” fma64_canon_def));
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
  |> RIGHT_CONV_RULE (DEPTH_CONV (riscvCvLib.canonical_let_conv canonical_pair_elim “canonS” fcvtsd_canon_def));
val _ =
  if can (find_term (fn tm => is_const tm andalso same_const “fcvtsd_canon” tm))
         (rhs (concl fcvt_equation))
    then ()
    else raise Fail "FCVT.S.D canonical pair rewrite did not apply";
val _ = riscvCvLib.cv_auto_trans fcvt_equation;
