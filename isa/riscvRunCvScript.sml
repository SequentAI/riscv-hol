Theory riscvRunCv
Ancestors riscvWiden riscv machine_ieee binary_ieee binary32 binary64
Libs riscvCvLib cv_transLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

Theorem fp_special_bits[cv_inline,local]:
  fp32_posZero = 0w ∧ fp32_negZero = 0x80000000w ∧
  fp64_posZero = 0w ∧ fp64_negZero = 0x8000000000000000w ∧
  fp64_posInf = 0x7ff0000000000000w ∧ fp64_negInf = 0xfff0000000000000w
Proof
  simp[fp32_posZero_def,fp32_negZero_def,fp64_posZero_def,fp64_negZero_def,
       fp64_posInf_def,fp64_negInf_def,float_to_fp32_def,float_to_fp64_def,
       float_negate_def,float_plus_zero_def,float_minus_zero_def,
       float_plus_infinity_def,float_minus_infinity_def] >> EVAL_TAC
QED

Theorem fp_zero_inf_nan[cv_inline,local]:
  (fp64_isZero v = f64_is_zero v) ∧
  (fp32_isInfinite w = f32_is_inf w) ∧ (fp64_isInfinite v = f64_is_inf v) ∧
  (fp64_isNan v = f64_is_nan v)
Proof
  simp[fp64_isZero_def,fp32_isInfinite_def,fp64_isInfinite_def,
       fp64_isNan_def,f32_decode_classification,f64_decode_classification]
QED

Theorem fp32_class_fields[cv_inline,local]:
  (fp32_isNormal w ⇔ ((30 >< 23) w : 8 word) ≠ 0w ∧ ((30 >< 23) w : 8 word) ≠ UINT_MAXw) ∧
  (fp32_isSubnormal w ⇔ ((30 >< 23) w : 8 word) = 0w ∧ (22 >< 0) w ≠ (0w : 23 word))
Proof
  simp[fp32_isNormal_def, fp32_isSubnormal_def, combinTheory.o_DEF,
       fp32_to_float_def, float_is_normal_def, float_is_subnormal_def]
QED

Theorem fp64_class_fields[cv_inline,local]:
  (fp64_isNormal w ⇔ ((62 >< 52) w : 11 word) ≠ 0w ∧ ((62 >< 52) w : 11 word) ≠ UINT_MAXw) ∧
  (fp64_isSubnormal w ⇔ ((62 >< 52) w : 11 word) = 0w ∧ (51 >< 0) w ≠ (0w : 52 word))
Proof
  simp[fp64_isNormal_def, fp64_isSubnormal_def, combinTheory.o_DEF,
       fp64_to_float_def, float_is_normal_def, float_is_subnormal_def]
QED

Theorem guarded_reservation[cv_inline,local]:
  IS_SOME x ∧ THE x = a ⇔ x = SOME a
Proof
  Cases_on `x` >> simp[]
QED

Theorem bit_insert_single[cv_inline,local]:
  bit_field_insert n n (a:word1) b =
    ((w2w a << n) && ((n '' n) (-1w))) || (b && ~((n '' n) (-1w)))
Proof
  simp[wordsTheory.bit_field_insert]
QED

val _ = riscvCvLib.cv_auto_trans (riscvCvLib.normalize Run_def);
