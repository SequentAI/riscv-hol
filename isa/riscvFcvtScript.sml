Theory riscvFcvt
Ancestors riscvFma64 binary32Flags binary64Arith machine_ieee riscv real intreal binary_ieee binary_ieeeProps binary64 binary32
Libs riscvCvLib realLib cv_transLib wordsLib

Overload to_single[local] = “fp64_to_fp32_with_flags”

Theorem fcvtsd_finite_zero[local]:
  f64_is_finite w ⇒
  (real_of_int (f64_signed_units w) / 2r pow 1074 = 0 ⇔ f64_is_zero w)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f64_decode_classification, float_is_zero_float_value_EQ0,
    f64_value_units, TypeBase.one_one_of “:float_value”]
QED

Theorem fcvtsd_scale[local]:
  (if f64_sign w then -(&(f64_units w) / (&(2 ** 925) * 2r pow 149))
   else &(f64_units w) / (&(2 ** 925) * 2r pow 149)) =
  real_of_int (f64_signed_units w) / 2r pow 1074
Proof
  Cases_on `f64_sign w` >>
  simp[f64_signed_units_def, real_of_int_num, real_of_int_neg,
       REAL_OF_NUM_POW, GSYM REAL_POW_ADD, neg_rat]
QED

Theorem fcvtsd_round[local]:
  (I ## float_to_fp32) (float_round_with_flags m (f64_sign w)
    (real_of_int (f64_signed_units w) / 2r pow 1074)) =
  f32_round_flags m (f64_sign w) (f64_units w) (2 ** 925)
Proof
  MP_TAC (Q.INST [`m` |-> `m`, `s` |-> `f64_sign w`,
                 `n` |-> `f64_units w`, `d` |-> `2 ** 925`]
                 f32_round_flags_correct) >>
  SIMP_TAC bool_ss [EQT_ELIM (EVAL “0 < (2 ** 925:num)”), fcvtsd_scale] >>
  Cases_on `f32_round_flags m (f64_sign w) (f64_units w) (2 ** 925)` >>
  simp[pairTheory.PAIR_MAP, float_to_fp32_fp32_to_float] >>
  disch_then (SUBST1_TAC o SYM) >>
  simp[pairTheory.PAIR_MAP, float_to_fp32_fp32_to_float]
QED

Theorem fcvtsd_finite[local]:
  f64_is_finite w ⇒
  to_single m w =
    if f64_is_zero w then
      (clear_flags, if f64_sign w then 0x80000000w else 0w)
    else f32_round_flags m (f64_sign w) (f64_units w) (2 ** 925)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [fp64_to_fp32_with_flags_def, convert_def, LET_THM,
    f64_value_units, fcvtsd_finite_zero, TypeBase.case_def_of “:float_value”] >>
  `((fp64_to_float w).Sign = 1w ⇔ f64_sign w)` by
    (Cases_on `f64_sign w` >> simp[f64_decode_sign]) >>
  Cases_on `f64_is_zero w` >-
    (Cases_on `f64_sign w` >>
     simp[f64_decode_sign, float_to_fp32_def, float_minus_zero_def,
          float_plus_zero_def, float_negate_def] >> wordsLib.WORD_DECIDE_TAC) >>
  ASM_SIMP_TAC bool_ss [fcvtsd_round]
QED

Definition fcvtsd_canon_def:
  fcvtsd_canon r w = (I ## canonS) (FP64_ToFP32R (r,w))
End

Theorem fcvtsd_canon_executable:
  fcvtsd_canon r w =
    if f64_is_finite w then
      UNCURRY (λf v. (f,canonS (if r = RMM ∧ f.Precision
                               then FP32_NearestAway (v,FP64_Scaled w,2 ** 925)
                               else v)))
        (if f64_is_zero w then
          (clear_flags, if f64_sign w then 0x80000000w else 0w)
        else f32_round_flags (ieeeRounding r) (f64_sign w) (f64_units w)
               (2 ** 925))
    else if f64_is_nan w then
      (clear_flags with InvalidOp := FP64_IsSignalingNan w, RV32_CanonicalNan)
    else (clear_flags, if f64_sign w then 0xff800000w else 0x7f800000w)
Proof
  Cases_on `f64_is_finite w`
  >- (simp[fcvtsd_canon_def,FP64_ToFP32R_def,fcvtsd_finite] >>
      Cases_on `f64_is_zero w` >>
      simp[pairTheory.PAIR_MAP,pairTheory.ELIM_UNCURRY]) >>
  Cases_on `f64_is_nan w`
  >- (`float_is_nan (fp64_to_float w)` by fs[f64_decode_classification] >>
      MP_TAC (ISPECL [“fp64_to_float”, “float_to_fp32”, “ieeeRounding r”, “w:word64”] convert_nan) >>
      asm_rewrite_tac[] >> strip_tac >>
      gvs[fcvtsd_canon_def,FP64_ToFP32R_def,fp64_to_fp32_with_flags_def,
           pairTheory.PAIR_MAP,check_for_signalling_def,fp64_signalling,
           clear_flags_def,canonS_def,fp32_isNan_def,fp32_to_float_float_to_fp32]) >>
  `float_value (fp64_to_float w) = Infinity` by
    (Cases_on `float_value (fp64_to_float w)` >>
     gvs[f64_decode_classification,float_is_nan_def,float_is_finite_thm]) >>
  Cases_on `f64_sign w` >>
  simp[fcvtsd_canon_def,FP64_ToFP32R_def,fp64_to_fp32_with_flags_def,convert_def,
       f64_decode_sign,clear_flags_def,canonS_def,
       pairTheory.PAIR_MAP, fp32_isNan_def,fp32_to_float_float_to_fp32,
       float_to_fp32_def,float_plus_infinity_def,float_minus_infinity_def,
       float_negate_def,float_is_nan_def,float_value_def] >> EVAL_TAC
QED

Theorem fp32_nan_inline[cv_inline]:
  fp32_isNan w = f32_is_nan w
Proof
  simp[fp32_isNan_def, f32_decode_classification]
QED

Theorem fp32_finite_inline[cv_inline]:
  fp32_isFinite w = f32_is_finite w
Proof
  simp[fp32_isFinite_def, f32_decode_classification]
QED

val _ = riscvCvLib.cv_auto_trans fcvtsd_canon_executable;
