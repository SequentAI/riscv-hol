Theory riscvWiden
Ancestors riscvFpInt riscvFma64 binary64Arith binary32 binary64 machine_ieee riscv real intreal binary_ieee
Libs riscvCvLib realLib cv_transLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

Triviality widen_units:
  real_of_int (n * &(2 ** 925)) / 2r pow 1074 = real_of_int n / 2r pow 149
Proof
  PURE_REWRITE_TAC [real_of_int_mul, real_of_int_num, GSYM REAL_OF_NUM_POW] >>
  REWRITE_TAC [GSYM (EVAL “925 + 149n”), REAL_POW_ADD] >>
  qabbrev_tac `p = 2r pow 925` >> qabbrev_tac `q = 2r pow 149` >>
  `0 < p ∧ 0 < q` by simp[Abbr `p`, Abbr `q`] >>
  qpat_x_assum `0 < p` mp_tac >> qpat_x_assum `0 < q` mp_tac >> RealField.REAL_FIELD_TAC
QED

Triviality f32_decode_zero:
  f32_is_finite w ⇒
  (real_of_int (f32_signed_units w) / 2r pow 149 = 0 ⇔ f32_is_zero w)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f32_decode_classification, float_is_zero_float_value_EQ0,
    f32_value_units, TypeBase.one_one_of “:float_value”]
QED

Triviality f32_widen_round:
  float_to_fp64 (SND (float_round_with_flags roundTiesToEven (f32_sign w)
    (real_of_int (f32_signed_units w) / 2r pow 149))) =
  SND (f64_round_integer_units roundTiesToEven (f32_sign w) (f32_signed_units w * &(2 ** 925)))
Proof
  mp_tac (Q.INST [`m` |-> `roundTiesToEven`, `s` |-> `f32_sign w`,
    `z` |-> `f32_signed_units w * &(2 ** 925)`] f64_round_integer_units_correct
    |> Q.AP_TERM `λp. float_to_fp64 (SND p)` |> BETA_RULE) >>
  simp[widen_units, pairTheory.PAIR_MAP, float_to_fp64_fp64_to_float]
QED

Definition fcvtds_canon_def:
  fcvtds_canon w = canonD (fp32_to_fp64 w)
End

Theorem fcvtds_canon_executable:
  fcvtds_canon w =
    if f32_is_finite w then
      if f32_is_zero w then
        if f32_sign w then 0x8000000000000000w else 0w
      else canonD
        (SND (f64_round_integer_units roundTiesToEven (f32_sign w)
          (f32_signed_units w * &(2 ** 925))))
    else if f32_is_nan w then RV64_CanonicalNan
    else if f32_sign w then 0xfff0000000000000w else 0x7ff0000000000000w
Proof
  simp[fcvtds_canon_def, fp32_to_fp64_def, fp32_to_fp64_with_flags_def, combinTheory.o_DEF] >>
  Cases_on `f32_is_finite w`
  >- (asm_simp_tac bool_ss [convert_def, LET_THM, f32_value_units, f32_decode_zero,
          TypeBase.case_def_of “:float_value”] >>
      Cases_on `f32_is_zero w`
      >- (Cases_on `f32_sign w` >>
          simp[f32_decode_sign, canonD_def, fp64_isNan_def, fp64_to_float_float_to_fp64,
               float_to_fp64_def, float_minus_zero_def, float_plus_zero_def, float_negate_def,
               float_is_nan_def, float_value_def] >> EVAL_TAC) >>
      `(fp32_to_float w).Sign = 1w ⇔ f32_sign w` by
        (Cases_on `f32_sign w` >> simp[f32_decode_sign]) >>
      simp[pairTheory.PAIR_MAP, SIMP_RULE (srw_ss()) [] f32_widen_round]) >>
  Cases_on `f32_is_nan w`
  >- (`float_is_nan (fp32_to_float w)` by fs[f32_decode_classification] >>
      MP_TAC (ISPECL [“fp32_to_float”, “float_to_fp64”, “roundTiesToEven”, “w:word32”] convert_nan) >>
      asm_rewrite_tac[] >> strip_tac >>
      simp[canonD_def, fp64_isNan_def, fp64_to_float_float_to_fp64]) >>
  `float_value (fp32_to_float w) = Infinity` by
    (Cases_on `float_value (fp32_to_float w)` >>
     gvs[f32_decode_classification, float_is_nan_def, float_is_finite_thm]) >>
  Cases_on `f32_sign w` >>
  simp[convert_def, f32_decode_sign, canon_f64_inf]
QED

val _ = riscvCvLib.cv_auto_trans fcvtds_canon_executable;

val _ = riscvCvLib.cv_auto_trans
  (REWRITE_RULE [GSYM fcvtds_canon_def] (riscvCvLib.normalize dfn'FCVT_D_S_def));
