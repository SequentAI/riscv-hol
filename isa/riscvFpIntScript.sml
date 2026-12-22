Theory riscvFpInt
Ancestors riscvFpArith32 riscvFpArith64 binary32Arith binary64Arith riscv machine_ieee binary_ieee intreal real
Libs riscvCvLib cv_transLib realLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

Triviality scaled_integer_real:
  real_of_int (z * &(2 ** n)) / 2r pow n = real_of_int z
Proof
  REWRITE_TAC[real_of_int_mul, real_of_int_num, GSYM REAL_OF_NUM_POW] >>
  qabbrev_tac `p = 2r pow n` >>
  `0 < p` by simp[Abbr `p`] >>
  pop_assum mp_tac >> RealField.REAL_FIELD_TAC
QED

Triviality integral_floor:
  is_integral r ⇔ r = real_of_int (INT_FLOOR r)
Proof
  REWRITE_TAC[GSYM is_int_def, real_of_ratTheory.IS_INT_REAL_OF_INT, is_integral_def] >>
  eq_tac >> strip_tac
  >- (Cases_on `0 ≤ r`
      >- (fs[realTheory.abs] >> qexists_tac `&n` >> simp[real_of_int_num]) >>
      fs[realTheory.abs] >>
      qexists_tac `-&n` >> simp[real_of_int_neg, real_of_int_num] >>
      RealArith.REAL_ASM_ARITH_TAC) >>
  qspec_then `i` strip_assume_tac integerTheory.INT_NUM_CASES >>
  gvs[real_of_int_neg, real_of_int_num] >>
  metis_tac[ABS_N, ABS_0]
QED

Triviality integral_from_exact:
  float_is_integral x ⇔
    case OPTION_MAP (λi. (i,float_value x ≠ Float (real_of_int i)))
      (float_to_int roundTowardNegative x) of
      NONE => F
    | SOME (_,inexact) => ¬inexact
Proof
  Cases_on `float_value x` >>
  simp[float_is_integral_def, float_to_int_def, integral_floor]
QED

Triviality fp32_to_int_exec:
  fp32_to_int m w = OPTION_MAP FST (f32_to_int m w)
Proof
  simp[f32_to_int_correct, fp32_to_int_def, combinTheory.o_DEF,
       optionTheory.OPTION_MAP_COMPOSE]
QED

Triviality fp32_integral_exec:
  fp32_isIntegral w ⇔
    case f32_to_int roundTowardNegative w of
      NONE => F
    | SOME (_,inexact) => ¬inexact
Proof
  simp[fp32_isIntegral_def, combinTheory.o_DEF, f32_to_int_correct, Once integral_from_exact]
QED

Triviality int_to_fp32_exec:
  int_to_fp32 m z =
    SND (f32_round_integer_units
      (if z = 0 then roundTiesToEven else m)
      (z ≠ 0 ∧ m = roundTowardNegative) (z * &(2 ** 149)))
Proof
  mp_tac (Q.INST [`m` |-> `if z = 0 then roundTiesToEven else m`,
                  `s` |-> `z ≠ 0 ∧ m = roundTowardNegative`,
                  `z` |-> `z * &(2 ** 149)`] f32_round_integer_units_correct
    |> Q.AP_TERM `λp. float_to_fp32 (SND p)` |> BETA_RULE) >>
  Cases_on `z = 0` >>
  simp[scaled_integer_real, int_to_fp32_def, real_to_fp32_def, real_to_float_def,
       combinTheory.o_DEF, float_round_with_flags_def, pairTheory.PAIR_MAP,
       float_to_fp32_fp32_to_float]
QED

Triviality fp64_to_int_exec:
  fp64_to_int m w = OPTION_MAP FST (f64_to_int m w)
Proof
  simp[f64_to_int_correct, fp64_to_int_def, combinTheory.o_DEF,
       optionTheory.OPTION_MAP_COMPOSE]
QED

Triviality fp64_integral_exec:
  fp64_isIntegral w ⇔
    case f64_to_int roundTowardNegative w of
      NONE => F
    | SOME (_,inexact) => ¬inexact
Proof
  simp[fp64_isIntegral_def, combinTheory.o_DEF, f64_to_int_correct, Once integral_from_exact]
QED

Triviality int_to_fp64_exec:
  int_to_fp64 m z =
    SND (f64_round_integer_units
      (if z = 0 then roundTiesToEven else m)
      (z ≠ 0 ∧ m = roundTowardNegative) (z * &(2 ** 1074)))
Proof
  mp_tac (Q.INST [`m` |-> `if z = 0 then roundTiesToEven else m`,
                  `s` |-> `z ≠ 0 ∧ m = roundTowardNegative`,
                  `z` |-> `z * &(2 ** 1074)`] f64_round_integer_units_correct
    |> Q.AP_TERM `λp. float_to_fp64 (SND p)` |> BETA_RULE) >>
  Cases_on `z = 0` >>
  simp[scaled_integer_real, int_to_fp64_def, real_to_fp64_def, real_to_float_def,
       combinTheory.o_DEF, float_round_with_flags_def, pairTheory.PAIR_MAP,
       float_to_fp64_fp64_to_float]
QED

val _ = List.app riscvCvLib.cv_auto_trans
  [fp32_to_int_exec, fp64_to_int_exec, fp32_integral_exec, fp64_integral_exec,
   int_to_fp32_exec, int_to_fp64_exec];

val _ = List.app (riscvCvLib.cv_auto_trans o riscvCvLib.normalize)
  [FP32_FromIntR_def, FP64_FromIntR_def, FP32_FromU64R_def, FP64_FromS64R_def];

Triviality divide_by_fp_scale:
  a / (2i ** 149) = cv_prim$total_int_div a (2 ** 149) ∧
  a / (2i ** 1074) = cv_prim$total_int_div a (2 ** 1074)
Proof
  simp[cv_primTheory.total_int_div_def]
QED

val _ = List.app
  (riscvCvLib.cv_auto_trans o REWRITE_RULE [divide_by_fp_scale] o riscvCvLib.normalize)
  [FP32_ToIntR_def, FP64_ToIntR_def];
