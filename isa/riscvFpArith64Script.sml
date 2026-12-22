Theory riscvFpArith64
Ancestors riscvFpInst riscvFpBits riscvFma64 riscv binary64Arith binary64Flags binary64 machine_ieee binary_ieee
Libs riscvCvLib cv_transLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

val nan64 = GSYM (cj 1 (SPEC_ALL f64_decode_classification));
val zero64 = GSYM (cj 3 (SPEC_ALL f64_decode_classification));

Theorem float_qnan_value:
  float_value (float_some_qnan op) = NaN
Proof
  mp_tac (cj 4 (Q.SPEC `op` some_nan_properties)) >>
  Cases_on `float_value (float_some_qnan op)` >>
  simp[float_is_nan_def]
QED

Triviality f64_round_trip:
  (I ## float_to_fp64) ((I ## fp64_to_float) p) = p
Proof
  Cases_on `p` >> simp[pairTheory.PAIR_MAP, float_to_fp64_fp64_to_float]
QED

Triviality canon64_identity:
  canonD w = if f64_is_nan w then RV64_CanonicalNan else w
Proof
  simp[canonD_def, fp64_isNan_def, nan64]
QED

Triviality f64_nan_value:
  f64_is_nan w ⇔ float_value (fp64_to_float w) = NaN
Proof
  Cases_on `float_value (fp64_to_float w)` >>
  simp[f64_decode_classification, float_is_nan_def]
QED

Triviality f64_inf_value:
  f64_is_inf w ⇔ float_value (fp64_to_float w) = Infinity
Proof
  Cases_on `float_value (fp64_to_float w)` >>
  simp[f64_decode_classification, float_is_infinite_def]
QED

Triviality f64_finite_value:
  f64_is_finite w ⇔ ∃r. float_value (fp64_to_float w) = Float r
Proof
  simp[f64_decode_classification, float_is_finite_thm]
QED

Triviality nonsignalling64:
  ¬f64_is_nan w ⇒ ¬FP64_IsSignalingNan w
Proof
  simp[GSYM fp64_signalling, nan64, float_is_signalling_def]
QED

Triviality canon64_uncurry:
  UNCURRY (λf w. (f,canonD w)) p = (I ## canonD) p
Proof
  Cases_on `p` >> simp[pairTheory.PAIR_MAP]
QED

Triviality f64_zero_value:
  f64_is_zero w ⇔ float_value (fp64_to_float w) = Float 0
Proof
  simp[f64_decode_classification, float_is_zero_float_value_EQ0]
QED

Triviality f64_finite_distinct:
  f64_is_finite w ⇒ ¬f64_is_nan w ∧ ¬f64_is_inf w
Proof
  simp[f64_decode_classification] >> metis_tac[float_distinct_finite]
QED

Triviality f64_encode_negate:
  float_to_fp64 (float_negate (fp64_to_float w)) = w ⊕ 0x8000000000000000w
Proof
  simp[GSYM (cj 1 f64_decode_flip_sign), float_to_fp64_fp64_to_float]
QED

Theorem fp64_negate_bits[cv_inline]:
  fp64_negate w = w ⊕ 0x8000000000000000w
Proof
  simp[fp64_negate_def, combinTheory.o_DEF, f64_encode_negate]
QED

Triviality f64_canon_zero:
  canonD (float_to_fp64 (float_plus_zero (:52 # 11))) = 0w ∧
  canonD (float_to_fp64 (float_minus_zero (:52 # 11))) = 0x8000000000000000w
Proof
  simp[canonD_def, fp64_isNan_def, fp64_to_float_float_to_fp64,
       float_to_fp64_def, float_plus_zero_def, float_minus_zero_def,
       float_negate_def, float_is_nan_def, float_value_def] >> EVAL_TAC
QED

Theorem float_negate_nan_value:
  float_value (float_negate a) = NaN ⇔ float_value a = NaN
Proof
  rw[float_value_def, float_negate_def]
QED

val f64_special_simp =
  [f64_nan_value, f64_inf_value, f64_finite_value, f64_zero_value,
   pairTheory.PAIR_MAP, float_to_fp64_fp64_to_float,
   check_for_signalling_def, fp64_signalling, f64_decode_sign,
   nonsignalling64];

fun f64_special_tac equations =
  Cases_on `float_value (fp64_to_float a)` >>
  Cases_on `float_value (fp64_to_float b)` >>
  gvs (equations @ f64_special_simp) >>
  Cases_on `f64_sign a` >> Cases_on `f64_sign b` >>
  rw[] >>
  gvs (equations @ [canon64_identity, f64_nan_value,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float,
       float_negate_nan_value, f64_decode_flip_sign, float_qnan_value]);

Definition f64_add_canon_def:
  f64_add_canon m a b = (I ## canonD) (fp64_add_with_flags m a b)
End

Theorem f64_add_canon_executable:
  f64_add_canon m a b =
    if f64_is_nan a ∨ f64_is_nan b then
      (clear_flags with InvalidOp :=
        (FP64_IsSignalingNan a ∨ FP64_IsSignalingNan b), RV64_CanonicalNan)
    else if f64_is_inf a then
      if f64_is_inf b ∧ f64_sign a ≠ f64_sign b then
        (invalidop_flags, RV64_CanonicalNan)
      else (clear_flags, a)
    else if f64_is_inf b then (clear_flags, b)
    else UNCURRY (λf w. (f,canonD w)) (f64_add_finite m a b)
Proof
  Cases_on `f64_is_finite a ∧ f64_is_finite b`
  >- gvs[f64_add_canon_def, fp64_add_with_flags_def, f64_finite_distinct,
         GSYM f64_add_finite_correct, f64_round_trip, canon64_uncurry] >>
  f64_special_tac [f64_add_canon_def, fp64_add_with_flags_def, float_add_def]
QED



Definition f64_sub_canon_def:
  f64_sub_canon m a b = (I ## canonD) (fp64_sub_with_flags m a b)
End

Theorem f64_sub_canon_executable:
  f64_sub_canon m a b =
    if f64_is_nan a ∨ f64_is_nan b then
      (clear_flags with InvalidOp :=
        (FP64_IsSignalingNan a ∨ FP64_IsSignalingNan b), RV64_CanonicalNan)
    else if f64_is_inf a then
      if f64_is_inf b ∧ f64_sign a = f64_sign b then
        (invalidop_flags, RV64_CanonicalNan)
      else (clear_flags, a)
    else if f64_is_inf b then (clear_flags, b ⊕ 0x8000000000000000w)
    else UNCURRY (λf w. (f,canonD w)) (f64_add_finite m a (b ⊕ 0x8000000000000000w))
Proof
  Cases_on `f64_is_finite a ∧ f64_is_finite b`
  >- gvs[f64_sub_canon_def, fp64_sub_with_flags_def, f64_finite_distinct,
         GSYM f64_sub_finite_correct, f64_round_trip, canon64_uncurry] >>
  f64_special_tac [f64_sub_canon_def, fp64_sub_with_flags_def, float_sub_def, f64_encode_negate]
QED

Definition f64_mul_canon_def:
  f64_mul_canon m a b = (I ## canonD) (fp64_mul_with_flags m a b)
End

Theorem f64_mul_canon_executable:
  f64_mul_canon m a b =
    if f64_is_nan a ∨ f64_is_nan b then
      (clear_flags with InvalidOp :=
        (FP64_IsSignalingNan a ∨ FP64_IsSignalingNan b), RV64_CanonicalNan)
    else if f64_is_inf a ∧ f64_is_zero b ∨ f64_is_inf b ∧ f64_is_zero a then
      (invalidop_flags, RV64_CanonicalNan)
    else if f64_is_inf a ∨ f64_is_inf b then (clear_flags, (if f64_sign a ≠ f64_sign b then 0xfff0000000000000w else 0x7ff0000000000000w))
    else UNCURRY (λf w. (f,canonD w)) (f64_mul_finite m a b)
Proof
  Cases_on `f64_is_finite a ∧ f64_is_finite b`
  >- gvs[f64_mul_canon_def, fp64_mul_with_flags_def, f64_finite_distinct,
         GSYM f64_mul_finite_correct, f64_round_trip, canon64_uncurry] >>
  f64_special_tac [f64_mul_canon_def, fp64_mul_with_flags_def, float_mul_def, canon_f64_inf]
QED

Definition f64_div_canon_def:
  f64_div_canon m a b = (I ## canonD) (fp64_div_with_flags m a b)
End

Theorem f64_div_canon_executable:
  f64_div_canon m a b =
    if f64_is_nan a ∨ f64_is_nan b then
      (clear_flags with InvalidOp :=
        (FP64_IsSignalingNan a ∨ FP64_IsSignalingNan b), RV64_CanonicalNan)
    else if f64_is_inf a then
      if f64_is_inf b then (invalidop_flags, RV64_CanonicalNan) else (clear_flags, (if f64_sign a ≠ f64_sign b then 0xfff0000000000000w else 0x7ff0000000000000w))
    else if f64_is_inf b then (clear_flags, (if f64_sign a ≠ f64_sign b then 0x8000000000000000w else 0w))
    else if f64_is_zero b then
      if f64_is_zero a then (invalidop_flags, RV64_CanonicalNan) else (dividezero_flags, (if f64_sign a ≠ f64_sign b then 0xfff0000000000000w else 0x7ff0000000000000w))
    else UNCURRY (λf w. (f,canonD w)) (f64_div_finite m a b)
Proof
  Cases_on `f64_is_finite a ∧ f64_is_finite b ∧ ¬f64_is_zero b`
  >- gvs[f64_div_canon_def, fp64_div_with_flags_def, f64_finite_distinct,
         GSYM f64_div_finite_correct, f64_round_trip, canon64_uncurry] >>
  f64_special_tac [f64_div_canon_def, fp64_div_with_flags_def, float_div_def, canon_f64_inf, f64_canon_zero]
QED

Triviality f64_nearest_away_canonical_input:
  canonD (FP64_NearestAway (w, x, k)) =
  canonD (FP64_NearestAway (canonD w, x, k))
Proof
  Cases_on `f64_is_nan w` >> simp[canon64_identity] >>
  `¬f64_is_finite w` by
    metis_tac[f64_decode_classification, float_distinct_finite] >>
  simp[FP64_NearestAway_def, canon64_identity,
       RV64_CanonicalNan_def, fp64_finite_inline,
       EVAL “f64_is_nan 0x7ff8000000000000w”,
       EVAL “f64_is_finite 0x7ff8000000000000w”]
QED

Triviality f64_ties_away_canonical_input:
  (I ## canonD) (FP64_TiesAway (p, x, k)) =
  (I ## canonD) (FP64_TiesAway ((I ## canonD) p, x, k))
Proof
  Cases_on `p` >>
  rw[FP64_TiesAway_def, pairTheory.PAIR_MAP] >>
  simp[Once f64_nearest_away_canonical_input, canonD_def] >>
  rw[] >> gvs[]
QED

Definition f64_add_riscv_def:
  f64_add_riscv m a b = (I ## canonD) (FP64_AddR (m, a, b))
End

Theorem f64_add_riscv_executable:
  f64_add_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonD w)) (FP64_TiesAway
        (f64_add_canon roundTiesToEven a b, FP64_Scaled a + FP64_Scaled b, 1))
    else f64_add_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f64_add_riscv_def, FP64_AddR_def, f64_add_canon_def, canon64_uncurry] >>
  MATCH_ACCEPT_TAC f64_ties_away_canonical_input
QED

Definition f64_sub_riscv_def:
  f64_sub_riscv m a b = (I ## canonD) (FP64_SubR (m, a, b))
End

Theorem f64_sub_riscv_executable:
  f64_sub_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonD w)) (FP64_TiesAway
        (f64_sub_canon roundTiesToEven a b, FP64_Scaled a - FP64_Scaled b, 1))
    else f64_sub_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f64_sub_riscv_def, FP64_SubR_def, f64_sub_canon_def, canon64_uncurry] >>
  MATCH_ACCEPT_TAC f64_ties_away_canonical_input
QED

Definition f64_mul_riscv_def:
  f64_mul_riscv m a b = (I ## canonD) (FP64_MulR (m, a, b))
End

Theorem f64_mul_riscv_executable:
  f64_mul_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonD w)) (FP64_TiesAway
        (f64_mul_canon roundTiesToEven a b, FP64_Scaled a * FP64_Scaled b, 2 ** 1074))
    else f64_mul_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f64_mul_riscv_def, FP64_MulR_def, f64_mul_canon_def, canon64_uncurry] >>
  MATCH_ACCEPT_TAC f64_ties_away_canonical_input
QED

Definition f64_div_riscv_def:
  f64_div_riscv m a b = (I ## canonD) (FP64_DivR (m, a, b))
End

Theorem f64_div_riscv_executable:
  f64_div_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonD w)) (FP64_TiesAway
        (f64_div_canon roundTiesToEven a b, FP64_Scaled a * 2 ** 1074, absInt (FP64_Scaled b)))
    else f64_div_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f64_div_riscv_def, FP64_DivR_def, f64_div_canon_def, canon64_uncurry] >>
  MATCH_ACCEPT_TAC f64_ties_away_canonical_input
QED

Triviality f64_positive_zero_round:
  float_round_with_flags m F 0 = (clear_flags, float_plus_zero (:52 # 11))
Proof
  `f64_from_int m 0 = (clear_flags, 0w)` by (Cases_on `m` >> CONV_TAC cv_eval) >>
  mp_tac (Q.INST [`z` |-> `0i`] f64_from_int_correct) >>
  simp[pairTheory.PAIR_MAP, fp64_to_float_def, float_plus_zero_def]
QED

Triviality f64_zero_encoding:
  f64_is_zero w ⇒
  fp64_to_float w =
    if f64_sign w then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11)
Proof
  Cases_on `f64_sign w` >>
  simp[f64_decode_classification, float_is_zero, float_component_equality,
       f64_decode_sign, float_plus_zero_def, float_minus_zero_def, float_negate_def]
QED

Definition f64_sqrt_canon_def:
  f64_sqrt_canon m w = (I ## canonD) (fp64_sqrt_with_flags m w)
End

Theorem f64_sqrt_canon_executable:
  f64_sqrt_canon m w =
    if f64_is_nan w then
      (clear_flags with InvalidOp := FP64_IsSignalingNan w, RV64_CanonicalNan)
    else if f64_is_zero w then (clear_flags,w)
    else if f64_sign w then (invalidop_flags,RV64_CanonicalNan)
    else if f64_is_inf w then (clear_flags,w)
    else UNCURRY (λf v. (f,canonD v)) (f64_sqrt_positive m w)
Proof
  Cases_on `f64_is_finite w ∧ ¬f64_is_zero w ∧ ¬f64_sign w`
  >- gvs[f64_sqrt_canon_def, fp64_sqrt_with_flags_def, combinTheory.o_DEF,
         f64_finite_distinct, GSYM f64_sqrt_positive_correct, f64_round_trip, canon64_uncurry] >>
  Cases_on `f64_is_zero w`
  >- (`float_sqrt m (fp64_to_float w) = (clear_flags,fp64_to_float w)` by
        (Cases_on `f64_sign w` >>
         simp[f64_zero_encoding, float_sqrt_def, float_values, float_components,
              realTheory.SQRT_0, f64_positive_zero_round]) >>
      `¬f64_is_nan w` by
        metis_tac[f64_zero_value, f64_nan_value,
                  TypeBase.distinct_of “:float_value”] >>
      simp[f64_sqrt_canon_def, fp64_sqrt_with_flags_def, combinTheory.o_DEF,
           pairTheory.PAIR_MAP, float_to_fp64_fp64_to_float, canon64_identity]) >>
  `fp64_to_float w ≠ float_minus_zero (:52 # 11)` by
    metis_tac[zero64, zero_properties] >>
  Cases_on `float_value (fp64_to_float w)` >>
  Cases_on `f64_sign w` >>
  gvs[f64_sqrt_canon_def, fp64_sqrt_with_flags_def, combinTheory.o_DEF,
      float_sqrt_def, f64_nan_value, f64_inf_value, f64_finite_value, f64_decode_sign,
      pairTheory.PAIR_MAP, canon_f64_inf, check_for_signalling_def, fp64_signalling] >>
  gvs[canon64_identity, f64_nan_value, fp64_to_float_float_to_fp64, float_qnan_value] >>
  fs[GSYM f64_inf_value, f64_is_inf_def, f64_sign_def, f64_code_def,
     arithmeticTheory.LESS_MOD] >>
  qpat_x_assum `w2n w = _` (ACCEPT_TAC o REWRITE_RULE [wordsTheory.n2w_w2n] o AP_TERM “n2w:num -> word64”)
QED

val _ = List.app riscvCvLib.cv_auto_trans
  [f64_sqrt_canon_executable, f64_add_canon_executable, f64_sub_canon_executable,
   f64_mul_canon_executable, f64_div_canon_executable,
   f64_add_riscv_executable, f64_sub_riscv_executable,
   f64_mul_riscv_executable, f64_div_riscv_executable];

fun translate_instruction (def, wrapper) =
  riscvCvLib.normalize def
  |> RIGHT_CONV_RULE (DEPTH_CONV (riscvCvLib.canonical_let_conv
       canonical_pair_elim “canonD” wrapper))
  |> riscvCvLib.cv_auto_trans;

val _ = List.app translate_instruction
  [(dfn'FSQRT_D_def,f64_sqrt_canon_def), (dfn'FADD_D_def,f64_add_riscv_def), (dfn'FSUB_D_def,f64_sub_riscv_def),
   (dfn'FMUL_D_def,f64_mul_riscv_def), (dfn'FDIV_D_def,f64_div_riscv_def),
   (dfn'FMSUB_D_def,fma64_canon_def), (dfn'FNMADD_D_def,fma64_canon_def),
   (dfn'FNMSUB_D_def,fma64_canon_def)];
