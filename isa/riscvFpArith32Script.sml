Theory riscvFpArith32
Ancestors riscvFpInst riscvFpArith64 riscvFcvt riscv binary32Arith binary32Flags binary32 machine_ieee binary_ieee
Libs riscvCvLib cv_transLib wordsLib blastLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

val nan32 = GSYM (cj 1 (SPEC_ALL f32_decode_classification));

Triviality f32_round_trip:
  (I ## float_to_fp32) ((I ## fp32_to_float) p) = p
Proof
  Cases_on `p` >> simp[pairTheory.PAIR_MAP, float_to_fp32_fp32_to_float]
QED

Triviality canon32_identity:
  canonS w = if f32_is_nan w then RV32_CanonicalNan else w
Proof
  simp[canonS_def, fp32_isNan_def, nan32]
QED

Triviality f32_nan_value:
  f32_is_nan w ⇔ float_value (fp32_to_float w) = NaN
Proof
  Cases_on `float_value (fp32_to_float w)` >>
  simp[f32_decode_classification, float_is_nan_def]
QED

Triviality f32_inf_value:
  f32_is_inf w ⇔ float_value (fp32_to_float w) = Infinity
Proof
  Cases_on `float_value (fp32_to_float w)` >>
  simp[f32_decode_classification, float_is_infinite_def]
QED

Triviality f32_finite_value:
  f32_is_finite w ⇔ ∃r. float_value (fp32_to_float w) = Float r
Proof
  simp[f32_decode_classification, float_is_finite_thm]
QED

Theorem fp32_signalling:
  float_is_signalling (fp32_to_float w) ⇔ FP32_IsSignalingNan w
Proof
  rw[FP32_IsSignalingNan_def, float_is_signalling_def, float_is_nan_def,
     float_value_def, fp32_to_float_def, wordsTheory.word_T_def] >>
  blastLib.FULL_BBLAST_TAC
QED

Triviality nonsignalling32:
  ¬f32_is_nan w ⇒ ¬FP32_IsSignalingNan w
Proof
  simp[GSYM fp32_signalling, nan32, float_is_signalling_def]
QED

Triviality canon32_uncurry:
  UNCURRY (λf w. (f,canonS w)) p = (I ## canonS) p
Proof
  Cases_on `p` >> simp[pairTheory.PAIR_MAP]
QED

Triviality f32_zero_value:
  f32_is_zero w ⇔ float_value (fp32_to_float w) = Float 0
Proof
  simp[f32_decode_classification, float_is_zero_float_value_EQ0]
QED

Triviality f32_finite_distinct:
  f32_is_finite w ⇒ ¬f32_is_nan w ∧ ¬f32_is_inf w
Proof
  simp[f32_decode_classification] >> metis_tac[float_distinct_finite]
QED

Triviality f32_encode_negate:
  float_to_fp32 (float_negate (fp32_to_float w)) = w ⊕ 0x80000000w
Proof
  simp[GSYM (cj 1 f32_decode_flip_sign), float_to_fp32_fp32_to_float]
QED

Theorem fp32_negate_bits[cv_inline]:
  fp32_negate w = w ⊕ 0x80000000w
Proof
  simp[fp32_negate_def, combinTheory.o_DEF, f32_encode_negate]
QED

Triviality f32_canon_infinity:
  canonS (float_to_fp32 (float_plus_infinity (:23 # 8))) = 0x7f800000w ∧
  canonS (float_to_fp32 (float_minus_infinity (:23 # 8))) = 0xff800000w
Proof
  simp[canonS_def, fp32_isNan_def, fp32_to_float_float_to_fp32,
       float_to_fp32_def, float_plus_infinity_def, float_minus_infinity_def,
       float_negate_def, float_is_nan_def, float_value_def] >> EVAL_TAC
QED

Triviality f32_canon_zero:
  canonS (float_to_fp32 (float_plus_zero (:23 # 8))) = 0w ∧
  canonS (float_to_fp32 (float_minus_zero (:23 # 8))) = 0x80000000w
Proof
  simp[canonS_def, fp32_isNan_def, fp32_to_float_float_to_fp32,
       float_to_fp32_def, float_plus_zero_def, float_minus_zero_def,
       float_negate_def, float_is_nan_def, float_value_def] >> EVAL_TAC
QED

val f32_special_simp =
  [f32_nan_value, f32_inf_value, f32_finite_value, f32_zero_value,
   pairTheory.PAIR_MAP, float_to_fp32_fp32_to_float,
   check_for_signalling_def, fp32_signalling, f32_decode_sign,
   nonsignalling32];

fun f32_special_tac equations =
  Cases_on `float_value (fp32_to_float a)` >>
  Cases_on `float_value (fp32_to_float b)` >>
  gvs (equations @ f32_special_simp) >>
  Cases_on `f32_sign a` >> Cases_on `f32_sign b` >>
  rw[] >>
  gvs (equations @ [canon32_identity, f32_nan_value,
       fp32_to_float_float_to_fp32, float_to_fp32_fp32_to_float,
       float_negate_nan_value, f32_decode_flip_sign, float_qnan_value]);

Definition f32_add_canon_def:
  f32_add_canon m a b = (I ## canonS) (fp32_add_with_flags m a b)
End

Theorem f32_add_canon_executable:
  f32_add_canon m a b =
    if f32_is_nan a ∨ f32_is_nan b then
      (clear_flags with InvalidOp :=
        (FP32_IsSignalingNan a ∨ FP32_IsSignalingNan b), RV32_CanonicalNan)
    else if f32_is_inf a then
      if f32_is_inf b ∧ f32_sign a ≠ f32_sign b then
        (invalidop_flags, RV32_CanonicalNan)
      else (clear_flags, a)
    else if f32_is_inf b then (clear_flags, b)
    else UNCURRY (λf w. (f,canonS w)) (f32_add_finite m a b)
Proof
  Cases_on `f32_is_finite a ∧ f32_is_finite b`
  >- gvs[f32_add_canon_def, fp32_add_with_flags_def, f32_finite_distinct,
         GSYM f32_add_finite_correct, f32_round_trip, canon32_uncurry] >>
  f32_special_tac [f32_add_canon_def, fp32_add_with_flags_def, float_add_def]
QED



Definition f32_sub_canon_def:
  f32_sub_canon m a b = (I ## canonS) (fp32_sub_with_flags m a b)
End

Theorem f32_sub_canon_executable:
  f32_sub_canon m a b =
    if f32_is_nan a ∨ f32_is_nan b then
      (clear_flags with InvalidOp :=
        (FP32_IsSignalingNan a ∨ FP32_IsSignalingNan b), RV32_CanonicalNan)
    else if f32_is_inf a then
      if f32_is_inf b ∧ f32_sign a = f32_sign b then
        (invalidop_flags, RV32_CanonicalNan)
      else (clear_flags, a)
    else if f32_is_inf b then (clear_flags, b ⊕ 0x80000000w)
    else UNCURRY (λf w. (f,canonS w)) (f32_add_finite m a (b ⊕ 0x80000000w))
Proof
  Cases_on `f32_is_finite a ∧ f32_is_finite b`
  >- gvs[f32_sub_canon_def, fp32_sub_with_flags_def, f32_finite_distinct,
         GSYM f32_sub_finite_correct, f32_round_trip, canon32_uncurry] >>
  f32_special_tac [f32_sub_canon_def, fp32_sub_with_flags_def, float_sub_def, f32_encode_negate]
QED

Definition f32_mul_canon_def:
  f32_mul_canon m a b = (I ## canonS) (fp32_mul_with_flags m a b)
End

Theorem f32_mul_canon_executable:
  f32_mul_canon m a b =
    if f32_is_nan a ∨ f32_is_nan b then
      (clear_flags with InvalidOp :=
        (FP32_IsSignalingNan a ∨ FP32_IsSignalingNan b), RV32_CanonicalNan)
    else if f32_is_inf a ∧ f32_is_zero b ∨ f32_is_inf b ∧ f32_is_zero a then
      (invalidop_flags, RV32_CanonicalNan)
    else if f32_is_inf a ∨ f32_is_inf b then (clear_flags, (if f32_sign a ≠ f32_sign b then 0xff800000w else 0x7f800000w))
    else UNCURRY (λf w. (f,canonS w)) (f32_mul_finite m a b)
Proof
  Cases_on `f32_is_finite a ∧ f32_is_finite b`
  >- gvs[f32_mul_canon_def, fp32_mul_with_flags_def, f32_finite_distinct,
         GSYM f32_mul_finite_correct, f32_round_trip, canon32_uncurry] >>
  f32_special_tac [f32_mul_canon_def, fp32_mul_with_flags_def, float_mul_def, f32_canon_infinity]
QED

Definition f32_div_canon_def:
  f32_div_canon m a b = (I ## canonS) (fp32_div_with_flags m a b)
End

Theorem f32_div_canon_executable:
  f32_div_canon m a b =
    if f32_is_nan a ∨ f32_is_nan b then
      (clear_flags with InvalidOp :=
        (FP32_IsSignalingNan a ∨ FP32_IsSignalingNan b), RV32_CanonicalNan)
    else if f32_is_inf a then
      if f32_is_inf b then (invalidop_flags, RV32_CanonicalNan) else (clear_flags, (if f32_sign a ≠ f32_sign b then 0xff800000w else 0x7f800000w))
    else if f32_is_inf b then (clear_flags, (if f32_sign a ≠ f32_sign b then 0x80000000w else 0w))
    else if f32_is_zero b then
      if f32_is_zero a then (invalidop_flags, RV32_CanonicalNan) else (dividezero_flags, (if f32_sign a ≠ f32_sign b then 0xff800000w else 0x7f800000w))
    else UNCURRY (λf w. (f,canonS w)) (f32_div_finite m a b)
Proof
  Cases_on `f32_is_finite a ∧ f32_is_finite b ∧ ¬f32_is_zero b`
  >- gvs[f32_div_canon_def, fp32_div_with_flags_def, f32_finite_distinct,
         GSYM f32_div_finite_correct, f32_round_trip, canon32_uncurry] >>
  f32_special_tac [f32_div_canon_def, fp32_div_with_flags_def, float_div_def, f32_canon_infinity, f32_canon_zero]
QED

Triviality f32_nearest_away_canonical_input:
  canonS (FP32_NearestAway (w, x, k)) =
  canonS (FP32_NearestAway (canonS w, x, k))
Proof
  Cases_on `f32_is_nan w` >> simp[canon32_identity] >>
  `¬f32_is_finite w` by
    metis_tac[f32_decode_classification, float_distinct_finite] >>
  simp[FP32_NearestAway_def, canon32_identity,
       RV32_CanonicalNan_def, fp32_finite_inline,
       EVAL “f32_is_nan 0x7fc00000w”,
       EVAL “f32_is_finite 0x7fc00000w”]
QED

Triviality f32_ties_away_canonical_input:
  (I ## canonS) (FP32_TiesAway (p, x, k)) =
  (I ## canonS) (FP32_TiesAway ((I ## canonS) p, x, k))
Proof
  Cases_on `p` >>
  rw[FP32_TiesAway_def, pairTheory.PAIR_MAP] >>
  simp[Once f32_nearest_away_canonical_input, canonS_def] >>
  rw[] >> gvs[]
QED

Definition f32_add_riscv_def:
  f32_add_riscv m a b = (I ## canonS) (FP32_AddR (m, a, b))
End

Theorem f32_add_riscv_executable:
  f32_add_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonS w)) (FP32_TiesAway
        (f32_add_canon roundTiesToEven a b, FP32_Scaled a + FP32_Scaled b, 1))
    else f32_add_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f32_add_riscv_def, FP32_AddR_def, f32_add_canon_def, canon32_uncurry] >>
  MATCH_ACCEPT_TAC f32_ties_away_canonical_input
QED

Definition f32_sub_riscv_def:
  f32_sub_riscv m a b = (I ## canonS) (FP32_SubR (m, a, b))
End

Theorem f32_sub_riscv_executable:
  f32_sub_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonS w)) (FP32_TiesAway
        (f32_sub_canon roundTiesToEven a b, FP32_Scaled a - FP32_Scaled b, 1))
    else f32_sub_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f32_sub_riscv_def, FP32_SubR_def, f32_sub_canon_def, canon32_uncurry] >>
  MATCH_ACCEPT_TAC f32_ties_away_canonical_input
QED

Definition f32_mul_riscv_def:
  f32_mul_riscv m a b = (I ## canonS) (FP32_MulR (m, a, b))
End

Theorem f32_mul_riscv_executable:
  f32_mul_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonS w)) (FP32_TiesAway
        (f32_mul_canon roundTiesToEven a b, FP32_Scaled a * FP32_Scaled b, 2 ** 149))
    else f32_mul_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f32_mul_riscv_def, FP32_MulR_def, f32_mul_canon_def, canon32_uncurry] >>
  MATCH_ACCEPT_TAC f32_ties_away_canonical_input
QED

Definition f32_div_riscv_def:
  f32_div_riscv m a b = (I ## canonS) (FP32_DivR (m, a, b))
End

Theorem f32_div_riscv_executable:
  f32_div_riscv m a b =
    if m = RMM then
      UNCURRY (λf w. (f,canonS w)) (FP32_TiesAway
        (f32_div_canon roundTiesToEven a b, FP32_Scaled a * 2 ** 149, absInt (FP32_Scaled b)))
    else f32_div_canon (ieeeRounding m) a b
Proof
  Cases_on `m = RMM` >>
  simp[f32_div_riscv_def, FP32_DivR_def, f32_div_canon_def, canon32_uncurry] >>
  MATCH_ACCEPT_TAC f32_ties_away_canonical_input
QED

Triviality f32_positive_zero_round:
  float_round_with_flags m F 0 = (clear_flags, float_plus_zero (:23 # 8))
Proof
  `f32_from_int m 0 = (clear_flags, 0w)` by (Cases_on `m` >> CONV_TAC cv_eval) >>
  mp_tac (Q.INST [`z` |-> `0i`] f32_from_int_correct) >>
  simp[pairTheory.PAIR_MAP, fp32_to_float_def, float_plus_zero_def]
QED

Triviality f32_zero_encoding:
  f32_is_zero w ⇒
  fp32_to_float w =
    if f32_sign w then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8)
Proof
  Cases_on `f32_sign w` >>
  simp[f32_decode_classification, float_is_zero, float_component_equality,
       f32_decode_sign, float_plus_zero_def, float_minus_zero_def, float_negate_def]
QED

Definition f32_sqrt_canon_def:
  f32_sqrt_canon m w = (I ## canonS) (fp32_sqrt_with_flags m w)
End

Theorem f32_sqrt_canon_executable:
  f32_sqrt_canon m w =
    if f32_is_nan w then
      (clear_flags with InvalidOp := FP32_IsSignalingNan w, RV32_CanonicalNan)
    else if f32_is_zero w then (clear_flags,w)
    else if f32_sign w then (invalidop_flags,RV32_CanonicalNan)
    else if f32_is_inf w then (clear_flags,w)
    else UNCURRY (λf v. (f,canonS v)) (f32_sqrt_positive m w)
Proof
  Cases_on `f32_is_finite w ∧ ¬f32_is_zero w ∧ ¬f32_sign w`
  >- gvs[f32_sqrt_canon_def, fp32_sqrt_with_flags_def, combinTheory.o_DEF,
         f32_finite_distinct, GSYM f32_sqrt_positive_correct, f32_round_trip, canon32_uncurry] >>
  Cases_on `f32_is_zero w`
  >- (`float_sqrt m (fp32_to_float w) = (clear_flags,fp32_to_float w)` by
        (Cases_on `f32_sign w` >>
         simp[f32_zero_encoding, float_sqrt_def, float_values, float_components,
              realTheory.SQRT_0, f32_positive_zero_round]) >>
      `¬f32_is_nan w` by
        metis_tac[f32_zero_value, f32_nan_value,
                  TypeBase.distinct_of “:float_value”] >>
      simp[f32_sqrt_canon_def, fp32_sqrt_with_flags_def, combinTheory.o_DEF,
           pairTheory.PAIR_MAP, float_to_fp32_fp32_to_float, canon32_identity]) >>
  `fp32_to_float w ≠ float_minus_zero (:23 # 8)` by
    metis_tac[f32_decode_classification, zero_properties] >>
  Cases_on `float_value (fp32_to_float w)` >>
  Cases_on `f32_sign w` >>
  gvs[f32_sqrt_canon_def, fp32_sqrt_with_flags_def, combinTheory.o_DEF,
      float_sqrt_def, f32_nan_value, f32_inf_value, f32_finite_value, f32_decode_sign,
      pairTheory.PAIR_MAP, f32_canon_infinity, check_for_signalling_def, fp32_signalling] >>
  gvs[canon32_identity, f32_nan_value, fp32_to_float_float_to_fp32, float_qnan_value] >>
  fs[GSYM f32_inf_value, f32_is_inf_def, f32_sign_def, f32_code_def,
     arithmeticTheory.LESS_MOD] >>
  qpat_x_assum `w2n w = _` (ACCEPT_TAC o REWRITE_RULE [wordsTheory.n2w_w2n] o AP_TERM “n2w:num -> word32”)
QED

Definition fma32_special_def:
  fma32_special a b c =
    if f32_is_nan a ∨ f32_is_nan b ∨ f32_is_nan c then
      (clear_flags with InvalidOp :=
        (FP32_IsSignalingNan a ∨ FP32_IsSignalingNan b ∨ FP32_IsSignalingNan c),
       RV32_CanonicalNan)
    else
      let product_inf = (f32_is_inf a ∨ f32_is_inf b) in
      let product_negative = (f32_sign a ≠ f32_sign b) in
      if f32_is_inf a ∧ f32_is_zero b ∨ f32_is_zero a ∧ f32_is_inf b ∨
         f32_is_inf c ∧ product_inf ∧ product_negative ≠ f32_sign c then
        (invalidop_flags, RV32_CanonicalNan)
      else
        (clear_flags, if f32_is_inf c ∧ ¬f32_sign c ∨ product_inf ∧ ¬product_negative
                      then 0x7f800000w else 0xff800000w)
End

Theorem fp32_nonfinite_cases[local]:
  (¬f32_is_finite w ⇔ f32_is_nan w ∨ f32_is_inf w)
Proof
  simp[f32_decode_classification] >> metis_tac[float_cases_finite,float_distinct_finite]
QED

Triviality sign_xor32:
  (fp32_to_float a).Sign ?? (fp32_to_float b).Sign =
    if f32_sign a ≠ f32_sign b then 1w else 0w
Proof
  Cases_on `f32_sign a` >> Cases_on `f32_sign b` >>
  simp[f32_decode_sign] >> EVAL_TAC
QED

Theorem fma32_special_correct[local]:
  ¬(f32_is_finite a ∧ f32_is_finite b ∧ f32_is_finite c) ⇒
  (I ## canonS) (fp32_mul_add_with_flags m a b c) = fma32_special a b c
Proof
  simp[fp32_nonfinite_cases, DE_MORGAN_THM] >>
  strip_tac >>
  simp[fma32_special_def,fp32_mul_add_with_flags_def,float_mul_add_def,
       pairTheory.PAIR_MAP, GSYM (cj 1 (SPEC_ALL f32_decode_classification)),
       GSYM (cj 2 (SPEC_ALL f32_decode_classification)),
       GSYM (cj 3 (SPEC_ALL f32_decode_classification)), sign_xor32, f32_decode_sign] >>
  Cases_on `f32_sign a ≠ f32_sign b` >>
  Cases_on `f32_sign c` >>
  fs[check_for_signalling_def,fp32_signalling] >>
  rw[] >> gvs[f32_canon_infinity, canon32_identity, f32_nan_value,
      fp32_to_float_float_to_fp32, float_qnan_value]
QED

Definition fma32_canon_def:
  fma32_canon r a b c =
    (I ## canonS) (FP32_MulAddR (r,a,b,c))
End

Theorem fma32_canon_executable:
  fma32_canon r a b c =
    if f32_is_finite a ∧ f32_is_finite b ∧ f32_is_finite c then
      UNCURRY (λf w. (f,canonS w))
        (if r = RMM then
          FP32_TiesAway
            (f32_fma_finite roundTiesToEven a b c,
             FP32_Scaled a * FP32_Scaled b + FP32_Scaled c * 2 ** 149,2 ** 149)
         else f32_fma_finite (ieeeRounding r) a b c)
    else fma32_special a b c
Proof
  Cases_on `f32_is_finite a ∧ f32_is_finite b ∧ f32_is_finite c`
  >- (Cases_on `r = RMM` >>
      simp[fma32_canon_def, FP32_MulAddR_def, fp32_mul_add_with_flags_def,
           GSYM f32_fma_finite_correct, f32_round_trip, canon32_uncurry]) >>
  Cases_on `r = RMM`
  >- (drule (Q.INST [`m` |-> `roundTiesToEven`] fma32_special_correct) >>
      Cases_on `fp32_mul_add_with_flags roundTiesToEven a b c` >>
      simp[pairTheory.PAIR_MAP] >> strip_tac >>
      `¬(FST (fma32_special a b c)).Precision` by
        (rw[fma32_special_def, clear_flags_def, invalidop_flags_def]) >>
      qpat_x_assum `(_,canonS _) = _`
        (fn th => assume_tac th >>
          mp_tac (BETA_RULE (AP_TERM “λp:flags # word32. (FST p).Precision” th))) >>
      simp[] >> strip_tac >>
      gvs[fma32_canon_def, FP32_MulAddR_def, FP32_TiesAway_def, pairTheory.PAIR_MAP]) >>
  simp[fma32_canon_def, FP32_MulAddR_def] >>
  irule fma32_special_correct >> asm_rewrite_tac[]
QED

Theorem fp32_inf_bits[cv_inline]:
  fp32_posInf = 0x7f800000w ∧ fp32_negInf = 0xff800000w
Proof
  simp[fp32_posInf_def,fp32_negInf_def,float_to_fp32_def,float_negate_def,
       float_plus_infinity_def,float_minus_infinity_def] >> EVAL_TAC
QED

Theorem fp32_zero_inline[cv_inline]:
  fp32_isZero w = f32_is_zero w
Proof
  simp[fp32_isZero_def, f32_decode_classification]
QED

val _ = List.app riscvCvLib.cv_auto_trans
  [fma32_canon_executable, f32_sqrt_canon_executable, f32_add_canon_executable, f32_sub_canon_executable,
   f32_mul_canon_executable, f32_div_canon_executable,
   f32_add_riscv_executable, f32_sub_riscv_executable,
   f32_mul_riscv_executable, f32_div_riscv_executable];

fun translate_instruction (def, wrapper) =
  riscvCvLib.normalize def
  |> RIGHT_CONV_RULE (DEPTH_CONV (riscvCvLib.canonical_let_conv
       canonical_pair_elim “canonS” wrapper))
  |> riscvCvLib.cv_auto_trans;

val _ = List.app translate_instruction
  [(dfn'FSQRT_S_def,f32_sqrt_canon_def), (dfn'FADD_S_def,f32_add_riscv_def), (dfn'FSUB_S_def,f32_sub_riscv_def),
   (dfn'FMUL_S_def,f32_mul_riscv_def), (dfn'FDIV_S_def,f32_div_riscv_def),
   (dfn'FMADD_S_def,fma32_canon_def), (dfn'FMSUB_S_def,fma32_canon_def),
   (dfn'FNMADD_S_def,fma32_canon_def), (dfn'FNMSUB_S_def,fma32_canon_def)];
