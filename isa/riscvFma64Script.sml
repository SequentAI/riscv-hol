Theory riscvFma64
Ancestors riscvFetchCv riscv machine_ieee binary_ieee binary64Arith binary64 cv_std
Libs riscvCvLib wordsLib blastLib cv_transLib

val classes = CONJUNCTS (SPEC_ALL f64_decode_classification);
val finite64 = GSYM (List.nth (classes, 3));
val nan64 = GSYM (hd classes);
val inf64 = GSYM (List.nth (classes, 1));
val zero64 = GSYM (List.nth (classes, 2));

Theorem canon_f64_nan[simp,local]:
  canonD (float_to_fp64 (float_some_qnan op)) = RV64_CanonicalNan
Proof
  simp[canonD_def, fp64_isNan_def, fp64_to_float_float_to_fp64,
       some_nan_properties]
QED

Theorem canonical_fma64_nan:
  fp64_isNan a ∨ fp64_isNan b ∨ fp64_isNan c ⇒
  (I ## canonD) (FP64_MulAddR (m,a,b,c)) =
    (check_for_signalling [fp64_to_float a; fp64_to_float b; fp64_to_float c],
     RV64_CanonicalNan)
Proof
  strip_tac >>
  Cases_on `m = RMM` >>
  gvs[FP64_MulAddR_def, FP64_TiesAway_def, fp64_mul_add_with_flags_def,
      float_mul_add_def, fp64_isNan_def, check_for_signalling_def,
      clear_flags_def, pairTheory.PAIR_MAP]
QED

Theorem fp64_finite_inline[cv_inline]:
  fp64_isFinite w = f64_is_finite w
Proof
  simp[fp64_isFinite_def,finite64]
QED

Theorem fp64_nan_inline[cv_inline]:
  fp64_isNan w = f64_is_nan w
Proof
  simp[fp64_isNan_def,nan64]
QED

Theorem canonical_fma64_finite[local]:
  f64_is_finite a ∧ f64_is_finite b ∧ f64_is_finite c ⇒
  fp64_mul_add_with_flags m a b c = f64_fma_finite m a b c
Proof
  strip_tac >> mp_tac (Q.SPECL [`a`,`b`,`c`,`m`] (GENL [“a:word64”,“b:word64”,“c:word64”,“m:rounding”] f64_fma_finite_correct)) >>
  Cases_on `f64_fma_finite m a b c` >>
  gs[fp64_mul_add_with_flags_def, pairTheory.PAIR_MAP, float_to_fp64_fp64_to_float] >> disch_then (SUBST1_TAC o SYM) >> simp[float_to_fp64_fp64_to_float]
QED

Theorem sign_xor64[local]:
  (fp64_to_float a).Sign ?? (fp64_to_float b).Sign =
    if f64_sign a ≠ f64_sign b then 1w else 0w
Proof
  Cases_on `f64_sign a` >> Cases_on `f64_sign b` >>
  simp[f64_decode_sign] >> EVAL_TAC
QED

Theorem canon_f64_inf[local,simp]:
  canonD (float_to_fp64 (float_plus_infinity (:52#11))) = 0x7ff0000000000000w ∧
  canonD (float_to_fp64 (float_minus_infinity (:52#11))) = 0xfff0000000000000w
Proof
  simp[canonD_def,fp64_isNan_def,fp64_to_float_float_to_fp64,
       float_to_fp64_def,float_is_nan_def,float_value_def,
       float_plus_infinity_def,float_minus_infinity_def] >>
  EVAL_TAC
QED

Theorem fp64_signalling:
  float_is_signalling (fp64_to_float w) ⇔ FP64_IsSignalingNan w
Proof
  rw[FP64_IsSignalingNan_def,float_is_signalling_def,float_is_nan_def,
       float_value_def,fp64_to_float_def,wordsTheory.word_T_def] >>
  blastLib.FULL_BBLAST_TAC
QED

Definition fma64_special_def:
  fma64_special a b c =
    if f64_is_nan a ∨ f64_is_nan b ∨ f64_is_nan c then
      (clear_flags with InvalidOp :=
        (FP64_IsSignalingNan a ∨ FP64_IsSignalingNan b ∨ FP64_IsSignalingNan c),
       RV64_CanonicalNan)
    else
      let product_inf = (f64_is_inf a ∨ f64_is_inf b) in
      let product_negative = (f64_sign a ≠ f64_sign b) in
      if f64_is_inf a ∧ f64_is_zero b ∨ f64_is_zero a ∧ f64_is_inf b ∨
         f64_is_inf c ∧ product_inf ∧ product_negative ≠ f64_sign c then
        (invalidop_flags, RV64_CanonicalNan)
      else
        (clear_flags, if f64_is_inf c ∧ ¬f64_sign c ∨ product_inf ∧ ¬product_negative
                      then 0x7ff0000000000000w else 0xfff0000000000000w)
End

Theorem fma64_special_precision[local,simp]:
  ¬(FST (fma64_special a b c)).Precision
Proof
  rw[fma64_special_def, clear_flags_def, invalidop_flags_def]
QED

Theorem fp64_nonfinite_cases[local]:
  (¬f64_is_finite w ⇔ f64_is_nan w ∨ f64_is_inf w)
Proof
  simp classes >> metis_tac[float_cases_finite,float_distinct_finite]
QED

Theorem fma64_special_correct[local]:
  ¬(f64_is_finite a ∧ f64_is_finite b ∧ f64_is_finite c) ⇒
  (I ## canonD) (fp64_mul_add_with_flags m a b c) = fma64_special a b c
Proof
  simp[fp64_nonfinite_cases, DE_MORGAN_THM] >>
  strip_tac >>
  simp[fma64_special_def,fp64_mul_add_with_flags_def,float_mul_add_def,
       pairTheory.PAIR_MAP,nan64,inf64,zero64,sign_xor64,f64_decode_sign] >>
  Cases_on `f64_sign a ≠ f64_sign b` >>
  Cases_on `f64_sign c` >>
  fs[check_for_signalling_def,fp64_signalling] >>
  rw[] >> gvs[canon_f64_nan,canon_f64_inf]
QED

Definition fma64_canon_def:
  fma64_canon r a b c =
    (I ## canonD) (FP64_MulAddR (r,a,b,c))
End

Theorem fma64_canon_executable:
  fma64_canon r a b c =
    if f64_is_finite a ∧ f64_is_finite b ∧ f64_is_finite c then
      UNCURRY (λf w. (f,canonD w))
        (if r = RMM then
          FP64_TiesAway
            (f64_fma_finite roundTiesToEven a b c,
             FP64_Scaled a * FP64_Scaled b + FP64_Scaled c * 2 ** 1074,
             2 ** 1074)
         else f64_fma_finite (ieeeRounding r) a b c)
    else fma64_special a b c
Proof
  Cases_on `f64_is_finite a ∧ f64_is_finite b ∧ f64_is_finite c`
  >- (Cases_on `r = RMM` >>
      simp[fma64_canon_def,FP64_MulAddR_def,canonical_fma64_finite,
           pairTheory.PAIR_MAP,pairTheory.ELIM_UNCURRY]) >>
  Cases_on `r = RMM`
  >- (drule (Q.INST [`m` |-> `roundTiesToEven`] fma64_special_correct) >>
      Cases_on `fp64_mul_add_with_flags roundTiesToEven a b c` >>
      simp[pairTheory.PAIR_MAP] >> strip_tac >>
      `¬q.Precision` by metis_tac[fma64_special_precision,pairTheory.FST] >>
      simp[fma64_canon_def,FP64_MulAddR_def,FP64_TiesAway_def,pairTheory.PAIR_MAP]) >>
  simp[fma64_canon_def,FP64_MulAddR_def] >>
  irule fma64_special_correct >> asm_rewrite_tac[]
QED

val _ = riscvCvLib.cv_auto_trans fma64_canon_executable;

Theorem fma64_leaf_replays:
  fma64_canon RNE 0x3ff0000000000000w 0x3ff0000000000000w 0x3ca0000000000000w =
    (clear_flags with Precision := T,0x3ff0000000000000w) ∧
  fma64_canon RMM 0x3ff0000000000000w 0x3ff0000000000000w 0x3ca0000000000000w =
    (clear_flags with Precision := T,0x3ff0000000000001w) ∧
  SND (fma64_canon RMM 0x7fefffffffffffffw 0x4000000000000000w 0w) =
    0x7ff0000000000000w ∧
  SND (fma64_canon RMM 0xffefffffffffffffw 0x4000000000000000w 0w) =
    0xfff0000000000000w ∧
  fma64_canon RMM 0x7ff8000000000001w 0w 0w = (clear_flags,0x7ff8000000000000w) ∧
  fma64_canon RMM 0x7ff0000000000001w 0w 0w = (invalidop_flags,0x7ff8000000000000w) ∧
  fma64_canon RMM 0w 0x7ff0000000000000w 0w = (invalidop_flags,0x7ff8000000000000w) ∧
  fma64_canon RMM 0x3ff0000000000000w 0xfff0000000000000w 0w =
    (clear_flags,0xfff0000000000000w)
Proof
  CONV_TAC cv_eval
QED
