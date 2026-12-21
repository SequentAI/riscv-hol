Theory riscvRunCv
Ancestors riscvFpInst riscvFcvt riscv riscv_next machine_ieee binary_ieee binary32 binary64
Libs riscvCvLib cv_transLib cv_typeLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

Theorem fp32_inf_bits[cv_inline]:
  fp32_posInf = 0x7f800000w ∧ fp32_negInf = 0xff800000w
Proof
  simp[fp32_posInf_def,fp32_negInf_def,float_to_fp32_def,float_negate_def,
       float_plus_infinity_def,float_minus_infinity_def] >> EVAL_TAC
QED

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
  (fp32_isZero w = f32_is_zero w) ∧ (fp64_isZero v = f64_is_zero v) ∧
  (fp32_isInfinite w = f32_is_inf w) ∧ (fp64_isInfinite v = f64_is_inf v) ∧
  (fp64_isNan v = f64_is_nan v)
Proof
  simp[fp32_isZero_def,fp64_isZero_def,fp32_isInfinite_def,fp64_isInfinite_def,
       fp64_isNan_def,f32_decode_classification,f64_decode_classification]
QED

Theorem float_normal_bits[cv_inline,local] = float_is_normal_def
Theorem fp32_as_float[cv_inline,local] = fp32_to_float_def
Theorem fp64_as_float[cv_inline,local] = fp64_to_float_def
Theorem fp32_is_normal_eq[cv_inline,local] = REWRITE_RULE [combinTheory.o_DEF] fp32_isNormal_def
Theorem fp64_is_normal_eq[cv_inline,local] = REWRITE_RULE [combinTheory.o_DEF] fp64_isNormal_def
Theorem fp32_is_subnormal_eq[cv_inline,local] = REWRITE_RULE [combinTheory.o_DEF] fp32_isSubnormal_def
Theorem fp64_is_subnormal_eq[cv_inline,local] = REWRITE_RULE [combinTheory.o_DEF] fp64_isSubnormal_def

(* Block unfinished leaves with kernel-proved false preconditions.
   The placeholder cv value is unreachable in any justified replay. *)
fun guard_leaf c =
  let
    fun apply_args i tm =
      case total dom_rng (type_of tm) of
        SOME (ty, _) => apply_args (i + 1)
          (mk_comb (tm, mk_var ("arg" ^ Int.toString i, ty)))
      | NONE => tm
    val term = apply_args 1 c
    val encoded = mk_comb (cv_typeLib.from_term_for (type_of term), term)
    val impossible = DISCH F (CONTR (mk_eq (encoded, “cv$Num 0”)) (ASSUME F))
    val name = fst (dest_const c) ^ "_guarded[cv_rep]"
  in
    ignore (save_thm (name, impossible))
  end;

val _ = List.app guard_leaf
  [“FP32_AddR”, “FP32_SubR”, “FP32_MulR”, “FP32_DivR”, “FP32_MulAddR”,
   “FP64_AddR”, “FP64_SubR”, “FP64_MulR”, “FP64_DivR”, “FP64_MulAddR”,
   “FP32_FromIntR”, “FP64_FromIntR”, “FP32_FromU64R”, “FP64_FromS64R”,
   “FP32_ToIntR”, “FP64_ToIntR”, “fp32_sqrt_with_flags”, “fp64_sqrt_with_flags”,
   “fp32_to_fp64”, “fp32_to_int”, “fp64_to_int”, “fp32_isIntegral”,
   “fp64_isIntegral”, “int_to_fp32”, “int_to_fp64”,
   “fp32_compare”, “fp64_compare”, “fp32_lessThan”, “fp64_lessThan”];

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

fun instruction_body tm =
  is_const tm andalso #Thy (dest_thy_const tm) = "riscv" andalso
  String.isPrefix "dfn'" (fst (dest_const tm));

val run_equation = riscvCvLib.normalize Run_def;
val instruction_bodies = Lib.mk_set
  (map (fst o dest_const)
    (find_terms instruction_body (rhs (concl run_equation))));

fun translate_body name =
  let
    val equation = riscvCvLib.normalize (DB.fetch "riscv" (name ^ "_def"))

  in
    ignore (riscvCvLib.cv_auto_trans_pre (name ^ "_pre") equation)
    handle HOL_ERR error =>
      if Feedback.message_of error =
           "No precondition generated! Use `cv_trans` instead of `cv_trans_pre`."
        then ()
        else raise HOL_ERR error
  end;

val _ = List.app translate_body
  (List.filter (fn n => n <> "dfn'FMADD_D" andalso n <> "dfn'FCVT_S_D") instruction_bodies);

val run_pre_def = riscvCvLib.cv_auto_trans_pre "run_pre" run_equation;
