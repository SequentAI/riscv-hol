Theory riscvFpBits
Ancestors riscvFpInst ieeeFp binary32 binary64 riscv machine_ieee binary_ieee
Libs riscvCvLib cv_transLib wordsLib

Theorem fmv_x_w_raw:
  fpEnabled () s ⇒
  dfn'FMV_X_S (rd, rs) s =
    write'GPR (sw2sw ((31 >< 0) (FPRD rs s) : word32), rd) s
Proof
  simp[dfn'FMV_X_S_def, FPRS_raw_def, FPRD_def]
QED

Theorem fsw_raw:
  fpEnabled () s ∧ v = GPR rs1 s + sw2sw offs ∧
  ((1 >< 0) v : word2) = 0w ∧ dataAddr (v, 4, PMP_Write) s = TR_Address p ⇒
  dfn'FSW (rs1, rs2, offs) s =
    rawWriteData (p, w2w ((31 >< 0) (FPRD rs2 s) : word32), 4) s
Proof
  strip_tac >> gvs[dfn'FSW_def, FPRS_raw_def, FPRD_def]
QED

Theorem fprs_bad_box:
  ((63 >< 32) (FPRD rs s) : word32) ≠ 0xffffffffw ⇒
  FPRS rs s = RV32_CanonicalNan
Proof
  simp[FPRS_def, FPRD_def]
QED

Triviality fp32_decode_inj:
  fp32_to_float a = fp32_to_float b ⇔ a = b
Proof
  metis_tac[float_to_fp32_fp32_to_float]
QED

Triviality fp64_decode_inj:
  fp64_to_float a = fp64_to_float b ⇔ a = b
Proof
  metis_tac[float_to_fp64_fp64_to_float]
QED

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

fun translate_compare def classes injective unpack =
  riscvCvLib.normalize def
  |> RIGHT_CONV_RULE (REWR_CONV fp_compare_bits)
  |> SIMP_RULE (srw_ss()) [
       fp_real_lt_def, fp_magnitude_lt_def, GSYM classes, injective]
  |> SIMP_RULE (srw_ss()) [unpack]
  |> riscvCvLib.cv_auto_trans
  |> ignore;

val _ = translate_compare fp32_compare_def f32_decode_classification
  fp32_decode_inj fp32_to_float_def;
val _ = translate_compare fp64_compare_def f64_decode_classification
  fp64_decode_inj fp64_to_float_def;

Theorem fp32_less_than_executable[local]:
  fp32_lessThan a b ⇔ fp32_compare a b = LT
Proof
  simp[fp32_lessThan_def, fp32_compare_def, float_less_than_def, combinTheory.o_DEF]
QED

Theorem fp64_less_than_executable[local]:
  fp64_lessThan a b ⇔ fp64_compare a b = LT
Proof
  simp[fp64_lessThan_def, fp64_compare_def, float_less_than_def, combinTheory.o_DEF]
QED

val _ = List.app (ignore o riscvCvLib.cv_auto_trans)
  [fp32_less_than_executable, fp64_less_than_executable];
