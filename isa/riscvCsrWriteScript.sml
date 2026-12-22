Theory riscvCsrWrite
Ancestors riscvCsrCommon riscv_step riscv
Libs riscvCsrLib riscvCvLib wordsLib blastLib cv_transLib

val _ = save_thm ("fflags_insert_inline[cv_inline]", fflags_insert);
val write_pmp_pre_def =
  riscvCvLib.cv_auto_trans_pre "write_pmp_pre" (riscvCvLib.normalize write_pmpaddr_def);

Theorem write_pmp_pre_total[cv_pre]:
  ∀i v s. write_pmp_pre (i,v) s
Proof
  rpt gen_tac >> wordsLib.Cases_on_word_value `i` >> simp[write_pmp_pre_def]
QED

val csr_write_value_cases = riscvCsrLib.define_with_fallback "csr_write_value"
  (``SND (raise'exception e s : unit # riscv_state)``, ``s:riscv_state``) write'CSRMap_def;

Theorem csr_write_value_allowed[local]:
  is_CSR_defined csr ∧ csrRW csr ≠ 3w ⇒
  write'CSRMap (v,csr) s = csr_write_value (v,csr) s
Proof
  strip_tac >> irule csr_write_value_cases >>
  fs[is_CSR_defined_def, is_mhpm_CSR_def, csrRW_def] >>
  blastLib.FULL_BBLAST_TAC
QED

val _ = riscvCvLib.cv_auto_trans (fetch "-" "csr_write_value_def");

Theorem cv_write'CSRMap_thm[cv_rep]:
  is_CSR_defined csr ∧ csrRW csr ≠ 3w ⇒
  from_riscv_riscv_riscv_state (write'CSRMap (v,csr) s) =
  cv_csr_write_value (cv$Pair (from_word v) (from_word csr)) (from_riscv_riscv_riscv_state s)
Proof
  simp[csr_write_value_allowed, cv_typeTheory.from_pair_def,
       fetch "-" "cv_csr_write_value_thm"]
QED
