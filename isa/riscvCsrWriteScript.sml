Theory riscvCsrWrite
Ancestors riscvCsrCommon riscv_step riscv
Libs riscvCvLib wordsLib blastLib cv_transLib

val _ = save_thm ("fflags_insert_inline[cv_inline]", fflags_insert);
val write_pmp_pre_def =
  riscvCvLib.cv_auto_trans_pre "write_pmp_pre" (riscvCvLib.normalize write_pmpaddr_def);

Theorem write_pmp_pre_total[cv_pre]:
  ∀i v s. write_pmp_pre (i,v) s
Proof
  rpt gen_tac >> wordsLib.Cases_on_word_value `i` >> simp[write_pmp_pre_def]
QED

Theorem csr_write_exception_cv[cv_rep]:
  F ⇒ from_riscv_riscv_state
    (SND (raise'exception (INTERNAL_ERROR
      ("unexpected CSR write to " ++ word_to_hex_string (csr:word12))) s
      : unit # riscv_state)) = cv$Num 0
Proof
  simp[]
QED

val csr_write_pre_def =
  riscvCvLib.cv_auto_trans_pre "csr_write_pre" (riscvCvLib.normalize write'CSRMap_def);

Theorem csr_write_pre_allowed[cv_pre]:
  is_CSR_defined csr ∧ csrRW csr ≠ 3w ⇒ csr_write_pre (v,csr) s
Proof
  simp[csr_write_pre_def,is_CSR_defined_def,is_mhpm_CSR_def,csrRW_def] >>
  blastLib.BBLAST_TAC
QED
