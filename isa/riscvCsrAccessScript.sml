Theory riscvCsrAccess
Ancestors riscvCsrRead riscvCsrWrite riscv
Libs riscvCvLib wordsLib cv_transLib

val csr_logged_pre_def = riscvCvLib.cv_auto_trans_pre "csr_logged_pre"
  (REWRITE_RULE [riscvCvLib.normalize write'CSR_def] (riscvCvLib.normalize writeCSR_def));

Theorem csr_logged_pre_allowed[cv_pre]:
  is_CSR_defined csr ∧ csrRW csr ≠ 3w ⇒ csr_logged_pre (csr,v) s
Proof
  simp[csr_logged_pre_def,csr_map_pre_defined,csr_write_pre_allowed]
QED

val csr_access_pre_def =
  riscvCvLib.cv_auto_trans_pre "csr_access_pre" (riscvCvLib.normalize accessCSR_def);

Theorem csr_access_pre_total[cv_pre]:
  ∀operand s. csr_access_pre operand s
Proof
  rpt gen_tac >> PairCases_on `operand` >> simp[csr_access_pre_def] >>
  rpt strip_tac >> fs[checkCSROp_def,check_CSR_access_def] >>
  irule csr_logged_pre_allowed >> simp[]
QED
