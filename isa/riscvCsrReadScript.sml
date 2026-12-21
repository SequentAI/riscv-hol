Theory riscvCsrRead
Ancestors riscvCsrCommon riscv_step riscv
Libs riscvCvLib wordsLib blastLib cv_transLib

Theorem csr_exception_cv[cv_rep]:
  F ⇒ from_pair from_word from_riscv_riscv_state
    (raise'exception e s : word64 # riscv_state) = cv$Num 0
Proof
  simp[]
QED

val csr_map_pre_def = riscvCvLib.cv_auto_trans_pre "csr_map_pre" (riscvCvLib.normalize CSRMap_def);

Theorem csr_map_pre_defined[cv_pre]:
  (csr_map_pre csr s ⇔ is_CSR_defined csr)
Proof
  simp[csr_map_pre_def,is_CSR_defined_def,is_mhpm_CSR_def] >>
  blastLib.BBLAST_TAC
QED

Theorem csr_map_pre_checked[cv_pre]:
  checkCSROp (csr,f,a) s ⇒ csr_map_pre csr s
Proof
  simp[checkCSROp_def,csr_map_pre_defined]
QED

(* The read wrapper adds no state changes. *)
val _ = save_thm ("CSR_map_inline[cv_inline]", riscvCvLib.normalize CSR_def);
