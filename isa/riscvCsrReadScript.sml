Theory riscvCsrRead
Ancestors riscvCsrCommon riscv_step riscv
Libs riscvCsrLib riscvCvLib wordsLib blastLib cv_transLib

val csr_read_value_cases = riscvCsrLib.define_with_fallback "csr_read_value"
  (``raise'exception e s : word64 # riscv_state``, ``(0w:word64,s:riscv_state)``) CSRMap_def;

Theorem csr_read_value_defined[local]:
  is_CSR_defined csr ⇒ CSRMap csr s = csr_read_value csr s
Proof
  strip_tac >> irule csr_read_value_cases >>
  fs[is_CSR_defined_def, is_mhpm_CSR_def] >>
  blastLib.FULL_BBLAST_TAC
QED

val _ = riscvCvLib.cv_auto_trans (fetch "-" "csr_read_value_def");

Theorem cv_CSRMap_thm[cv_rep]:
  is_CSR_defined csr ⇒
  from_pair from_word from_riscv_riscv_riscv_state (CSRMap csr s) =
  cv_csr_read_value (from_word csr) (from_riscv_riscv_riscv_state s)
Proof
  simp[csr_read_value_defined, fetch "-" "cv_csr_read_value_thm"]
QED

(* The read wrapper adds no state changes. *)
val _ = save_thm ("CSR_map_inline[cv_inline]", riscvCvLib.normalize CSR_def);
