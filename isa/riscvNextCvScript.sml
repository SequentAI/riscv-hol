Theory riscvNextCv
Ancestors riscvRunCv riscv_next riscv
Libs riscvCvLib cv_transLib wordsLib

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

Theorem next_executable:
  Next s =
    cycle_step
      (case checkInterrupts () s of
         SOME (i, p) => takeTrap (T, interruptIndex i, PC s, 0w, p) (next_pre s)
       | NONE =>
           UNCURRY (λf t.
             next_post (¬word_bit 2 (s.c_MCSR s.procID).mcountinhibit)
               (fetch_bits f, Run (fetch_inst f (haveRVC () s)) t))
             (Fetch () (next_pre s)))
Proof
  simp[Next_split, fetchAndExecute_next_pre, exec_state_def] >>
  Cases_on `checkInterrupts () s` >> simp[] >>
  Cases_on `Fetch () s` >> simp[Fetch_next_pre]
QED

val next_precondition_def = riscvCvLib.cv_auto_trans_pre "next_guard" next_executable;
