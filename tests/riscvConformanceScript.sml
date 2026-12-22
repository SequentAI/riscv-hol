Theory riscvConformance
Ancestors riscvReplayBase riscvDecodeCv riscvNextCv riscv
Libs riscvCvLib cv_computeLib wordsLib

Definition conformance_state_def:
  conformance_state mode (setup:word64 list) gprs fprs reservation program =
    zero_state with
      <| c_MCSR := K ((MCSR zero_state) with
           <| misa := rec'misa (EL 1 setup); mstatus := rec'mstatus (EL 2 setup);
              mtvec := EL 3 setup; mepc := EL 4 setup; mcounteren := EL 6 setup;
              pmpcfg0 := EL 8 setup; pmpaddr0 := EL 9 setup; pmpaddr1 := EL 10 setup |>);
         c_SCSR := K ((SCSR zero_state) with <| sepc := EL 5 setup; scounteren := EL 7 setup |>);
         c_UCSR := K ((UCSR zero_state) with fpcsr := rec'FPCSR (w2w (EL 11 setup)));
         c_PC := K (HD setup);
         c_ReserveLoad := K reservation;
         c_privilege := K (privLevel mode);
         c_gpr := K (FOLDL (λregs (i,v). (i =+ v) regs) (K 0w) gprs);
         c_fpr := K (FOLDL (λregs (i,v). (i =+ v) regs) (K 0w) fprs);
         c_cycles := K (EL 12 setup);
         c_instret := K (EL 13 setup);
         MEM8 := FOLDL (λmem (i,v). (i =+ v) mem) (K 0w) program |>
End

Definition conformance_observed_def:
  conformance_observed addresses s =
    (GENLIST (λi. GPR (n2w i) s) 32,
     GENLIST (λi. FPRD (n2w i) s) 32,
     [PC s; w2w (MCSR s).mstatus.FS; w2w (reg'FPCSR (fcsr s));
      reg'mcause (MCSR s).mcause; (MCSR s).mtval; (MCSR s).mepc;
      s.c_cycles s.procID; s.c_instret s.procID],
     ReserveLoad s, MAP s.MEM8 addresses)
End

val _ = riscvCvLib.cv_auto_trans conformance_observed_def;

Definition conformance_decoded_def:
  conformance_decoded s = (FST (Fetch () s), step_inst s)
End

val _ = riscvCvLib.cv_auto_trans conformance_decoded_def;
