Theory riscvUserStepTest
Ancestors riscvStep riscvUser riscv_next riscv
Libs riscvStepLib

val step_tac = CONV_TAC (LHS_CONV riscvStepLib.run_conv);

Theorem compressed_addi_next:
  user_bare s ∧ checkInterrupts () s = NONE ∧
  FST (Fetch () s) = F_Result (Half h) ∧ haveRVC () s ∧
  DecodeRVC h = ArithI (ADDI (rd,rs,offset)) ⇒
  Next s =
    cycle_step (next_post (¬word_bit 2 (MCSR s).mcountinhibit)
      (w2w h, write'GPR (GPR rs (exec_state s) + sw2sw offset,rd) (exec_state s)))
Proof
  strip_tac >>
  `step_inst s = SOME (ArithI (ADDI (rd,rs,offset)))` by
    simp[step_inst_def, fetch_inst_def] >>
  qpat_x_assum `step_inst s = _` (assume_tac o riscvStepLib.next_rule) >>
  fs[fetch_bits_def]
QED

Theorem denied_upper_parcel:
  user_bare s ∧ ¬word_bit 0 (PC s) ∧ haveRVC () s ∧
  pmpCheck (PC s,2,PMP_Execute,User) s ∧
  FST (rawReadInst (PC s) s) = Word w ∧
  ¬pmpCheck (PC s + 2w,2,PMP_Execute,User) s ⇒
  FST (Fetch () s) = F_Error (Internal (FETCH_FAULT (Fetch_Fault,PC s + 2w)))
Proof
  simp[user_fetch]
QED

Theorem lr_d_reservation:
  user_bare s ∧ ¬in32BitMode () s ∧ (2 >< 0) (GPR rs s) = (0w:word3) ∧
  pmpCheck (GPR rs s,8,PMP_Read,User) s ⇒
  Run (AMO (LR_D (aq,rl,rd,rs))) s =
    write'ReserveLoad (SOME (GPR rs s)) (write'GPR (rawReadData (GPR rs s) s,rd) s)
Proof
  strip_tac >> step_tac >> simp[]
QED

Theorem sc_d_reservation:
  user_bare s ∧ ¬in32BitMode () s ∧ (2 >< 0) (GPR rs s) = (0w:word3) ∧
  pmpCheck (GPR rs s,8,PMP_Write,User) s ⇒
  Run (AMO (SC_D (aq,rl,rd,rs,src))) s =
    write'ReserveLoad NONE
      (if ReserveLoad s = SOME (GPR rs s) then
         write'GPR (0w,rd) (rawWriteData (GPR rs s,GPR src s,8) s)
       else write'GPR (1w,rd) s)
Proof
  strip_tac >> step_tac >> Cases_on `ReserveLoad s = SOME (GPR rs s)` >> simp[]
QED

Theorem sc_d_denied:
  user_bare s ∧ ¬in32BitMode () s ∧ (2 >< 0) (GPR rs s) = (0w:word3) ∧
  ¬pmpCheck (GPR rs s,8,PMP_Write,User) s ⇒
  Run (AMO (SC_D (aq,rl,rd,rs,src))) s =
    signalAddressException (Store_AMO_Fault,GPR rs s) s
Proof
  strip_tac >> step_tac >> simp[]
QED

Theorem lr_d_misaligned:
  user_bare s ∧ ¬in32BitMode () s ∧ (2 >< 0) (GPR rs s) ≠ (0w:word3) ⇒
  Run (AMO (LR_D (aq,rl,rd,rs))) s =
    signalAddressException (Load_Misaligned,GPR rs s) s
Proof
  strip_tac >> step_tac >> simp[]
QED
