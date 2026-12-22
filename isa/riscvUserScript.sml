Theory riscvUser
Ancestors riscv riscv_next riscv_step[qualified]
Libs riscvCvLib wordsLib

Definition user_bare_def:
  user_bare s ⇔
    s.c_privilege s.procID = 0w ∧
    (s.c_SCSR s.procID).satp = 0w ∧
    ¬(s.c_MCSR s.procID).mstatus.MPRV
End

Theorem user_bare_privilege:
  user_bare s ⇒ curPrivilege () s = User ∧ effectivePrivilege () s = User
Proof
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [user_bare_def, curPrivilege_def, effectivePrivilege_def, privilege_def, MCSR_def]
QED

Triviality user_bare_translate:
  user_bare s ⇒ translateAddr (a, ft, ac, p) s = TR_Address a
Proof
  strip_tac >> irule riscv_stepTheory.translateAddr_Bare >>
  fs[user_bare_def, wordsTheory.WORD_EXTRACT_ZERO2]
QED

Theorem user_bare_fetch_addr:
  user_bare s ⇒
  fetchAddr a s =
    if pmpCheck (a,2,PMP_Execute,User) s then TR_Address a else TR_Fault Fetch_Fault
Proof
  strip_tac >> simp[fetchAddr_def, LET_THM, user_bare_privilege, user_bare_translate]
QED

Theorem user_bare_data_addr:
  user_bare s ⇒
  dataAddr (a,n,kind) s =
    if pmpCheck (a,n,kind,User) s then TR_Address a
    else TR_Fault (if kind = PMP_Read then Load_Fault else Store_AMO_Fault)
Proof
  strip_tac >>
  Cases_on `kind` >>
  simp[dataAddr_def, LET_THM, user_bare_privilege, user_bare_translate, accessFault_def]
QED

Theorem user_bare_exec_state:
  user_bare (exec_state s) ⇔ user_bare s
Proof
  qspec_then `next_pre s` strip_assume_tac Fetch_state >>
  simp[exec_state_def, next_pre_def, user_bare_def]
QED

Theorem no_pending_interrupts:
  read_mip () s = 0w ⇒ checkInterrupts () s = NONE
Proof
  simp[checkInterrupts_def, LET_THM, highestInterrupt_def] >> rw[]
QED

Theorem user_next:
  step_inst s = SOME i ⇒
  Next s =
    cycle_step (next_post (¬word_bit 2 (MCSR s).mcountinhibit)
      (fetch_bits (FST (Fetch () s)), Run i (exec_state s)))
Proof
  Cases_on `checkInterrupts () s` >>
  simp[Next_split, step_inst_def, fetchAndExecute_next_pre, MCSR_def]
QED

Theorem trans_result_if:
  (case (if permitted then TR_Address a else TR_Fault e) of
     TR_Address p => success p
   | TR_Fault f => fault f) =
  if permitted then success a else fault e
Proof
  Cases_on `permitted` >> simp[]
QED

Triviality pmp_entry_skip:
  pmpEntryCheck (i,a,last,kind,priv) (s with c_Skip := skip) =
  pmpEntryCheck (i,a,last,kind,priv) s
Proof
  simp[pmpEntryCheck_def, pmpRegion_def, pmpcfg_ent_def, pmpaddr_def, MCSR_def, LET_THM]
QED

Triviality raw_read_context:
  (user_bare (SND (rawReadInst pc s)) ⇔ user_bare s) ∧
  pmpCheck (a,n,kind,priv) (SND (rawReadInst pc s)) = pmpCheck (a,n,kind,priv) s ∧
  (SND (rawReadInst pc s)).MEM8 = s.MEM8
Proof
  qspecl_then [`pc`,`s`] strip_assume_tac rawReadInst_state >>
  simp[user_bare_def, pmpCheck_def, pmp_entry_skip, LET_THM]
QED

val fetch_context = “user_bare s”;
val fetch_rewrites =
  [riscvCvLib.normalize Fetch_def, ASSUME fetch_context, user_bare_fetch_addr,
   trans_result_if, raw_read_context, LET_THM, pairTheory.UNCURRY, pairTheory.ELIM_UNCURRY,
   Delta_write'Delta, write'Delta_write'Delta];
val user_fetch = save_thm ("user_fetch",
  DISCH fetch_context (SIMP_CONV (srw_ss()) fetch_rewrites “Fetch () s”));
