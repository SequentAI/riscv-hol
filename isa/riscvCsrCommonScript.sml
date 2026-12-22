Theory riscvCsrCommon
Ancestors riscvDecodeCv riscv
Libs riscvCvLib blastLib cv_memLib cv_transLib

fun translate_selector definition =
  let
    val selector = rator (lhs (concl (SPEC_ALL definition)))
    val arg = mk_var ("r", fst (dom_rng (type_of selector)))
    val application = mk_comb (selector, arg)
    fun matches (pattern, _) = can (match_term pattern) application
  in
    if List.exists matches (cv_memLib.cv_rep_thms ()) then ()
    else riscvCvLib.cv_auto_trans definition
  end;

val _ = List.app translate_selector
  (List.concat (map TypeBase.accessors_of
     [``:riscv_state``, ``:MachineCSR``, ``:SupervisorCSR``,
      ``:UserCSR``, ``:mstatus``, ``:FPCSR``]));

Theorem reg_mstatus_flat:
  reg'mstatus x =
    (w2w ((40 >< 0) x.mstatus'rst : 41 word) << 23) ||
    (if x.TSR then 0x400000w else 0w) ||
    (if x.TW then 0x200000w else 0w) ||
    (if x.TVM then 0x100000w else 0w) ||
    (if x.MXR then 0x80000w else 0w) ||
    (if x.SUM then 0x40000w else 0w) ||
    (if x.MPRV then 0x20000w else 0w) ||
    (w2w ((42 >< 41) x.mstatus'rst : word2) << 15) ||
    (w2w x.FS << 13) || (w2w x.MPP << 11) ||
    (w2w ((44 >< 43) x.mstatus'rst : word2) << 9) ||
    (if x.SPP then 0x100w else 0w) ||
    (if x.MPIE then 0x80w else 0w) ||
    (w2w ((45 >< 45) x.mstatus'rst : word1) << 6) ||
    (if x.SPIE then 0x20w else 0w) ||
    (w2w ((46 >< 46) x.mstatus'rst : word1) << 4) ||
    (if x.MIE then 8w else 0w) ||
    (w2w ((47 >< 47) x.mstatus'rst : word1) << 2) ||
    (if x.SIE then 2w else 0w) ||
    w2w ((48 >< 48) x.mstatus'rst : word1)
Proof
  Cases_on `x` >> simp[reg'mstatus_def] >> blastLib.BBLAST_TAC
QED

val _ = riscvCvLib.cv_auto_trans reg_mstatus_flat;

val _ = List.app riscvCvLib.cv_auto_trans
  [reg'FPCSR_def, reg'misa_def, reg'mcause_def, SSTATUS_MASK_def,
   MSTATUS_WMASK_def, is_mhpm_CSR_def, ext_status_def];

(* Translate the existing first-order writers. The CV translator lowers
   their record updates using the record's update equations. *)
val _ = List.app
  (riscvCvLib.cv_auto_trans o REWRITE_RULE [boolTheory.literal_case_THM] o SPEC_ALL)
  [legalize_sstatus_def, legalize_misa_def, legalize_scause_def,
   legalize_satp_def, legalize_xtvec_def, legalize_pmpcfg_def];

Theorem csr_case_agreement:
  ∀c p q a b x y.
  (p ⇒ a = b) ⇒ (q ⇒ x = y) ⇒
  (if c then p else q) ⇒
  (if c then a else x) = (if c then b else y)
Proof
  rpt gen_tac >> Cases_on `c` >> simp[]
QED
