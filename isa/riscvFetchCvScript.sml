Theory riscvFetchCv
Ancestors riscvStateCv riscv_next riscv
Libs riscvCvLib wordsLib cv_transLib

Theorem pmpaddr_equation:
  pmpaddr i s =
    if i = 0w then (MCSR s).pmpaddr0
    else if i = 1w then (MCSR s).pmpaddr1
    else if i = 2w then (MCSR s).pmpaddr2
    else if i = 3w then (MCSR s).pmpaddr3
    else if i = 4w then (MCSR s).pmpaddr4
    else if i = 5w then (MCSR s).pmpaddr5
    else if i = 6w then (MCSR s).pmpaddr6
    else if i = 7w then (MCSR s).pmpaddr7
    else if i = 8w then (MCSR s).pmpaddr8
    else if i = 9w then (MCSR s).pmpaddr9
    else if i = 10w then (MCSR s).pmpaddr10
    else if i = 11w then (MCSR s).pmpaddr11
    else if i = 12w then (MCSR s).pmpaddr12
    else if i = 13w then (MCSR s).pmpaddr13
    else if i = 14w then (MCSR s).pmpaddr14
    else (MCSR s).pmpaddr15
Proof
  wordsLib.Cases_on_word_value `i` >>
  simp[pmpaddr_def,boolTheory.literal_case_THM]
QED

Theorem raise_exception_unit:
  (raise'exception e s : unit # riscv_state) =
    ((), if s.exception = NoException then s with exception := e else s)
Proof
  simp[raise'exception_def,oneTheory.one]
QED

val _ = riscvCvLib.cv_auto_trans pmpaddr_equation;
val _ = riscvCvLib.cv_auto_trans raise_exception_unit;

val pmp_region_pre_def = riscvCvLib.cv_auto_trans_pre "pmp_region_pre" (riscvCvLib.normalize pmpRegion_def);

Theorem pmp_region_pre_total[cv_pre]:
  ∀i s. pmp_region_pre i s
Proof
  simp[pmp_region_pre_def] >> rpt gen_tac >>
  wordsLib.Cases_on_word_value `(pmpcfg_ent i s).A` >> simp[]
QED

Theorem guarded_option[local]:
  (if IS_SOME x then THE x else d) = case x of NONE => d | SOME v => v
Proof
  Cases_on `x` >> simp[]
QED

val _ = riscvCvLib.cv_auto_trans
  (REWRITE_RULE [guarded_option] (riscvCvLib.normalize pmpCheck_def));
val _ = riscvCvLib.cv_auto_trans (riscvCvLib.normalize Fetch_def);
