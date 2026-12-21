Theory riscvStateCv
Ancestors riscv cv_std cv_type cv sptree update words arithmetic
Libs wordsLib cv_transLib cv_typeLib dep_rewrite
Overload Num[local] = “cv$Num”

Definition build_spt_def:
  build_spt (f:'a -> cv) 0 (m:'w word -> 'a) = LN ∧
  build_spt f (SUC n) m =
    if f (m (n2w n)) = Num 0 then build_spt f n m
    else insert n (m (n2w n)) (build_spt f n m)
End

Theorem wf_build_spt[simp]:
  ∀n m. wf (build_spt f n m)
Proof
  Induct >> rw[build_spt_def, wf_insert]
QED

Theorem lookup_build_spt:
  ∀n k. lookup k (build_spt f n m) =
  if n ≤ k then NONE
  else if f (m (n2w k)) = Num 0 then NONE
  else SOME (m (n2w k))
Proof
  Induct >> gvs[build_spt_def] >> rw[lookup_insert, LESS_OR_EQ] >> gvs[NOT_LESS] >> rw[] >> gvs[] >> strip_tac >> gvs[]
QED

Definition from_fun_def:
  from_fun (f:'a -> cv) (m:'w word -> 'a) =
    from_sptree_sptree_spt f (build_spt f (dimword (:'w)) m)
End

Definition to_fun_def:
  to_fun (t:cv -> 'a) r (k:'w word) =
    case lookup (w2n k) (to_sptree_spt t r) of
    | NONE => t (Num 0)
    | SOME v => v
End

Theorem from_to_fun[cv_from_to]:
  from_to (f:'a -> cv) t ⇒ from_to (from_fun f:('w word -> 'a) -> cv) (to_fun t)
Proof
  strip_tac >> drule from_sptree_to_sptree_spt_thm >>
  rw[from_to_def, from_fun_def, to_fun_def, FUN_EQ_THM, lookup_build_spt] >>
  gvs[GSYM NOT_LESS, w2n_lt, from_to_def] >> rw[] >> metis_tac[]
QED

Definition cv_read_def:
  cv_read k r =
    let v = cv_lookup k r in cv_if (cv_ispair v) (cv_snd v) (Num 0)
End

Theorem read_fun:
  f ((m:'w word -> 'a) k) = cv_read (from_word k) (from_fun f m)
Proof
  rw[from_fun_def, cv_read_def, GSYM cv_lookup_thm, from_word_def, lookup_build_spt,
     GSYM NOT_LESS, w2n_lt, from_option_def]
  >> Cases_on `f (m k) = Num 0` >> gs[from_option_def, cv_if_def, cv_ispair_def, cv_snd_def, c2b_def]
QED

Definition cv_write_def:
  cv_write k v r = cv_if (cv_eq v (Num 0)) (cv_delete k r) (cv_insert k v r)
End

Theorem update_fun[cv_rep]:
  from_fun f ((k =+ v) (m:'w word -> 'a)) =
  cv_write (from_word k) (f v) (from_fun f m)
Proof
  Cases_on `f v = Num 0` >>
  rw[from_fun_def,cv_write_def,from_word_def,cv_eq_def,cv_if_def,c2b_def,
     GSYM cv_insert_thm, GSYM cv_delete_thm] >>
  AP_TERM_TAC >> DEP_REWRITE_TAC[spt_eq_thm] >>
  simp[wf_insert,wf_delete,lookup_insert,lookup_delete,lookup_build_spt,APPLY_UPDATE_THM] >>
  rw[] >> gvs[GSYM NOT_LESS,w2n_lt] >>
  Cases_on `k = n2w n` >> gs[] >>
  metis_tac[w2n_n2w, LESS_MOD]
QED

Definition word_fun_read_def:
  word_fun_read (m:'w word -> 'a) k = m k
End

Theorem word_fun_read_cv[cv_rep]:
  f (word_fun_read (m:'w word -> 'a) k) = cv_read (from_word k) (from_fun f m)
Proof
  REWRITE_TAC[word_fun_read_def] >> MATCH_ACCEPT_TAC read_fun
QED

val state = mk_var ("s", “:riscv_state”);
fun register_read (field, {accessor, ...}:TypeBasePure.rcd_fieldinfo) =
  let
    fun loop i rhs =
      case total dom_rng (type_of rhs) of
        SOME (keyty, _) =>
          let
            val key = mk_var ("key" ^ Int.toString i, keyty)
            val read = inst (match_type (type_of “word_fun_read”) (type_of rhs --> type_of rhs)) “word_fun_read”
            val wrapped = list_mk_comb (read, [rhs, key])
            val th = SYM (REWRITE_CONV [word_fun_read_def] wrapped)
            val _ = save_thm ("read_" ^ field ^ "_" ^ Int.toString i ^ "[cv_inline]", th)
          in loop (i+1) wrapped end
      | NONE => ()
  in loop 0 (mk_comb (accessor, state)) end;
val _ = List.app register_read (TypeBase.fields_of “:riscv_state”);
val _ = List.app (ignore o cv_typeLib.from_to_thm_for)
  [“:MachineCSR”, “:TransferControl”, “:SupervisorCSR”, “:UserCSR”, “:StateDelta”];
val _ = cv_typeLib.from_to_thm_for “:riscv_state”;
val _ = cv_auto_trans PC_def;
val _ = cv_auto_trans (BETA_RULE (AP_THM (SPEC_ALL write'PC_def) “s:riscv_state”));
fun eta_state def = BETA_RULE (AP_THM (SPEC_ALL def) “s:riscv_state”);
val _ = cv_auto_trans (eta_state gpr_def);
val _ = cv_auto_trans (eta_state GPR_def);
val _ = cv_auto_trans (eta_state write'gpr_def);
val _ = cv_auto_trans (eta_state write'GPR_def);

val _ = cv_auto_trans RV32_CanonicalNan_def;
val _ = cv_auto_trans (eta_state fpr_def);
val _ = cv_auto_trans (eta_state FPRD_def);
val _ = cv_auto_trans (eta_state FPRS_def);
val _ = cv_auto_trans (eta_state write'fpr_def);
val _ = cv_auto_trans (eta_state write'FPRS_def);

Theorem boxed_single_read:
  FPRS n (write'FPRS (v,n) s) = v
Proof
  simp[FPRS_def,write'FPRS_def,write'fpr_def,fpr_def] >> wordsLib.WORD_DECIDE_TAC
QED

Theorem unboxed_single_read:
  (63 >< 32) (FPRD n s) ≠ (0xffffffffw:word32) ⇒ FPRS n s = 0x7fc00000w
Proof
  simp[FPRD_def,FPRS_def,RV32_CanonicalNan_def]
QED

Theorem build_spt_zero:
  build_spt from_word n (K (0w:'v word):'w word -> 'v word) = LN
Proof
  Induct_on `n` >> simp[build_spt_def,from_word_def]
QED

Theorem sparse_zero_memory:
  from_fun from_word (K 0w:word64 -> word8) = from_sptree_sptree_spt (from_word:word8 -> cv) LN
Proof
  simp[from_fun_def,build_spt_zero]
QED
