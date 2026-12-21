Theory riscvReplayTest
Ancestors riscvNextCv riscvRunCv riscvDecodeCv riscvFpInst riscvCsrCommon riscvFetchCv sptree cv_std riscvStateCv riscv riscv_next cv_type cv
Libs riscvCvLib cv_transLib cv_computeLib wordsLib

(* Use one explicitly initialized hart. The other hart records are concrete
   so no field admits an ARB through the encoding. *)
fun zero_value ty =
  if wordsSyntax.is_word_type ty then
    wordsSyntax.mk_word (Arbnum.zero, fcpSyntax.dest_numeric_type (wordsSyntax.dest_word_type ty))
  else if ty = bool then F
  else if ty = numSyntax.num then numSyntax.zero_tm
  else if ty = “:riscv$exception” then “NoException”
  else if ty = “:rawInstType” then “Half 0w”
  else if optionSyntax.is_option ty then optionSyntax.mk_none (optionSyntax.dest_option ty)
  else if listSyntax.is_list_type ty then listSyntax.mk_nil (listSyntax.dest_list_type ty)
  else if can dom_rng ty then
    let val (domain, range) = dom_rng ty
    in combinSyntax.mk_K_1 (zero_value range, domain) end
  else
    list_mk_comb (hd (TypeBase.constructors_of ty),
      map (fn (_, {accessor, ...}) => zero_value (snd (dom_rng (type_of accessor))))
        (TypeBase.fields_of ty));

val zero_state_def = new_definition ("zero_state_def",
  mk_eq (mk_var ("zero_state", “:riscv_state”), zero_value “:riscv_state”));

Definition initial_state_def:
  initial_state pc addr ra a b c mode program =
    let m = (MCSR zero_state) with
              <| misa := rec'misa 0x800000000014112dw; mstatus := rec'mstatus 0x2000w;
                 pmpcfg0 := 0x1b1dw; pmpaddr0 := 0x41fw; pmpaddr1 := 0x81fw;
                 mtvec := 0x3000w; mcounteren := 4w |> in
    let s = write'MCSR m zero_state in
    let s = write'SCSR ((SCSR s) with scounteren := 4w) s in
    let s = write'UCSR ((UCSR s) with fpcsr := rec'FPCSR (w2w (mode:word3) << 5)) s in
    let s = write'GPR (addr,10w) (write'GPR (ra,1w) (write'PC pc s)) in
    let s = write'fpr (a,10w) (write'fpr (b,11w) (write'fpr (c,12w) s)) in
    s with MEM8 := FOLDL (λmem (k,v). (k =+ v) mem) (K 0w) program
End

Definition fill_cv_def[nocompute]:
  fill_cv 0 v = cv$Num 0 ∧
  fill_cv (SUC n) v =
    if v = cv$Num 0 then cv$Num 0 else cv_insert (cv$Num n) v (fill_cv n v)
End

Theorem fill_zero[simp,local]:
  ∀n. fill_cv n (cv$Num 0) = cv$Num 0
Proof
  Cases >> simp[fill_cv_def]
QED

Theorem encode_constant_tree[local]:
  ∀n. from_sptree_sptree_spt f (build_spt f n (K x:'w word -> 'a)) =
      fill_cv n (f x)
Proof
  Induct >> simp[build_spt_def, fill_cv_def, from_sptree_sptree_spt_def] >>
  Cases_on `f x = cv$Num 0` >>
  gvs[GSYM cv_insert_thm, from_sptree_sptree_spt_def] >> metis_tac[cv_insert_thm]
QED

Definition cv_fill_def[nocompute]:
  cv_fill n v = fill_cv (cv$c2n n) v
End

Theorem cv_fill_eq[local]:
  cv_fill n v =
    cv_if (cv_ispair n) (cv$Num 0)
      (cv_if (cv_eq v (cv$Num 0)) (cv$Num 0)
        (cv_if (cv_eq n (cv$Num 0)) (cv$Num 0)
          (cv_insert (cv_sub n (cv$Num 1)) v (cv_fill (cv_sub n (cv$Num 1)) v))))
Proof
  Cases_on `n` >> simp[cv_fill_def,cv_ispair_def,cv_if_def,cv_eq_def,fill_cv_def] >>
  Cases_on `m` >> simp[fill_cv_def,cv_sub_def,cv_if_def,cv_eq_def] >>
  Cases_on `v = cv$Num 0` >> simp[cvTheory.c2b_def]
QED

Theorem encode_constant_map[local]:
  from_fun f (K x:'w word -> 'a) = cv_fill (cv$Num (dimword (:'w))) (f x)
Proof
  simp[from_fun_def, encode_constant_tree, cv_fill_def]
QED

Theorem decoded_value[local]:
  from_to f t ⇒ f x = v ⇒ x = t v
Proof
  simp[from_to_def] >> metis_tac[]
QED

Theorem admitted_step[local]:
  step_inst s = SOME i ⇒ (∀t. run_pre i t) ⇒ next_guard s
Proof
  Cases_on `checkInterrupts () s` >>
  Cases_on `Fetch () s` >>
  simp[step_inst_def, next_guard_cases, Fetch_next_pre]
QED

fun unmarshal enc =
  (MATCH_MP (MATCH_MP decoded_value
      (cv_typeLib.from_to_thm_for (type_of (rand (lhs (concl enc)))))) enc)
  |> CONV_RULE (RAND_CONV EVAL);

val _ = computeLib.add_convs [(“fcp$dimindex”, 1, wordsLib.SIZES_CONV)];

fun project_encoding ty def =
  let
    val state = mk_var ("s", ty)
    val fields = map (fn (_, {accessor, ...}) => mk_comb (accessor, state))
      (TypeBase.fields_of ty)
    val packed = list_mk_comb (hd (TypeBase.constructors_of ty), fields)
    val eta = prove (mk_eq (packed, state), Cases_on `s` >> simp[])
  in
    CONV_RULE (LHS_CONV (RAND_CONV (K eta))) (SPECL fields def)
  end;

val state_encoding = project_encoding “:riscv_state” from_riscv_riscv_riscv_state_def;
val mcsr_encoding = project_encoding “:MachineCSR” from_riscv_riscv_MachineCSR_def;
val scsr_encoding = project_encoding “:SupervisorCSR” from_riscv_riscv_SupervisorCSR_def;
val ucsr_encoding = project_encoding “:UserCSR” from_riscv_riscv_UserCSR_def;

val marshalling = REWRITE_CONV [state_encoding]
  THENC SIMP_CONV (srw_ss()) [
    initial_state_def, LET_THM, zero_state_def, MCSR_def, SCSR_def, UCSR_def,
    write'MCSR_def, write'SCSR_def,
    write'UCSR_def, write'fpr_def, write'GPR_def, write'gpr_def, write'PC_def,
    updateTheory.APPLY_UPDATE_THM, listTheory.FOLDL,
    rec'misa_def, rec'mstatus_def, rec'FPCSR_def]
  THENC REWRITE_CONV [sparse_zero_memory, update_fun, encode_constant_map,
                      ucsr_encoding, scsr_encoding, mcsr_encoding, wordsTheory.dimword_def]
  THENC REWRITE_CONV [cvTheory.b2c_def]
  THENC computeLib.RESTR_EVAL_CONV [“cv_fill”, “cv_write”]
  THENC SIMP_CONV (srw_ss()) [cvTheory.b2c_def]
  THENC (fn term => cv_compute (cv_fill_eq :: cv_eqs_for “cv_write v1 v2 v3” @
    cv_eqs_for “cv_insert v1 v2 v3”) term);

fun new_seed term = marshalling (mk_comb (“from_riscv_riscv_riscv_state”, term));

(* Compiled Rust instruction sequence: fmadd.d, c.fsd, c.jr. *)
Definition sample_program_def:
  sample_program =
    [(0x1000w,0xc3w); (0x1001w,0x77w); (0x1002w,0xb5w); (0x1003w,0x62w);
     (0x1004w,0x1cw); (0x1005w,0xa1w); (0x1006w,0x82w); (0x1007w,0x80w)] :
    (word64 # word8) list
End

fun eval_cv head =
  let val x = mk_var ("cv_input", “:cv”)
      val convert = cv_compute (cv_eqs_for (mk_comb (head,x)))
  in fn input => convert (mk_comb (head,input)) end;

val eval_next = eval_cv “cv_Next”;
val eval_decode = eval_cv “cv_step_inst”;

fun compute_with_state head evaluator state =
  TRANS (AP_TERM head state) (evaluator (rhs (concl state)));

fun advance state =
  let
    val unpacked = rand (lhs (concl state))
    val decoded = unmarshal (TRANS (Q.INST [`s` |-> ‘^unpacked’] cv_step_inst_thm)
      (compute_with_state “cv_step_inst” eval_decode state))
    val instruction = optionSyntax.dest_some (rhs (concl decoded))
    val pre = prove
      (subst [“i:instruction” |-> instruction] “∀t. run_pre i t”,
       simp[run_pre_cases])
    val admitted = MATCH_MP (MATCH_MP admitted_step decoded) pre
    val equation = MATCH_MP cv_Next_thm admitted
  in
    TRANS equation (compute_with_state “cv_Next” eval_next state)
  end;

Definition observed_def:
  observed s =
    (PC s, FPRD 15w s, ((4 >< 0) (reg'FPCSR (fcsr s)) : word5),
     (MCSR s).mcause.EC, (MCSR s).mtval,
     s.MEM8 0x1000w, rawReadData 0x2000w s, GPR 5w s, GPR 6w s)
End

val _ = riscvCvLib.cv_auto_trans observed_def;
val eval_observed = eval_cv “cv_observed”;
fun observe state =
  let
    val source = rand (lhs (concl state))
    val equation = Q.INST [`s` |-> ‘^source’] (fetch "-" "cv_observed_thm")
  in
    unmarshal (TRANS equation (compute_with_state “cv_observed” eval_observed state))
  end;

fun verify name state expected =
  let val result = observe state
  in
    if rhs (concl result) ~~ expected then ignore (save_thm (name, result))
    else raise Fail (name ^ " observed unexpected architectural state")
  end;

fun repeat 0 step s = s
  | repeat n step s = repeat (n-1) step (step s);

fun seed program =
  new_seed (rhs (concl (QCONV (REWRITE_CONV [sample_program_def]) program)));

val _ = verify "replay_sample_rne" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 0w sample_program”))
  “((0x1080w,0x3ff0000000000000w,1w,0w,0w,0xc3w,0x3ff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_sample_rmm" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 4w sample_program”))
  “((0x1080w,0x3ff0000000000001w,1w,0w,0w,0xc3w,0x3ff0000000000001w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_invalid_fma" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0x7ff0000000000000w
    0x7ff8000000000001w 0w sample_program”))
  “((0x1080w,0x7ff8000000000000w,16w,0w,0w,0xc3w,0x7ff8000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_positive_overflow" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x7fefffffffffffffw
    0x4000000000000000w 0w 0w sample_program”))
  “((0x1080w,0x7ff0000000000000w,5w,0w,0w,0xc3w,0x7ff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_negative_overflow" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0xffefffffffffffffw
    0x4000000000000000w 0w 4w sample_program”))
  “((0x1080w,0xfff0000000000000w,5w,0w,0w,0xc3w,0xfff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_fcvt_rmm" (advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000010000000w 0w 0w 0w
    [(0x1000w,0xd3w); (0x1001w,0x47w); (0x1002w,0x15w); (0x1003w,0x40w)]”))
  “((0x1004w,0xffffffff3f800001w,1w,0w,0w,0xd3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_denied_store" (repeat 2 advance (seed
  “initial_state 0x1000w 0x1000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 0w sample_program”))
  “((0x3000w,0x3ff0000000000000w,1w,7w,0x1000w,0xc3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_second_parcel_fault" (advance (seed
  “initial_state 0x10few 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x10few,0xc3w); (0x10ffw,0x77w); (0x1100w,0xb5w); (0x1101w,0x62w)]”))
  “((0x3000w,0w,0w,1w,0x1100w,0w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_illegal_csr" (advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x1000w,0xf3w); (0x1001w,0x22w); (0x1002w,0x00w); (0x1003w,0x30w)]”))
  “((0x3000w,0w,0w,2w,0x300022f3w,0xf3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_two_rdinstret" (repeat 2 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x1000w,0xf3w); (0x1001w,0x22w); (0x1002w,0x20w); (0x1003w,0xc0w);
     (0x1004w,0x73w); (0x1005w,0x23w); (0x1006w,0x20w); (0x1007w,0xc0w)]”))
  “((0x1008w,0w,0w,0w,0w,0xf3w,0w,0w,1w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_unboxed_single_transfers" (repeat 2 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x0123456787654321w 0w 0w 0w
    [(0x1000w,0x27w); (0x1001w,0x20w); (0x1002w,0xa5w); (0x1003w,0x00w);
     (0x1004w,0xd3w); (0x1005w,0x02w); (0x1006w,0x05w); (0x1007w,0xe0w)]”))
  “((0x1008w,0w,0w,0w,0w,0x27w,0x0000000087654321w,0xffffffff87654321w,0w) :
      word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;
