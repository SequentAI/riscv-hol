Theory riscvReplayBase
Ancestors riscvStateCv riscvNextCv sptree cv_std riscv cv_type cv
Libs cv_computeLib wordsLib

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

Theorem cv_fill_eq:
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

Theorem encode_constant_map:
  from_fun f (K x:'w word -> 'a) = cv_fill (cv$Num (dimword (:'w))) (f x)
Proof
  simp[from_fun_def, encode_constant_tree, cv_fill_def]
QED

Theorem decoded_value:
  from_to f t ⇒ f x = v ⇒ x = t v
Proof
  simp[from_to_def] >> metis_tac[]
QED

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

val _ = save_thm ("state_encoding", project_encoding “:riscv_state” from_riscv_riscv_riscv_state_def);
val _ = save_thm ("mcsr_encoding", project_encoding “:MachineCSR” from_riscv_riscv_MachineCSR_def);
val _ = save_thm ("scsr_encoding", project_encoding “:SupervisorCSR” from_riscv_riscv_SupervisorCSR_def);
val _ = save_thm ("ucsr_encoding", project_encoding “:UserCSR” from_riscv_riscv_UserCSR_def);
