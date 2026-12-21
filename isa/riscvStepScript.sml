Theory riscvStep
Ancestors riscvUser riscv
Libs riscvCvLib

Triviality reservation_matches:
  matchLoadReservation a s ⇔ ReserveLoad s = SOME a
Proof
  Cases_on `ReserveLoad s` >> simp[matchLoadReservation_def]
QED

Triviality user_csr_check:
  user_bare s ⇒
  (checkCSROp (csr, source, access) s ⇔
   is_CSR_defined csr ∧ (access = Read ∨ csrRW csr ≠ 3w) ∧
   csrPR csr = 0w ∧ check_CSR_conditions (csr,User) s)
Proof
  simp[checkCSROp_def, user_bare_privilege, check_CSR_access_def, privLevel_def,
       wordsTheory.WORD_HS, arithmeticTheory.GREATER_EQ, wordsTheory.w2n_eq_0, GSYM CONJ_ASSOC]
QED

val state = “s:riscv_state”;
val context = “user_bare ^state”;

(* Expand the family and opcode constructors. Tuple fields remain symbolic. *)
fun instruction_shapes family =
  let
    val (fields, _) = strip_fun (type_of family)
    fun operand name ty =
      case total pairSyntax.dest_prod ty of
        SOME (left, right) =>
          pairSyntax.mk_pair (operand (name ^ "l") left, operand (name ^ "r") right)
      | NONE => mk_var (name, ty)
    fun shape constructor =
      let
        val (args, _) = strip_fun (type_of constructor)
        val operands = Lib.mapi (fn index => fn ty =>
          operand ("arg" ^ Int.toString index) ty) args
      in
        list_mk_comb (constructor, operands)
      end
  in
    case fields of
      [ty] =>
        if can pairSyntax.dest_prod ty then [shape family]
        else map (fn c => mk_comb (family, shape c)) (TypeBase.constructors_of ty)
    | _ => [shape family]
  end;

val dispatch = riscvCvLib.normalize Run_def;
val run_rewrites =
  [ASSUME context, user_bare_data_addr, user_bare_privilege, trans_result_if,
   accessCSR_def, user_csr_check, reservation_matches, LET_THM, pairTheory.UNCURRY, pairTheory.ELIM_UNCURRY];

fun run_theorem instruction =
  let
    val run = “Run ^instruction ^state”
    val select = SIMP_CONV (srw_ss()) [dispatch] run
    val body = rhs (concl select)
    val head = fst (strip_comb body)
    val equations =
      case total dest_thy_const head of
        SOME {Thy = "riscv", Name, ...} =>
          if String.isPrefix "dfn'" Name then
            riscvCvLib.normalize (DB.fetch "riscv" (Name ^ "_def")) :: run_rewrites
          else run_rewrites
      | _ => run_rewrites
  in
    DISCH context (TRANS select (QCONV (SIMP_CONV (srw_ss()) equations) body))
  end;

fun save_family family =
  let val name = fst (dest_const family) ^ "_user_run"
  in save_thm (name, LIST_CONJ (map run_theorem (instruction_shapes family))) end;

val _ = map save_family (TypeBase.constructors_of “:instruction”);
