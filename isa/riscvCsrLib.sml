structure riscvCsrLib :> riscvCsrLib =
struct

open HolKernel boolLib riscvCsrCommonTheory

(* Drop an unspecified branch from a definition used on a proved domain. *)
fun define_with_fallback name (pattern, fallback) definition =
  let
    val source = riscvCvLib.normalize definition
    val (left, body) = dest_eq (concl source)
    val (head, arguments) = strip_comb left
    val unavailable = find_term (can (match_term pattern)) body
    val (terms, types) = match_term pattern unavailable
    val value = subst terms (inst types fallback)
    val executable = list_mk_comb (mk_var (name, type_of head), arguments)
    val def = SPEC_ALL (new_definition (name ^ "_def",
      mk_eq (executable, subst [unavailable |-> value] body)))

    fun agreement tm =
      if aconv tm unavailable then
        DISCH F (CONTR (mk_eq (tm, value)) (ASSUME F))
      else if can (find_term (aconv unavailable)) tm then
        let
          val (test, yes, no) = dest_cond tm
          val yes_rule = agreement yes
          val no_rule = agreement no
          val (yes_guard, yes_eq) = dest_imp (concl yes_rule)
          val (no_guard, no_eq) = dest_imp (concl no_rule)
          val combine = ISPECL
            [test, yes_guard, no_guard, lhs yes_eq, rhs yes_eq, lhs no_eq, rhs no_eq]
            csr_case_agreement
        in
          MP (MP combine yes_rule) no_rule
        end
      else DISCH T (REFL tm)
    val domain_conv = REWRITE_CONV [COND_EXPAND_OR]
    val agrees = CONV_RULE (RATOR_CONV (RAND_CONV domain_conv)) (agreement body)
    val (domain, equation) = dest_imp (concl agrees)
    val adjusted = PART_MATCH rhs def (rhs equation)
  in
    DISCH domain (TRANS source (TRANS (UNDISCH agrees) (SYM adjusted)))
  end

end
