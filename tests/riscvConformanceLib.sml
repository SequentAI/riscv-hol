structure riscvConformanceLib :> riscvConformanceLib =
struct

open HolKernel boolLib bossLib riscvTheory riscv_nextTheory riscvReplayBaseTheory
     riscvConformanceTheory riscvNextCvTheory riscvDecodeCvTheory
     riscvReplayLib cv_computeLib cv_transLib

val normalized_seed = REWRITE_CONV [state_encoding]
  THENC SIMP_CONV (srw_ss()) [
    conformance_state_def, zero_state_def, MCSR_def, SCSR_def, UCSR_def,
    rec'misa_def, rec'mstatus_def, rec'FPCSR_def];

val seed_template = normalized_seed
  “from_riscv_riscv_riscv_state (conformance_state mode setup gprs fprs reservation program)”;

val marshalling = PART_MATCH lhs seed_template
  THENC SIMP_CONV (srw_ss()) [privLevel_def, listTheory.EL, listTheory.HD, listTheory.FOLDL];
fun seed term = encode marshalling term;

val eval_decode = eval_cv “cv_conformance_decoded”;
val eval_project = cv_compute (cv_eqs_for “cv_conformance_observed a s”);

fun observe addresses step =
  let
    val equation = INST [“addresses:word64 list” |-> addresses,
                         “s:riscv_state” |-> rand (lhs (concl step))]
      cv_conformance_observed_thm
  in
    CONV_RULE (RAND_CONV
      (LAND_CONV EVAL THENC RAND_CONV (K step) THENC eval_project)) equation
    |> unmarshal
  end;

fun check_case (name, (initial, (addresses, expected))) =
  let
    val encoding = seed initial
    val decoded = TRANS (INST [“s:riscv_state” |-> initial] cv_conformance_decoded_thm)
      (compute_with_state “cv_conformance_decoded” eval_decode encoding)
    val checked = observe addresses (advance encoding)
    val name = "case_" ^ name
  in
    if rhs (concl checked) ~~ expected then
      (ignore (save_thm (name, checked)); ignore (save_thm (name ^ "_decoded", unmarshal decoded)))
    else raise Fail (name ^ ": HOL " ^ term_to_string (rhs (concl checked)) ^
                     "\nSail " ^ term_to_string expected)
  end;

fun check_cases cases =
  let
    fun check term =
      let
        val (name_tm, data) = pairSyntax.dest_pair term
        val (initial, observations) = pairSyntax.dest_pair data
        val (addresses, expected) = pairSyntax.dest_pair observations
        val name = stringSyntax.fromHOLstring name_tm
      in
        (check_case (name,(initial,(addresses,expected))); NONE)
        handle Fail details => (print (details ^ "\n"); SOME name)
      end;
    val failures = List.mapPartial check (fst (listSyntax.dest_list (rhs (concl cases))))
  in
    if null failures then ()
    else raise Fail ("Sail conformance mismatches: " ^ String.concatWith ", " failures)
  end;

end
