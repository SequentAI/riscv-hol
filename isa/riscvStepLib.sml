structure riscvStepLib :> riscvStepLib =
struct

open HolKernel boolLib riscvStepTheory riscvUserTheory

val rules =
  List.concat (map (fn family =>
    CONJUNCTS (DB.fetch "riscvStep" (fst (dest_const family) ^ "_user_run")))
    (TypeBase.constructors_of “:riscv$instruction”));

fun run_lhs tm = lhs (snd (dest_imp tm));

val instruction_patterns = map (rand o rator o run_lhs o concl) rules;

val net = foldl (fn (th, n) =>
  Net.insert (run_lhs (concl th), PART_MATCH run_lhs th) n) Net.empty rules;

fun run_conv tm =
  case List.mapPartial (fn apply => total apply tm) (Net.match tm net) of
    [th] => UNDISCH th
  | _ => raise mk_HOL_ERR "riscvStepLib" "run_conv"
      ("no unique constructor rule for " ^ term_to_string tm);

fun next_rule decoded =
  let
    val next = MATCH_MP user_next decoded
    val (step, result) = dest_eq (concl decoded)
    val state = rand step
    val instruction = optionSyntax.dest_some result
    val execute = run_conv “riscv$Run ^instruction (riscv_next$exec_state ^state)”
    val context = ASSUME “riscvUser$user_bare ^state”
    val context_at_exec = EQ_MP
      (SYM (INST [“s:riscv$riscv_state” |-> state] user_bare_exec_state)) context
  in
    SUBS [PROVE_HYP context_at_exec execute] next
  end;

end
