signature riscvStepLib =
sig
  include Abbrev

  val instruction_patterns : term list

  (* Rewrite Run i s for a constructor-shaped instruction i.
     The returned equation assumes riscvUser$user_bare s. *)
  val run_conv : conv

  (* From a theorem step_inst s = SOME i, derive the full Next s
     equation using the indexed Run rule. Adds the assumption user_bare s. *)
  val next_rule : thm -> thm
end
