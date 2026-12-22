signature riscvConformanceLib =
sig
  val seed : Term.term -> Thm.thm
  val observe : Term.term -> Thm.thm -> Thm.thm
  val check_cases : Thm.thm -> unit
end
