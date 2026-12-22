signature riscvReplayLib =
sig
  val encode : Abbrev.conv -> Term.term -> Thm.thm
  val unmarshal : Thm.thm -> Thm.thm
  val eval_cv : Term.term -> Abbrev.conv
  val compute_with_state : Term.term -> Abbrev.conv -> Thm.thm -> Thm.thm
  val advance : Thm.thm -> Thm.thm
end
