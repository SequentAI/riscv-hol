signature riscvCvLib =
sig
  val normalize : Thm.thm -> Thm.thm
  val cv_auto_trans : Thm.thm -> unit
  val cv_auto_trans_pre : string -> Thm.thm -> Thm.thm
end
