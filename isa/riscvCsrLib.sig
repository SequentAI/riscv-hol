signature riscvCsrLib =
sig
  include Abbrev
  val define_with_fallback : string -> term * term -> thm -> thm
end
