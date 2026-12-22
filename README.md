# riscv-hol

riscv-hol provides kernel-checked `cv_eval` support for the RV64GC
instruction-set model in HOL4's L3 RISC-V theories. It translates the
upstream fetch, decode and execution functions and encodes the model's
word-indexed state maps as sparse trees.

Use `riscvNextCvTheory.cv_Next_thm` to evaluate a step of the original
`Next` without an execution guard. The replay theorems in
`tests/riscvReplayTestScript.sml` show how to evaluate concrete programs
and check the resulting architectural state. The floating-point evaluator
preserves RISC-V rounding and NaN-box semantics.

For symbolic execution, `riscvStepLib.run_conv` rewrites `Run i s` using
the saved rule for the decoded instruction `i`. Its operands can be symbolic.
The result assumes `user_bare s`, which sets U-mode, `satp = 0`, and
`mstatus.MPRV = 0`. The rules leave PMP configurable and expose alignment,
access-fault, and LR/SC reservation branches.

Use `riscvUserTheory.user_fetch` to reason about fetch and its PMP checks.
Given `step_inst s = SOME i`, which also establishes that no interrupt was
taken, `riscvStepLib.next_rule` applies the indexed execution rule to `Next s`.
The theorem keeps the shared PC, trap, and counter updates in `next_post`
and `cycle_step`. Compressed instructions use the same execution rules after
`DecodeRVC` selects the base opcode.

## Build and check

Install [holbuild](https://github.com/HOL-Theorem-Prover/holbuild)
and Poly/ML. The root theory builds the execution refinements, symbolic
step rules, and replay and step checks.

```bash
holbuild buildhol
holbuild -j2 --max-heap 4096 build riscvHolTheory

scripts=(riscvHolScript.sml isa/*Script.sml isa/fp/*Script.sml tests/*Script.sml)
scripts=("${scripts[@]##*/}")
holbuild -j2 --max-heap 4096 check "${scripts[@]/Script.sml/Theory}"
```
