# riscv-hol

riscv-hol provides kernel-checked `cv_eval` support for the RV64GC
instruction-set model in HOL4's L3 RISC-V theories. It translates the
upstream fetch, decode and execution functions and encodes the model's
word-indexed state maps as sparse trees.

The translations for `Run` and `Next` carry preconditions
(`run_pre` and `next_guard`). They require that execution avoid
the floating-point operations whose executable refinements are still
missing. Double-precision fused multiply-add (`FMADD.D`) and
double-to-single conversion (`FCVT.S.D`) have executable refinements,
including RMM rounding and canonical NaNs.

Use `riscvNextCvTheory.cv_Next_thm` with a proof of the guard to evaluate
a step of the original `Next`. The replay theorems in
`tests/riscvReplayTestScript.sml` show how to discharge the guard for
concrete instructions and check the resulting architectural state.

## Build and check

Install [holbuild](https://github.com/HOL-Theorem-Prover/holbuild)
and Poly/ML. The root theory builds the execution refinements and the
architectural replays.

```bash
holbuild buildhol
holbuild -j2 --max-heap 4096 build riscvHolTheory

scripts=(riscvHolScript.sml isa/*Script.sml isa/fp/*Script.sml tests/*Script.sml)
scripts=("${scripts[@]##*/}")
holbuild -j2 --max-heap 4096 check "${scripts[@]/Script.sml/Theory}"
```
