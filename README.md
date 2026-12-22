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
step rules, and the replay, step, conformance, and reverse coverage checks.

```bash
holbuild buildhol
holbuild -j2 --max-heap 4096 build riscvHolTheory
holbuild -j2 --max-heap 4096 build riscvThroughputTheory

scripts=(riscvHolScript.sml isa/*Script.sml isa/fp/*Script.sml tests/*Script.sml tools/*Script.sml)
scripts=("${scripts[@]##*/}")
holbuild -j2 --max-heap 4096 check "${scripts[@]/Script.sml/Theory}"
```

The throughput theory checks integer, memory, and floating-point loops
after 128 full `Next` steps, timing three runs per workload. CI records
these rates in steps per second after the cold project build.

## Differential conformance

The four generated theories under `tests/` compare `Next` against the
official [Sail RISC-V 0.17.1 simulator](https://github.com/riscv/sail-riscv/releases/tag/0.17.1).
Each case checks the GPR and FPR banks, PC, `fcsr` (including `fflags`),
`mstatus.FS`, trap CSRs, the test's code and data bytes, and cycle and
retirement counts. Follow-up store-conditionals observe LR/SC reservation
state. The odd-PC case starts at a misaligned ELF entry and observes the
trap destination by tracing the following fetch.
The reverse check matches the kernel-proved `step_inst` results against
all 163 indexed shapes, including internal fetch faults and privileged
instructions. It also checks the fetched halfwords for each of the 37
[RV64GC compressed forms](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html)
and checks the decoded CSR addresses for each of the three Zicntr reads.

The cases use a single Bare-mode hart, PMP with separate code and data
regions, alignment exceptions for scalar loads and stores, and exact-address
LR/SC matching. Sail is configured to tick once per step and to mark
floating-point state dirty when an instruction raises an FP flag. The
platform supplies the timer value before each HOL step, including for
`rdtime`.

Install GNU RISC-V binutils and place `sail_riscv_sim` from the pinned
release in your path. Regenerate the shards with

```bash
python3 tools/riscv_conformance.py --sail "$(command -v sail_riscv_sim)" --output tests
```

Use `--binutils` to set a different GNU tool prefix. CI regenerates the
shards and compares them with the checked-in copies before running the
HOL checks.
