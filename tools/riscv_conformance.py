#!/usr/bin/env python3
"""Regenerate the HOL4 conformance shards with GNU RISC-V binutils and Sail."""

import argparse
from dataclasses import dataclass, field, replace
from pathlib import Path
import re
import subprocess
import tempfile

from riscv_conformance_cases import Case, cases

SAIL_VERSION = "0.17.1"
ROM = 0x80000000
CODE = ROM + 0x1000
DATA = ROM + 0x2000
TRAP = ROM + 0x3000
DATA_BYTES = bytes.fromhex("81 82 83 84 85 86 87 88 01 02 03 04 05 06 07 08")
STEP = re.compile(r"^\[\d+] \[[UMS]]: (0x[\dA-F]+) \((0x[\dA-F]+)\) (.*)$")
REGISTER = re.compile(r"^([xf])(\d+) <- (0x[\dA-F]+)$")
CSR = re.compile(r"^CSR \S+ \((0x[\dA-F]+)\) <- (0x[\dA-F]+)$")
STORE = re.compile(r"^mem\[\w+,(0x[\dA-F]+)] <- (0x[\dA-F]+)$")
HEX = 16


@dataclass
class Step:
    pc: int
    bits: int
    assembly: str
    effects: list[str] = field(default_factory=list)


@dataclass
class State:
    gpr: list[int] = field(default_factory=lambda: [0] * 32)
    fpr: list[int] = field(default_factory=lambda: [0] * 32)
    csr: dict[int, int] = field(default_factory=dict)
    memory: dict[int, int] = field(default_factory=dict)
    reservation: int | None = None
    pc: int = 0
    cycles: int = 0
    retired: int = 0
    time: int = 0

    def snapshot(self) -> "State":
        return replace(self, gpr=self.gpr.copy(), fpr=self.fpr.copy(),
                       csr=self.csr.copy(), memory=self.memory.copy())

    def apply(self, lines: list[str]) -> None:
        for line in lines:
            if match := REGISTER.fullmatch(line):
                bank, index, bits = match.groups()
                (self.gpr if bank == "x" else self.fpr)[int(index)] = int(bits, HEX)
            elif match := CSR.fullmatch(line):
                address, value = (int(part, HEX) for part in match.groups())
                self.csr[address] = value
                if address == 1:
                    self.csr[3] = (self.register(3) & 0xE0) | value
                elif address == 2:
                    self.csr[3] = (self.register(3) & 0x1F) | (value << 5)
            elif match := STORE.fullmatch(line):
                address, literal = match.groups()
                start = int(address, HEX)
                value = int(literal, HEX).to_bytes((len(literal) - 2) // 2, "little")
                self.memory.update((start + i, b) for i, b in enumerate(value))

    def register(self, address: int) -> int:
        return self.csr.get(address, 0)


def _assembly(case: Case) -> str:
    prefix = [
        "li x5,0x2000", "csrw mstatus,x5",
        *[line for index, value in zip((10, 11, 12), case.fp, strict=True)
          for line in (f"li x5,{value:#x}", f"fmv.d.x f{index},x5")],
        f"li x5,{case.fcsr}", "csrw fcsr,x5",
        "la x5,trap", "csrw mtvec,x5",
        "li x5,7", "csrw mcounteren,x5", "csrw scounteren,x5",
        "li x5,0x2000041f", "csrw pmpaddr0,x5",
        "li x5,0x2000081f", "csrw pmpaddr1,x5",
        f"li x5,{case.pmp:#x}", "csrw pmpcfg0,x5",
        "la x2,data", f"addi x10,x2,{case.base_offset}",
        f"li x11,{case.integer:#x}", "li x12,3", "la x13,target", "li x14,-1",
        f"addi x18,x2,{case.reservation or 0}",
        *([] if case.reservation is None else ["lr.d x0,(x18)"]),
        f"li x5,{(case.fs << 13) | (1 << 21):#x}", "csrw mstatus,x5",
        "la x5,target", "csrw sepc,x5",
        f"la x5,{'test' if case.mode == 'U' else 'target'}", "csrw mepc,x5",
        "li x5,256", "csrw mcycle,x5", "li x5,512", "csrw minstret,x5",
        "rdcycle x30", "rdinstret x31", "rdtime x29",
        "mret" if case.mode == "U" else "j test",
    ]
    observer = ["rdcycle x30", "rdinstret x31", "rdtime x29"]
    if case.probe or case.name in ("lr_w", "lr_d"):
        width = "w" if case.name in ("lr_w", "sc_w_success", "sc_w_miss") else "d"
        observer += [f"sc.{width} x25,x11,(x18)"]
    observer += ["j ."]
    if case.offset == 254:
        # The trap is the only executable continuation of this case.
        target = [".set target,test"]
    else:
        target = [f".org {0x1040 + case.offset}", "target:", *observer]
    if case.mode == "reset":
        return ".text\n.global test\ntest:\n.byte 0\n" + "\n".join(case.instructions)
    return "\n".join((
        ".text", ".option norelax", ".option norvc", ".global _start", "_start:", *prefix,
        f".org {0x1000 + case.offset}", "test:",
        *([".option rvc"] if case.name.startswith("c_") else []), *case.instructions,
        ".option norvc", *observer, *target,
        ".org 0x2000", "data:", ".byte " + ",".join(map(str, DATA_BYTES)),
        ".org 0x3000", "trap:", *observer,
    )) + "\n"


def _run(*args: str) -> str:
    process = subprocess.run(args, check=True, capture_output=True, text=True, timeout=15)
    return process.stdout + process.stderr


def _program(case: Case, work: Path, binutils: str) -> bytes:
    asm, obj, elf = (work / name for name in ("case.s", "case.o", "case.elf"))
    asm.write_text(_assembly(case))
    _run(binutils + "as", "-march=rv64gc", "-o", str(obj), str(asm))
    entry = str(ROM + 1) if case.mode == "reset" else "_start"
    _run(binutils + "ld", "-m", "elf64lriscv", "-n", "-Ttext", hex(ROM),
         "--entry", entry, "-o", str(elf), str(obj))
    # Extract the .text segment for deterministic initial RAM bytes.
    raw = work / "case.bin"
    _run(binutils + "objcopy", "-O", "binary", "-j", ".text", str(elf), str(raw))
    return raw.read_bytes()


def _trace(trace: str) -> tuple[list[str], list[Step]]:
    initial = []
    effects = initial
    steps = []
    for line in trace.splitlines():
        if match := STEP.fullmatch(line):
            address, bits, assembly = match.groups()
            step = Step(int(address, HEX), int(bits, HEX), assembly.split("  ", 1)[0].strip())
            steps.append(step)
            effects = step.effects
        else:
            effects.append(line)
    return initial, steps


def _word(value: int) -> str:
    return f"0x{value:x}w"


def _words(values: list[int]) -> str:
    return "[" + ";".join(map(_word, values)) + "]"


def _memory(memory: dict[int, int]) -> str:
    return "[" + ";".join(f"({_word(a)},{_word(b)})"
                          for a, b in sorted(memory.items()) if b) + "]"


def _reservation(addr: int | None) -> str:
    return "NONE" if addr is None else f"(SOME {_word(addr)})"


def _registers(registers: list[int]) -> str:
    return "[" + ";".join(f"({_word(i)},{_word(v)})" for i, v in enumerate(registers) if v) + "]"


def _reset_states(pc: int, initial: list[str], steps: list[Step]) -> tuple[State, State]:
    first = initial.index("")
    after, landing = State(cycles=1), State()
    after.apply(initial[:first])
    landing.apply(initial[first + 1:])
    if (steps or after.register(0x343) != pc or after.register(0x341) != pc
            or landing.register(0x342) != 1 or "misaligned-fetch" not in "\n".join(initial[:first])):
        raise ValueError(f"Expected a Sail fetch-alignment exception at {pc:#x}")
    after.pc = landing.register(0x341)
    return State(pc=pc), after


def _check_instruction(case: Case, program: bytes, pc: int, step: Step) -> None:
    width = 4 if step.bits & 3 == 3 else 2
    offset = pc - ROM
    if step.pc != pc or int.from_bytes(program[offset:offset + width], "little") != step.bits:
        raise ValueError(f"Expected the assembled instruction at {pc:#x}")
    if case.name.startswith("c_") and width != 2:
        raise ValueError(f"Expected a compressed encoding for {case.name}")


def _observe_continuation(case: Case, state: State, before: State, continuation: list[Step]) -> None:
    state.pc = continuation[0].pc
    reads = ("csrrs x30, cycle, x0", "csrrs x31, instret, x0", "csrrs x29, time, x0")
    observations = state.snapshot()
    for step, read in zip(continuation[:3], reads, strict=True):
        if step.assembly != read:
            raise ValueError(f"Missing counter observation after {case.name}: {step.assembly}")
        observations.apply(step.effects)
    state.cycles = observations.gpr[30]
    state.retired = observations.gpr[31] - 1
    if case.probe or case.name in ("lr_w", "lr_d"):
        probe = continuation[3]
        if not probe.assembly.startswith("sc."):
            raise ValueError(f"Missing reservation observation after {case.name}")
        observations.gpr[25] = 2
        observations.apply(probe.effects)
        if observations.gpr[25] not in (0, 1):
            raise ValueError(f"Invalid reservation probe result for {case.name}")
        state.reservation = before.gpr[18] if observations.gpr[25] == 0 else None


def _stepped_states(case: Case, program: bytes, pc: int,
                    initial: list[str], steps: list[Step]) -> tuple[State, State]:
    state = State(pc=pc, memory={DATA + i: b for i, b in enumerate(DATA_BYTES)})
    state.apply(initial)
    start = next(i for i, step in enumerate(steps) if step.pc >= CODE)
    prefix = steps[:start]
    # A fetch fault has no instruction line. Its effects follow the final
    # prefix step's blank trace separator.
    for step in prefix[:-1]:
        state.apply(step.effects)
    last = prefix[-1].effects
    boundary = last.index("")
    state.apply(last[:boundary])
    before = state.snapshot()
    before.reservation = None if case.reservation is None else DATA + case.reservation
    before.cycles = before.gpr[30] + 4
    before.retired = before.gpr[31] + 3
    before.time = before.gpr[29] + 2
    if case.offset == 254:
        state.apply(last[boundary + 1:])
        end = start
    else:
        end = start + len(case.instructions)
        _check_instruction(case, program, pc, steps[start])
        for step in steps[start:end]:
            state.apply(step.effects)
    _observe_continuation(case, state, before, steps[end:])
    return before, state


def _semantic_case(case: Case, work: Path, sail: str, binutils: str) -> str:
    program = _program(case, work, binutils)
    limit = "2" if case.mode == "reset" else "100"
    initial, steps = _trace(_run(
        sail, "--config", str(work / "config.json"),
        "--trace-instr", "--trace-arch-regs", "--trace-csr", "--trace-mem", "--trace-exception",
        "--trace-step", "--inst-limit", limit, str(work / "case.elf"),
    ))
    pc = (ROM if case.mode == "reset" else CODE) + case.offset
    if case.mode == "reset":
        before, state = _reset_states(pc, initial, steps)
    else:
        before, state = _stepped_states(case, program, pc, initial, steps)

    start = pc - ROM
    instruction = program[start:start + 4]
    before.memory.update((pc + i, b) for i, b in enumerate(instruction))
    for i, b in enumerate(instruction):
        state.memory.setdefault(pc + i, b)
    misa = 0x800000000014112D
    mode = "Machine" if case.mode in ("M", "reset") else "User"
    settings = [
        before.pc, misa, before.register(0x300) & 0x3fffff, before.register(0x305),
        before.register(0x341), before.register(0x141), before.register(0x306),
        before.register(0x106), before.register(0x3a0), before.register(0x3b0),
        before.register(0x3b1), before.register(0x003), before.cycles,
        before.retired,
    ]
    timer = {0x200BFF8 + i: b for i, b in enumerate(before.time.to_bytes(8, "little"))}
    seed = (
        f"conformance_state {mode} {_words(settings)} "
        f"{_registers(before.gpr)} {_registers(before.fpr)} {_reservation(before.reservation)} "
        f"{_memory(before.memory | timer)}"
    )
    csrs = [
        state.pc, (state.register(0x300) >> 13) & 3, state.register(0x003),
        state.register(0x342), state.register(0x343), state.register(0x341), state.cycles, state.retired,
    ]
    # Check the initial program/data bytes too, including those expected to be zero.
    addresses = sorted(set(before.memory) | set(state.memory))
    expected_memory = _words([state.memory.get(a, 0) for a in addresses])
    expected = (f"({_words(state.gpr)},{_words(state.fpr)},{_words(csrs)},"
                f"{_reservation(state.reservation)},{expected_memory})")
    return (
        f'    ("{case.name}",\n'
        f"     {seed},\n"
        f"     ({_words(addresses)} : word64 list),\n"
        f"     ({expected} : word64 list # word64 list # word64 list # word64 option # word8 list))"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sail", required=True, help=f"path to sail_riscv_sim {SAIL_VERSION}")
    parser.add_argument("--binutils", default="riscv64-linux-gnu-", help="GNU cross-tool prefix")
    parser.add_argument("--output", type=Path, required=True, help="directory for generated theories")
    parser.add_argument("--case", action="append", help="generate only named cases for diagnosis")
    args = parser.parse_args()
    if _run(args.sail, "--version").strip() != SAIL_VERSION:
        parser.error(f"expected sail_riscv_sim {SAIL_VERSION}")
    selected = cases()
    if args.case:
        selected = [case for case in selected if case.name in args.case]
        if {case.name for case in selected} != set(args.case):
            parser.error("unknown case name")
    shards = 4 if not args.case else 1
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        config = _run(args.sail, "--print-default-config")
        config = config.replace('"instructions_per_tick": 2', '"instructions_per_tick": 1')
        config = config.replace('"require_exact_reservation_addr": false',
                                '"require_exact_reservation_addr": true')
        config = config.replace('"load_store": {\n          "None" : null',
                                '"load_store": {\n          "Some" : "AlignmentException"')
        config = config.replace('"fflags_dirty_policy": "Fflags_Dirty_Precise"',
                                '"fflags_dirty_policy": "Fflags_Dirty_Flag"')
        (work / "config.json").write_text(config)
        for index in range(shards):
            title = f"riscvConformanceCases{index + 1}"
            blocks = []
            for case in selected[index::shards]:
                try:
                    blocks.append(_semantic_case(case, work, args.sail, args.binutils))
                except (ValueError, StopIteration, subprocess.SubprocessError) as error:
                    raise SystemExit(f"{case.name}: {error}\n{getattr(error, 'stderr', '')}") from error
            output = args.output / f"{title}Script.sml"
            output.write_text(
                f"(* Generated by tools/riscv_conformance.py with Sail {SAIL_VERSION}. *)\n"
                f"Theory {title}\nAncestors riscvConformance\nLibs riscvConformanceLib\n\n"
                'val () = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;\n'
                "\nDefinition cases_def[nocompute]:\n  cases = [\n"
                + ";\n".join(blocks) + "\n  ]\nEnd\n\n"
                "val () = riscvConformanceLib.check_cases cases_def;\n"
            )


if __name__ == "__main__":
    main()
