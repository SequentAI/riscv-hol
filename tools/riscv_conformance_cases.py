"""Deterministic inputs for the Sail differential suite."""

from dataclasses import dataclass, replace

__all__ = ["Case", "cases"]

S_ONE = 0xFFFFFFFF3F800000
S_TWO = 0xFFFFFFFF40000000
D_ONE = 0x3FF0000000000000
D_TWO = 0x4000000000000000


@dataclass(frozen=True)
class Case:
    name: str
    instructions: tuple[str, ...]
    fp: tuple[int, int, int] = (D_ONE, D_TWO, D_ONE)
    integer: int = 0x8000000000000003
    fcsr: int = 0
    fs: int = 2
    mode: str = "U"
    pmp: int = 0x1B1D
    offset: int = 0
    base_offset: int = 0
    reservation: int | None = None
    probe: bool = False


def _base() -> list[Case]:
    result = []

    def add(mnemonics: str, operands: str) -> None:
        for op in mnemonics.split():
            result.append(Case(op.replace(".", "_"), (f"{op} {operands}".strip(),)))

    add("addi addiw andi ori slti sltiu xori", "x15,x11,-17")
    add("auipc lui", "x15,0x80000")
    add("add addw and or slt sltu sub subw xor sll sllw sra sraw srl srlw", "x15,x11,x12")
    add("slli srai srli", "x15,x11,63")
    add("slliw sraiw srliw", "x15,x11,31")
    add("div divu divuw divw mul mulh mulhsu mulhu mulw rem remu remuw remw", "x15,x11,x12")
    add("beq bge bgeu blt bltu bne", "x11,x12,target")
    add("jal", "x15,target")
    add("jalr", "x15,0(x13)")
    add("lb lbu ld lh lhu lw lwu", "x15,0(x10)")
    add("sb sd sh sw", "x11,0(x10)")
    add("fence", "rw,rw")
    add("fence.i ebreak ecall", "")
    add("csrrw csrrs csrrc", "x15,fcsr,x12")
    add("csrrwi csrrsi csrrci", "x15,fflags,3")
    add("rdcycle rdtime rdinstret", "x15")
    add("flw fld", "f15,0(x10)")
    add("fsw fsd", "f10,0(x10)")
    for width in ("w", "d"):
        add(f"lr.{width}", "x15,(x10)")
        add(" ".join(f"amo{op}.{width}.aqrl" for op in
                     ("add", "and", "max", "maxu", "min", "minu", "or", "swap", "xor")),
            "x15,x11,(x10)")
        result.append(Case(f"sc_{width}_success", (f"sc.{width} x15,x11,(x10)",),
                           reservation=0, probe=True))
        result.append(Case(f"sc_{width}_miss", (f"sc.{width} x15,x11,(x10)",),
                           reservation=8, probe=True))
    result.extend((
        Case("mret", ("mret",), mode="M"),
        Case("sret", ("sret",), mode="M"),
        Case("sfence_vma", ("sfence.vma x0,x0",), mode="M"),
        Case("wfi_user", ("wfi",)),
    ))
    return result


def _floating_point() -> list[Case]:
    result = []
    for fmt, a, b in (("s", S_ONE, S_TWO), ("d", D_ONE, D_TWO)):
        def add(stem: str, operands: str) -> None:
            name = stem.replace(".", "_")
            result.append(Case(name, (f"{stem} {operands}",), fp=(a, b, a)))

        for op in ("fadd", "fsub", "fmul", "fdiv"):
            add(f"{op}.{fmt}", "f15,f10,f11,rne")
        for op in ("fmadd", "fmsub", "fnmadd", "fnmsub"):
            add(f"{op}.{fmt}", "f15,f10,f11,f12,rne")
        add(f"fsqrt.{fmt}", "f15,f11,rne")
        for op in ("fsgnj", "fsgnjn", "fsgnjx", "fmin", "fmax"):
            add(f"{op}.{fmt}", "f15,f10,f11")
        for op in ("feq", "fle", "flt"):
            add(f"{op}.{fmt}", "x15,f10,f11")
        add(f"fclass.{fmt}", "x15,f10")
        for kind in ("w", "wu", "l", "lu"):
            add(f"fcvt.{kind}.{fmt}", "x15,f11,rtz")
            rounding = "" if fmt == "d" and kind in ("w", "wu") else ",rne"
            add(f"fcvt.{fmt}.{kind}", f"f15,x11{rounding}")

    result.extend((
        Case("fcvt_d_s", ("fcvt.d.s f15,f10",), fp=(S_ONE, 0, 0)),
        Case("fcvt_s_d", ("fcvt.s.d f15,f10,rne",)),
        Case("fmv_x_w", ("fmv.x.w x15,f10",), fp=(S_ONE, 0, 0)),
        Case("fmv_w_x", ("fmv.w.x f15,x11",)),
        Case("fmv_x_d", ("fmv.x.d x15,f10",)),
        Case("fmv_d_x", ("fmv.d.x f15,x11",)),
        Case("unboxed_fmv_x_w", ("fmv.x.w x15,f10",), fp=(0x1234567880000013, 0, 0)),
        Case("unboxed_fsw", ("fsw f10,0(x10)",), fp=(0x1234567880000013, 0, 0)),
        Case("unboxed_fadd_s", ("fadd.s f15,f10,f11,rne",), fp=(0x3F800000, S_ONE, 0)),
        Case("fp_disabled", ("fadd.d f15,f10,f11,rne",), fs=0),
    ))

    for fmt, one, half_ulp, largest, inf, qnan, snan, subnormal, neg_zero, two in (
        ("s", S_ONE, 0xFFFFFFFF33800000, 0xFFFFFFFF7F7FFFFF, 0xFFFFFFFF7F800000,
         0xFFFFFFFF7FC00023, 0xFFFFFFFF7F800023, 0xFFFFFFFF00000001, 0xFFFFFFFF80000000, S_TWO),
        ("d", D_ONE, 0x3CA0000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
         0x7FF8000000000023, 0x7FF0000000000023, 1, 0x8000000000000000, D_TWO),
    ):
        for mode, rounding in enumerate(("rne", "rtz", "rdn", "rup", "rmm")):
            result.append(Case(f"halfway_{fmt}_{rounding}", (f"fadd.{fmt} f15,f10,f11,dyn",),
                               fp=(one, half_ulp, 0), fcsr=(mode << 5) | 8))
        result.extend((
            Case(f"overflow_{fmt}", (f"fmul.{fmt} f15,f10,f11,rne",), fp=(largest, two, 0)),
            Case(f"underflow_{fmt}", (f"fdiv.{fmt} f15,f10,f11,rne",), fp=(subnormal, two, 0)),
            Case(f"qnan_{fmt}", (f"feq.{fmt} x15,f10,f11",), fp=(qnan, one, 0)),
            Case(f"snan_{fmt}", (f"feq.{fmt} x15,f10,f11",), fp=(snan, one, 0)),
            Case(f"inf_zero_fma_{fmt}", (f"fmadd.{fmt} f15,f10,f11,f12,rne",),
                 fp=(inf, neg_zero, qnan)),
            Case(f"min_zero_{fmt}", (f"fmin.{fmt} f15,f10,f11",),
                 fp=(neg_zero ^ (1 << (31 if fmt == "s" else 63)), neg_zero, 0)),
            Case(f"max_zero_{fmt}", (f"fmax.{fmt} f15,f10,f11",),
                 fp=(neg_zero, neg_zero ^ (1 << (31 if fmt == "s" else 63)), 0)),
        ))
    return result


def _compressed() -> list[Case]:
    instructions = (
        "c.addi4spn x9,x2,4", "c.fld f9,0(x10)", "c.lw x9,0(x10)", "c.ld x9,0(x10)",
        "c.fsd f10,0(x10)", "c.sw x11,0(x10)", "c.sd x11,0(x10)", "c.nop", "c.addi x9,-1",
        "c.addiw x9,1", "c.li x9,-1", "c.addi16sp x2,-16", "c.lui x9,0x1",
        "c.srli x11,63", "c.srai x11,63", "c.andi x11,-2", "c.sub x11,x12", "c.xor x11,x12",
        "c.or x11,x12", "c.and x11,x12", "c.subw x11,x12", "c.addw x11,x12", "c.j target",
        "c.beqz x11,target", "c.bnez x11,target", "c.slli x11,63", "c.fldsp f9,0(x2)",
        "c.lwsp x9,0(x2)", "c.ldsp x9,0(x2)", "c.jr x13", "c.mv x9,x11", "c.ebreak",
        "c.jalr x13", "c.add x11,x12", "c.fsdsp f10,0(x2)", "c.swsp x11,0(x2)",
        "c.sdsp x11,0(x2)",
    )
    return [Case(line.split()[0].replace(".", "_"), (line,)) for line in instructions]


def cases() -> list[Case]:
    base = _base()
    integer_edges = [
        replace(case, name=f"{case.name}_equal", integer=3)
        for case in base if case.name in ("beq", "bge", "bgeu", "blt", "bltu", "bne")
    ]
    return base + integer_edges + _floating_point() + _compressed() + [
        Case("illegal_instruction", (".4byte 0xffffffff",)),
        Case("illegal_compressed", (".2byte 0",)),
        Case("c_beqz_taken", ("c.beqz x11,target",), integer=0),
        Case("c_bnez_fallthrough", ("c.bnez x11,target",), integer=0),
        Case("illegal_csr_read", ("csrr x15,mstatus",)),
        Case("illegal_csr_write", ("csrw cycle,x11",)),
        Case("misaligned_load", ("ld x15,0(x10)",), base_offset=1),
        Case("misaligned_store", ("sd x11,0(x10)",), base_offset=1),
        Case("pmp_load", ("ld x15,0(x10)",), pmp=0x181D),
        Case("pmp_store", ("sd x11,0(x10)",), pmp=0x191D),
        Case("pmp_second_parcel", ("addi x15,x0,1",), offset=254),
        Case("misaligned_fetch", (".4byte 0x13",), offset=1, mode="reset"),
        Case("sc_denied_reserved", ("sc.d x15,x11,(x10)",),
             pmp=0x191D, reservation=0, probe=True),
        Case("sc_denied_miss", ("sc.d x15,x11,(x10)",),
             pmp=0x191D, reservation=8, probe=True),
        Case("divide_by_zero", ("div x15,x11,x0",)),
        Case("signed_division_overflow", ("div x15,x11,x14",), integer=0x8000000000000000),
    ]
