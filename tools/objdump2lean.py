#!/usr/bin/env python3
"""Extract AArch64 primitive instruction sequences from objdump -d of kernel.o into Lean."""
import re
import sys

PRIMS = [
    # Stack
    "w_dup", "w_drop", "w_swap", "w_over",
    "w_tor", "w_rfrom", "w_rfetch", "w_depth", "w_pick",
    # Arithmetic & logic
    "w_plus", "w_minus", "w_star", "w_slashmod", "w_umstar", "w_umslashmod",
    "w_and", "w_or", "w_xor", "w_invert", "w_lshift", "w_rshift",
    "w_equal", "w_less", "w_uless", "w_zequal", "w_zless",
    # Memory & barriers
    "w_fetch", "w_store", "w_cfetch", "w_cstore",
    "w_lfetch", "w_lstore", "w_wfetch", "w_wstore",
    "w_dmb", "w_dsb",
    # User & loops
    "w_upfetch", "w_pdo", "w_i", "w_j", "w_unloop",
    # Bulk memory loops
    "w_cmove", "w_cmoveup", "w_fill",
    # SHA-256 cryptography primitives (V5 <-> V8)
    "w_sha256out", "w_sha256block",
]

TRAP_MAP = {
    "err_divzero": ".divZero",
    "err_range": ".outOfRange",
}

COND_MAP = {
    "eq": ".eq",
    "ne": ".ne",
    "lt": ".lt",
    "cc": ".lo",
    "lo": ".lo",
    "cs": ".hs",
    "hs": ".hs",
}


def parse_reg(tok: str) -> int:
    tok = tok.strip().rstrip(",")
    if tok in ("xzr", "wzr"):
        return 31
    m = re.fullmatch(r"[xw](\d+)", tok)
    if not m:
        raise ValueError(f"unexpected register: {tok!r}")
    return int(m.group(1))


def parse_imm(tok: str) -> int:
    tok = tok.strip().rstrip(",")
    if tok.startswith("#"):
        tok = tok[1:]
    return int(tok, 0)


def parse_symbols(lines):
    """Return dict: sym_name -> list of (addr, mnemonic, operands)."""
    syms = {}
    cur = None
    sym_re = re.compile(r"^[0-9a-f]+\s+<([^>]+)>:\s*$")
    ins_re = re.compile(r"^\s*([0-9a-f]+):\s+[0-9a-f]{8}\s+(\S+)(?:\s+(.*))?$")
    for line in lines:
        m = sym_re.match(line)
        if m:
            cur = m.group(1)
            syms[cur] = []
            continue
        if cur is None:
            continue
        m = ins_re.match(line)
        if m:
            addr = int(m.group(1), 16)
            mnem = m.group(2)
            ops = (m.group(3) or "").split("//")[0].strip()
            syms[cur].append((addr, mnem, ops))
    return syms


def decode_prim(name, raw_insns):
    """Convert raw objdump instructions up to NEXT (ldr x8, [x19], #8; br x8) into A64.Ins."""
    # Trim trailing NEXT (ldr x8, [x19], #8; br x8) and any padding nop after it
    body = []
    i = 0
    while i < len(raw_insns):
        addr, mnem, ops = raw_insns[i]
        if (mnem == "ldr" and ops == "x8, [x19], #8"
                and i + 1 < len(raw_insns)
                and raw_insns[i + 1][1] == "br" and raw_insns[i + 1][2] == "x8"):
            body.append((addr, "NEXT", ""))
            break
        body.append((addr, mnem, ops))
        i += 1
    else:
        raise ValueError(f"{name}: NEXT not found")

    addr_to_pc = {addr: idx for idx, (addr, _, _) in enumerate(body)}
    out = []

    def target_info(tok: str):
        m = re.match(r"([0-9a-f]+)\s+<([^>]+)>", tok.strip())
        if not m:
            raise ValueError(f"{name}: unexpected branch target {tok!r}")
        taddr = int(m.group(1), 16)
        tsym = m.group(2)
        if taddr in addr_to_pc:
            return ("pc", addr_to_pc[taddr])
        if tsym in TRAP_MAP:
            return ("trap", TRAP_MAP[tsym])
        raise ValueError(f"{name}: external branch target {tsym!r}")

    for addr, mnem, ops in body:
        if mnem == "NEXT":
            out.append(".next")
            continue
        if mnem in ("dmb", "dsb"):
            out.append(f".{mnem}")
            continue
        if mnem == "mov":
            a, b = [x.strip() for x in ops.split(",")]
            if b.startswith("#"):
                out.append(f".movImm {parse_reg(a)} {parse_imm(b)}#64")
            elif a.startswith("w"):
                out.append(f".mov32 {parse_reg(a)} {parse_reg(b)}")
            else:
                out.append(f".mov {parse_reg(a)} {parse_reg(b)}")
            continue
        if mnem == "rev":
            a, b = [x.strip() for x in ops.split(",")]
            if not a.startswith("w"):
                raise ValueError(f"{name}: only 32-bit rev supported: {ops}")
            out.append(f".rev32 {parse_reg(a)} {parse_reg(b)}")
            continue
        if mnem == "ror":
            parts = [x.strip() for x in ops.split(",")]
            if not parts[0].startswith("w"):
                raise ValueError(f"{name}: only 32-bit ror supported: {ops}")
            out.append(f".ror32 {parse_reg(parts[0])} {parse_reg(parts[1])} {parse_imm(parts[2])}")
            continue
        if mnem == "bic":
            parts = [x.strip() for x in ops.split(",")]
            if not parts[0].startswith("w"):
                raise ValueError(f"{name}: only 32-bit bic supported: {ops}")
            out.append(f".bic32 {parse_reg(parts[0])} {parse_reg(parts[1])} {parse_reg(parts[2])}")
            continue
        if mnem in ("ldp", "stp"):
            m = re.fullmatch(r"x(\d+),\s*x(\d+),\s*\[x(\d+)(?:,\s*(#-?(?:0x)?[0-9a-f]+))?\]", ops)
            if not m:
                raise ValueError(f"{name}: unrecognized {mnem} operand {ops}")
            rt1, rt2, rn = int(m.group(1)), int(m.group(2)), int(m.group(3))
            off = parse_imm(m.group(4)) if m.group(4) else 0
            out.append(f".{mnem} {rt1} {rt2} {rn} ({off})")
            continue
        if mnem == "mvn":
            a, b = [x.strip() for x in ops.split(",")]
            out.append(f".mvn {parse_reg(a)} {parse_reg(b)}")
            continue
        if mnem in ("add", "sub", "subs", "orr", "and", "eor", "mul", "umulh", "sdiv", "lsl", "lsr", "asr"):
            parts = [x.strip() for x in ops.split(",")]
            is_w = parts[0].startswith("w")
            rd, rn, op2 = parse_reg(parts[0]), parse_reg(parts[1]), parts[2]
            if len(parts) == 4 and is_w and mnem == "eor":
                rm = parse_reg(op2)
                sh_tok = parts[3]
                if sh_tok.startswith("ror "):
                    out.append(f".eorRor32 {rd} {rn} {rm} {parse_imm(sh_tok[4:])}")
                    continue
                if sh_tok.startswith("lsr "):
                    out.append(f".eorLsr32 {rd} {rn} {rm} {parse_imm(sh_tok[4:])}")
                    continue
                raise ValueError(f"{name}: unsupported shifted eor {ops}")
            if op2.startswith("#"):
                imm = parse_imm(op2)
                if mnem == "add":
                    out.append(f".addImm {rd} {rn} {imm}#64")
                elif mnem == "sub":
                    out.append(f".subImm {rd} {rn} {imm}#64")
                elif mnem == "subs":
                    out.append(f".subsImm {rd} {rn} {imm}#64")
                elif mnem == "orr":
                    out.append(f".orrImm {rd} {rn} {imm}#64")
                elif mnem == "lsl":
                    out.append(f".lslImm {rd} {rn} {imm}")
                elif mnem == "lsr":
                    out.append(f".lsrImm {rd} {rn} {imm}")
                elif mnem == "asr":
                    out.append(f".asrImm {rd} {rn} {imm}")
                else:
                    raise ValueError(f"{name}: unsupported imm op {mnem} {ops}")
            elif is_w and mnem in ("add", "and", "eor"):
                rm = parse_reg(op2)
                out.append(f".{mnem}32 {rd} {rn} {rm}")
            else:
                rm = parse_reg(op2)
                out.append(f".{mnem} {rd} {rn} {rm}")
            continue
        if mnem == "msub":
            parts = [x.strip() for x in ops.split(",")]
            out.append(f".msub {parse_reg(parts[0])} {parse_reg(parts[1])} {parse_reg(parts[2])} {parse_reg(parts[3])}")
            continue
        if mnem == "extr":
            parts = [x.strip() for x in ops.split(",")]
            out.append(f".extr {parse_reg(parts[0])} {parse_reg(parts[1])} {parse_reg(parts[2])} {parse_imm(parts[3])}")
            continue
        if mnem == "cmp":
            parts = [x.strip() for x in ops.split(",")]
            rn, op2 = parse_reg(parts[0]), parts[1]
            if op2.startswith("#"):
                out.append(f".cmpImm {rn} {parse_imm(op2)}#64")
            else:
                out.append(f".cmp {rn} {parse_reg(op2)}")
            continue
        if mnem == "csetm":
            parts = [x.strip() for x in ops.split(",")]
            out.append(f".csetm {parse_reg(parts[0])} {COND_MAP[parts[1]]}")
            continue
        if mnem in ("cbz", "cbnz"):
            parts = [x.strip() for x in ops.split(",", 1)]
            rt = parse_reg(parts[0])
            kind, val = target_info(parts[1])
            if kind == "pc":
                out.append(f".{mnem} {rt} {val}")
            else:
                out.append(f".{mnem}Trap {rt} {val}")
            continue
        if mnem == "tbz":
            parts = [x.strip() for x in ops.split(",", 2)]
            rt, bit = parse_reg(parts[0]), parse_imm(parts[1])
            kind, val = target_info(parts[2])
            if kind != "pc":
                raise ValueError(f"{name}: unexpected tbz trap")
            out.append(f".tbz {rt} {bit} {val}")
            continue
        if mnem.startswith("b."):
            cc = COND_MAP[mnem[2:]]
            kind, val = target_info(ops)
            if kind == "pc":
                out.append(f".bCond {cc} {val}")
            else:
                out.append(f".bCondTrap {cc} {val}")
            continue
        if mnem in ("ldr", "str", "ldrb", "strb", "ldrh", "strh"):
            m = re.match(r"([xw]\d+),\s*(.*)", ops)
            if not m:
                raise ValueError(f"{name}: bad mem op {mnem} {ops}")
            rt_tok, mem_op = m.group(1), m.group(2).strip()
            rt = parse_reg(rt_tok)
            is_w = rt_tok.startswith("w")
            width = 1 if mnem.endswith("b") else (2 if mnem.endswith("h") else (4 if is_w else 8))
            is_load = mnem.startswith("ldr")
            base_name = "ldr" if is_load else "str"
            # [rn, #off]!  (pre-indexed)
            m_pre = re.fullmatch(r"\[([xw]\d+),\s*(#-?(?:0x)?[0-9a-f]+)\]!", mem_op)
            if m_pre:
                rn, off = parse_reg(m_pre.group(1)), parse_imm(m_pre.group(2))
                out.append(f".{base_name}Pre {width} {rt} {rn} ({off})")
                continue
            # [rn], #off  (post-indexed)
            m_post = re.fullmatch(r"\[([xw]\d+)\],\s*(#-?(?:0x)?[0-9a-f]+)", mem_op)
            if m_post:
                rn, off = parse_reg(m_post.group(1)), parse_imm(m_post.group(2))
                out.append(f".{base_name}Post {width} {rt} {rn} ({off})")
                continue
            # [rn, rm, lsl #sh]  (register indexed with shift)
            m_idx_sh = re.fullmatch(r"\[([xw]\d+),\s*([xw]\d+),\s*lsl\s*#(\d+)\]", mem_op)
            if m_idx_sh:
                rn, rm, sh = parse_reg(m_idx_sh.group(1)), parse_reg(m_idx_sh.group(2)), int(m_idx_sh.group(3))
                out.append(f".{base_name}Idx {width} {rt} {rn} {rm} {sh}")
                continue
            # [rn, rm]  (register indexed, shift 0)
            m_idx = re.fullmatch(r"\[([xw]\d+),\s*([xw]\d+)\]", mem_op)
            if m_idx:
                rn, rm = parse_reg(m_idx.group(1)), parse_reg(m_idx.group(2))
                out.append(f".{base_name}Idx {width} {rt} {rn} {rm} 0")
                continue
            # [rn, #off] or [rn]  (unsigned offset)
            m_off = re.fullmatch(r"\[([xw]\d+)(?:,\s*(#-?(?:0x)?[0-9a-f]+))?\]", mem_op)
            if m_off:
                rn = parse_reg(m_off.group(1))
                off = parse_imm(m_off.group(2)) if m_off.group(2) else 0
                out.append(f".{base_name} {width} {rt} {rn} ({off})")
                continue
            raise ValueError(f"{name}: unrecognized mem operand {mnem} {ops}")
        raise ValueError(f"{name}: unsupported instruction {mnem} {ops}")
    return out


def main():
    if len(sys.argv) != 3:
        print(f"usage: {sys.argv[0]} OBJDUMP_TXT OUT_LEAN", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], encoding="utf-8") as f:
        syms = parse_symbols(f)
    lines = [
        "-- Generated by tools/objdump2lean.py from build/virt/kernel.o (aarch64-linux-gnu-objdump -d).",
        "-- Do not edit; change arch/aarch64/prims.s and regenerate.",
        "import OS4.AArch64",
        "",
        "namespace OS4.AsmPrims",
        "open OS4.A64",
        "",
    ]
    for name in PRIMS:
        if name not in syms:
            raise SystemExit(f"missing symbol {name} in objdump")
        insns = decode_prim(name, syms[name])
        body = ", ".join(insns)
        lines.append(f"def {name} : List A64.Ins := [{body}]")
    lines.append("")
    lines.append("end OS4.AsmPrims")
    lines.append("")
    with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    print(f"extracted {len(PRIMS)} AArch64 primitives to {sys.argv[2]}")


if __name__ == "__main__":
    main()
