#!/usr/bin/env python3
"""Generate Lean definitions of Forth words from the dictionary as compiled.

Reads the dump that tools/dump-words.fs prints (make proofs-extract) and
writes a Lean module defining every word the model in proofs/OS4/Machine.lean
can express, over its primitives. Proofs are about these definitions, so
changing a word's Forth changes what is proven. A word is left out if it, or
anything it calls, needs something the model lacks; the report says what.

Words are named as in Forth. A name defined more than once gets #2, #3 ... on
its later definitions, oldest first ("allot#2"). The DOES> code of a defining
word W is "does:W".

Fails, rather than skipping, on a dump it cannot read. With --require FILE,
fails unless each word named in FILE was modelled.

With --yields CONFIG COSTS REPORT, also writes counted words for the roots
CONFIG names, with their Costs (proofs/OS4/Yield.lean), and fails on a loop
without a pause that CONFIG does not list as uncounted.

With --foots FOOTS REPORT, also writes each word's footprint (what it may
write; proofs/OS4/Footprint.lean) and a report of them.

Usage: forth2lean.py words.txt Words.lean [--require roots.txt]
         [--specs Specs.lean --findings findings.txt] [--foots Foots.lean footprints.txt]
         [--yields yields.txt Costs.lean report.txt]
"""

import bisect
import os
import re
import sys
from collections import Counter

# Primitives the model defines, by Forth name.
PRIMS = {
    "dup": "Prim.dup", "drop": "Prim.drop", "swap": "Prim.swap", "over": "Prim.over",
    ">r": "Prim.tor", "r>": "Prim.rfrom", "r@": "Prim.rfetch", "pick": "Prim.pick",
    "depth": "Prim.depth",
    "+": "Prim.plus", "-": "Prim.minus", "*": "Prim.star", "/mod": "Prim.slashmod",
    "um*": "Prim.umstar", "um/mod": "Prim.umslashmod",
    "and": "Prim.and", "or": "Prim.or", "xor": "Prim.xor", "invert": "Prim.invert",
    "lshift": "Prim.lshift", "rshift": "Prim.rshift",
    "=": "Prim.equal", "<": "Prim.less", "u<": "Prim.uless",
    "0=": "Prim.zequal", "0<": "Prim.zless",
    "@": "Prim.fetch", "!": "Prim.store", "c@": "Prim.cfetch", "c!": "Prim.cstore",
    "w@": "Prim.wfetch", "w!": "Prim.wstore", "l@": "Prim.lfetch", "l!": "Prim.lstore",
    "cmove": "Prim.cmove", "cmove>": "Prim.cmoveUp", "fill": "Prim.fill",
    "up@": "Prim.upfetch", "(do)": "Prim.pdo", "i": "Prim.i", "j": "Prim.j", "unloop": "Prim.unloop",
    # The outside world.
    "pause": "Prim.pause", "counter": "Prim.ask", "key": "Prim.ask", "key?": "Prim.ask",
    "emit": "Prim.emit", "syscall": "Prim.syscall", "bye": "Prim.bye",
    "dmb": "Prim.barrier", "dsb": "Prim.barrier", ">phys": "Prim.phys", "execute": "executeM",
    "map-mmio": "Prim.mapMmio", "map-ram": "Prim.mapMmio", "rsdp@": "Prim.ask", "hhdm@": "Prim.ask",
    "rndr?": "Prim.ask", "rndr@": "Prim.ask", "rndr-ok?": "Prim.ask",
    "sha256-block": "Prim.sha256block", "sha256-out": "Prim.sha256out",
    # The compiler and the interpreter.
    ",": "Prim.comma", "search-list": "Prim.searchList", "parse-name": "Prim.parseName",
    "parse": "Prim.parse", "header": "Prim.header", "(": "Prim.paren",
}
# Kernel words that only push an address or value (defconst, defuser, deftramp).
KCONST = {
    "'tib", "#tib", ">in", "state", "base", "watchdog-limit", "task-ticks", "f-length", "f-compile-only",
    "f-hidden", "f-immediate", "user-free", "/user", "main-task", "dict-owner", "'dict-end",
    "dict-end", "task-rlimit", "task-slimit", "task-name", "task-r0", "task-s0", "task-rp",
    "task-sp", "task-wake", "task-status", "task-link", "blk", "handler", "errname", "'throw",
    "'quit", "latest", "dp", "docon", "dovar", "docol", "counter-hz", "args",
    "sp@", "rp@",                                   # the stacks are not in memory here: unknown
}
# Stack effects of the primitives, as proven in proofs/OS4/PrimSpecs.lean:
# (data in, data out, return in, return out).
EFFECTS = {
    "dup": (1, 2, 0, 0), "drop": (1, 0, 0, 0), "swap": (2, 2, 0, 0), "over": (2, 3, 0, 0),
    "tor": (1, 0, 0, 1), "rfrom": (0, 1, 1, 0), "rfetch": (0, 1, 1, 1), "pick": (1, 1, 0, 0),
    "depth": (0, 1, 0, 0), "plus": (2, 1, 0, 0), "minus": (2, 1, 0, 0), "star": (2, 1, 0, 0),
    "and": (2, 1, 0, 0), "or": (2, 1, 0, 0), "xor": (2, 1, 0, 0), "invert": (1, 1, 0, 0),
    "lshift": (2, 1, 0, 0), "rshift": (2, 1, 0, 0), "equal": (2, 1, 0, 0), "less": (2, 1, 0, 0),
    "uless": (2, 1, 0, 0), "zequal": (1, 1, 0, 0), "zless": (1, 1, 0, 0),
    "slashmod": (2, 2, 0, 0), "umstar": (2, 2, 0, 0), "umslashmod": (3, 2, 0, 0),
    "fetch": (1, 1, 0, 0), "store": (2, 0, 0, 0), "cfetch": (1, 1, 0, 0), "cstore": (2, 0, 0, 0),
    "wfetch": (1, 1, 0, 0), "wstore": (2, 0, 0, 0), "lfetch": (1, 1, 0, 0), "lstore": (2, 0, 0, 0),
    "cmove": (3, 0, 0, 0), "cmoveUp": (3, 0, 0, 0), "fill": (3, 0, 0, 0), "upfetch": (0, 1, 0, 0),
    "pdo": (2, 0, 0, 2), "i": (0, 1, 1, 1), "j": (0, 1, 3, 3), "unloop": (0, 0, 2, 0),
    "pause": (0, 0, 0, 0), "ask": (0, 1, 0, 0), "emit": (1, 0, 0, 0), "syscall": (5, 1, 0, 0),
    "bye": (0, 0, 0, 0), "barrier": (0, 0, 0, 0), "phys": (1, 1, 0, 0), "mapMmio": (2, 1, 0, 0), "sha256block": (4, 0, 0, 0), "sha256out": (2, 0, 0, 0),
    "comma": (1, 0, 0, 0), "searchList": (3, 1, 0, 0), "parseName": (0, 2, 0, 0), "parse": (1, 2, 0, 0), "paren": (0, 0, 0, 0),
    "header": (2, 0, 0, 0),
}
PRIM_SPECS = {f"Prim.{p}": e + (f"Prim.{p}_spec",) for p, e in EFFECTS.items()}
PRIM_SPECS["throwM"] = (1, 0, 0, 0, "throwM_spec")

# Footprints (proofs/OS4/Footprint.lean): symbolic values as tuples, mirroring
# `Val`, and the same arithmetic on them, so the certificates check.
M64 = 1 << 64
ANY = ("any",)
ALL = (ANY, ANY)                                    # a region: anywhere


def A(i, k=0):
    return ("arg", i, k)


def R(i, k=0):
    return ("rarg", i, k)


def v_shift(v, c):
    if v[0] in ("arg", "rarg", "word", "kaddr"):
        return v[:2] + ((v[2] + c) % M64,)
    if v[0] in ("user", "num"):
        return (v[0], (v[1] + c) % M64)
    if v[0] == "top":
        return ("top", (v[1] - c) % M64)
    return ANY


def v_add(a, b):
    if a[0] == "num":
        return v_shift(b, a[1])
    if b[0] == "num":
        return v_shift(a, b[1])
    return ANY


def v_subst(v, DS, RS):
    """A callee's value in its caller's terms (`Val.subst`)."""
    if v[0] == "arg":
        return v_shift(DS[v[1]] if v[1] < len(DS) else ANY, v[2])
    if v[0] == "rarg":
        return v_shift(RS[v[1]] if v[1] < len(RS) else ANY, v[2])
    if v[0] == "sum":
        return v_add(v_subst(v[1], DS, RS), v_subst(v[2], DS, RS))
    return v


def r_subst(r, DS, RS):
    return (v_subst(r[0], DS, RS), v_subst(r[1], DS, RS))


def v_join(a, b):
    return [x if x == y else ANY for x, y in zip(a, b)]


def v_lean(v):
    if v == ANY:
        return ".any"
    if v[0] == "sum":
        return f"(.sum {v_lean(v[1])} {v_lean(v[2])})"
    args = " ".join('"' + a.replace("\\", "\\\\").replace('"', '\\"') + '"' if isinstance(a, str) else str(a)
                    for a in v[1:])
    return f"(.{v[0]} {args})"


def vs_lean(vs):
    return "[" + ", ".join(v_lean(v) for v in vs) + "]"


def rs_lean(regs):
    return "[" + ", ".join(f"⟨{v_lean(b)}, {v_lean(n)}⟩" for b, n in regs) + "]"


def lit_proof(v):
    """A proof that a literal is the value v says (`∀ ρ, v.holds ρ x`)."""
    if v == ("top", 0):
        return "holds_top0"
    if v[0] in ("word", "kaddr") and v[-1] == 0:
        return f"(holds_{v[0]}0 _)"
    return f"(holds_{v[0]} _ _)" if v[0] == "word" else f"(holds_{v[0]} _)"


QDUP = "«?dup»"


def qdups(insns):
    """Where a thread calls ?dup just before a 0branch, or before 0= and a
    0branch, that nothing else jumps into: the `?dup if` and `?dup 0= if`
    idioms, which certificates take as one step (`QDup`, `ZEq`). pc -> 1 or 2,
    the instructions after ?dup that the step takes in."""
    targets = {op[1] for op in insns if op[0] in ("branch", "zbranch", "qdo", "loop", "ploop")}
    found = {}
    for pc, op in enumerate(insns):
        if op != ("call", QDUP):
            continue
        rest = insns[pc + 1:pc + 3]
        if rest[:1] and rest[0][0] == "zbranch" and pc + 1 not in targets:
            found[pc] = 1
        elif (len(rest) == 2 and rest[0] == ("call", "Prim.zequal") and rest[1][0] == "zbranch"
              and pc + 1 not in targets and pc + 2 not in targets):
            found[pc] = 2
    return found


def zequals(qd):
    """The 0= of each `?dup 0= if`."""
    return {pc + 1 for pc, kind in qd.items() if kind == 2}


LOCKED = "«locked»"

# System calls that write no memory of ours (Linux AArch64 numbers): fcntl,
# openat, lseek, write, pwrite64, fsync, socket, bind, connect. A call to one
# of these, by a number the certificate knows, writes nothing (the effect is
# the world's, as for PAUSE: `syscall_quiet_foot`); any other may fill a
# buffer, so it is shown as writing anywhere (`syscall_foot`).
QUIET_SYSCALLS = {25, 56, 62, 64, 68, 82, 198, 200, 203}


# Words that run what their task's vector holds, with the effect every word a
# vector may hold has: trusted, and stated where used (`Vectored`, Runners.lean).
VECTORED = {"«type»": (2, 0), "«key#2»": (0, 1), "«key?#2»": (0, 1), "«bye#2»": (0, 0)}

# Words whose footprint's regions a hand proof names (`X.regs`), so that it
# need not copy them: they hold offsets in reserved memory, which move.
NAMED_REGS = {"«tcp-output»"}


def picks(op, ds):
    """`pick` of a number the symbolic stack knows (`FCert.pk`)."""
    return op == ("call", "Prim.pick") and bool(ds) and ds[0][0] == "num"


def in_seg(sg, pc):
    """Whether pc is one of the two calls of a `['] word sem locked` step."""
    return pc - 1 in sg or pc - 2 in sg


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def v_text(v, names):
    """A value for the footprint report: in0 is the top input; a user
    variable or a word's body by its name (names: the user offsets' and the
    words whose body starts after their code field)."""
    def plus(base, k):
        k = k if k < M64 // 2 else k - M64
        return base if not k else f"{base}{k:+d}"
    if v == ANY:
        return "?"
    if v[0] == "arg":
        return plus(f"in{v[1]}", v[2])
    if v[0] == "rarg":
        return plus(f"r{v[1]}", v[2])
    if v[0] == "user":
        return names["user"].get(v[1], plus("user", v[1]))
    if v[0] == "word" and v[1] in names["body"] and v[2] >= 8:
        return plus(v[1], v[2] - 8)
    if v[0] in ("word", "kaddr"):
        return plus(v[1] + (" xt" if v[0] == "word" else ""), v[2])
    if v[0] == "top":
        return plus("top", -v[1] % M64)
    if v[0] == "num":
        return str(v[1] if v[1] < M64 // 2 else v[1] - M64)
    return f"({v_text(v[1], names)} + {v_text(v[2], names)})"


def r_text(r, names):
    if ANY in r:
        return "anywhere"
    n = v_text(r[1], names)
    return f"{v_text(r[0], names)} ({'a cell' if n == '8' else 'a byte' if n == '1' else n + ' bytes'})"


# Footprints of the primitives, as proven in proofs/OS4/FootPrims.lean:
# (regions written, data outputs, return outputs). The rest write nothing,
# and their outputs are unknown.
PRIM_FOOTS = {
    "dup": ([], [A(0), A(0)], []), "swap": ([], [A(1), A(0)], []),
    "over": ([], [A(1), A(0), A(1)], []), "tor": ([], [], [A(0)]),
    "rfrom": ([], [R(0)], []), "rfetch": ([], [R(0)], [R(0)]),
    "plus": ([], [("sum", A(1), A(0))], []),
    "store": ([(A(0), ("num", 8))], [], []), "cstore": ([(A(0), ("num", 1))], [], []),
    "wstore": ([(A(0), ("num", 2))], [], []), "lstore": ([(A(0), ("num", 4))], [], []),
    "cmove": ([(A(1), A(0))], [], []), "cmoveUp": ([(A(1), A(0))], [], []),
    "fill": ([(A(2), A(1))], [], []), "upfetch": ([], [("user", 0)], []),
    "pdo": ([], [], [A(0), A(1)]), "i": ([], [R(0)], [R(0)]),
    "j": ([], [R(2)], [R(0), R(1), R(2)]),
    "syscall": ([ALL], [ANY], []), "sha256block": ([ALL], [], []), "sha256out": ([ALL], [], []),
    "comma": ([ALL], [], []), "header": ([ALL], [], []),
    "parseName": ([(("user", 16), ("num", 8))], [ANY, ANY], []),
    "parse": ([(("user", 16), ("num", 8))], [ANY, ANY], []),
    "paren": ([(("user", 16), ("num", 8))], [], []),
}
FOOTS = {f"Prim.{p}": PRIM_FOOTS.get(p, ([], [ANY] * e[1], [])) + (f"Prim.{p}_foot",)
         for p, e in EFFECTS.items()}
FOOTS["throwM"] = ([], [], [], "throwM_foot")
# The defining words whose children's DOES> code starts by fetching an offset
# from the body, which nothing changes afterwards (Machine.lean's header).
FIXED_BODY = {"user-cells", "field"}


def kernel_words(arch):
    """The kernel's constants and user variables, from its assembly:
    name -> ("user", offset) | ("addr",) | ("num", value)."""
    equ, found = {}, {}
    defs = re.compile(r'^\s*(defuser|defconst)\s+"([^"]+)",\s*\w+,\s*(\w+)')
    for path in sorted(os.listdir(arch)):
        if not path.endswith(".s"):
            continue
        for line in open(os.path.join(arch, path)):
            f = line.split("//")[0].replace(",", " ").split()
            if f[:1] == [".equ"] and len(f) == 3:
                try:
                    equ[f[1]] = int(f[2], 0)
                except ValueError:
                    pass
            m = defs.match(line)
            if m:
                found[m.group(2)] = (m.group(1), m.group(3))
    out = {}
    for name, (how, value) in found.items():
        if how == "defuser" and value in equ:
            out[name] = ("user", equ[value])
        elif how == "defconst" and value in equ:
            out[name] = ("num", equ[value])
        elif how == "defconst" and (value.startswith("var_") or value == "user0"):
            out[name] = ("addr",)
    return out
# Forth words replaced by a trusted specification in Machine.lean.
OVERRIDES = {"throw": "throwM", "catch": "catchM"}
# Thread cells followed by an operand.
BRANCHES = {"branch": "branch", "0branch": "zbranch", "(?do)": "qdo", "(loop)": "loop", "(+loop)": "ploop"}
KINDS = {0: "primitive", 1: "colon", 2: "constant", 3: "variable", 4: "does"}


class Word:
    def __init__(self, xt, kind, name, cells, wordlist=None):
        self.xt, self.kind, self.name, self.cells = xt, kind, name, cells
        self.id = name
        self.wordlist = wordlist                    # a wordlist other than FORTH-WORDLIST


class Blocked(Exception):
    """The model cannot express a word: why, at the root of the trouble."""


def load(path):
    """The dump, oldest word first, with unique ids; and the dictionary's top.
    The words of other wordlists come last, each list oldest first."""
    words, complete, top, lists, wordlist = [], False, None, {}, None
    for line in open(path):
        f = line.split()
        if f == ["@@", "end"]:
            complete = True
        elif f[:2] == ["@@", "top"] and len(f) == 3:
            top = int(f[2])
        elif f[:2] == ["@@", "list"] and len(f) == 3:
            wordlist = f[2]
            lists[wordlist] = []
        elif len(f) >= 4 and f[0] == "@@":
            if f[2] not in ("0", "1", "2", "3", "4"):
                sys.exit(f"{path}: {f[3]}: bad kind {f[2]}: is the dump garbled?")
            w = Word(int(f[1]), int(f[2]), f[3], [int(c) for c in f[4:]], wordlist)
            (lists[wordlist] if wordlist else words).append(w)
    if not complete or top is None:
        sys.exit(f"{path}: the dump stops before its end line, or has no top line")
    words.reverse()
    for ws in lists.values():
        words += reversed(ws)
    seen = {}
    for w in words:
        seen[w.name] = seen.get(w.name, 0) + 1
        if seen[w.name] > 1:
            w.id = f"{w.name}#{seen[w.name]}"
    return words, top


def decode(cells, base, label, by_xt):
    """A thread as (cell index, op) pairs: ("call", word), ("lit", n),
    (branch kind, target cell), ("exit",). Stops at (does>), and at an EXIT
    that no branch jumps past: what follows is data (a MESSAGE: record)."""
    out, i, furthest = [], 0, 0
    while i < len(cells):
        at = i
        callee = by_xt.get(cells[i])
        if callee is None:
            raise Blocked(f"undecodable cell in {label}")
        i += 1
        name = callee.name if callee.kind == 0 else None
        if name == "(does>)":
            raise Blocked("defines with DOES>")
        if name == "exit":
            out.append((at, ("exit",)))
            if furthest < i:
                break
        elif name == "lit":
            out.append((at, ("lit", cells[i])))
            i += 1
        elif callee.name == "(s\")":                # pushes the inline string (a colon word)
            n = cells[i]
            out.append((at, ("lit", base + 8 * (i + 1))))
            out.append((None, ("lit", n)))
            i += 1 + (n + 7) // 8
        elif name in BRANCHES:
            target, rem = divmod(cells[i] - base, 8)
            if rem or not 0 <= target <= len(cells):
                raise Blocked(f"branch out of {label}")
            out.append((at, (BRANCHES[name], target)))
            furthest = max(furthest, target)
            i += 1
        else:
            out.append((at, ("call", callee)))
    return out


def lean_name(ident):
    return "«" + ident + "»"


class Generator:
    def __init__(self, words, top):
        self.words, self.top = words, top
        self.by_xt = {w.xt: w for w in words}
        self.colon = [w for w in words if w.kind == 1]
        self.memo = {}                              # xt -> Lean reference, or Blocked
        self.open = set()
        self.defs = []                              # Lean definitions, callees first
        self.loops = 0
        self.loopy = set()                          # words that run a loop
        self.deep = False
        self.specs = dict(PRIM_SPECS)               # Lean ref -> (k, j, rk, rj, proof)
        self.thms = []                              # Spec theorems, callees first
        self.no_spec = {}                           # Lean ref -> why it has none
        self.threads = {}                           # Lean ref -> its instructions
        self.children = {}                          # Lean ref of a DOES> child -> (body, code)
        self.tmemo, self.topen = {}, set()          # counted words (OS4.Yield): ref -> (term, cost)
        self.tdefs = []
        self.uncounted, self.uncounted_used = set(), set()
        self.vectors = {}                           # Lean ref -> the words its EXECUTE may run
        self.collect, self.unlisted = True, set()   # loops without a pause, not listed
        self.foots = dict(FOOTS)                    # Lean ref -> (regions, outputs, return outputs, proof)
        self.fthms = []                             # Foot theorems, callees first
        self.no_foot = {}                           # Lean ref -> why it has none
        self.consts = set()                         # words that push a constant (pushConst)
        self.needs = {}                             # Lean ref -> the `Runs` facts its theorems rest on
        self.kernel = kernel_words("arch/aarch64")
        self.does_owner = None
        # The boot files' words, by address: the kernel defines no colon words,
        # so the dictionary starts at the oldest one.
        first = next((n for n, w in enumerate(words) if w.kind == 1), len(words))
        placed = sorted((w for w in words[first:] if not w.wordlist), key=lambda w: w.xt)
        self.placed_xts = [w.xt for w in placed]
        self.placed_ids = [w.id for w in placed]
        self.dict_end = max((w.xt + 8 * (len(w.cells) + 1) for w in placed), default=0)

    def cell(self, v):
        """A cell as a Lean term. An address in the dictionary is its word's
        address (opaque) plus an offset, and one in reserved memory is an
        offset below the top of its space, so the Lean is the same wherever
        the dictionary lands (DECISIONS.md #110); anything else is a number."""
        if not self.placed_xts or not self.placed_xts[0] <= v <= self.top:
            return str(v)
        if v >= self.dict_end:
            return f"(dictTop - {self.top - v})" if v < self.top else "dictTop"
        n = bisect.bisect_right(self.placed_xts, v) - 1
        name = self.placed_ids[n].replace("\\", "\\\\").replace('"', '\\"')
        k = v - self.placed_xts[n]
        return f'(wordAddr "{name}" + {k})' if k else f'(wordAddr "{name}")'

    def val(self, v):
        """A cell as `cell` writes it, as a symbolic value."""
        if not self.placed_xts or not self.placed_xts[0] <= v <= self.top:
            return ("num", v % M64)
        if v >= self.dict_end:
            return ("top", self.top - v)
        n = bisect.bisect_right(self.placed_xts, v) - 1
        return ("word", self.placed_ids[n], v - self.placed_xts[n])

    def ref(self, w):
        """The Lean term for a word, defining it (and its callees) first."""
        if w.xt in self.memo:
            if isinstance(self.memo[w.xt], Blocked):
                raise self.memo[w.xt]
            return self.memo[w.xt]
        if w.xt in self.open:
            raise Blocked("recursion")
        self.open.add(w.xt)
        try:
            self.memo[w.xt] = self.define(w)
        except Blocked as e:
            self.memo[w.xt] = e
            raise
        finally:
            self.open.discard(w.xt)
        return self.memo[w.xt]

    def define(self, w):
        if w.name in OVERRIDES:
            return OVERRIDES[w.name]
        if w.kind == 0:
            if w.name in PRIMS:
                return PRIMS[w.name]
            kind = self.kernel.get(w.name)
            if w.name in KCONST and kind:
                kname = lean_name(w.id)
                if kind[0] == "user":
                    self.defs.append(f"abbrev {kname}.off : Cell := {kind[1]}\n")
                    ref = f"(userAt {kind[1]})"
                    self.specs[ref] = (0, 1, 0, 0, f"(userAt_spec {kind[1]})")
                    self.foots[ref] = ([], [("user", kind[1])], [], f"(userAt_foot {kind[1]})")
                    return ref
                v = ("kaddr", w.name, 0) if kind[0] == "addr" else ("num", kind[1])
                kval = f'kernelAddr "{w.name}"' if kind[0] == "addr" else str(kind[1])
                self.defs.append(f"abbrev {kname}.val : Cell := {kval}\n")
                ref = f'(pushConst (kernelAddr "{w.name}"))' if kind[0] == "addr" else f"(pushConst {kind[1]})"
                self.specs[ref] = (0, 1, 0, 0, "(pushConst_spec _)")
                self.foots[ref] = ([], [v], [], f"(pushConst_foot _ {v_lean(v)} {lit_proof(v)})")
                return ref
            if w.name in KCONST:
                ref = f'(kconst "{w.name}")'
                self.specs[ref] = (0, 1, 0, 0, f'(kconst_spec "{w.name}")')
                self.foots[ref] = ([], [ANY], [], f'(kconst_foot "{w.name}")')
                return ref
            raise Blocked(f"primitive {w.name}")
        if w.kind in (2, 3):
            value = w.cells[0] if w.kind == 2 else w.xt + 8
            name = lean_name(w.id)
            self.defs.append(f"abbrev {name}.val : Cell := {self.cell(value)}\n")
            self.emit(w.id, KINDS[w.kind], f"pushConst {name}.val")
            self.consts.add(name)
            self.prove(name, (0, 1, 0, 0), "pushConst_spec _")
            v = self.val(value)
            self.prove_foot(name, [], [v], [], f"pushConst_foot _ {v_lean(v)} {lit_proof(v)}")
            return name
        if w.kind == 4:
            code = self.does_code(w)
            self.deep = code in self.loopy
            insns = self.threads.get(code, [])
            if self.does_owner in FIXED_BODY and len(w.cells) > 1 and insns[:1] == [("call", "Prim.fetch")]:
                # `user` and `field`: the offset its body holds, as a literal
                loops = any(op[0] in ("qdo", "loop", "ploop") or (op[0] in ("branch", "zbranch") and op[1] <= n)
                            for n, op in enumerate(insns))
                return self.emit_thread(w.id, f"made by {self.does_owner}", loops, [("lit", w.cells[1])] + insns[1:],
                                        offset=w.cells[1])
            name = self.emit(w.id, "DOES> child", f"doesChild {self.cell(w.xt + 8)} {code}")
            self.children[name] = (w.xt + 8, code)
            if code in self.specs:                  # push the body, then run the code
                k, j, rk, rj, proof = self.specs[code]
                if k:
                    self.prove(name, (k - 1, j, rk, rj), f"doesChild_spec _ {proof}")
                else:
                    self.prove(name, (0, j + 1, rk, rj), f"doesChild_spec _ (spec_frame {proof} 1)")
            if code in self.foots and self.specs[code][0]:
                k, rk = self.specs[code][0] - 1, self.specs[code][2]
                regs, dout, rout, proof = self.foots[code]
                bv = self.val(w.xt + 8)
                DS, RS = [bv] + [A(i) for i in range(k)], [R(i) for i in range(rk)]
                self.prove_foot(name, [r_subst(r, DS, RS) for r in regs], [v_subst(v, DS, RS) for v in dout],
                                [v_subst(v, DS, RS) for v in rout],
                                f"doesChild_foot _ {v_lean(bv)} {lit_proof(bv)} {proof}\n"
                                f"    (by decide) (by decide) (by decide)")
            elif code in self.specs:
                self.no_foot[name] = "its DOES> code has no footprint, or takes no input"
            return name
        return self.emit_thread(w.id, "colon", *self.thread(w.cells, w.xt + 8, w.id))

    def does_code(self, child):
        """The DOES> code a child runs: the thread after "mov x9, x30; bl dodoes"."""
        target = child.cells[0] if child.cells else 0
        for p in self.colon:
            base = p.xt + 8
            if base <= target < base + 8 * len(p.cells):
                j = (target - base) // 8
                does = self.by_xt.get(p.cells[j - 1]) if j else None
                if not does or does.name != "(does>)":
                    break
                self.does_owner = p.name
                key = ("does", p.xt)
                if key not in self.memo:
                    try:
                        loops, insns = self.thread(p.cells[j + 1:], target + 8, f"does:{p.id}")
                        self.memo[key] = self.emit_thread(f"does:{p.id}", "DOES> code", loops, insns)
                    except Blocked as e:
                        self.memo[key] = e
                if isinstance(self.memo[key], Blocked):
                    raise self.memo[key]
                return self.memo[key]
        raise Blocked("DOES> code not in a colon word")

    def thread(self, cells, base, label):
        """(has loops, instructions): ("call", Lean ref), ("lit", n),
        (branch kind, target instruction), ("exit",)."""
        ops = decode(cells, base, label, self.by_xt)
        index = {at: n for n, (at, _) in enumerate(ops) if at is not None}
        index[len(cells)] = len(ops)
        loops, deep, insns = False, False, []
        for n, (at, op) in enumerate(ops):
            if op[0] in ("exit", "lit"):
                insns.append(op)
            elif op[0] == "call":
                callee = self.ref(op[1])
                deep |= callee in self.loopy
                insns.append(("call", callee))
            else:
                if op[1] not in index:
                    raise Blocked(f"branch into an operand in {label}")
                t = index[op[1]]
                loops |= t <= n or op[0] in ("qdo", "loop", "ploop")
                insns.append((op[0], t))
        self.loops += loops
        self.deep = loops or deep
        return loops, insns

    def emit_thread(self, ident, what, loops, insns, offset=None):
        """A thread's code and word, and its Spec if its depths check out."""
        name = lean_name(ident)
        self.threads[name] = insns
        if offset is not None:
            self.defs.append(f"abbrev {name}.off : Cell := {offset}\n")
        parts = []
        for idx, op in enumerate(insns):
            if op[0] == "exit":
                parts.append(".exit")
            elif op[0] == "lit":
                parts.append(f".lit {name}.off" if idx == 0 and offset is not None else f".lit {self.cell(op[1])}")
            elif op[0] == "call":
                parts.append(f".call {op[1]}")
            else:
                parts.append(f".{op[0]} {op[1]}")
        self.defs.append(f"@[forth] noncomputable def {name}.code : List Ins := [{', '.join(parts)}]\n")
        runner = "loopThread" if loops else "thread"
        attr = "" if loops else "@[forth] "
        self.defs.append(f"/-- {what} -/\n{attr}noncomputable def {name} : Sem := {runner} {name}.code\n")
        if self.deep:                               # runs a loop, here or in a callee
            self.loopy.add(name)
        self.deep = False
        sg = self.segs(insns)
        needs = set()
        for pc, op in enumerate(insns):
            if op[0] == "call" and not in_seg(sg, pc):
                needs |= self.needs.get(op[1], set())
        for g, n, _ in sg.values():
            needs |= {(n, g)} | self.needs.get(g, set())
        self.needs[name] = needs
        if name in VECTORED:                        # runs what its vector holds: trusted
            k, j = VECTORED[name]
            self.needs[name] = needs | {("vec", name, k, j)}
            self.prove(name, (k, j, 0, 0), "Vectored.spec")
            self.prove_foot(name, [ALL], [ANY] * j, [], "Vectored.foot")
            return name
        found = self.infer(insns)
        if isinstance(found, str):
            self.no_spec[name] = found
        else:
            k, j, certs = found
            qd = qdups(insns)
            zq = zequals(qd)
            th = self.throws(insns)
            calls = "True.intro"
            for pc in reversed(range(len(insns))):
                op = insns[pc]
                if pc in sg:
                    g, _, P = sg[pc]
                    proof = f"(locked_seg_spec Runs.runs {self.specs[g][4]} {self.specs[P][4]})"
                elif in_seg(sg, pc):
                    proof = "True.intro"
                else:
                    proof = (f"{QDUP}.qdup" if pc in qd else "Prim.zequal_zeq" if pc in zq
                             else "rfl" if pc in th
                             else self.specs[op[1]][4] if op[0] == "call" else "True.intro")
                calls = f"And.intro {proof} ({calls})"
            self.thms.append(f"noncomputable def {name}.cert : List Cert := [{', '.join(certs)}]\n")
            self.prove(name, (k, j, 0, 0),
                       f"{runner}_spec (code := {name}.code) (cert := {name}.cert)\n"
                       f"    (by decide)\n    ({calls})")
            store = self.masked_store(insns)
            if store:
                self.prove_foot(name, [store], [], [],
                                f"masked_cstore_foot (code := {name}.code) rfl rfl (by decide)")
                return name
            found = self.infer_foot(name, insns)
            if isinstance(found, str):
                self.no_foot[name] = found
            else:
                regs, dout, certs, proofs = found
                hyps = "True.intro"
                for p in reversed(proofs):
                    hyps = f"And.intro {p} ({hyps})"
                self.fthms.append(f"noncomputable def {name}.fcert : List FCert := [{', '.join(certs)}]\n")
                self.prove_foot(name, regs, dout, [],
                                f"{runner}_foot (code := {name}.code) (cert := {name}.fcert)\n"
                                f"    (by decide)\n    ({hyps})")
        return name

    def prove_foot(self, name, regs, dout, rout, proof):
        """State and prove a word's Foot; later words' proofs use it."""
        k, j, rk, rj = self.specs[name][:4]
        self.foots[name] = (regs, dout, rout, f"{name}.foot")
        stated = rs_lean(regs)
        if name in NAMED_REGS:
            self.fthms.append(f"/-- {name}'s regions, by name for hand proofs. -/\n"
                              f"def {name}.regs : List Reg := {stated}\n")
            stated = f"{name}.regs"
        self.fthms.append(f"theorem {name}.foot{self.binders(name)} : Foot {name} {k} {j} {rk} {rj}\n"
                          f"    {stated} {vs_lean(dout)} {vs_lean(rout)} :=\n  {proof}\n")

    def infer_foot(self, name, insns):
        """The symbolic stacks before each instruction, from the word's inputs
        (`arg i`), joined where paths meet; the regions its calls write, in
        its own terms; and what it leaves. Or why not."""
        k, j = self.specs[name][:2]
        qd = qdups(insns)
        zq = zequals(qd)
        sg = self.segs(insns)
        th = self.throws(insns)
        for pc, op in enumerate(insns):
            if op[0] == "call" and op[1] not in self.foots and pc not in qd and not in_seg(sg, pc):
                return "calls a word with no footprint"
        seg = {}                                        # pc -> the step's (k, j, regions, outputs, proof)
        for pc, (g, _, P) in sg.items():
            pd = self.foots[P][1]
            if g not in self.foots or len(pd) != 1 or pd[0][0] != "word":
                return "runs a word with no footprint under LOCKED"
            gregs, gdout, _, gproof = self.foots[g]
            seg[pc] = (self.specs[g][0], self.specs[g][1], gregs + [(pd[0], ("num", 16))], gdout,
                       f"(locked_seg_foot Runs.runs {gproof} {self.foots[P][3]} (fun _ => rfl))")
        state, work, exits = {0: ([A(i) for i in range(k)], [])}, [0], []
        while work:
            pc = work.pop()
            ds, rs = state[pc]
            op = insns[pc]
            if op[0] == "exit":
                exits.append(ds)
                continue
            if pc in seg:                               # ['] word sem locked: as word, and the semaphore
                ck, _, _, cdout, _ = seg[pc]
                succ = [(pc + 3, [v_subst(v, ds[:ck], []) for v in cdout] + ds[ck:], rs)]
            elif pc in qd:                              # ?dup [0=] 0branch: zero one down, else as it was
                if qd[pc] == 1:
                    succ = [(insns[pc + 1][1], ds[1:], rs), (pc + 2, ds, rs)]
                else:
                    succ = [(pc + 3, ds[1:], rs), (insns[pc + 2][1], ds, rs)]
            elif picks(op, ds):                         # n pick: the value n items down
                n = ds[0][1]
                succ = [(pc + 1, [ds[1 + n] if 1 + n < len(ds) else ANY] + ds[1:], rs)]
            elif op[0] == "call":
                ck, cj, crk, crj = self.specs[op[1]][:4]
                _, dout, rout, _ = self.foot_at(op, ds)
                DS, RS = ds[:ck], rs[:crk]
                succ = [(pc + 1, [v_subst(v, DS, RS) for v in dout] + ds[ck:],
                         [v_subst(v, DS, RS) for v in rout] + rs[crk:])]
            elif op[0] == "lit" and pc in th:        # n throw: never returns
                succ = []
            elif op[0] == "lit":
                succ = [(pc + 1, [self.val(op[1])] + ds, rs)]
            elif op[0] == "branch":
                succ = [(op[1], ds, rs)]
            elif op[0] == "zbranch":
                succ = [(op[1], ds[1:], rs), (pc + 1, ds[1:], rs)]
            elif op[0] == "qdo":
                succ = [(op[1], ds[2:], rs), (pc + 1, ds[2:], ds[:2] + rs)]
            elif op[0] == "loop":
                succ = [(op[1], ds, [ANY] + rs[1:]), (pc + 1, ds, rs[2:])]
            else:                                   # ploop
                succ = [(op[1], ds[1:], [ANY] + rs[1:]), (pc + 1, ds[1:], rs[2:])]
            for t, nds, nrs in succ:
                old = state.get(t)
                new = (nds, nrs) if old is None else (v_join(old[0], nds), v_join(old[1], nrs))
                if new != old:
                    state[t] = new
                    work.append(t)
        dout = exits[0] if exits else [ANY] * j          # never returns: anything
        for ds in exits[1:]:
            dout = v_join(dout, ds)
        regs, certs, proofs = [], [], []
        for pc, op in enumerate(insns):             # a dead call still names its callee's Foot
            live = pc in state
            ds, rs = state.get(pc, ([], []))
            ck = cj = crk = crj = 0
            cregs, cdout, crout, lv = [], [], [], ANY
            if pc in seg:
                ck, cj, cregs, cdout, proof = seg[pc]
                if live:
                    regs += [r_subst(r, ds[:ck], []) for r in cregs]
                proofs.append(proof)
            elif in_seg(sg, pc):
                proofs.append("True.intro")
            elif pc in qd:
                proofs.append(f"{QDUP}.qdup")
            elif pc in zq:
                proofs.append("Prim.zequal_zeq")
            elif live and picks(op, ds):
                proofs.append("rfl")
            elif op[0] == "call":
                ck, cj, crk, crj = self.specs[op[1]][:4]
                cregs, cdout, crout, proof = self.foot_at(op, ds)
                if live:
                    regs += [r_subst(r, ds[:ck], rs[:crk]) for r in cregs]
                proofs.append(proof)
            elif op[0] == "lit" and pc in th:
                proofs.append("rfl")
            elif op[0] == "lit":
                lv = self.val(op[1])
                proofs.append(lit_proof(lv))
            else:
                proofs.append("True.intro")
            certs.append(f"⟨{self.bool(live)}, {vs_lean(ds)}, {vs_lean(rs)}, {ck}, {cj}, {crk}, {crj}, "
                         f"{rs_lean(cregs)}, {vs_lean(cdout)}, {vs_lean(crout)}, {v_lean(lv)}, {self.bool(pc in qd)}, {self.bool(pc in zq)}, "
                         f"{self.bool(pc in seg or in_seg(sg, pc))}, {self.bool(live and picks(op, ds))}, "
                         f"{self.bool(pc in th)}⟩")
        regs = [ALL] if any(ANY in r for r in regs) else list(dict.fromkeys(regs))
        return regs, dout, certs, proofs

    def masked_store(self, insns):
        """`( c offset -- )  mask and buf + c!`, buf a constant in reserved
        memory: the region the mask bounds (`masked_cstore_foot`), or None."""
        if len(insns) != 6 or insns[0][0] != "lit" or insns[5][0] != "exit":
            return None
        mask, buf = self.val(insns[0][1]), insns[2]
        if (insns[1] != ("call", "Prim.and") or insns[3] != ("call", "Prim.plus")
                or insns[4] != ("call", "Prim.cstore") or buf[0] != "call" or buf[1] not in self.consts):
            return None
        bv = self.foots[buf[1]][1]
        if mask[0] != "num" or mask[1] + 1 >= M64 or len(bv) != 1 or bv[0][0] != "top":
            return None
        return (bv[0], ("num", mask[1] + 1))

    def throws(self, insns):
        """`n throw` with n a number other than 0: the literal's pc. THROW of
        it always fails, so the path ends there (`Cert.th`)."""
        return {pc for pc, op in enumerate(insns[:-1])
                if op[0] == "lit" and insns[pc + 1] == ("call", "throwM")
                and self.val(op[1])[0] == "num" and self.val(op[1])[1] != 0}

    def segs(self, insns):
        """`['] word sem locked`, which certificates take as one step (`seg3`):
        the literal's pc -> (word's ref, word's name, sem's ref). The sem word
        pushes a constant, and nothing else jumps into the step."""
        targets = {op[1] for op in insns if op[0] in ("branch", "zbranch", "qdo", "loop", "ploop")}
        found = {}
        for pc, op in enumerate(insns[:-2]):
            if op[0] != "lit" or insns[pc + 1][0] != "call" or insns[pc + 2] != ("call", LOCKED):
                continue
            if pc + 1 in targets or pc + 2 in targets:
                continue
            v, g, P = self.val(op[1]), self.memo.get(op[1]), insns[pc + 1][1]
            if v[0] == "word" and v[2] == 0 and isinstance(g, str) and P in self.consts:
                found[pc] = (g, v[1], P)
        return found

    def foot_at(self, op, ds):
        """A call's callee summary, given the stack before it: a system call
        whose number shows it writes no memory gets the precise one."""
        if op == ("call", "Prim.syscall") and ds and ds[0][0] == "num" and ds[0][1] in QUIET_SYSCALLS:
            return [], [ANY], [], "Prim.syscall_quiet_foot"
        return self.foots[op[1]]

    def binders(self, name):
        """The `Runs` and `Vectored` facts a word's theorems rest on, as
        instance arguments."""
        out = []
        for t in sorted(self.needs.get(name, ()), key=str):
            out.append(f" [Vectored {t[1]} {t[2]} {t[3]}]" if t[0] == "vec" else f" [Runs {lean_str(t[0])} {t[1]}]")
        return "".join(out)

    def emit(self, ident, what, body):
        self.defs.append(f"/-- {what} -/\n@[forth] noncomputable def {lean_name(ident)} : Sem := {body}\n")
        if self.deep:
            self.loopy.add(lean_name(ident))
        self.deep = False
        return lean_name(ident)

    def prove(self, name, effect, proof):
        """State and prove a word's Spec; later words' proofs use it."""
        k, j, rk, rj = effect
        self.specs[name] = (k, j, rk, rj, f"{name}.spec")
        self.thms.append(f"theorem {name}.spec{self.binders(name)} : Spec {name} {k} {j} {rk} {rj} :=\n  {proof}\n")

    def infer(self, insns):
        """The depths of both stacks before each instruction, relative to the
        word's floor: (inputs, outputs, certificate entries), or why not."""
        state, work, low, exits = {0: (0, 0)}, [0], 0, set()
        qd = qdups(insns)
        zq = zequals(qd)
        sg = self.segs(insns)
        th = self.throws(insns)
        while work:
            pc = work.pop()
            d, r = state[pc]
            op = insns[pc]
            if op[0] == "exit":
                exits.add((d, r))
                continue
            if pc in sg:                            # ['] word sem locked: word's effect
                g = sg[pc][0]
                if g not in self.specs or self.specs[g][2:4] != (0, 0):
                    return "runs a word with no Spec under LOCKED"
                k, j = self.specs[g][:2]
                low = min(low, d - k)
                succ = [(pc + 3, d - k + j, r)]
            elif pc in qd:                          # ?dup [0=] 0branch: zero one down, else as it was
                low = min(low, d - 1)
                if qd[pc] == 1:
                    succ = [(insns[pc + 1][1], d - 1, r), (pc + 2, d, r)]
                else:
                    succ = [(pc + 3, d - 1, r), (insns[pc + 2][1], d, r)]
            elif op[0] == "call":
                if op[1] not in self.specs:
                    return "calls a word with no Spec"
                k, j, rk, rj, _ = self.specs[op[1]]
                if r < rk:
                    return "takes return-stack items it did not push"
                low = min(low, d - k)
                succ = [(pc + 1, d - k + j, r - rk + rj)]
            elif op[0] == "lit" and pc in th:        # n throw: never returns
                succ = []
            elif op[0] == "lit":
                succ = [(pc + 1, d + 1, r)]
            elif op[0] == "branch":
                succ = [(op[1], d, r)]
            elif op[0] == "zbranch":
                low = min(low, d - 1)
                succ = [(op[1], d - 1, r), (pc + 1, d - 1, r)]
            elif op[0] == "qdo":
                low = min(low, d - 2)
                succ = [(op[1], d - 2, r), (pc + 1, d - 2, r + 2)]
            elif op[0] == "loop":
                if r < 2:
                    return "LOOP without its parameters"
                succ = [(op[1], d, r), (pc + 1, d, r - 2)]
            else:                                   # ploop
                if r < 2:
                    return "+LOOP without its parameters"
                low = min(low, d - 1)
                succ = [(op[1], d - 1, r), (pc + 1, d - 1, r - 2)]
            for t, nd, nr in succ:
                if t >= len(insns):
                    return "runs off its end"
                if t not in state:
                    state[t] = (nd, nr)
                    work.append(t)
                elif state[t] != (nd, nr):
                    return "paths meet with different depths"
        if not exits:                               # it never returns: any effect holds
            exits = {(low, 0)}
        if len(exits) != 1:
            return "exits with different depths"
        dx, rx = exits.pop()
        if rx:
            return "leaves items on the return stack"
        certs = []
        for pc, op in enumerate(insns):
            if pc not in state:                     # a dead call still names its callee's effect
                dk, dj, drk, drj = (self.specs[op[1]][:4] if op[0] == "call" and op[1] in self.specs
                                    and pc not in qd and pc not in zq and not in_seg(sg, pc) else (0, 0, 0, 0))
                certs.append(f"⟨Bool.false, 0, 0, {dk}, {dj}, {drk}, {drj}, {self.bool(pc in qd)}, {self.bool(pc in zq)}, "
                             f"{self.bool(in_seg(sg, pc))}, {self.bool(pc in th)}⟩")
                continue
            d, r = state[pc]
            if pc in qd:
                certs.append(f"⟨Bool.true, {d - low}, {r}, 0, 0, 0, 0, Bool.true, Bool.false, Bool.false, Bool.false⟩")
                continue
            if pc in sg:
                k, j = self.specs[sg[pc][0]][:2]
                certs.append(f"⟨Bool.true, {d - low}, {r}, {k}, {j}, 0, 0, Bool.false, Bool.false, Bool.true, Bool.false⟩")
                continue
            k, j, rk, rj = self.specs[op[1]][:4] if op[0] == "call" else (0, 0, 0, 0)
            certs.append(f"⟨Bool.true, {d - low}, {r}, {k}, {j}, {rk}, {rj}, Bool.false, Bool.false, Bool.false, "
                         f"{self.bool(pc in th)}⟩")
        return -low, dx - low, certs

    # ---- Counted words (proofs/OS4/Yield.lean): steps between pauses

    def tref(self, ref):
        """The counted version of a word: (Lean term, (n, m, p, proof of its Cost))."""
        if ref in self.tmemo:
            if isinstance(self.tmemo[ref], Blocked):
                raise self.tmemo[ref]
            return self.tmemo[ref]
        if ref in self.topen:
            raise Blocked("recursion")
        self.topen.add(ref)
        try:
            self.tmemo[ref] = self.tdefine(ref)
        except Blocked as e:
            self.tmemo[ref] = e
            raise
        finally:
            self.topen.discard(ref)
        return self.tmemo[ref]

    def tdefine(self, ref):
        if ref in self.uncounted:                   # a loop without a pause: not counted
            self.uncounted_used.add(ref)
            return f"(liftT {ref})", (0, 0, False, f"(liftT_cost {ref})")
        if ref == "Prim.pause":
            return "pauseT", (0, 0, True, "pauseT_cost")
        if ref in ("catchM", "executeM"):
            raise Blocked(f"{ref[:-1].upper()} of an xt not known here")
        if ref in self.children:
            body, code = self.children[ref]
            t, (n, m, p, proof) = self.tref(code)
            body = self.cell(body)
            return f"(doesChildT {body} {t})", (n, m, p, f"(doesChildT_cost {body} {proof})")
        if ref in self.threads:
            return self.tthread(ref)
        return f"(liftT {ref})", (0, 0, False, f"(liftT_cost {ref})")

    def tcall(self, insns, pc, owner, given):
        """A call's counted callee. `lit xt catch` and `lit xt execute` call xt;
        in a word specialised on its xt argument (given), a CATCH or EXECUTE of
        an xt from the stack calls that; a call that passes a literal xt to a
        word that runs it calls the word specialised on it."""
        ref, prev = insns[pc][1], insns[pc - 1] if pc else None
        if ref in ("catchM", "executeM"):
            if prev and prev[0] == "lit" and isinstance(self.memo.get(prev[1]), str):
                t, (n, m, p, proof) = self.tref(self.memo[prev[1]])
            elif given:
                t, (n, m, p, proof) = given
            elif owner in self.vectors and ref == "executeM":
                return self.execute_of(self.vectors[owner])
            else:
                raise Blocked(f"{owner} runs an xt from its stack")
            if ref == "catchM":
                return f"(catchT {t})", (n, m, False, f"(catchT_cost {proof})")
            return f"(executeT {t})", (n, m, p, f"(executeT_cost {proof})")
        if ref in self.threads and ref not in self.vectors and self.runs_xt(self.threads[ref]):
            xt, depth = self.passed_xt(insns, pc)
            if xt is None or not self.xt_on_top(self.threads[ref], depth):
                raise Blocked(f"{owner} calls {ref}, which runs an xt, with one not known here")
            key = (ref, xt)
            if key not in self.tmemo:
                self.tmemo[key] = self.tthread(ref, f"{ref}.«with {xt.strip('«»')}»", self.tref(xt))
            return self.tmemo[key]
        return self.tref(ref)

    def execute_of(self, refs):
        """EXECUTE of an xt from a table that holds only these words: the
        worst of their Costs."""
        found = [self.tref(r) for r in refs]
        N = max((c[0] for _, c in found), default=0)
        M = max((c[1] for _, c in found), default=0)
        P = bool(found) and all(c[2] for _, c in found)
        proof = "True.intro"
        for _, (n, m, p, pr) in reversed(found):
            proof = f"And.intro (Cost.weaken {pr} (by decide) (by decide) (by decide)) ({proof})"
        terms = ", ".join(t for t, _ in found)
        return f"(executeOf [{terms}])", (N, M, P, f"(executeOf_cost (n := {N}) (m := {M}) (p := {self.bool(P)}) ({proof}))")

    @staticmethod
    def runs_xt(insns):
        """Whether a thread runs, with CATCH or EXECUTE, an xt it did not push."""
        return any(op[0] == "call" and op[1] in ("catchM", "executeM")
                   and not (pc and insns[pc - 1][0] == "lit") for pc, op in enumerate(insns))

    def passed_xt(self, insns, pc):
        """(xt, items above it) if the code before a call pushed a literal xt
        and then only pushed items: `['] word sem locked`."""
        depth, q = 0, pc - 1
        while q >= 0:
            op = insns[q]
            if op[0] == "lit" and isinstance(self.memo.get(op[1]), str) and self.memo[op[1]] in self.threads:
                return self.memo[op[1]], depth
            if op[0] == "lit" or (op[0] == "call" and self.specs.get(op[1], (None,))[:4] == (0, 1, 0, 0)):
                depth, q = depth + 1, q - 1
                continue
            break
        return None, 0

    def xt_on_top(self, insns, depth):
        """Whether the one CATCH or EXECUTE in a straight run of code takes the
        item that was `depth` items down at entry: a symbolic run over stack
        primitives and callees' proven effects."""
        ds, rs = ["xt"] + ["?"] * depth, []         # top last: the xt, then the items above it
        def pop(stack):
            return stack.pop() if stack else "?"
        for pc, op in enumerate(insns):
            if op[0] == "lit":
                ds.append("?")
            elif op[0] != "call":
                return False
            elif op[1] in ("catchM", "executeM"):
                return pop(ds) == "xt" and not self.runs_xt(insns[pc + 1:])
            elif op[1] == "Prim.dup":
                x = pop(ds); ds += [x, x]
            elif op[1] == "Prim.drop":
                pop(ds)
            elif op[1] == "Prim.swap":
                b, a = pop(ds), pop(ds); ds += [b, a]
            elif op[1] == "Prim.over":
                b, a = pop(ds), pop(ds); ds += [a, b, a]
            elif op[1] == "Prim.tor":
                rs.append(pop(ds))
            elif op[1] == "Prim.rfrom":
                ds.append(pop(rs))
            elif op[1] in self.specs:
                k, j, rk, rj = self.specs[op[1]][:4]
                gone = [pop(ds) for _ in range(k)] + [pop(rs) for _ in range(rk)]
                if "xt" in gone:
                    return False
                ds += ["?"] * j
                rs += ["?"] * rj
            else:
                return False
        return False

    def tthread(self, ref, name=None, given=None):
        """A colon word counted, its certificate, and its Cost theorem; name and
        given for a word specialised on the xt it runs."""
        insns = self.threads[ref]
        ref = name or ref
        calls = {pc: self.tcall(insns, pc, ref, given) for pc, op in enumerate(insns) if op[0] == "call"}
        # Before each instruction: at most x steps since entry, y since a pause,
        # and whether a pause surely happened. Paths join by the worst of each.
        state, rounds, work = {0: (0, 0, False)}, Counter(), [0]
        while work:
            pc = work.pop()
            x, y, paused = state[pc]
            op = insns[pc]
            after = (x + 1, y + 1, paused)
            if op[0] == "exit":
                continue
            if op[0] == "call":
                n, m, p, _ = calls[pc][1]
                after = (m, m, True) if p else (max(x + 1 + n, m), max(y + 1 + n, m), paused)
                succ = [pc + 1]
            elif op[0] == "lit":
                succ = [pc + 1]
            elif op[0] == "branch":
                succ = [op[1]]
            else:
                succ = [op[1], pc + 1]
            for t in succ:
                if t >= len(insns):
                    raise Blocked("runs off its end")
                old = state.get(t)
                new = after if old is None else (max(old[0], after[0]), max(old[1], after[1]), old[2] and after[2])
                if new != old:
                    rounds[t] += 1
                    if rounds[t] > 32 and (name or not self.collect):
                        raise Blocked(f"{ref} has a loop without a pause")
                    if rounds[t] > 32:                # report it, and go on as if uncounted
                        self.unlisted.add(ref)
                        return f"(liftT {ref})", (0, 0, False, f"(liftT_cost {ref})")
                    state[t] = new
                    work.append(t)
        N, M, P, certs, proofs = 0, 0, True, [], []
        for pc, op in enumerate(insns):
            if pc not in state:
                certs.append("⟨Bool.false, 0, 0, Bool.false, 0, 0, Bool.false⟩")
                continue
            x, y, paused = state[pc]
            n, m, p = 0, 0, False
            N, M = max(N, x + 1), max(M, y + 1)
            if op[0] == "call":
                n, m, p, proof = calls[pc][1]
                N, M = max(N, x + 1 + n, m), max(M, y + 1 + n, m)
                proofs.append(proof)
            if op[0] == "exit":
                P = P and paused
            certs.append(f"⟨Bool.true, {x}, {y}, {self.bool(paused)}, {n}, {m}, {self.bool(p)}⟩")
        parts = []
        for pc, op in enumerate(insns):
            if op[0] == "exit":
                parts.append(".exit")
            elif op[0] == "lit":
                parts.append(f".lit {self.cell(op[1])}")
            elif op[0] == "call":
                parts.append(f".call {calls[pc][0]}")
            else:
                parts.append(f".{op[0]} {op[1]}")
        hyps = "True.intro"
        for pc in reversed(range(len(insns))):
            hyps = f"And.intro {calls[pc][1][3] if pc in calls else 'True.intro'} ({hyps})"
        self.tdefs.append(
            f"noncomputable def {ref}.tcode : List InsT := [{', '.join(parts)}]\n"
            f"noncomputable def {ref}.t : SemT := threadT {ref}.tcode\n"
            f"noncomputable def {ref}.tcert : List CertT := [{', '.join(certs)}]\n"
            f"theorem {ref}.cost : Cost {ref}.t {N} {M} {self.bool(P)} :=\n"
            f"  threadT_cost (code := {ref}.tcode) (cert := {ref}.tcert) (by decide)\n    ({hyps})\n")
        return f"{ref}.t", (N, M, P, f"{ref}.cost")

    @staticmethod
    def bool(b):
        return "Bool.true" if b else "Bool.false"


def insns_owner(gen, insns):
    return next((r for r, i in gen.threads.items() if i is insns), "a word")


def yields(gen, config, out_path, report_path):
    """Counted words for the roots in config, and a theorem each that the
    watchdog never stops it; fails on a loop without a pause not listed."""
    roots, problems = [], []
    for line in open(config):
        f = line.split("\\")[0].split()
        if f[:1] == ["root"]:
            roots += f[1:]
        elif f[:1] == ["uncounted"]:
            gen.uncounted |= {lean_name(i) for i in f[1:]}
        elif f[:1] == ["vector"]:
            gen.vectors[lean_name(f[1])] = [lean_name(i) for i in f[2:]]
    by_id = {w.id: w for w in gen.words}
    for ref, refs in gen.vectors.items():
        for r in [ref] + refs:
            if r not in gen.threads and r not in gen.memo.values():
                problems.append(f"{r}: named in {config} but not modelled")
    report = []
    for root in roots:
        ref = gen.memo.get(by_id[root].xt) if root in by_id else None
        if not isinstance(ref, str):
            problems.append(f"{root}: not modelled")
            continue
        try:
            _, (n, m, p, proof) = gen.tref(ref)
        except Blocked as e:
            problems.append(f"{root}: {e}")
            continue
        gen.tdefs.append(f"/-- `{root}` is never stopped by the watchdog if the allowance is at least {max(n, m)}\n"
                     f"steps: at most {n} before it first pauses, {m} between pauses. -/\n"
                     f"theorem {ref}.yields : {n} ≤ allowance → {m} ≤ allowance → ∀ s, {ref}.t s allowance ≠ .watchdog :=\n"
                     f"  Cost.never_stopped {proof}\n")
        report.append(f"{root}: at most {n} steps before its first pause, {m} between pauses")
    for ref in sorted(gen.unlisted):
        problems.append(f"{ref}: a loop without a pause: make it pause, or list it as uncounted")
    for ref in sorted(gen.uncounted - gen.uncounted_used) if not problems else []:
        problems.append(f"{ref}: listed as uncounted but not reached, or not modelled")
    report += [f"not counted: {r}" for r in sorted(gen.uncounted_used)]
    count = sum(".tcode :" in t for t in gen.tdefs)
    write_modules(out_path, gen.tdefs, gen,
                  "each word the system tasks run, counted (OS4.Yield),\n-- with its Cost; then each root's theorem",
                  ["OS4.Yield"], lambda m: [f"OS4.Words.{m}"],
                  lambda m, has: [f"OS4.Words.{m}"] + ([f"OS4.Costs.{m}"] if has else []),
                  ["set_option maxRecDepth 16384             -- `decide` over the longest threads' certificates"])
    open(report_path, "w", newline="\n").write("".join(r + "\n" for r in report + problems))
    print(f"{out_path}: {count} words counted")
    for r in report + problems:
        print(f"  {r}")
    if problems:
        sys.exit(f"{config}: {len(problems)} problems")


COLON =re.compile(r"(?:^|\s):\s+(\S+)(?:\s+\(\s([^)]*)\))?")
COMMENT = re.compile(r"(?:^|\s)\\(?:\s.*)?$|(?:^|\s)\(\s[^)]*\)")
NAME = re.compile(r"«[^»]*»(?:\.«[^»]*»)*")         # a Lean name, «locked».«with x» whole
DEFINES = re.compile(r"(?:def|abbrev|theorem) («[^»]*»(?:\.«[^»]*»)*)")


def module_name(path):
    """forth/net/tcp.fs is NetTcp, hal/linux-blk.fs HalLinuxBlk."""
    stem = path.removeprefix("forth/").rsplit(".", 1)[0]
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[/_-]", stem) if p)


def assign_files(gen, kernel):
    """Which module each word's Lean goes in: one for the kernel's words, then
    one per boot file in loading order (DECISIONS.md #110), so a change to a
    file re-checks only what depends on it. A word belongs to the first file,
    from the previous word's on, whose code names it (a word named nowhere
    stays with the previous one). Any such choice is sound: callees are older."""
    files = boot_files(kernel) + ["tools/dump-words.fs"]
    names = []
    for path in files:
        seen = set()
        for line in open(path):
            seen.update(COMMENT.sub(" ", line).split())
        names.append(seen)
    gen.files = ["the kernel"] + files
    gen.modules = ["Kernel"] + [module_name(f) for f in files]
    gen.owners, at = {}, 0
    for w in gen.words:
        if w.wordlist:                              # with the file that makes its wordlist
            gen.owners[lean_name(w.id)] = gen.owners[lean_name(w.wordlist)]
            continue
        if w.kind == 1 and not at:                  # the kernel defines no colon words
            at = 1
        if at:
            at = next((n for n in range(at, len(gen.modules)) if w.name in names[n - 1]), at)
        gen.owners[lean_name(w.id)] = at
        gen.owners[lean_name(f"does:{w.id}")] = at


def runners_after_core(m):
    """A module's own imports, for Specs and Foots: its words, and after
    core.fs's the `locked` lemmas (OS4.Runners), which rest on core.fs's."""
    return [f"OS4.Words.{m}"] + ([] if m == "Core" else ["OS4.Runners"])


def write_modules(path, chunks, gen, what, base, own, uses, opening=(), closing=()):
    """Each chunk of Lean goes in the module of the newest boot file it names,
    which imports only the modules it uses: own(module) for its own file's,
    uses(module, has one of this kind) for an older file's. The module at path
    imports them all."""
    homes, needs, placed = {}, {}, {}
    for text in chunks:
        refs = set()
        for name in NAME.findall(text):
            m = placed.get(name, gen.owners.get(name, gen.owners.get(name.split(".«")[0])))
            if m is not None:
                refs.add(m)
        home = max(refs, default=0)
        for name in DEFINES.findall(text):          # a specialised word lives here too
            placed[name] = home
            gen.owners.setdefault(name, home)
        homes.setdefault(home, []).append(text)
        needs.setdefault(home, set()).update(refs - {home})
    kind = path[:-len(".lean")]
    os.makedirs(kind, exist_ok=True)
    prefix = "OS4." + os.path.basename(kind)
    written = []
    for home, texts in sorted(homes.items()):
        m = gen.modules[home]
        if VIRT and not gen.files[home].startswith("hal/virtio"):
            continue
        if EC2 and not (gen.files[home].startswith("hal/") and
                        not gen.files[home].startswith("hal/linux-") and
                        not gen.files[home].startswith("hal/virtio")):
            continue
        written.append(home)
        imports = base + own(m) + [i for g in sorted(needs[home]) for i in uses(gen.modules[g], g in homes)]
        lines = [
            f"-- Generated by tools/forth2lean.py (make proofs-extract) from {gen.files[home]}:",
            f"-- {what}. Do not edit; change the Forth and regenerate.",
        ] + [f"import {i}" for i in dict.fromkeys(imports)] + [
            "",
            "namespace OS4.Words",
            "open OS4",
            *opening,
            "",
        ] + texts + [*closing, "end OS4.Words"]
        open(f"{kind}/{m}.lean", "w", newline="\n").write("\n".join(lines) + "\n")
    if VIRT or EC2:                                 # the bare-metal drivers' own root
        gen.virt_modules = getattr(gen, "virt_modules", []) + [f"{prefix}.{gen.modules[h]}" for h in written]
        return
    lines = [f"-- Generated by tools/forth2lean.py: {what}, from every boot file."]
    lines += [f"import {prefix}.{gen.modules[h]}" for h in sorted(homes)]
    open(path, "w", newline="\n").write("\n".join(lines) + "\n")


VIRT = False                    # generating the bare-metal build's drivers (--virt; V4)
EC2 = False                     # generating the EC2 build's drivers (--ec2; milestone 12)


def boot_files(kernel):
    """The boot files of the hosted, virt (--virt), or EC2 (--ec2) build,
    in the order kernel.s loads them."""
    defs = set()
    if not VIRT and not EC2:
        defs.add("HOSTED")
    if EC2:
        defs.add("EC2")
    files, stack = [], []
    for line in open(kernel):
        f = line.split()
        if f[:1] == [".ifdef"] and len(f) >= 2:
            stack.append(f[1] in defs)
        elif f[:1] == [".else"] and stack:
            stack[-1] = not stack[-1]
        elif f[:1] == [".endif"] and stack:
            stack.pop()
        elif f[:1] == ["bootfile"] and all(stack):
            files.append(f[1].strip('"'))
    return files


def stack_effect(comment):
    """(inputs, outputs) of a plain stack comment, or None if it is not one."""
    if comment is None:
        return None
    f = comment.split()
    if f.count("--") != 1 or any(t in ("|", "R:", "C:", "...") or '"' in t or "*" in t for t in f):
        return None
    k = f.index("--")
    return cells(f[:k]), cells(f[k + 1:])


DOUBLE = re.compile(r"^(u?d|xd)\d*'*$")


def cells(items):
    """Stack cells named in a comment: a double number (d, ud, xd) is two."""
    return sum(2 if DOUBLE.match(t) else 1 for t in items)


def comments(gen, kernel):
    """Check each plain stack comment against the word's proven Spec. A
    comment that agrees (perhaps naming items the word passes through) gets a
    theorem in its own words; one that disagrees is a finding."""
    source = {}                                     # name -> (where, comment), in loading order
    for path in boot_files(kernel):
        for n, line in enumerate(open(path), 1):
            if line.lstrip().startswith("\\"):
                continue
            for m in COLON.finditer(line):
                source.setdefault(m.group(1), []).append((f"{path}:{n}", m.group(2)))
    dumped = {}
    for w in gen.colon:
        dumped.setdefault(w.name, []).append(w)
    thms, findings, counts = [], [], Counter()
    for name, ws in dumped.items():
        defs = source.get(name, [])
        if len(defs) != len(ws):
            counts["source and dictionary disagree"] += len(ws)
            findings.append(f"{name}: compiled {len(ws)} times, but {len(defs)} colon definitions found "
                            f"in the boot files: its stack comments are not checked")
            continue
        for w, (where, comment) in zip(ws, defs):
            ref = gen.memo.get(w.xt)
            effect = stack_effect(comment)
            if ref is None or isinstance(ref, Blocked):
                continue
            if effect is None:
                counts["no plain stack comment"] += 1
                continue
            if ref not in gen.specs:
                counts["no Spec"] += 1
                if ref in gen.no_spec:
                    findings.append(f"{where}: {name} ( {comment.strip()} ): no fixed effect: {gen.no_spec[ref]}")
                continue
            k, j = gen.specs[ref][:2]
            ck, cj = effect
            if ck >= k and ck - k == cj - j:
                counts["agree"] += 1
                thms.append(f"/-- `{name}` ( {comment.strip()} ) -/\n"
                            f"theorem {lean_name(w.id)}.comment{gen.binders(ref)} : Spec {ref} {ck} {cj} 0 0 :=\n"
                            f"  spec_frame {ref}.spec {ck - k}\n")
            else:
                counts["disagree"] += 1
                findings.append(f"{where}: {name} ( {comment.strip()} ): proven ( {k} -- {j} )")
    return thms, findings, counts


def footprints(gen, path, report_path):
    """Each word's Foot theorem, and a report of what each word may write:
    in0 is its top input, user its task's user area, top the end of the
    dictionary's space."""
    write_modules(path, gen.fthms, gen,
                  "each word's footprint (OS4.Footprint): what it may write, proven\n"
                  "-- from a certificate and its callees' footprints",
                  ["OS4.FootPrims", "OS4.Idioms"], runners_after_core,
                  lambda m, has: [f"OS4.Foots.{m}" if has else f"OS4.Words.{m}"],
                  ["set_option maxRecDepth 16384             -- `decide` over the longest threads' certificates"])
    names = {"user": {off: name for name, (how, *rest) in gen.kernel.items() if how == "user" for off in rest},
             "body": {w.id for w in gen.words if w.kind in (3, 4)}}
    for w in gen.words:                             # those `user` made: their offset, from the body
        ref = gen.memo.get(w.xt)
        if w.kind == 4 and ref in gen.threads and gen.threads[ref][1:2] == [("call", "Prim.upfetch")]:
            names["user"].setdefault(w.cells[1], w.id)
    lines, counts = [], Counter()
    for w in gen.words:
        ref = gen.memo.get(w.xt)
        if not isinstance(ref, str) or w.kind == 0:
            continue
        if ref in gen.foots:
            regs = gen.foots[ref][0]
            counts["anywhere" if ALL in regs else "somewhere" if regs else "nothing"] += 1
            lines.append(f"{w.id}: writes {', '.join(r_text(r, names) for r in regs) or 'nothing'}")
        elif ref in gen.specs:
            counts["no footprint"] += 1
            lines.append(f"{w.id}: no footprint: {gen.no_foot.get(ref, 'unknown')}")
    open(report_path, "w", newline="\n").write("".join(l + "\n" for l in lines))
    print(f"{path}: {sum(t.startswith('theorem') for t in gen.fthms)} footprints proven; words with a Spec write:")
    for r, n in counts.most_common():
        print(f"  {n:4}  {r}")
    for why, n in Counter(gen.no_foot.values()).most_common():
        print(f"  no footprint: {n:4}  {why}")


def coverage(path, found):
    """The proofs' coverage, against the counts recorded in path: a drop fails
    the build (lower the record, with a decision in DECISIONS.md, if it is
    meant); a rise is reported, to be recorded."""
    recorded = {}
    for line in open(path, encoding="utf-8"):
        line = line.split("#")[0].strip()
        if line:
            name, n = line.rsplit(":", 1)
            recorded[name.strip()] = int(n)
    drops = [f"{k}: {found.get(k, 0)}, recorded {n}" for k, n in recorded.items() if found.get(k, 0) < n]
    rises = [f"{k}: {n}, recorded {recorded.get(k, 0)}" for k, n in found.items() if n > recorded.get(k, 0)]
    print(f"{path}: " + ", ".join(f"{k} {n}" for k, n in found.items()))
    for r in rises:
        print(f"  up: {r} (record it in {path})")
    if drops:
        sys.exit(f"{path}: coverage dropped: " + "; ".join(drops))


STACK_ROOM = 16                 # cells below a stack's limit (kernel.s STACK_MARGIN; tasks.fs)


def stack_runs(gen, report_path):
    """TD-13: the stacks are checked on entering a colon word, at every branch
    and loop step, and in PAUSE. Between checks, no path may push more than the
    STACK_ROOM cells left below the limit, on either stack. A word's growth
    since its last check carries into its caller; EXECUTE and CATCH of an xt
    not known here get the worst any word leaves. (d, r): cells pushed on the
    data and return stacks since the last check."""
    threads = gen.threads
    prim = [gen.specs[r][:4] for r in gen.specs if r.startswith("Prim.") and r not in ("catchM", "executeM")]
    pd = max(j - k for k, j, _, _ in prim)
    pr = max(rj - rk for _, _, rk, rj in prim)
    tails = {name: (-STACK_ROOM, -STACK_ROOM) for name in threads}
    unknown = set()

    def analyse(insns, worst):
        state, work = {0: (0, 1)}, [0]           # a colon word checks, then pushes its return address
        peak, tail = (0, 1), None

        def go(t, s):
            nonlocal peak
            peak = (max(peak[0], s[0]), max(peak[1], s[1]))
            old = state.get(t)
            new = s if old is None else (max(old[0], s[0]), max(old[1], s[1]))
            if new != old:
                state[t] = new
                work.append(t)
        while work:
            pc = work.pop()
            d, r = state[pc]
            op = insns[pc]
            if op[0] == "exit":
                e = (d, r - 1)
                tail = e if tail is None else (max(tail[0], e[0]), max(tail[1], e[1]))
            elif op[0] == "lit":
                go(pc + 1, (d + 1, r))
            elif op[0] == "branch":
                go(op[1], (0, 0))
            elif op[0] == "zbranch":
                go(op[1], (-1, 0))
                go(pc + 1, (-1, 0))
            elif op[0] == "loop":
                go(op[1], (0, 0))
                go(pc + 1, (0, -2))
            elif op[0] == "ploop":
                go(op[1], (-1, 0))
                go(pc + 1, (-1, -2))
            elif op[0] == "qdo":
                go(op[1], (d - 2, r))
                go(pc + 1, (d - 2, r + 2))
            elif op[1] in threads:                  # its entry checks
                go(pc + 1, tails[op[1]])
            elif op[1] == "Prim.pause":
                go(pc + 1, (0, 0))
            elif op[1] == "executeM":               # a colon word's tail, or a primitive's push
                go(pc + 1, (max(worst[0], d - 1 + pd), max(worst[1], r + pr)))
            elif op[1] == "catchM":                 # CATCH is a colon word: it checks, frames, executes
                go(pc + 1, (worst[0] + 1, worst[1]))
            elif op[1] in gen.specs:
                k, j, rk, rj = gen.specs[op[1]][:4]
                go(pc + 1, (d - k + j, r - rk + rj))
            else:
                unknown.add(op[1])
                go(pc + 1, (d + STACK_ROOM, r + STACK_ROOM))
        return peak, tail if tail is not None else (-STACK_ROOM, -STACK_ROOM)

    peaks = {}
    for _ in range(10):                             # to a fixed point: tails only grow
        worst = (max(max(t[0] for t in tails.values()), pd), max(max(t[1] for t in tails.values()), pr))
        new = {}
        for name, insns in threads.items():
            peaks[name], new[name] = analyse(insns, worst)
        if new == tails:
            break
        tails = new
    over = sorted((n for n, p in peaks.items() if max(p) > STACK_ROOM), key=lambda n: -max(peaks[n]))
    top = sorted(peaks, key=lambda n: -max(peaks[n]))[:10]
    unchecked = sorted(w.id for w in gen.colon if isinstance(gen.memo.get(w.xt), Blocked))
    with open(report_path, "w", newline="\n") as f:
        f.write(f"# TD-13: the most each thread pushes between stack checks (room: {STACK_ROOM} cells)\n")
        f.write(f"# {len(peaks)} threads checked; the deepest, as (data, return):\n")
        for n in top:
            f.write(f"{n}: {peaks[n]}\n")
        for n in over:
            f.write(f"OVER: {n}: {peaks[n]}\n")
        for u in sorted(unknown):
            f.write(f"UNKNOWN EFFECT: {u}\n")
        for u in unchecked:
            f.write(f"NOT CHECKED (not modelled): {u}\n")
    print(f"{report_path}: {len(peaks)} threads; deepest run {max(max(p) for p in peaks.values())} cells "
          f"of {STACK_ROOM}; {len(unchecked)} not modelled")
    if over or unknown:
        sys.exit(f"{report_path}: {len(over)} threads push past the stack's room, "
                 f"{len(unknown)} callees of unknown effect")


def main():
    global VIRT, EC2
    args = sys.argv[1:]
    VIRT = "--virt" in args
    EC2 = "--ec2" in args
    words_path, out_path = args[:2]
    check = []
    if "--require" in args:                         # a file of words the proofs use
        for line in open(args[args.index("--require") + 1]):
            check += line.split("\\")[0].split()
    gen = Generator(*load(words_path))
    reasons = Counter()
    for w in gen.words:
        try:
            gen.ref(w)
        except Blocked as e:
            if w.kind == 1:
                reasons[str(e)] += 1

    for wl in dict.fromkeys(w.wordlist for w in gen.words if w.wordlist):
        ws = [w for w in reversed(gen.words) if w.wordlist == wl]
        out = [w.id for w in ws if isinstance(gen.memo.get(w.xt), Blocked)]
        if out:                                     # a theorem about the list would miss them
            sys.exit(f"{wl}: not modelled: {' '.join(out)}")
        gen.defs.append(f"/-- The words in `{wl}`, newest first. -/\n"
                        f"noncomputable def {lean_name(wl)}.words : List Sem :=\n"
                        f"  [{', '.join(gen.memo[w.xt] for w in ws)}]\n")

    kernel = "arch/aarch64/kernel.s"
    assign_files(gen, kernel)
    write_modules(out_path, gen.defs, gen, "the words of the hosted build's dictionary",
                  ["OS4.Machine"], lambda m: [], lambda m, has: [f"OS4.Words.{m}"],
                  ["noncomputable section"], ["end"])

    done = sum(1 for w in gen.colon if not isinstance(gen.memo.get(w.xt), Blocked))
    print(f"{out_path}: {done} of {len(gen.colon)} colon words ({gen.loops} threads with loops)")
    print("left out, by what blocks them first:")
    for r, n in reasons.most_common(12):
        print(f"  {n:4}  {r}")
    if "--specs" in args:                           # stack-effect theorems
        path = args[args.index("--specs") + 1]
        report = args[args.index("--findings") + 1]
        thms, findings, counts = comments(gen, kernel)
        write_modules(path, gen.thms + thms, gen,
                      "each word's stack effect, proven from a certificate and its\n"
                      "-- callees' effects; then each agreeing stack comment",
                      ["OS4.PrimSpecs", "OS4.Idioms"], runners_after_core,
                      lambda m, has: [f"OS4.Specs.{m}" if has else f"OS4.Words.{m}"],
                      ["set_option maxRecDepth 16384             -- `decide` over the longest threads' certificates"])
        open(report, "w", newline="\n").write("".join(f + "\n" for f in findings))
        print(f"{path}: {sum(t.startswith("theorem") for t in gen.thms)} stack effects proven; stack comments:")
        for r, n in counts.most_common():
            print(f"  {n:4}  {r}")
        print(f"{report}: {len(findings)} findings")
        for why, n in Counter(gen.no_spec.values()).most_common():
            print(f"  no Spec: {n:4}  {why}")
    if "--foots" in args:                           # what each word may write
        i = args.index("--foots")
        footprints(gen, *args[i + 1:i + 3])
    if "--yields" in args:                          # steps between pauses
        i = args.index("--yields")
        yields(gen, *args[i + 1:i + 4])
    if "--runs" in args:                            # pushes between stack checks (TD-13)
        stack_runs(gen, args[args.index("--runs") + 1])
    if "--coverage" in args:                        # coverage only goes up
        found = {"modelled colon words": done,
                 "stack effects": sum(t.startswith("theorem") for t in gen.thms)}
        if "--specs" in args:
            found["agreeing stack comments"] = counts["agree"]
        if "--foots" in args:
            found["footprints"] = sum(t.startswith("theorem") for t in gen.fthms)
        if "--yields" in args:
            found["counted words"] = sum(".tcode :" in t for t in gen.tdefs)
        coverage(args[args.index("--coverage") + 1], found)
    if VIRT or EC2:                                 # the bare-metal drivers' own root
        flag = "--virt" if VIRT else "--ec2"
        root = args[args.index(flag) + 1]
        open(root, "w", newline="\n").write(
            f"-- Generated by tools/forth2lean.py {flag}: the bare-metal build's drivers.\n"
            + "".join(f"import {m}\n" for m in gen.virt_modules))
        print(f"{root}: {len(gen.virt_modules)} modules")
    by_id = {w.id: w for w in gen.words}
    missing =[c for c in check if c not in by_id or isinstance(gen.memo.get(by_id[c].xt), Blocked)]
    if missing:
        sys.exit(f"not modelled: {' '.join(missing)}")


if __name__ == "__main__":
    main()
