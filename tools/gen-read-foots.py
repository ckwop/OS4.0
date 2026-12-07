#!/usr/bin/env python3
"""Generate whole-dictionary read-set noninterference proofs (OS4.ReadFoots).

Scans the compiled Forth dictionary in proofs/OS4/Words/*.lean (in dependency
order), propagates zero-read/zero-write purity (`OS4.ReadFootprint.PureRead`)
bottom-up across all constants, user variables, DOES> children, and colon
definitions (both loop-free `thread` and looping `loopThread`), and emits:

  - proofs/OS4/ReadFoots.lean : machine-checked Lean 4 theorems proving
    `PureRead Words.<w>` for every pure word in the OS 4.0 dictionary.
  - build/read-footprints.txt : summary report of every modelled word.
"""

from __future__ import annotations
import re
import sys
from pathlib import Path

PURE_PRIMS = {
    "Prim.dup": "pureRead_dup",
    "Prim.drop": "pureRead_drop",
    "Prim.swap": "pureRead_swap",
    "Prim.over": "pureRead_over",
    "Prim.tor": "pureRead_tor",
    "Prim.rfrom": "pureRead_rfrom",
    "Prim.rfetch": "pureRead_rfetch",
    "Prim.pick": "pureRead_pick",
    "Prim.depth": "pureRead_depth",
    "Prim.plus": "pureRead_plus",
    "Prim.minus": "pureRead_minus",
    "Prim.star": "pureRead_star",
    "Prim.and": "pureRead_and",
    "Prim.or": "pureRead_or",
    "Prim.xor": "pureRead_xor",
    "Prim.invert": "pureRead_invert",
    "Prim.lshift": "pureRead_lshift",
    "Prim.rshift": "pureRead_rshift",
    "Prim.equal": "pureRead_equal",
    "Prim.less": "pureRead_less",
    "Prim.uless": "pureRead_uless",
    "Prim.zequal": "pureRead_zequal",
    "Prim.zless": "pureRead_zless",
    "Prim.slashmod": "pureRead_slashmod",
    "Prim.umstar": "pureRead_umstar",
    "Prim.umslashmod": "pureRead_umslashmod",
    "Prim.upfetch": "pureRead_upfetch",
    "Prim.pdo": "pureRead_pdo",
    "Prim.i": "pureRead_i",
    "Prim.j": "pureRead_j",
    "Prim.unloop": "pureRead_unloop",
    "Prim.emit": "pureRead_emit",
    "throwM": "pureRead_throwM",
}

# Match `import OS4.Words.Foo`
RE_IMPORT = re.compile(r"^import\s+(OS4\.Words\.\w+)", re.M)
# Match `[...]` code definitions: `def <name>.code : List Ins := [...]`
RE_CODE = re.compile(
    r"def\s+(«[^»]+»|[A-Za-z_][\w']*)\.code\s*:\s*List Ins\s*:=\s*\[([^\]]*)\]"
)
# Match word definitions: `def <name> : Sem := <body>`
RE_DEF = re.compile(
    r"def\s+(«[^»]+»|[A-Za-z_][\w']*)\s*:\s*Sem\s*:=\s*(.+)$", re.M
)
# Match `.call <callee>` inside a code list
RE_CALL = re.compile(
    r"\.call\s+(\([^)]+\)|«[^»]+»|[A-Za-z_][\w'.]*)"
)


def thm_name(word_id: str) -> str:
    """Create a valid Lean theorem name for a word identifier."""
    if word_id.startswith("«") and word_id.endswith("»"):
        return f"«{word_id[1:-1]}_pure_read»"
    return f"«{word_id}_pure_read»"


def build_all_pure_tuple(proofs: list[str]) -> str:
    """Construct right-nested `⟨p1, ⟨p2, ... trivial⟩⟩` for `AllPure`."""
    acc = "trivial"
    for p in reversed(proofs):
        acc = f"⟨{p}, {acc}⟩"
    return acc


def load_hosted_modules(words_root: Path) -> list[str]:
    """Read the hosted OS4.Words module list from proofs/OS4/Words.lean."""
    text = words_root.read_text(encoding="utf-8")
    return RE_IMPORT.findall(text)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    words_lean = root / "proofs" / "OS4" / "Words.lean"
    out_lean = root / "proofs" / "OS4" / "ReadFoots.lean"
    out_report = root / "build" / "read-footprints.txt"

    modules = load_hosted_modules(words_lean)

    # Known pure proofs: word identifier -> Lean proof expression
    pure: dict[str, str] = dict(PURE_PRIMS)
    emitted: list[str] = []
    report_lines: list[str] = []
    total_words = 0
    pure_count = 0

    for mod in modules:
        mod_file = root / "proofs" / (mod.replace(".", "/") + ".lean")
        text = mod_file.read_text(encoding="utf-8")
        codes = {m.group(1): m.group(2) for m in RE_CODE.finditer(text)}

        for m in RE_DEF.finditer(text):
            wname = m.group(1)
            body = m.group(2).strip()
            total_words += 1
            tname = thm_name(wname)
            proof_expr = None

            if body.startswith("pushConst "):
                proof_expr = "pureRead_pushConst _"
            elif body.startswith("userAt "):
                proof_expr = "pureRead_userAt _"
            elif body.startswith("doesChild "):
                # `doesChild <body_expr> <callee>`
                # Callee is the last token (possibly quoted «...»)
                m_dc = re.match(r"doesChild\s+.+\s+(«[^»]+»|[A-Za-z_][\w'.]*)$", body)
                if m_dc and m_dc.group(1) in pure:
                    proof_expr = f"pureRead_doesChild _ {pure[m_dc.group(1)]}"
            elif body.startswith("thread ") or body.startswith("loopThread "):
                is_loop = body.startswith("loopThread ")
                if wname in codes:
                    calls = RE_CALL.findall(codes[wname])
                    call_proofs = []
                    ok = True
                    for c in calls:
                        if c.startswith("(userAt "):
                            call_proofs.append("(pureRead_userAt _)")
                        elif c.startswith("(pushConst "):
                            call_proofs.append("(pureRead_pushConst _)")
                        elif c in pure:
                            call_proofs.append(pure[c])
                        else:
                            ok = False
                            break
                    if ok:
                        runner = "pureRead_loopThread" if is_loop else "pureRead_thread"
                        tup = build_all_pure_tuple(call_proofs)
                        proof_expr = f"{runner} _ {tup}"

            if proof_expr is not None:
                pure[wname] = tname
                pure_count += 1
                emitted.append(
                    f"theorem {tname} : PureRead Words.{wname} := {proof_expr}"
                )
                report_lines.append(f"{wname}: pure (reads nothing, writes nothing)")
            else:
                report_lines.append(f"{wname}: reads/writes memory or outside world")

    header = (
        "-- Generated by tools/gen-read-foots.py: whole-dictionary read-set\n"
        "-- noninterference proofs (`OS4.ReadFootprint.PureRead`) for every pure\n"
        "-- (zero-read, zero-write) word in `OS4.Words`.\n"
        "import OS4.ReadFootprint\n\n"
        "namespace OS4.ReadFoots\n"
        "open OS4 OS4.ReadFootprint\n\n"
    )
    footer = "\nend OS4.ReadFoots\n"
    with open(out_lean, "w", encoding="utf-8", newline="\n") as f:
        f.write(header + "\n".join(emitted) + "\n" + footer)
    out_report.parent.mkdir(parents=True, exist_ok=True)
    with open(out_report, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(report_lines) + "\n")
    print(f"{out_lean}: {pure_count} / {total_words} words proven PureRead (reads nothing, writes nothing)")


if __name__ == "__main__":
    main()
