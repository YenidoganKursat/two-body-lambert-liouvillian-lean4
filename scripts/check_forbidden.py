#!/usr/bin/env python3
"""Fail if Lean sources contain proof-escape hatches outside comments and strings.

Usage: python3 scripts/check_forbidden.py <file-or-dir> [...]

Comments (``-- ...`` and nested ``/- ... -/``, including docstrings) and string literals are
stripped first, so explanatory prose may mention the forbidden words freely.
"""
from __future__ import annotations

import pathlib
import re
import sys

FORBIDDEN = [
    r"\bsorry\b", r"\bsorryAx\b", r"\badmit\b", r"\baxiom\b", r"\bopaque\b", r"\bunsafe\b",
    r"\bpartial\b", r"\bimplemented_by\b", r"@\[\s*extern\b", r"\bnative_decide\b",
    r"\bofReduceBool\b", r"\bdebug\.skipKernelTC\b",
]
PATTERN = re.compile("|".join(FORBIDDEN))


def strip_comments_and_strings(src: str) -> str:
    """Replace comments and string literals by spaces, preserving line structure."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_line_comment = in_string = False
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if c == "\n":
                in_line_comment = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(c if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\":
                out.append("  ")
                i += 2
            else:
                if c == '"':
                    in_string = False
                out.append(c if c == "\n" else " ")
                i += 1
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif c == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main(paths: list[str]) -> int:
    files: list[pathlib.Path] = []
    for p in map(pathlib.Path, paths):
        files.extend(sorted(p.rglob("*.lean")) if p.is_dir() else [p])
    hits = 0
    for f in files:
        code = strip_comments_and_strings(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(code.splitlines(), 1):
            m = PATTERN.search(line)
            if m:
                hits += 1
                print(f"{f}:{lineno}: forbidden token `{m.group(0)}`")
    print(f"checked {len(files)} Lean files: {hits} forbidden token(s)")
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["TwoBodyProof", "TwoBodyProof.lean", "AxiomAudit.lean"]))
