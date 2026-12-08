#!/usr/bin/env python3
"""Check the output of ``lake env lean AxiomAudit.lean``.

Usage: python3 scripts/check_axioms.py AxiomAudit.lean axioms.log

Passes iff every ``#print axioms`` command produced exactly one report and every report
mentions only the standard axioms ``propext``, ``Classical.choice`` and ``Quot.sound``
(a declaration that depends on no axioms at all also passes). Any error line fails.
"""
from __future__ import annotations

import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main(audit_file: str, log_file: str) -> int:
    expected = [
        m.group(1)
        for m in re.finditer(r"^#print axioms\s+(\S+)", open(audit_file, encoding="utf-8").read(), re.M)
    ]
    log = open(log_file, encoding="utf-8").read()
    ok = True
    if re.search(r"(^|\s)error\b", log, re.I):
        print("Lean reported an error while running the axiom audit.")
        ok = False
    reports = re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    found = {name for name, _, _ in reports}
    for name in expected:
        if name not in found:
            print(f"missing axiom report for {name}")
            ok = False
    for name, _, axioms in reports:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        extra = used - STANDARD
        if extra:
            print(f"{name} depends on non-standard axioms: {sorted(extra)}")
            ok = False
    print(f"{len(reports)}/{len(expected)} declarations audited; "
          f"{'all standard' if ok else 'AUDIT FAILED'}")
    return 0 if ok and len(reports) == len(expected) else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:3]))
