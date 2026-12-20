#!/usr/bin/env python3
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. All rights reserved; see LICENSE-PIPELINE.
"""Fail unless every theorem in Audit.lean uses only standard axioms.

Usage: lake env lean Audit.lean > audit-output.txt && python3 scripts/check_axioms.py audit-output.txt

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
All rights reserved; see LICENSE-PIPELINE.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
text = pathlib.Path(sys.argv[1]).read_text()
expected = len(re.findall(r"^#print axioms", (ROOT / "Audit.lean").read_text(), re.M))
OK = {"propext", "Classical.choice", "Quot.sound"}
hits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms", text, re.S)
bad = [h[0] for h in hits if h[0] and {a.strip() for a in h[1].split(",")} - OK]
errors = "error:" in text
print(f"{len(hits)}/{expected} theorems audited; non-standard: {bad or 'none'}")
sys.exit(1 if bad or errors or len(hits) != expected else 0)
