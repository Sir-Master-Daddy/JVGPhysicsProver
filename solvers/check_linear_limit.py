#!/usr/bin/env python3
"""Cross-check of the field solver's normalization against SMLib (Symmetron/Basic.lean).

SMLib states G_eff/G = 1 + 2 beta^2 for an unscreened source and tracer well inside the
Compton range. In this library the tracer excess is beta^2 F(r) Q, so in that limit the
solver's F(r) must approach 2. This script solves small, unscreened halos (1e6, 1e7 Msun)
at r = 0.5-10 kpc and checks 1.95 < F < 2.0 at r <= 2 kpc. Information only: changes no limit.

Usage: python3 solvers/check_linear_limit.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import benchmark_select as bs  # noqa: E402
import cassini_window as cw  # noqa: E402

ok = True
for M200 in (1e6, 1e7):
    for m in (1e-3, 5e-4):
        _, F, _ = cw.profile(m, 1000.0, M200, 15, 0, 0, tol=1e-8, bg=bs.BG)
        vals = {r: float(F(r)) for r in (0.5, 1, 2, 5, 10)}
        good = all(1.95 < vals[r] < 2.0 for r in (0.5, 1, 2))
        ok &= good
        print(f"M200={M200:.0e} M={m:.0e} rho_c=1000: " + "  ".join(f"F({r})={v:.4f}" for r, v in vals.items())
              + ("  OK" if good else "  FAIL"))
print("linear limit F -> 2:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
