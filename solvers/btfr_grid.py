#!/usr/bin/env python3
"""Unit-coupling force F(r; M200) for isolated NFW halos (PATTERNS.md, test 3).

Benchmark M = 5e-4 M_Pl, rho_c = 300 rho_crit,0, no baryons (cassini_window.profile).
Grid: log M200 = 8.5 ... 13.0 (step 0.25), r = 0.5 ... 60 kpc. Also writes the
cluster check (log M200 = 14.5, c = 4) to stdout.

Usage: python3 solvers/btfr_grid.py OUT.csv

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cassini_window as cw  # noqa: E402
import dwarf_sweep as ds  # noqa: E402

M, K = 5e-4, 300
LOGM = [round(8.5 + 0.25 * i, 2) for i in range(19)]
RADII = [0.5, 1, 1.5, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60]


def main():
    rows = []
    for lm in LOGM:
        c = float(ds.conc(lm))
        _, F, _ = cw.profile(M, K, 10 ** lm, c, 0, 0)
        rows += [dict(logM200=lm, c=round(c, 4), r_kpc=r, F=f"{float(F(r)):.6g}") for r in RADII]
    with open(sys.argv[1], "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    _, F, _ = cw.profile(M, K, 10 ** 14.5, 4.0, 0, 0)
    print("cluster 10^14.5, c=4: beta^2 F at", [(r, round(0.464 ** 2 * float(F(r)), 4)) for r in (300, 700, 1000, 1500, 2000)])
    print(f"{len(rows)} rows -> {sys.argv[1]}")


if __name__ == "__main__":
    main()
