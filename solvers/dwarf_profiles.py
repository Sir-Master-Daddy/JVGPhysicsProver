#!/usr/bin/env python3
"""Predictions for the pre-registered dwarf test (PATTERNS.md).

1. Isolated dwarfs: unit-coupling force F(r) at r = 0.25 ... 6 kpc for halos of
   10^8 ... 10^10.5 Msun (step 0.25 dex), concentration from dwarf_sweep.conc,
   at the benchmark (M = 5e-4, rho_c = 300) and at M = 3e-4, 1e-3.
2. Satellite controls: F(r) for the same halos at host distance d = 30 ... 400 kpc
   (dwarf_window.F_satellite, Milky Way host).

Prediction for a galaxy: D_pred = beta^2 F(r; M_halo) (1 - Q*).

Usage: python3 solvers/dwarf_profiles.py OUT_PREFIX [--jobs N]
  writes OUT_PREFIX_isolated.csv and OUT_PREFIX_satellite.csv

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import os
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

RADII = [0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0]
LOGM = [round(8 + 0.25 * i, 2) for i in range(11)]
MS = [3e-4, 5e-4, 1e-3]
DIST = [30, 50, 75, 100, 150, 200, 300, 400]
K = 300


def iso(args):
    m, logm = args
    import cassini_window as cw
    import dwarf_sweep as ds
    c = ds.conc(logm)
    try:
        _, F, _ = cw.profile(m, K, 10 ** logm, c, 0, 0)
        return [dict(M_over_Mpl=m, logM200=logm, c=c, r_kpc=r, F=float(F(r))) for r in RADII]
    except Exception:  # noqa: BLE001
        return [dict(M_over_Mpl=m, logM200=logm, c=c, r_kpc=r, F=float("nan")) for r in RADII]


def sat(args):
    logm, d = args
    import dwarf_sweep as ds
    import dwarf_window as dw
    c = ds.conc(logm)
    out = []
    for r in RADII:
        try:
            F, psi = dw.F_satellite(5e-4, K, 10 ** logm, c, d, R=r)
        except Exception:  # noqa: BLE001
            F, psi = float("nan"), float("nan")
        out.append(dict(M_over_Mpl=5e-4, logM200=logm, c=c, d_kpc=d, psi_host=psi, r_kpc=r, F=F))
    return out


def write(path, rows):
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})


def main():
    pre = sys.argv[1]
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 6
    with ProcessPoolExecutor(jobs) as ex:
        a = [r for rs in ex.map(iso, [(m, lm) for m in MS for lm in LOGM]) for r in rs]
        write(f"{pre}_isolated.csv", a)
        print(f"isolated: {len(a)} rows", flush=True)
        b = [r for rs in ex.map(sat, [(lm, d) for lm in LOGM for d in DIST]) for r in rs]
        write(f"{pre}_satellite.csv", b)
        print(f"satellite: {len(b)} rows", flush=True)


if __name__ == "__main__":
    main()
