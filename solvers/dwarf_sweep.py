#!/usr/bin/env python3
"""Forward predictions from Pattern 9: dwarf offsets versus halo mass.

For each grid point (M, rho_c) of cassini_window_map.csv, solves the profile
of isolated NFW halos of 1e8 ... 10^11.5 Msun and reads the unit-coupling
force F at r = 2 kpc (same solver as dwarf_window.F_isolated). The gas-star
offset is beta^2 F (1 - Q*); ratios between two halo masses are beta-free and
Q*-free, so they depend only on (M, rho_c) and on halo structure.

Concentration: log-linear through the repository's values (c = 17 at 1e9,
15 at 1e10, 14 at 1e11), times a factor cfac in {0.7, 1, 1.3} to bracket the
scatter of real halos (~0.1-0.15 dex).

Usage:
  python3 solvers/dwarf_sweep.py OUT.csv [--m-index i,j,...] [--jobs N]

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

LOGM = [8.0, 8.5, 9.0, 9.5, 10.0, 10.5, 11.0, 11.5]
CFAC = [0.7, 1.0, 1.3]
_LC = np.polyfit([9, 10, 11], np.log10([17.0, 15.0, 14.0]), 1)


def conc(logm):
    return float(10 ** np.polyval(_LC, logm))


def task(args):
    m, k, logm, cf = args
    import dwarf_window as dw
    c = conc(logm) * cf
    try:
        F = dw.F_isolated(m, k, 10 ** logm, c)
        err = ""
    except Exception as e:  # noqa: BLE001
        F, err = float("nan"), str(e)[:60]
    return dict(M_over_Mpl=m, rho_c=k, logM200=logm, cfac=cf, c=c, F2kpc=F, err=err)


def main():
    out = sys.argv[1]
    rows = list(csv.DictReader(open(os.path.join(HERE, "cassini_window_map.csv"))))
    Ms = sorted({float(r["M_over_Mpl"]) for r in rows})
    ks = sorted({float(r["rho_c"]) for r in rows})
    idx = range(len(Ms))
    jobs = 6
    a = sys.argv[2:]
    if "--m-index" in a:
        idx = [int(x) for x in a[a.index("--m-index") + 1].split(",")]
    if "--jobs" in a:
        jobs = int(a[a.index("--jobs") + 1])
    work = [(Ms[i], k, lm, cf) for i in idx for k in ks for lm in LOGM for cf in CFAC]
    print(f"{len(work)} solves on {jobs} processes", flush=True)
    with ProcessPoolExecutor(jobs) as ex, open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=["M_over_Mpl", "rho_c", "logM200", "cfac", "c", "F2kpc", "err"],
                           lineterminator="\n")
        w.writeheader()
        for n, r in enumerate(ex.map(task, work, chunksize=4), 1):
            w.writerow({kk: (f"{v:.6g}" if isinstance(v, float) else v) for kk, v in r.items()})
            if n % 200 == 0:
                print(f"{n}/{len(work)}", flush=True)
                fh.flush()


if __name__ == "__main__":
    main()
