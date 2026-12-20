#!/usr/bin/env python3
"""Cepheid-versus-TRGB distance prediction (PATTERNS.md, pre-registered test 2).

In an unscreened host the scalar strengthens gravity in a Cepheid's envelope
by DeltaG/G = 2 beta^2 psi_host^2 Q_C, where psi_host is the background field
fraction at the Cepheid and Q_C the Cepheid's scalar charge (polytrope,
cassini_window.Q_polytrope). The shorter period makes the Cepheid distance
too small by Delta d/d = -0.3 DeltaG/G (Jain, Vikram & Sakstein 2013,
arXiv:1204.6044, Eq. 14). TRGB cores are screened (Q ~ 0.003), so the TRGB
distance is taken as unaffected (their Sec. 4: robust below chi ~ 1e-6).

Output per (M, log M_halo): psi^2 at r = 1 kpc and P = -0.3 * 2 psi^2 Q_C, so
that Delta d/d = beta^2 * P (beta-free form). Q_C is bracketed by n = 3 and
n = 4 polytropes for a 6 Msun, 50 Rsun Cepheid (P ~ 7 d, as Jain+2013).

Usage: python3 solvers/cepheid_trgb.py OUT.csv [--jobs N]

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

MS = [2e-4, 3e-4, 4e-4, 5e-4, 7e-4, 1e-3, 1.5e-3, 2e-3]
LOGM = [8.5, 9.0, 9.5, 10.0, 10.5, 11.0, 11.5, 12.0]
K = 300
R_C = 1.0                       # kpc, typical Cepheid galactocentric radius in a dwarf
PHI_C = 2.12e-6 * 6 / 50        # 6 Msun, 50 Rsun


def task(args):
    m, logm = args
    import cassini_window as cw
    import dwarf_sweep as ds
    q3, q4 = cw.Q_polytrope(PHI_C, m, 3), cw.Q_polytrope(PHI_C, m, 4)
    try:
        s, _, _ = cw.profile(m, K, 10 ** logm, ds.conc(logm), 0, 0)
        psi2 = float(s.sol(R_C)[0]) ** 2
    except Exception:  # noqa: BLE001
        psi2 = float("nan")
    return dict(M_over_Mpl=m, logM200=logm, psi2_1kpc=psi2, Q_C_n3=q3, Q_C_n4=q4,
                P_n3=-0.3 * 2 * psi2 * q3, P_n4=-0.3 * 2 * psi2 * q4,
                dd_bench_n3=-0.3 * 2 * 0.464 ** 2 * psi2 * q3, dd_bench_n4=-0.3 * 2 * 0.464 ** 2 * psi2 * q4)


def main():
    out = sys.argv[1]
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 6
    with ProcessPoolExecutor(jobs) as ex:
        rows = list(ex.map(task, [(m, lm) for m in MS for lm in LOGM]))
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})
    print(f"{len(rows)} rows -> {out}")


if __name__ == "__main__":
    main()
