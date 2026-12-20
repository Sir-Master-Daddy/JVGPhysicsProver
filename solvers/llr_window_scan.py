#!/usr/bin/env python3
"""Fine scan of the scalar window with lunar laser ranging added (PATTERNS.md, CRITICAL).

For each (M, rho_c), isolated Milky Way model (no disk):
  psi_sun from cassini_window.profile at tol 1e-6 and 1e-9, and from the
  independent finite-difference solver (independent_cassini_check), as a check;
  Q_sun (n = 3), Q_earth, Q_moon (uniform), Q_jupiter (n = 1 polytrope).
Caps on beta:
  Cassini  4 beta^2 psi^2 Q_sun Q_earth <= 2.3e-5
  LLR      2 beta^2 psi^2 Q_sun |Q_moon - Q_earth| <= LLR (default 1.3e-13)
  MaNGA    beta^2 (1 - Q*) F_2e11(5 kpc) <= 0.1   (as cassini_window.point)
Signals at the combined cap: Milky Way gas at 150 kpc, isolated 1e9 / 1e10 dwarf
gas-star D at 2 kpc, and the Sun-Jupiter vs Sun-Earth differential.

Usage: python3 solvers/llr_window_scan.py OUT.csv [--jobs N] [--llr 1.3e-13]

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

MS = [1.0e-4, 1.25e-4, 1.5e-4, 1.75e-4, 2.0e-4, 2.25e-4, 2.5e-4, 2.75e-4, 3.0e-4]
KS = [30, 50, 100, 200, 300]
PHI_MOON = 3.139e-11
PHI_JUP = 1.97e-8               # GM/(R c^2), R = 71,492 km
LLR = float(sys.argv[sys.argv.index("--llr") + 1]) if "--llr" in sys.argv else 1.3e-13


def task(args):
    m, k = args
    import cassini_window as cw
    import dwarf_sweep as ds
    import independent_cassini_check as ic
    out = dict(M_over_Mpl=m, rho_c=k)
    s6, F, mu = cw.profile(m, k, tol=1e-6)
    s9, F9, _ = cw.profile(m, k, tol=1e-9)
    ic.M, ic.K = m, k
    psi_i, Fi, _ = ic.galactic_profile(N=12000)
    psi = float(s9.sol(8.0)[0])
    qs = cw.Q_polytrope(cw.PHI_SUN, m)
    qe, qm = cw.Q_uniform(cw.PHI_EARTH, m), cw.Q_uniform(PHI_MOON, m)
    qj = cw.Q_polytrope(PHI_JUP, m, 1)
    qstar = cw.Q_STAR_BENCH * qs / cw.Q_polytrope(cw.PHI_SUN, 1e-3)
    _, Fm, _ = cw.profile(m, k, 2e11, 13.5, 2e9, 0.55, tol=1e-9)
    b_c = np.sqrt(2.3e-5 / (4 * psi ** 2 * qs * qe))
    b_l = np.sqrt(LLR / (2 * psi ** 2 * qs * abs(qm - qe)))
    b_m = np.sqrt(0.1 / ((1 - qstar) * Fm(5.0))) if Fm(5.0) > 0 else np.inf
    cap = min(b_c, b_l, b_m)
    d9 = d10 = float("nan")
    try:
        _, Fd9, _ = cw.profile(m, k, 1e9, ds.conc(9.0), 0, 0, tol=1e-9)
        _, Fd10, _ = cw.profile(m, k, 1e10, ds.conc(10.0), 0, 0, tol=1e-9)
        d9, d10 = cap ** 2 * Fd9(2.0) * (1 - qstar), cap ** 2 * Fd10(2.0) * (1 - qstar)
    except Exception:  # noqa: BLE001
        pass
    out.update(range_kpc=1 / mu, psi_sun_tol6=float(s6.sol(8.0)[0]), psi_sun=psi, psi_sun_indep=psi_i(8.0),
               Q_sun=qs, Q_earth=qe, Q_moon=qm, Q_jup=qj, Q_star=qstar,
               beta_cassini=b_c, beta_llr=b_l, beta_manga=b_m, beta_cap=cap,
               binding=min((b_c, "Cassini"), (b_l, "LLR"), (b_m, "MaNGA"))[1],
               F150=F9(150.0), F150_indep=Fi(150.0), halo150=cap ** 2 * F9(150.0),
               dwarf1e9_D=d9, dwarf1e10_D=d10,
               jup_earth_diff=2 * cap ** 2 * psi ** 2 * qs * (qe - qj))
    return out


def main():
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 6
    with ProcessPoolExecutor(jobs) as ex:
        rows = list(ex.map(task, [(m, k) for m in MS for k in KS]))
    with open(sys.argv[1], "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({a: (f"{v:.6g}" if isinstance(v, float) else v) for a, v in r.items()})
    print(f"{len(rows)} rows -> {sys.argv[1]} (LLR {LLR:g})")


if __name__ == "__main__":
    main()
