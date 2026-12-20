#!/usr/bin/env python3
"""What closes the untested region (M <= 1.25e-4 M_Pl)? Information only: changes no limit.

For every map point in the untested rows, at its largest allowed coupling b_lim
(solvers/benchmark_map.json), this computes:

  (a) Hot halo. The gas-minus-star pull eps(r) = b_lim (1 - Q*) F(r) on Milky Way gas at
      r = 50 and 100 kpc. The OVII/OVIII emission that fixes the hot-halo density slope
      (Miller & Bregman 2015, beta = 0.50 +- 0.03) comes mostly from r <~ 50 kpc. If eps(50)
      is far below 1 everywhere, hydrostatic balance of the hot gas cannot test the region,
      whatever the temperature, rotation or non-thermal pressure.
  (b) Leo T. The predicted gas-star offset D = b_lim (1 - Q*) F_LeoT(r) at r = 0.3 kpc (the
      HI body) for a Leo T halo of log10 M200 = 8.5, 9.0, 9.5 and at the two ends of the
      Read+2017 estimate, 3.5-7.5e8 Msun (log 8.544, 8.875; concentration from the dwarf
      model). A Leo T measurement finding D = 0 +- s excludes a point at 95% when
      D > 1.645 s (one-sided, same rule as the map). The script reports, per halo mass, the
      largest s that still excludes every untested point.

Usage: python3 solvers/untested_region.py [--jobs N]   (writes solvers/untested_region_output.json)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
M_MAX = 1.25e-4
LEOT_LOGM = (8.5, 8.544, 8.875, 9.0, 9.5)   # 8.544-8.875 = Read+2017 Leo T range, 3.5-7.5e8
R_LEOT = 0.3            # kpc
R_HALO = (50.0, 100.0)  # kpc
Z95 = 1.6449


def task(p):
    import benchmark_select as bs
    import cassini_window as cw
    import dwarf_sweep as ds
    q = 1 - p["Q_star"]
    b = p["b_lim"]
    _, F, _ = cw.profile(p["M"], p["rho_c"], tol=1e-9, bg=bs.BG)
    out = dict(M=p["M"], rho_c=p["rho_c"], beta_lim=p["beta_lim"],
               eps={str(r): b * q * float(F(r)) for r in R_HALO}, leoT={})
    for lm in LEOT_LOGM:
        _, f, _ = cw.profile(p["M"], p["rho_c"], 10 ** lm, ds.conc(lm), 0, 0, tol=1e-9, bg=bs.BG)
        out["leoT"][str(lm)] = b * q * float(f(R_LEOT))
    return out


def main():
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 8
    pts = [p for p in json.load(open(os.path.join(HERE, "benchmark_map.json")))["points"]
           if p["ok"] and p["M"] <= M_MAX * (1 + 1e-9)]
    with ProcessPoolExecutor(jobs) as ex:
        rows = list(ex.map(task, pts))
    summ = dict(n_points=len(rows),
                eps_max={str(r): max(x["eps"][str(r)] for x in rows) for r in R_HALO},
                eps_max_at={str(r): max(rows, key=lambda x: x["eps"][str(r)])["M"] for r in R_HALO},
                leoT_min_D={str(lm): min(x["leoT"][str(lm)] for x in rows) for lm in LEOT_LOGM},
                leoT_sigma_to_close={str(lm): min(x["leoT"][str(lm)] for x in rows) / Z95 for lm in LEOT_LOGM})
    json.dump(dict(summary=summ, points=rows), open(os.path.join(HERE, "untested_region_output.json"), "w"), indent=1)
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    main()
