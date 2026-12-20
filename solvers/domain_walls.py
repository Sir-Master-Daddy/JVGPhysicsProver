#!/usr/bin/env python3
"""Domain walls at every map point (Dec 2, 2026; outside review 4, point 4.6).

After symmetry breaking, causally separate regions can pick opposite vacua, leaving domain walls.
Tension of a symmetron wall in vacuum (Llinares & Pogosian 2014, PRD 90, 124041, Eqs. 11, 12, 31):
    sigma = 2 phi_0^2 / (3 lambda_0),  lambda_0 = 1/(sqrt(2) mu),  phi_0 = beta M^2 / M_Pl = beta m^2 M_Pl,
so sigma = (2 sqrt(2) / 3) beta^2 m^4 M_Pl^2 mu. (In matter the tension is smaller: their gamma(a) <= 1.)
Cosmological test (Zel'dovich, Kobzarev & Okun 1975): walls of horizon size perturb the CMB by about
    delta T / T ~ 2 pi G sigma / H_0 = sigma / (4 M_Pl^2 H_0),
which must stay below the observed ~1e-5. One wall per horizon is the most damaging case; walls
pinned to halos or a decaying network give less. Evaluated at each point's largest allowed coupling.

Output: solvers/domain_walls.json and the worst case on stdout.
Usage: python3 solvers/domain_walls.py solvers/benchmark_map.json

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
M_PL = 2.435e18                       # reduced Planck mass, GeV
H0 = 0.70 * 2.1332e-42                # 70 km/s/Mpc in GeV (H0 = h * 2.1332e-42 GeV)
INV_KPC = 1.9733e-16 / 3.0857e19      # 1/kpc in GeV
DT_MAX = 1e-5


def main():
    pts = [r for r in json.load(open(sys.argv[1]))["points"] if r["ok"]]
    rows = []
    for r in pts:
        m, k = r["M"], r["rho_c"]
        mu = (1 / 148.37) * math.sqrt(k / 300) * (1e-3 / m) * INV_KPC     # GeV (same mu as the solver)
        sigma = 2 * math.sqrt(2) / 3 * r["b_lim"] * m ** 4 * M_PL ** 2 * mu  # GeV^3
        dT = sigma / (4 * M_PL ** 2 * H0)
        rows.append(dict(M=m, rho_c=k, sigma_MeV3=sigma * 1e9, dT=dT, margin=DT_MAX / dT))
    worst = min(rows, key=lambda x: x["margin"])
    json.dump(dict(rows=rows, worst=worst), open(os.path.join(HERE, "domain_walls.json"), "w"), indent=1)
    print(f"{len(rows)} points; largest wall tension {max(x['sigma_MeV3'] for x in rows):.3g} MeV^3; "
          f"largest delta T/T {worst['dT']:.3g} at M={worst['M']:.4e} rho_c={worst['rho_c']:g}; "
          f"margin below 1e-5: {worst['margin']:.3g}")


if __name__ == "__main__":
    main()
