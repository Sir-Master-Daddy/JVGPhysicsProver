#!/usr/bin/env python3
"""Is the map's treatment valid at large beta? And how small is lambda? (Dec 2, 2026; outside review 7.)

1. Linearity in b = beta^2 is exact, not a linearization. With phi = phi_0 psi and lambda phi_0^2 = mu^2,
   the radial equation becomes psi'' + (2/r) psi' = (rho/M^2 - mu^2) psi + mu^2 psi^3, which does not
   contain lambda. At fixed (M, rho_c), beta = M_Pl phi_0 / M^2 changes only through lambda, so the field
   profile psi(r) and every screening charge Q are independent of beta, and the force on a body,
   grad ln A = phi grad phi / M^2 = beta^2 m^2 psi grad psi (m = M/M_Pl, in Planck units), is exactly
   proportional to beta^2.
2. What could still break at large beta, evaluated at each point's largest allowed coupling:
   * the conformal factor, A - 1 = phi^2 / 2M^2 <= beta^2 m^2 / 2 (psi <= 1): the metric matter sees;
   * the scalar's vacuum energy relative to the critical density of symmetry breaking,
     (mu^4 / 4 lambda) / rho_c = phi_0^2 / (4 M^2) = beta^2 m^2 / 4: backreaction on gravity.
   Both must be << 1. (The remaining breakdown, a force on gas above gravity, is astrophysical
   equilibrium, which the paper already flags with the s = 1 contour.)
3. The quartic: lambda = mu^2 / phi_0^2 = mu^2 M_Pl^2 / (beta^2 M^4), with mu from (M, rho_c) as in
   the solver (domain_walls.py), in natural units.

Usage: python3 solvers/low_m_consistency.py solvers/benchmark_map.json

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import sys

M_PL = 2.435e18                       # reduced Planck mass, GeV
INV_KPC = 1.9733e-16 / 3.0857e19      # 1/kpc in GeV


def main():
    pts = [r for r in json.load(open(sys.argv[1]))["points"] if r["ok"]]
    conf, vac, lam = [], [], []
    for r in pts:
        m, k, b = r["M"], r["rho_c"], r["b_lim"]
        mu = (1 / 148.37) * math.sqrt(k / 300) * (1e-3 / m) * INV_KPC     # GeV, as in the solver
        conf.append((b * m ** 2 / 2, m, k))
        vac.append((b * m ** 2 / 4, m, k))
        lam.append(mu ** 2 / (b * (m * M_PL) ** 2 * m ** 2))             # mu^2 M_Pl^2 / (b M^4), M = m M_Pl
    c, v = max(conf), max(vac)
    print(f"{len(pts)} points at the largest allowed coupling")
    print(f"conformal factor A - 1 <= {c[0]:.3g} (M={c[1]:.4e}, rho_c={c[2]:g})")
    print(f"scalar vacuum energy / rho_c <= {v[0]:.3g} (M={v[1]:.4e}, rho_c={v[2]:g})")
    print(f"lambda between {min(lam):.2g} and {max(lam):.2g} (log10 {math.log10(min(lam)):.1f} to {math.log10(max(lam)):.1f})")


if __name__ == "__main__":
    main()
