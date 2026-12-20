#!/usr/bin/env python3
"""PPN beta for the screened symmetron, at every map point (Dec 2, 2026; outside review 4, point 4.2).

Derivation (Einstein frame, canonical field, A(phi) = 1 + phi^2 / (2 M^2), m = M/M_Pl):
  * the galaxy holds the field at phi_inf = psi_sun phi_0 near the Sun;
  * the Sun (charge Q_s) perturbs it: phi = phi_inf (1 + u), u(r) = -2 Q_s (G M_s / r c^2) / m^2;
  * a planet of charge Q_p feels a = -Q_p (phi / M^2) grad phi = -Q_p beta^2 psi^2 m^2 (1 + u) grad u,
    using phi_0^2 / M^2 = beta^2 m^2 (beta = phi_0 M_Pl / M^2):
      leading:    -2 beta^2 psi^2 Q_s Q_p G M_s / r^2           (the paper's LLR/Cassini force)
      next order: +2 beta^2 psi^2 Q_s Q_p (2 Q_s / m^2) (G M_s)^2 / (r^3 c^2), outward.
  * In PPN, g_00 = -1 + 2U - 2 beta_PPN U^2 gives an outward 2 beta_PPN (GM)^2 / r^3, so
      beta_PPN - 1 = 2 beta^2 psi^2 Q_s^2 Q_p / m^2   (positive).
    This is Damour & Esposito-Farese's beta - 1 = beta_0 alpha_0^2 / 2 with alpha_0^2 = 2 beta^2 psi^2,
    beta_0 = 2 M_Pl^2 / M^2, and the screening charges.
  * The range in the Solar neighbourhood (field mass^2 ~ rho_local / M^2) is hundreds of pc,
    so the 1/r^3 form holds across the planetary orbits.

Measurement: Mercury perihelion from MESSENGER ranging, beta - 1 = (-2.7 +/- 3.9) e-5
(Park et al. 2017, AJ 153, 121), fitted with gamma fixed; gamma - 1 here is far below Cassini's
error at the allowed couplings. Same rule as every test of the map: Gaussian, one-sided 95% profile
likelihood (Delta chi^2 <= 2.7055), sign derived.

Planetary equivalence-principle tests (Kepler's third law, Lagrange points, orbital polarization;
Overduin, Mitcham & Warecki 2014, CQG 31, 015001, Table 4): |Delta_p| < 1e-10 (Earth) ... 2e-6.
In this model a planet's anomalous pull toward the Sun is Delta_p = 2 b psi^2 Q_s Q_p, and only
differences between bodies are observable (a common part is absorbed into G M_sun). As a deliberately
over-strict check, each body's bound is applied to its whole Delta_p with Q_p = 1; the strictest is
Earth's 1e-10. If the map's limit is still stricter, no planetary EP test can bind.

Output: for every point, the beta_PPN limit on b = beta^2 and its ratio to the map's b_lim.
Ratio > 1 means the perihelion test is weaker than the map's binding test at that point.
Writes solvers/ppn_beta.json.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from benchmark_select import b_limit, quad_form  # noqa: E402
import cassini_window as cw  # noqa: E402

BETA_PPN = (-2.7e-5, 3.9e-5)      # Park et al. 2017
DELTA_MAX = {"Sun": 2e-10, "Mercury": 1e-7, "Venus": 1e-8, "Earth": 1e-10, "Moon": 9e-9, "Mars": 8e-9,
             "Jupiter": 9e-8, "Saturn": 9e-8, "Uranus": 5e-7, "Neptune": 2e-6}   # Overduin+2014 Table 4
PHI_MERCURY = 1.0e-10             # G M / (R c^2): 2.2032e13 m^3 s^-2 / (2.4397e6 m * c^2)


def main():
    pts = [r for r in json.load(open(sys.argv[1]))["points"] if r["ok"]]
    rows, worst = [], None
    qmerc = {}
    for r in pts:
        m = r["M"]
        if m not in qmerc:
            qmerc[m] = float(cw.Q_uniform(PHI_MERCURY, m))
        # Q_p = 1, as the paper states (over-strict: Q_Mercury <= 1); Theories/CosmoChecks.lean uses the same.
        k = 2 * r["psi_sun"] ** 2 * r["Q_sun"] ** 2 / m ** 2
        b_beta = b_limit(*quad_form([(k, *BETA_PPN)]))
        ratio = b_beta / r["b_lim"]
        b_planet = min(DELTA_MAX.values()) / (2 * r["psi_sun"] ** 2 * r["Q_sun"])   # Q_p = 1, over-strict
        ratio_planet = b_planet / r["b_lim"]
        row = dict(M=m, rho_c=r["rho_c"], k_beta=k, b_beta=b_beta, b_lim=r["b_lim"], ratio=ratio, ratio_planet=ratio_planet,
                   Q_sun=r["Q_sun"], Q_merc=qmerc[m], beta_ppn_at_cap=k * r["b_lim"], binding=r["binding"])
        rows.append(row)
        if worst is None or ratio < worst["ratio"]:
            worst = row
    json.dump(dict(measurement=BETA_PPN, rows=rows, worst=worst), open(os.path.join(HERE, "ppn_beta.json"), "w"), indent=1)
    n_bind = sum(1 for x in rows if x["ratio"] < 1)
    print(f"{len(rows)} points; perihelion limit stricter than the map's at {n_bind} points")
    print(f"weakest margin: M={worst['M']:.4e} rho_c={worst['rho_c']:g}: b_beta/b_lim = {worst['ratio']:.3g} "
          f"(Q_sun={worst['Q_sun']:.4g}, binding {worst['binding']})")
    print(f"largest beta_PPN - 1 at the map's caps: {max(x['beta_ppn_at_cap'] for x in rows):.3g}")
    wp = min(rows, key=lambda x: x["ratio_planet"])
    print(f"planetary EP (over-strict, Q_p = 1, Earth 1e-10): stricter than the map at "
          f"{sum(1 for x in rows if x['ratio_planet'] < 1)} points; weakest margin {wp['ratio_planet']:.3g} "
          f"at M={wp['M']:.4e} rho_c={wp['rho_c']:g}")
    # Earth-orbit tests: the Earth's pull on a satellite (Q = 1) minus its pull on the Moon,
    # 2 b psi^2 Q_e (1 - Q_m), against the Earth-Moon Kepler bound 1e-8 (Overduin+2014 Table 1).
    eo = [1e-8 / (2 * r["psi_sun"] ** 2 * r["Q_earth"] * (1 - r["Q_moon"])) / r["b_lim"] for r in pts]
    print(f"Earth orbit (satellite vs Moon, Kepler 1e-8): stricter than the map at {sum(1 for x in eo if x < 1)} "
          f"points; weakest margin {min(eo):.3g}")
    # Laboratory tests: the field is restored to zero wherever rho > rho_c. Densest map rho_c is
    # 1000 rho_crit,0; an ultra-high vacuum at 1e-10 Pa of N2 at 293 K is far denser.
    rho_crit = 9.204e-30                                  # g/cm^3 (h = 0.70)
    rho_uhv = 1e-10 / (1.380649e-23 * 293) * 4.652e-26 * 1e-3   # kg/m^3 -> g/cm^3
    print(f"lab: UHV {rho_uhv:.2g} g/cm^3 vs largest rho_c {1000 * rho_crit:.2g} g/cm^3: "
          f"ratio {rho_uhv / (1000 * rho_crit):.2g} (field pinned at zero inside any apparatus)")
    byM = {}
    for x in rows:
        byM.setdefault(x["M"], []).append(x["ratio"])
    print("min ratio per M:", " ".join(f"{M * 1e4:g}:{min(v):.3g}" for M, v in sorted(byM.items())))


if __name__ == "__main__":
    main()
