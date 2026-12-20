#!/usr/bin/env python3
"""Prediction III: gas versus stars in dwarf galaxies, and the window it closes.

A dwarf's own potential is too shallow to screen it, so its gas feels the
symmetron force while its (self-screened) stars do not. Gas minus stars:

    Delta G / G = beta^2 F(r) (1 - Q*)

with F from the same profile solver as the Milky Way (cassini_window.profile),
for NFW halos of 1e9 (c = 17) and 1e10 Msun (c = 15), no baryonic bulge, read
at r = 2 kpc. Isolated dwarfs have the field pinned to its vacuum value far
away; satellites sit inside the Milky Way, where the ambient density and
field are those of the host at distance d (estimate: uniform background
rho_MW(d) and psi = psi_MW(d) at the outer edge).

Modes:
  python3 solvers/dwarf_window.py --benchmark   numbers at M = 5e-4, rho_c = 300 (isolated + satellites),
                                                and three open-region points M = 4e-4, 3e-4, 2e-4
  python3 solvers/dwarf_window.py --map         the 13 x 11 (M, rho_c) grid of cassini_window_map.csv,
                                                writes dwarf_window_map.csv

The grid reports, per point: the dwarf gas-star offset allowed today (at the
Cassini/MaNGA cap), the cap a dwarf bound Delta G/G < 0.1 would set, and the
Milky Way outer-halo signal left after it.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import os
import sys

import numpy as np
from scipy.integrate import solve_bvp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cassini_window as cw  # noqa: E402

DWARFS = {"1e9": (1e9, 17.0), "1e10": (1e10, 15.0)}
R_READ = 2.0
DWARF_BOUND = 0.1


def q_star(m):
    return cw.Q_STAR_BENCH * cw.Q_polytrope(cw.PHI_SUN, m) / cw.Q_polytrope(cw.PHI_SUN, 1e-3)


def F_isolated(m, k, M200, c, R=R_READ):
    _, F, _ = cw.profile(m, k, M200, c, 0, 0)
    return F(R)


def F_satellite(m, k, M200, c, d, R=R_READ):
    """Dwarf at distance d from the Milky Way centre (estimate, see docstring)."""
    s_mw, _, mu = cw.profile(m, k)
    rho_mw, _ = cw.galaxy(1e12, 12, 1e10, 0.7, False)
    rho_d, Menc_d = cw.galaxy(M200, c, 0, 0, False)
    rho_bg, psi_b = float(rho_mw(d)), float(s_mw.sol(d)[0])
    rho_c = k * cw.rhocrit
    rout = max(min(d, 40 / mu), 10 * R)
    f = lambda r, y: np.vstack([y[1], -2 / r * y[1] + mu**2 * (((rho_d(r) + rho_bg) / rho_c - 1) * y[0] + y[0] ** 3)])
    bc = lambda a, b: np.array([a[1], b[0] - psi_b])
    r = np.logspace(-2, np.log10(rout), 6000)
    g = np.full_like(r, psi_b)
    s = solve_bvp(f, bc, r, np.vstack([g, np.zeros_like(r)]), tol=1e-6, max_nodes=600000)
    if s.status != 0:
        raise RuntimeError(s.message)
    return m**2 * s.sol(R)[0] * s.sol(R)[1] * R**2 / (cw.GMc2 * Menc_d(R)), psi_b


def benchmark(m=5e-4, k=300, beta=0.464):
    Qs = q_star(m)
    print(f"M = {m:g}, rho_c = {k}: Q* = {Qs:.5f}, beta = {beta}")
    for name, (M200, c) in DWARFS.items():
        F = F_isolated(m, k, M200, c)
        x = beta**2 * F * (1 - Qs)
        print(f"  isolated {name:4s}: F(2 kpc) = {F:.6g}  gas-star = {100 * x:.3f}%  v_gas/v_star = {np.sqrt(1 + x):.4f}"
              f"  dwarf-bound cap beta < {np.sqrt(DWARF_BOUND / (F * (1 - Qs))):.4f}")
        for d in (50, 100, 150):
            Fs, pb = F_satellite(m, k, M200, c, d)
            xs = beta**2 * Fs * (1 - Qs)
            print(f"    satellite at {d:3d} kpc (psi_MW = {pb:.4f}): F(2 kpc) = {Fs:.6g}  gas-star = {100 * xs:.3f}%"
                  f"  ({Fs / F:.3f} of isolated)")


def open_region(k=300, ms=(4e-4, 3e-4, 2e-4)):
    """Points below the benchmark M where Cassini and MaNGA allow beta > 1."""
    for m in ms:
        p = cw.point(m, k, False)
        Qs = q_star(m)
        F9 = F_isolated(m, k, *DWARFS["1e9"])
        bD = np.sqrt(DWARF_BOUND / (F9 * (1 - Qs)))
        print(f"open M = {m:g}, rho_c = {k}: psi_sun = {p['psi_sun']:.6g} Q_sun = {p['Q_sun']:.6g} Q_earth = {p['Q_earth']:.6g}"
              f" F_manga5 = {p['F_manga5']:.6g} Q* = {Qs:.6g} beta_C = {p['beta_cassini']:.4g} beta_M = {p['beta_manga']:.4g}"
              f" F150 = {p['F150']:.6g} F_1e9(2) = {F9:.6g} beta_dwarf < {bD:.4f} halo after = {100 * bD**2 * p['F150']:.3f}%")


def window_map(path):
    rows = list(csv.DictReader(open(os.path.join(HERE, "cassini_window_map.csv"))))
    out = []
    for r in rows:
        m, k = float(r["M_over_Mpl"]), float(r["rho_c"])
        Qs = cw.Q_STAR_BENCH * float(r["Q_sun"]) / cw.Q_polytrope(cw.PHI_SUN, 1e-3)
        cap = float(r["beta_cap"])
        F150 = float(r["F150"])
        row = dict(M_over_Mpl=m, rho_c=k, beta_cassini=float(r["beta_cassini"]), beta_manga=float(r["beta_manga"]),
                   beta_cap=cap, Q_star=Qs, F150=F150)
        for name, (M200, c) in DWARFS.items():
            F = F_isolated(m, k, M200, c)
            row[f"F_{name}"] = F
            row[f"dwarf_today_{name}"] = cap**2 * F * (1 - Qs)
            row[f"beta_dwarf_{name}"] = np.sqrt(DWARF_BOUND / (F * (1 - Qs)))
        bD = min(cap, row["beta_dwarf_1e9"], row["beta_dwarf_1e10"])
        row["beta_after_dwarf"] = bD
        row["signal150_after_dwarf"] = bD**2 * F150
        out.append(row)
        print(f"M={m:.3e} rho_c={k:7.1f} cap={cap:.3g} beta_D(1e9)={row['beta_dwarf_1e9']:.3f}"
              f" dwarf today={100 * row['dwarf_today_1e9']:.3g}% halo after={100 * row['signal150_after_dwarf']:.3g}%", flush=True)
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(out[0]), lineterminator="\n")
        w.writeheader()
        for r in out:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})


if __name__ == "__main__":
    if "--map" in sys.argv:
        window_map(os.path.join(HERE, "dwarf_window_map.csv"))
    else:
        benchmark()
        open_region()
