#!/usr/bin/env python3
"""Joint Solar System (Cassini) + galaxy (MaNGA) window for the symmetron.

The two model scales are M (coupling mass, in units of the reduced Planck
mass) and rho_c (the symmetry-breaking density, in units of rho_crit,0).
Every other quantity follows: mu = sqrt(rho_c)/M, the solar and planetary
screening parameters kappa^2 = 6 Phi (Mpl/M)^2, and the force prefactor
(M/Mpl)^2. The paper's benchmark is M = 1e-3, rho_c = 300.

For each (M, rho_c) this solves the Milky Way profile (NFW halo + Hernquist
bulge, optionally + a spherically averaged exponential disk) and reports

  psi_sun   phi/phi_0 at 8 kpc
  Q_sun     solar scalar charge (n = 3 polytrope, as stellar_screening.py)
  Q_earth   Earth's charge (uniform sphere, Phi = 6.95e-10)
  eps       anomalous Sun-planet force 2 beta^2 psi_sun^2 Q_sun Q_earth
  beta_C    Cassini cap: |gamma - 1| ~ 2 eps <= 2.3e-5
  beta_M    MaNGA cap: beta^2 F(5 kpc) (1 - Q*) <= 0.1 in the 2e11 Msun
            sample-floor halo (c = 13.5, bulge 2e9 Msun / 0.55 kpc), the
            paper's convention (MaNGASample.manga_2e11_beta_5kpc); Q* is the
            main-sequence charge 0.12 scaled with M like Q_sun
  signal    outer-halo gas excess beta^2 F(150 kpc) at min(beta_C, beta_M)

Spherically averaging the disk spreads its mass over a shell, which UNDER-
states the density at the Sun's in-plane position, so the disk column is a
conservative (too-weak) estimate of the extra screening.

Usage: python3 solvers/cassini_window.py              scan, writes solvers/cassini_window_output.csv
       python3 solvers/cassini_window.py --benchmark  every paper number at M = 5e-4, rho_c = 300
       python3 solvers/cassini_window.py --map        13 x 11 grid for the window figure (cassini_window_map.csv)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import contextlib
import csv
import io
import os
import sys
import warnings

import numpy as np
from scipy.integrate import solve_bvp, solve_ivp

warnings.filterwarnings("ignore")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with contextlib.redirect_stdout(io.StringIO()):
    from stellar_screening import lane_emden  # noqa: E402

h = 0.674
rhocrit = 2.775e11 * h**2 / 1e9          # Msun / kpc^3
GMc2 = 4.7857e-17                        # G/c^2 in kpc per Msun
CASSINI = 2.3e-5                         # |gamma - 1| (Bertotti et al. 2003)
MANGA = 0.1                              # Delta G / G, gas vs stars
Q_STAR_BENCH = 0.12                      # main-sequence charge at M = 1e-3 (MaNGA cap)
PHI_SUN, PHI_EARTH = 2.12e-6, 6.95e-10
MD, RD = 5e10, 2.6                       # MW stellar disk mass [Msun], scale length [kpc]


def galaxy(M200, c, Mb, ab, disk):
    R200 = (3 * M200 / (4 * np.pi * 200 * rhocrit)) ** (1 / 3)
    rs = R200 / c
    rhos = M200 / (4 * np.pi * rs**3 * (np.log(1 + c) - c / (1 + c)))

    def rho(r):
        out = rhos / ((r / rs) * (1 + r / rs) ** 2)
        if Mb:
            out = out + Mb * ab / (2 * np.pi * r * (r + ab) ** 3)
        if disk:
            out = out + MD * np.exp(-r / RD) / (4 * np.pi * RD**2 * r)
        return out

    def Menc(r):
        x = r / rs
        out = 4 * np.pi * rhos * rs**3 * (np.log(1 + x) - x / (1 + x))
        if Mb:
            out = out + Mb * r**2 / (r + ab) ** 2
        if disk:
            out = out + MD * (1 - (1 + r / RD) * np.exp(-r / RD))
        return out
    return rho, Menc


def profile(m, k, M200=1e12, c=12, Mb=1e10, ab=0.7, disk=False, tol=1e-6, bg=0.0):
    """Field psi = phi/phi_0 around one galaxy. bg = uniform background density in units of
    rho_crit,0 (the cosmic mean, Omega_m, for the v4 map); the far field is then the background
    VEV sqrt(1 - bg/k) instead of 1. bg = 0 reproduces the v1-v3 solver exactly."""
    if bg >= k:
        raise ValueError(f"rho_c = {k} is not above the background {bg}: no broken phase")
    rho, Menc = galaxy(M200, c, Mb, ab, disk)
    rho_c = k * rhocrit
    rho_b = bg * rhocrit
    mu = (1 / 148.37) * np.sqrt(k / 300) * (1e-3 / m)          # 1/kpc
    f = lambda r, y: np.vstack([y[1], -2 / r * y[1] + mu**2 * (((rho(r) + rho_b) / rho_c - 1) * y[0] + y[0] ** 3)])
    v_inf = np.sqrt(1 - bg / k)
    bc = lambda a, b: np.array([a[1], b[0] - v_inf])
    r = np.logspace(-2, np.log10(max(3000, 40 / (mu * v_inf))), 8000)
    g = np.maximum(np.sqrt(np.clip(1 - (rho(r) + rho_b) / rho_c, 0, 1)), 1e-3)  # local-VEV guess
    s = solve_bvp(f, bc, r, np.vstack([g, np.gradient(g, r)]), tol=tol, max_nodes=600000)
    if s.status != 0:
        raise RuntimeError(f"BVP did not converge at M={m}, rho_c={k}: {s.message}")
    F = lambda R: m**2 * s.sol(R)[0] * s.sol(R)[1] * R**2 / (GMc2 * Menc(R))
    return s, F, mu


def Q_polytrope(Phi, m, n=3):
    k2 = 6 * Phi / m**2
    s, x1 = lane_emden(n)
    rr = -x1 / (3 * s.sol(x1)[1])
    f = lambda u, y: [y[1], k2 * rr * max(s.sol(u * x1)[0], 0) ** n * y[0] - 2 * y[1] / u]
    so = solve_ivp(f, [1e-6, 1], [1, 0], rtol=1e-10, atol=1e-14, method="LSODA")
    p, dp = so.y[0, -1], so.y[1, -1]
    return dp / ((p + dp) * k2 / 3)


def Q_uniform(Phi, m):
    k2 = 6 * Phi / m**2
    k = np.sqrt(k2)
    return 1 - 2 * k2 / 5 if k < 1e-3 else 3 / k2 * (1 - np.tanh(k) / k)


def point(m, k, disk):
    s, F, mu = profile(m, k, disk=disk)
    psi = s.sol(8.0)[0]
    Qs, Qe = Q_polytrope(PHI_SUN, m), Q_uniform(PHI_EARTH, m)
    bC = np.sqrt(CASSINI / 2 / (2 * psi**2 * Qs * Qe))
    Qstar = Q_STAR_BENCH * Qs / Q_polytrope(PHI_SUN, 1e-3)
    _, Fm, _ = profile(m, k, 2e11, 13.5, 2e9, 0.55)
    F5 = Fm(5.0)
    bM = np.sqrt(MANGA / ((1 - Qstar) * F5)) if F5 > 0 else np.inf
    cap = min(bC, bM)
    return dict(M_over_Mpl=m, rho_c=k, disk=int(disk), range_kpc=1 / mu,
                z_ssb=(k / 0.315) ** (1 / 3) - 1, psi_sun=psi, Q_sun=Qs, Q_earth=Qe,
                F50=F(50), F150=F(150), F_manga5=F5, beta_cassini=bC, beta_manga=bM, beta_cap=cap,
                binding="Cassini" if bC < bM else "MaNGA", signal150=cap**2 * F(150),
                gas_star=1 / Qs)


if __name__ == "__main__" and not {"--benchmark", "--map"} & set(sys.argv):
    rows = []
    for m in (1e-3, 5e-4, 4e-4, 3e-4, 2e-4):
        for k in (30, 100, 300, 1000):
            for disk in (False, True):
                rows.append(point(m, k, disk))
                r = rows[-1]
                print(f"M={m:.0e} rho_c={k:5d} disk={disk:d} range={r['range_kpc']:6.1f} kpc"
                      f" psi_sun={r['psi_sun']:.2e} Q_sun={r['Q_sun']:.4f} beta_C={r['beta_cassini']:.3g}"
                      f" beta_M={r['beta_manga']:.3f} [{r['binding']}] signal150={100 * r['signal150']:.3f}%"
                      f" F50/F150={r['F50'] / r['F150']:.3f} gas/star={r['gas_star']:.0f}")
    with open(os.path.join(HERE, "cassini_window_output.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})


def benchmark_report(m=5e-4, k=300, beta=0.464):
    """Every number the paper quotes at the Cassini-safe benchmark."""
    from scipy.optimize import brentq
    s, F, mu = profile(m, k)
    rho, _ = galaxy(1e12, 12, 1e10, 0.7, False)
    print(f"benchmark M = {m:g} Mpl, rho_c = {k} rho_crit: range 1/mu = {1 / mu:.3f} kpc, z_SSB = {(k / 0.315) ** (1 / 3) - 1:.3f}")
    print(f"  half-VEV radius {brentq(lambda R: s.sol(R)[0] - 0.5, 1, 1000):.2f} kpc;"
          f" rho = rho_c at {brentq(lambda R: rho(R) - k * rhocrit, 10, 500):.1f} kpc")
    radii = [4, 8, 20, 50, 80, 100, 150, 200, 300]
    Fs = {R: F(R) for R in radii}
    rr = np.logspace(0, 3, 3000)
    Fr = np.array([F(R) for R in rr])
    print(f"  peak F = {Fr.max():.4f} at {rr[Fr.argmax()]:.0f} kpc")
    for R in radii:
        print(f"  r = {R:4d} kpc  psi = {s.sol(R)[0]:.6f}  F = {Fs[R]:.6g}  R(r) = F/F(8) = {Fs[R] / Fs[8]:.4g}"
              f"  gas(beta={beta}) = {100 * beta**2 * Fs[R]:.4f}%")
    Qs = {}
    for name, Phi, n in (("Sun", 2.12e-6, 3), ("K dwarf 0.7", 2.12e-6, 3), ("M dwarf 0.2", 1.93e-6, 1.5), ("M dwarf 0.5", 2.0e-6, 1.5)):
        Qs[name] = Q_polytrope(Phi, m, n)
        print(f"  Q {name:12s} = {Qs[name]:.5f}  (kappa^2 = {6 * Phi / m**2:.2f})  1/Q = {1 / Qs[name]:.2f}")
    Qstar = Q_STAR_BENCH * Qs["Sun"] / Q_polytrope(PHI_SUN, 1e-3)
    print(f"  representative Q* = {Qstar:.5f};  stars at beta: " + ", ".join(f"{R}: {100 * beta**2 * Fs[R] * Qstar:.4f}%" for R in radii))
    _, Fm, _ = profile(m, k, 2e11, 13.5, 2e9, 0.55)
    for R in (2, 5, 10):
        print(f"  MaNGA 2e11 halo F({R} kpc) = {Fm(R):.6f}  -> beta < {np.sqrt(MANGA / ((1 - Qstar) * Fm(R))):.4f}")
    psi = s.sol(8.0)[0]
    print(f"  psi_sun = {psi:.6f}; wide binary (two Sun-like stars) at beta=4: {2 * 16 * psi**2 * Qstar**2:.3e};"
          f" at beta={beta}: {2 * beta**2 * psi**2 * Qstar**2:.3e}")


if __name__ == "__main__" and "--benchmark" in sys.argv:
    benchmark_report()


def window_map(path):
    """Fine (M, rho_c) grid for the paper's window figure."""
    Ms = np.geomspace(2e-4, 2e-3, 13)
    ks = np.geomspace(10, 3000, 11)
    rows = []
    for m in Ms:
        for k in ks:
            try:
                rows.append(point(m, k, False))
            except RuntimeError as e:
                print("skip:", e)
                continue
            r = rows[-1]
            print(f"M={m:.3e} rho_c={k:7.1f} beta_C={r['beta_cassini']:.3g} beta_M={r['beta_manga']:.3g}"
                  f" signal150={100 * r['signal150']:.3g}%", flush=True)
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})


if __name__ == "__main__" and "--map" in sys.argv:
    window_map(os.path.join(HERE, "cassini_window_map.csv"))
