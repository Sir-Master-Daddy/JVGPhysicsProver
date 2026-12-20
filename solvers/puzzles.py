#!/usr/bin/env python3
"""Inputs for Theories/Puzzles.lean: what the Cassini-safe benchmark
(M = 5e-4 M_Pl, rho_c = 300 rho_crit) does to the open puzzles.

  - isolated halos from 1e9 to 1e12 Msun: F(r) = scalar force / Newton per beta^2
    (the field is pinned to its vacuum value far away, i.e. a field/void galaxy)
  - the Milky Way interior (F, psi at 1, 2, 5 kpc) for cusp-core / Cepheid hosts
  - the Newtonian acceleration at 150 kpc, for the MOND comparison
  - the minimum of F over every profile (sign of the force)

Usage: python3 solvers/puzzles.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cassini_window as cw  # noqa: E402

M, K = 5e-4, 300
HALOS = [("MW 1e12", 1e12, 12, 1e10, 0.7), ("2e11", 2e11, 13.5, 2e9, 0.55),
         ("1e11", 1e11, 14, 0, 0), ("1e10 dwarf", 1e10, 15, 0, 0), ("1e9 dwarf", 1e9, 17, 0, 0)]
G_KPC = 4.30091e-6          # kpc (km/s)^2 / Msun
KMS2_KPC_TO_SI = 1e6 / 3.0857e19

if __name__ == "__main__":
    print(f"benchmark M = {M:g} Mpl, rho_c = {K} rho_crit = {K * cw.rhocrit:.4g} Msun/kpc^3")
    for name, M200, c, Mb, ab in HALOS:
        s, F, mu = cw.profile(M, K, M200, c, Mb, ab)
        rr = np.logspace(-1, np.log10(300), 400)
        Fr = np.array([F(R) for R in rr])
        row = "  ".join(f"r={R:g}: psi={s.sol(R)[0]:.6f} F={F(R):.6g}" for R in (0.5, 1, 2, 5, 150))
        print(f"{name:11s} {row}")
        print(f"{'':11s} min F(0.1-300 kpc) = {Fr.min():.3g} (>0: attractive everywhere);"
              f" F(2)/F(0.5) = {F(2) / F(0.5):.4f}")
    _, Menc = cw.galaxy(1e12, 12, 1e10, 0.7, False)
    gN = G_KPC * Menc(150) / 150**2 * KMS2_KPC_TO_SI
    print(f"MW Newtonian acceleration at 150 kpc: g_N = {gN:.4g} m/s^2 (MOND a0 = 1.2e-10)")
