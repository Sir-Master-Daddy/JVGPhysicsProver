#!/usr/bin/env python3
"""Cusp-core check: can the scalar make a cuspy halo LOOK cored?

Gas rotation measures v^2 = G M(r) (1 + beta^2 F(r)) / r, so an observer using
Newton infers M_app = M (1 + beta^2 F). If F rises steeply through the inner
kpc (a partly screened dwarf centre), M_app grows faster than M and the
inferred density slope d ln rho_app / d ln r is flatter than the true one --
the chameleon mechanism of Lombriser & Penarrubia (2015). Stars are screened,
so stellar kinematics see the true (cuspy) mass.

For isolated NFW dwarfs (1e9, 1e10, 1e11 Msun) at M = 5, 4, 3, 2 x 1e-4 M_Pl
(rho_c = 300) this prints the true and apparent slope at r = 0.5 kpc, for the
benchmark beta = 0.464 and for couplings that raise gravity at 2 kpc by
10%, 30% and 100% (beta^2 F(2 kpc) = 0.1, 0.3, 1). Observed dwarf cores:
mean slope -0.32 +- 0.24 (Oh et al. 2015, LITTLE THINGS).

Usage: python3 solvers/cusp_core.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cassini_window as cw  # noqa: E402

HALOS = ((1e9, 17), (1e10, 15), (1e11, 14))


def apparent_slope(m, k, M200, c, b2, r0=0.5):
    _, F, _ = cw.profile(m, k, M200, c, 0, 0)
    rho, Menc = cw.galaxy(M200, c, 0, 0, False)
    r = np.logspace(np.log10(0.2), np.log10(3), 400)
    Fr = np.array([F(x) for x in r])
    Mapp = Menc(r) * (1 + b2 * Fr)
    g_app = np.gradient(np.log(np.gradient(Mapp, r) / r**2), np.log(r))
    g_true = np.gradient(np.log(rho(r)), np.log(r))
    i = np.argmin(abs(r - r0))
    return g_true[i], g_app[i], F(2.0)


if __name__ == "__main__":
    worst = -9
    for m in (5e-4, 4e-4, 3e-4, 2e-4):
        for M200, c in HALOS:
            _, _, F2 = apparent_slope(m, 300, M200, c, 0)
            cases = [("benchmark beta=0.464", 0.464**2)] if m == 5e-4 else []
            cases += [(f"beta^2 F(2)={t:g}", t / F2) for t in (0.1, 0.3, 1.0)]
            for lab, b2 in cases:
                gt, ga, _ = apparent_slope(m, 300, M200, c, b2)
                worst = max(worst, ga)
                print(f"M={m:.0e} halo={M200:.0e} {lab:22s} beta={np.sqrt(b2):8.3g}  true slope {gt:+.3f}"
                      f"  apparent {ga:+.3f}  flattening {ga - gt:+.3f}")
    print(f"flattest apparent slope anywhere: {worst:+.3f} (observed cores: -0.32 +- 0.24)")
