#!/usr/bin/env python3
"""Lunar laser ranging (Earth-Moon equivalence principle) check of the scalar window.

The paper's two-body formula gives each body an extra pull toward the Sun of
2 beta^2 psi_sun^2 Q_sun Q_i. Earth (Q = 0.9934) and Moon (Q = 0.9997) differ,
so they fall toward the Sun at different rates:
    Delta a / a = 2 beta^2 psi_sun^2 Q_sun (Q_Moon - Q_Earth).
LLR measures (-3 +- 5) x 1e-14 (as used in arXiv:2405.14638); |Delta a/a| <= 1.3e-13
(2 sigma) is required here. Uniform-sphere charges (cassini_window.Q_uniform);
Earth's central concentration only enlarges the difference (n = 1 polytrope: 0.0079).

Usage: python3 solvers/llr_check.py   (reads cassini_window_output.csv)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cassini_window as cw  # noqa: E402

PHI_MOON = 3.139e-11
LLR = 1.3e-13


def main():
    print("M/Mpl  rho_c disk  psi_sun   Q_sun  Q_M-Q_E  beta_Cassini beta_LLR  dA/A@beta=0.464  halo150 at cap  dwarf 2b^2 at cap")
    for r in csv.DictReader(open(os.path.join(HERE, "cassini_window_output.csv"))):
        m, psi, qs = float(r["M_over_Mpl"]), float(r["psi_sun"]), float(r["Q_sun"])
        dq = cw.Q_uniform(PHI_MOON, m) - cw.Q_uniform(cw.PHI_EARTH, m)
        bl = np.sqrt(LLR / (2 * psi ** 2 * qs * dq))
        b = min(bl, float(r["beta_cap"]))
        da = 2 * 0.464 ** 2 * psi ** 2 * qs * dq
        print(f"{m:.0e} {r['rho_c']:>5} {r['disk']:>3}  {psi:.2e} {qs:.4f} {dq:.2e}  {float(r['beta_cassini']):9.3g}  {bl:8.2e}   {da:.2e}        {b * b * float(r['F150']):.2e}       {2 * b * b:.1e}")


if __name__ == "__main__":
    main()
