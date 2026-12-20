#!/usr/bin/env python3
"""The U(1)_{B-L} plane from the constraints the paper encodes (Dec 2, 2026; outside review 4, point 4.8).

Drawn from archived data and the paper's own formulas only:
  * SN 1987A: the cooling and LESNe excluded regions, polygons read from the vector paths of
    arXiv:2610.35379v1 Fig. 5 (solvers/sn1987a_bl_*_poly.csv, digitize_curves.py).
  * NA64: the unbroken-B-L 90% limit, read from the vector path of arXiv:2606.17320v2 Fig. 6
    (solvers/fig6_top_curve_points.csv), weakened by sqrt(1.25) for heavy Majorana right-handed
    neutrinos (NA64Condition: invisible branching 0.75 -> 0.60).
  * CEvNS on germanium: COHERENT Ge-Mini (0.98 +/- 0.14 of SM) and CONUS+ (1565 +/- 155 observed vs
    1701 +/- 198 expected), the same total chi^2 <= 2.7055 criterion as NeutrinoData2026.chi2Ge_lt,
    with the paper's shift formula at q -> 0 (the largest shift, so the strictest curve).
Limits the paper cites but does not re-derive (beam dumps, BaBar, LHCb, KLOE, the CsI rate analyses)
are not drawn.

Output: paper/figures/fig7_bl_plane.pdf and the margins at the island point on stdout.
Usage: python3 solvers/bl_exclusion.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import math
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "..", "paper", "figures")
G_F, S2W, T95 = 1.1663788e-5, 0.2312, 2.7055
N_GE, Z_GE = 40.63, 32.0
ISLAND = (100.0, 3.3e-5)          # (m_B MeV, g_B)


def read(name):
    rows = []
    with open(os.path.join(HERE, name)) as fh:
        for line in fh:
            if line.startswith("#") or not line.strip() or line[0].isalpha():
                continue
            rows.append([float(x) for x in line.split(",")])
    return np.array(rows)


def chi2_ge(x):
    return (x - 0.98) ** 2 / 0.02 + (1701 * x - 1565) ** 2 / (155 ** 2 + (198 * x) ** 2)


def x_max():
    lo, hi = 1.0, 2.0
    for _ in range(100):
        mid = (lo + hi) / 2
        (lo, hi) = (mid, hi) if chi2_ge(mid) <= T95 else (lo, mid)
    return lo


def g_ge(m_mev, xm):
    m = m_mev * 1e-3
    qw = N_GE - (1 - 4 * S2W) * Z_GE
    return math.sqrt((xm - 1) * G_F * m ** 2 * qw / (2 * math.sqrt(2) * (N_GE + Z_GE)))


def main():
    cool, lesne = read("sn1987a_bl_cooling_poly.csv"), read("sn1987a_bl_lesne_poly.csv")
    na = read("fig6_top_curve_points.csv")
    na_m, na_g = na[:, 0] * 1e3, na[:, 1] * math.sqrt(1.25)
    xm = x_max()
    ms = np.logspace(0, 3, 300)
    ge = np.array([g_ge(m, xm) for m in ms])

    fig, ax = plt.subplots(figsize=(3.4, 3.3), constrained_layout=True)
    ax.fill(lesne[:, 0], lesne[:, 1], color="#9ecae1", lw=0, alpha=0.8, label="SN 1987A LESNe")
    ax.fill(cool[:, 0], cool[:, 1], facecolor="none", edgecolor="#1a9641", lw=1.0, label="SN 1987A cooling")
    ax.fill_between(na_m, na_g, 1e-2, color="#f4a582", alpha=0.7, lw=0, label=r"NA64 ($\times\sqrt{1.25}$)")
    ax.fill_between(ms, ge, 1e-2, color="#bdbdbd", alpha=0.6, lw=0, label=r"CE$\nu$NS Ge (2026)")
    ax.plot(*ISLAND, "*", color="k", ms=9, label="island point")
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xlim(1, 1000); ax.set_ylim(1e-12, 1e-3)
    ax.set_xlabel(r"$m_B$ [MeV]"); ax.set_ylabel(r"$g_B$")
    ax.legend(frameon=False, fontsize=6.5, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2)
    fig.savefig(os.path.join(FIG, "fig7_bl_plane.pdf"))

    g_na_100 = float(np.interp(math.log10(100), np.log10(na_m), np.log10(na_g)))
    print(f"Ge chi2 <= {T95}: rate up to {xm:.5f} x SM; Ge limit at 100 MeV g < {g_ge(100, xm):.3g} "
          f"(island 3.3e-5: margin {g_ge(100, xm) / 3.3e-5:.2f}); NA64 (broken) at 100 MeV g < {10 ** g_na_100:.3g} "
          f"(margin {10 ** g_na_100 / 3.3e-5:.2f})")


if __name__ == "__main__":
    main()
