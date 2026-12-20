#!/usr/bin/env python3
"""Regenerate the paper's two figures from the library's own solvers.

  paper/figures/fig1_halo_profile_force_ratio.pdf
      left:  solved symmetron profile psi(r) = phi/phi_0 at the Cassini-safe
             benchmark M = 5e-4 Mpl, rho_c = 300 rho_crit (cassini_window.py)
      right: unit-coupling fifth-force ratio F(r) = a_phi/a_N at beta = 1,
             with the Table I radii marked
  paper/figures/fig2_cevns_recoil_tilt.pdf
      Q_W^2-weighted CsI rate shift vs recoil energy at the island
      (g_B, m_B) = (3.3e-5, 100 MeV) (param_scan.csi_qw = TiltPort.csiQW),
      with the Table II points as squares
  paper/figures/fig3_cassini_window.pdf
      maximum outer-halo gas excess allowed by Cassini and MaNGA over the
      (M, rho_c) plane (cassini_window.py --map -> cassini_window_map.csv)

Usage: python3 solvers/make_figures.py      (needs numpy, scipy, matplotlib)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import contextlib
import io
import os
import runpy
import sys

import numpy as np
import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper", "figures")
sys.path.insert(0, HERE)

plt.rcParams.update({"font.family": "serif", "font.size": 9, "axes.linewidth": 0.6,
                     "xtick.direction": "in", "ytick.direction": "in",
                     "xtick.top": True, "ytick.right": True, "pdf.fonttype": 42})


def fig1():
    import cassini_window as cw
    from scipy.optimize import brentq
    sol, Ff, _ = cw.profile(5e-4, 300)                   # Cassini-safe benchmark
    rho, _ = cw.galaxy(1e12, 12, 1e10, 0.7, False)
    rho_c = 300 * cw.rhocrit
    ratio = lambda R: (Ff(R), sol.sol(R)[0])
    r_half = brentq(lambda R: sol.sol(R)[0] - 0.5, 1, 1000)
    r_cross = brentq(lambda R: rho(R) - rho_c, 10, 500)

    r = np.logspace(0, np.log10(1000), 600)
    psi = sol.sol(r)[0]
    F = np.array([ratio(R)[0] for R in r])
    table_r = [4, 8, 20, 50, 80, 100, 150]
    table_F = [ratio(R)[0] for R in table_r]

    fig, (a, b) = plt.subplots(1, 2, figsize=(7.0, 2.6), constrained_layout=True)
    a.semilogx(r, psi, color="#1f4e79", lw=1.3)
    a.axvline(r_half, color="0.4", ls="--", lw=0.7)
    a.axvline(r_cross, color="0.4", ls=":", lw=0.8)
    a.axhline(0.5, color="0.75", lw=0.5)
    a.text(r_half * 0.93, 0.95, f"half VEV\n{r_half:.1f} kpc", ha="right", va="top", fontsize=7.5)
    a.text(r_cross * 1.08, 0.08, rf"$\rho=\rho_c$" + f"\n{r_cross:.0f} kpc", ha="left", va="bottom", fontsize=7.5)
    a.set_xlim(1, 1000)
    a.set_ylim(0, 1.05)
    a.set_xlabel(r"$r$ [kpc]")
    a.set_ylabel(r"$\phi(r)/\phi_0$")

    b.semilogx(r, F, color="#8b0a3a", lw=1.3)
    b.plot(table_r, table_F, "s", ms=3.5, mfc="white", mec="#8b0a3a", mew=0.9)
    b.set_xlim(1, 1000)
    b.set_ylim(0, None)
    b.set_xlabel(r"$r$ [kpc]")
    b.set_ylabel(r"$F(r)=a_\phi/a_N$ at $\beta=1$")
    path = os.path.join(OUT, "fig1_halo_profile_force_ratio.pdf")
    fig.savefig(path)
    print(f"{path}: half-VEV {r_half:.2f} kpc, rho=rho_c at {r_cross:.1f} kpc,"
          f" F(150 kpc) = {ratio(150)[0]:.4f}, peak F = {F.max():.4f} at {r[F.argmax()]:.0f} kpc")


def fig2():
    with contextlib.redirect_stdout(io.StringIO()):
        import param_scan as ps
    g, m = 3.3e-5, 0.100
    T = np.linspace(0.5, 60, 400)                       # keV
    d = np.array([ps.csi_qw(g, m, t * 1e-6) for t in T]) * 100
    tk = [1, 5, 10, 15, 20, 30, 50]
    dk = [ps.csi_qw(g, m, t * 1e-6) * 100 for t in tk]

    fig, a = plt.subplots(figsize=(3.4, 2.5), constrained_layout=True)
    a.plot(T, d, color="#1f4e79", lw=1.3)
    a.plot(tk, dk, "s", ms=3.5, mfc="white", mec="#1f4e79", mew=0.9)
    a.set_xlim(0, 60)
    a.set_xlabel(r"nuclear recoil $T$ [keV]")
    a.set_ylabel(r"$\delta\sigma/\sigma_{\rm SM}$ [%] (CsI)")
    path = os.path.join(OUT, "fig2_cevns_recoil_tilt.pdf")
    fig.savefig(path)
    print(f"{path}: " + ", ".join(f"{t} keV {v:.2f}%" for t, v in zip(tk, dk)))


def fig3():
    import csv
    rows = list(csv.DictReader(open(os.path.join(HERE, "cassini_window_map.csv"))))
    Ms = sorted({float(r["M_over_Mpl"]) for r in rows})
    ks = sorted({float(r["rho_c"]) for r in rows})
    d = {(float(r["M_over_Mpl"]), float(r["rho_c"])): r for r in rows}
    S = np.array([[100 * float(d[(m, k)]["signal150"]) for m in Ms] for k in ks])
    B = np.array([[d[(m, k)]["binding"] == "MaNGA" for m in Ms] for k in ks])
    fig, a = plt.subplots(figsize=(3.4, 2.9), constrained_layout=True)
    pc = a.pcolormesh(Ms, ks, np.log10(np.clip(S, 1e-3, 100)), shading="gouraud", cmap="viridis", vmin=-3, vmax=2)
    cs = a.contour(Ms, ks, S, levels=[1, 20], colors=["white", "white"], linestyles=["--", "-"], linewidths=0.9)
    a.clabel(cs, fmt={1: "1%", 20: "20%"}, fontsize=6.5)
    a.contourf(Ms, ks, B.astype(float), levels=[0.5, 1.5], colors="none", hatches=["////"])
    a.plot([5e-4], [300], marker="*", ms=9, mfc="#ffcc00", mec="k", mew=0.6, ls="none")
    a.plot([1e-3], [300], marker="x", ms=6, mec="#ff5050", mew=1.4, ls="none")
    a.annotate("benchmark", (5e-4, 300), (5.6e-4, 560), fontsize=6.5, bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.8))
    a.annotate("v3 (excluded)", (1e-3, 300), (8.2e-4, 150), fontsize=6.5, bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.8))
    a.text(2.1e-4, 11.5, "MaNGA hosts\nself-screen", fontsize=6.5, bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.8))
    a.text(1.05e-3, 1500, "Cassini\nbinds", fontsize=6.5, bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.8))
    a.set_xscale("log"); a.set_yscale("log")
    a.set_xticks([2e-4, 5e-4, 1e-3, 2e-3])
    a.set_xticklabels([r"$2\times10^{-4}$", r"$5\times10^{-4}$", r"$10^{-3}$", r"$2\times10^{-3}$"])
    a.minorticks_off()
    a.set_xlabel(r"$M/M_{\rm Pl}$")
    a.set_ylabel(r"$\rho_c/\rho_{{\rm crit},0}$")
    cb = fig.colorbar(pc, ax=a, pad=0.02)
    cb.set_label(r"max gas excess at 150 kpc, $\log_{10}$[%]")
    path = os.path.join(OUT, "fig3_cassini_window.pdf")
    fig.savefig(path)
    print(f"{path}: {len(rows)} grid points")


def fig4():
    import csv
    rows = list(csv.DictReader(open(os.path.join(HERE, "dwarf_window_map.csv"))))
    Ms = sorted({float(r["M_over_Mpl"]) for r in rows})
    ks = sorted({float(r["rho_c"]) for r in rows})
    d = {(float(r["M_over_Mpl"]), float(r["rho_c"])): r for r in rows}
    T = np.array([[100 * float(d[(m, k)]["dwarf_today_1e9"]) for m in Ms] for k in ks])
    A = np.array([[100 * float(d[(m, k)]["signal150_after_dwarf"]) for m in Ms] for k in ks])
    fig, axs = plt.subplots(1, 2, figsize=(6.8, 2.9), constrained_layout=True)
    box = dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.8)
    for a, Z, lev, lab, title in ((axs[0], T, [10], {10: "10%"}, r"(a) dwarf gas$-$star $\Delta G/G$ allowed today"),
                                  (axs[1], A, [1], {1: "1%"}, r"(b) 150 kpc gas excess after a dwarf null")):
        pc = a.pcolormesh(Ms, ks, np.log10(np.clip(Z, 1e-3, 1e3)), shading="gouraud", cmap="viridis", vmin=-3, vmax=3)
        cs = a.contour(Ms, ks, Z, levels=lev, colors="white", linewidths=0.9)
        a.clabel(cs, fmt=lab, fontsize=6.5)
        a.plot([5e-4], [300], marker="*", ms=9, mfc="#ffcc00", mec="k", mew=0.6, ls="none")
        a.set_xscale("log"); a.set_yscale("log")
        a.set_xticks([2e-4, 5e-4, 1e-3, 2e-3])
        a.set_xticklabels([r"$2\times10^{-4}$", r"$5\times10^{-4}$", r"$10^{-3}$", r"$2\times10^{-3}$"])
        a.minorticks_off()
        a.set_xlabel(r"$M/M_{\rm Pl}$")
        a.set_title(title, fontsize=8)
    axs[0].set_ylabel(r"$\rho_c/\rho_{{\rm crit},0}$")
    axs[0].text(2.1e-4, 12, "open region:\nno current bound", fontsize=6.5, bbox=box)
    cb = fig.colorbar(pc, ax=axs, pad=0.02)
    cb.set_label(r"$\log_{10}$[%]")
    path = os.path.join(OUT, "fig4_dwarf_window.pdf")
    fig.savefig(path)
    print(f"{path}: {len(rows)} grid points")


def fig8():
    """Island signal vs measurement precision.

    Every number is one the paper already states:
      signal   CsI event rate +3.0..4.0% by threshold (CEvNSRate.csi_rate_*keV),
               Ge shift <= 5.02% (NeutrinoData2026.ge_shift_le_q0)
      1 sigma  COHERENT Ge 2026 sqrt(0.10^2+0.10^2) = 14.1% (LegacyPort.gemini_total_14pct),
               CONUS+ 155/1701 = 9.1% statistical only (NeutrinoData2026.not_decisive),
               NUCLEUS ~20% projected (nucleus2026, cited, not derived)
      3 sigma  statistics-only N = 9/delta^2 (LegacyPort.three_sigma_budget), i.e.
               sigma <= delta/3: 1.0..1.33% for CsI, 1.67% for Ge
    """
    rows = [  # label, 1-sigma [%], hatched = projection
        ("COHERENT Ge (2026)", 100 * np.sqrt(0.10**2 + 0.10**2), False),
        ("CONUS+ Ge (stat. only)", 100 * 155 / 1701, False),
        ("NUCLEUS (projected)", 20.0, True),
    ]
    csi_lo, csi_hi, ge = 3.0, 4.0, 5.02

    fig, a = plt.subplots(figsize=(3.4, 2.2), constrained_layout=True)
    a.axvspan(csi_lo, csi_hi, color="#7fa7d6", alpha=0.55, lw=0, zorder=3)
    a.axvline(ge, color="#1f4e79", lw=0.9, ls="--", zorder=4)
    y = np.arange(len(rows))[::-1] + 1
    for yi, (lab, s, proj) in zip(y, rows):
        a.barh(yi, s, height=0.55, color="white" if proj else "#9a9a9a",
               edgecolor="#555555", hatch="////" if proj else None, lw=0.6, zorder=2)
        a.text(s + 0.3, yi, f"{s:.1f}%", va="center", fontsize=7)
    a.barh(0, csi_hi / 3 - csi_lo / 3, left=csi_lo / 3, height=0.55,
           color="#1f4e79", zorder=2)
    a.plot([ge / 3], [0], "|", color="#1f4e79", ms=7, mew=1.2, zorder=3)
    a.text(ge + 0.6, 0, "CsI 1.0–1.3%, Ge 1.7%", va="center", fontsize=7)
    a.set_yticks(list(y) + [0])
    a.set_yticklabels([r[0] for r in rows] + [r"needed for $3\sigma$"], fontsize=7)
    a.tick_params(axis="y", which="both", length=0, right=False)
    a.set_xlim(0, 25)
    a.set_ylim(-0.6, len(rows) + 0.7)
    a.text((csi_lo + csi_hi) / 2, len(rows) + 0.45, "CsI", ha="center", va="center",
           fontsize=7, color="#1f4e79")
    a.text(ge + 0.3, len(rows) + 0.45, "Ge", ha="left", va="center",
           fontsize=7, color="#1f4e79")
    a.set_xlabel(r"$1\sigma$ precision or island shift [%]")
    path = os.path.join(OUT, "fig8_cevns_precision.pdf")
    fig.savefig(path)
    print(f"{path}: " + ", ".join(f"{r[0]} {r[1]:.2f}%" for r in rows)
          + f"; 3sigma CsI {csi_lo/3:.2f}-{csi_hi/3:.2f}%, Ge {ge/3:.2f}%")


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    only = sys.argv[1:]
    for name, fn in [("fig1", fig1), ("fig2", fig2), ("fig3", fig3),
                     ("fig4", fig4), ("fig8", fig8)]:
        if not only or name in only:
            fn()
