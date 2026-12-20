#!/usr/bin/env python3
"""Figures and profile table for paper v4 (allowed-region map, no benchmark).

  paper/figures/fig5_allowed_map.pdf
      (a) largest allowed Milky Way gas excess at 150 kpc, log10 of the percentage,
          over (M, rho_c); orange line = boundary between dwarf-bound (left) and LLR-bound (right) points;
          white dashed/solid = 1%/10%; grey dotted + hatched = beyond the isolation limit (range above
          half the M31 distance, rule E2); magenta dash-dot = excess 100% (not a perturbation beyond it);
          dots = row maxima (rule R1 of scripts/gen_map_headline.py)
      (b) the row maximum against M, coloured by the binding test
  paper/figures/fig6_map_profiles.pdf
      R(r) = F(r)/F(150 kpc) and psi(r) at the row maxima of the three rows around the
      Solar System boundary (the first row whose maximum is LLR-bound, and its two
      neighbours) -- a display rule, not a benchmark.
Prints the radial table used in the paper (also written to solvers/map_figure_output.txt).

Usage: python3 solvers/map_figure.py   (reads solvers/benchmark_map.json, solvers/map_headline.json)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import os
import sys

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
FIG = os.path.join(HERE, "..", "paper", "figures")
plt.rcParams.update({"font.family": "serif", "font.size": 9, "axes.linewidth": 0.6,
                     "xtick.direction": "in", "ytick.direction": "in"})
INK, LLRC, DWC = "#222222", "#2a6fb0", "#c0602a"

mp = json.load(open(os.path.join(HERE, "benchmark_map.json")))
hd = json.load(open(os.path.join(HERE, "map_headline.json")))
pts = [p for p in mp["points"] if p["ok"]]
Ms = sorted({p["M"] for p in pts})
Ks = sorted({p["rho_c"] for p in pts})
S = np.full((len(Ks), len(Ms)), np.nan)
D = np.zeros_like(S, dtype=bool)
ISO = np.zeros_like(S)
for p in pts:
    i, j = Ms.index(p["M"]), Ks.index(p["rho_c"])
    S[j, i] = np.log10(100 * p["signal150"])
    D[j, i] = p["binding"].startswith("dwarfs")
    ISO[j, i] = float(p.get("isolated", True))

fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9), constrained_layout=True)
x, y = np.array(Ms) * 1e4, np.array(Ks)
pc = ax[0].pcolormesh(x, y, S, shading="nearest", cmap="viridis", vmin=-4, vmax=4, edgecolors="face", rasterized=True)
cs = ax[0].contour(x, y, S, levels=[0, 1], colors="white", linewidths=[0.8, 0.8], linestyles=["--", "-"])
ax[0].contour(x, y, D.astype(float), levels=[0.5], colors=[DWC], linewidths=1.4)
ax[0].contour(x, y, ISO, levels=[0.5], colors=["0.75"], linewidths=1.0, linestyles=[":"])
# Zones (referee request, Dec 2 2026): hatched = beyond the isolation limit (lone-galaxy profile not
# valid, exploratory); magenta dash-dot = allowed excess equal to gravity (100%), beyond which the
# scalar is not a perturbation and the fixed-profile, equilibrium modelling is not self-consistent.
ax[0].contourf(x, y, 1 - ISO, levels=[0.5, 1.5], colors="none", hatches=["////"])
ax[0].contour(x, y, S, levels=[2], colors=["#ff4fd8"], linewidths=1.1, linestyles=["-."])
for r in hd["rows"]:
    ax[0].plot(r["M"] * 1e4, r["rho_c"], ".", color="white", ms=2.5)
ax[0].set_yscale("log")
ax[0].set_xlabel(r"$M\ [10^{-4}M_{\rm Pl}]$")
ax[0].set_ylabel(r"$\rho_c\ [\rho_{\rm crit,0}]$")
ax[0].set_title("(a) largest allowed gas excess at 150 kpc", fontsize=9)
cb = fig.colorbar(pc, ax=ax[0], pad=0.01)
cb.set_label(r"$\log_{10}$ (excess / %)")

rows = hd["rows"]
for r in rows:
    c = LLRC if r["binding"].startswith("LLR") else DWC
    ax[1].plot(r["M"] * 1e4, 100 * r["row_cap"], "o", ms=3, color=c,
               mfc=c if r["isolated"] else "none")
ax[1].plot([r["M"] * 1e4 for r in rows], [100 * r["row_cap"] for r in rows], "-", lw=0.6, color=INK, zorder=0)
ax[1].set_yscale("log")
ax[1].axhline(1, color=INK, lw=0.5, ls=":")
ax[1].axhline(100, color="#ff4fd8", lw=0.9, ls="-.")
ax[1].text(3.95, 130, "excess = gravity", color="#ff4fd8", fontsize=6.5, ha="right")
ax[1].set_xlabel(r"$M\ [10^{-4}M_{\rm Pl}]$")
ax[1].set_ylabel(r"max over $\rho_c$ of the excess (%)")
ax[1].set_title("(b) row maximum and binding test", fontsize=9)
ax[1].plot([], [], "o", color=LLRC, ms=3, label="lunar laser ranging binds")
ax[1].plot([], [], "o", color=DWC, ms=3, label="dwarf gas-star data bind")
ax[1].plot([], [], "o", color=LLRC, mfc="none", ms=3, label="beyond isolation limit")
ax[1].legend(frameon=False, fontsize=7.5, loc="upper right")
fig.savefig(os.path.join(FIG, "fig5_allowed_map.pdf"))

# ---- profiles at the three rows around the Solar System boundary
import cassini_window as cw  # noqa: E402
from benchmark_select import BG  # noqa: E402

i0 = next(g for g in hd["regions"] if g["name"] == "llr")["M0"]
k0 = [r["i"] for r in rows if r["M"] == i0][0]
sel = [rows[k] for k in (k0 - 1, k0, k0 + 1)]
radii = [8, 20, 50, 80, 100, 150, 200]
lines = []
fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.6), constrained_layout=True)
rr = np.logspace(0, np.log10(400), 400)
for r, col in zip(sel, ["#7b3294", INK, "#008837"]):
    s, F, mu = cw.profile(r["M"], r["rho_c"], tol=1e-9, bg=BG)
    F150 = float(F(150.0))
    R = [float(F(q)) / F150 for q in radii]
    psi = s.sol(rr)[0]
    half = float(rr[np.argmax(psi >= 0.5)])
    lab = rf"$M={r['M']*1e4:.4g}$, $\rho_c={r['rho_c']:.3g}$"
    ax[0].plot(rr, psi, color=col, lw=1, label=lab)
    ax[1].plot(rr, [float(F(q)) / F150 for q in rr], color=col, lw=1)
    lines.append(f"{r['point']} M={r['M']:.4e} rho_c={r['rho_c']:g} range={r['range_kpc']:.1f} kpc half-VEV={half:.1f} kpc "
                 f"psi_sun={float(s.sol(8.0)[0]):.3e} F150={F150:.4e} | R(" + ",".join(map(str, radii)) + ") = "
                 + " ".join(f"{v:.4f}" for v in R) + f" | peak R={max(float(F(q)) for q in rr)/F150:.3f} at "
                 f"{rr[int(np.argmax([float(F(q)) for q in rr]))]:.0f} kpc")
for a in ax:
    a.set_xscale("log")
    a.set_xlabel("Galactocentric radius $r$ [kpc]")
ax[0].set_ylabel(r"$\phi/\phi_0$")
ax[1].set_ylabel(r"$R(r)=F(r)/F(150\,{\rm kpc})$")
ax[0].legend(frameon=False, fontsize=7)
fig.savefig(os.path.join(FIG, "fig6_map_profiles.pdf"))
open(os.path.join(HERE, "map_figure_output.txt"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
