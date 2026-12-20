#!/usr/bin/env python3
"""Benchmark selection by a stated rule, with no hand-picked numbers (PATTERNS.md, Benchmark rule).

Rule (fixed before the run, Nov 25 2026; E1-E2 added Nov 27 2026):
  E1. Every field profile includes the cosmic mean matter density Omega_m rho_crit as a
      uniform background (far field = sqrt(1 - Omega_m/rho_c)), and the rho_c grid runs
      down to the last 1/8-dex step above Omega_m.
  E2. A point whose range (in that background) exceeds half the Milky Way-M31 distance is
      computed but flagged isolated=False: a lone-galaxy profile is not valid there.
  1. Every measurement enters as a Gaussian, central value mu and error sigma as
     published. The model prediction is linear in b = beta^2: pred = k b.
  2. Each measurement gives a one-sided 95% profile-likelihood upper limit on b
     (Delta chi^2 = z^2 = 1.6449^2 = 2.7055, b >= 0).
  3. Where the sign of a prediction is derived (LLR), it is used. Where it is not
     (Cassini), the stricter of the two signs is used.
  4. Where several analyses or readings of the same data exist (five LLR
     solutions; WLM read at r_h or at the outer bin, by Leaman or MeerKAT), the strictest one
     binds: the benchmark must pass every one of them.
  5. MaNGA is a published upper bound (Delta G/G < 0.1), used as a hard cap.
  6. b_lim(M, rho_c) = the smallest of the limits. The benchmark is the grid point
     with the largest Prediction I signal b_lim * F(150 kpc); beta is sqrt(b_lim)
     rounded DOWN to 3 decimals, so it stays allowed.
  7. The grid must contain the optimum in its interior; if the best point is on an
     edge the grid is extended and the run repeated.

The Lean file JVGPhysicsProver/Theories/BenchmarkSelect.lean is generated from the
JSON output (scripts/gen_benchmark_lean.py) and re-proves rules 2-6 for every
grid point from the solver outputs.

LLR prediction sign: the anomalous pull on body i toward the Sun is
2 beta^2 psi^2 Q_sun Q_i, so Delta(m_g/m_i)_EM = 2 beta^2 psi^2 Q_sun (Q_E - Q_M) < 0
(the Moon is less screened). All three LLR papers report Earth minus Moon.

Usage: python3 solvers/benchmark_select.py OUT.json [--grid coarse|map|fine:...] [--jobs N] [--shard i/n]
       python3 solvers/benchmark_select.py OUT.json --relimit IN.json   (new data, stored profiles)
       python3 solvers/benchmark_select.py OUT.json --merge PART1.json PART2.json ...

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

T95 = 2.7055                    # (Phi^-1(0.95))^2, one-sided 95% CL
BG = 0.315                      # cosmic mean matter density / rho_crit,0 (Planck 2018 Omega_m; Lean Omega_m)
D_M31 = 785.0                   # kpc, McConnachie+2005 (MNRAS 356, 979)
RANGE_MAX = D_M31 / 2           # isolated-galaxy validity: range below half the M31 distance
PHI_MOON = 3.139e-11
# Delta(m_g/m_i)_EM = Earth - Moon, (mu, sigma)
LLR = [("2609.15303 EPM21", 0.900e-14, 3.183e-14),
       ("2609.15303 INPOP21", 0.496e-14, 3.624e-14),
       ("2609.15303 DE430", 2.669e-14, 7.048e-14),
       ("2012.12032 Biskupek+2020", -2.1e-14, 2.4e-14),
       ("1203.2150 Williams+2012", -0.8e-13, 1.3e-13)]
CASSINI = (2.1e-5, 2.3e-5)      # gamma - 1, Bertotti+2003
MANGA_MAX = 0.1                 # Landim+2024
# PATTERNS.md test 1, Result v0: (name, log M_halo, r kpc, D_obs, sigma)
# WLM (Leaman readings): the pre-registered error sigma = 0.20 (PATTERNS.md test 1, Nov 24 2026).
# Primary again since Dec 2 2026 (referee concern: rule W1 was chosen after the data were seen;
# the pre-registered rule is also the stricter one). Rule W1 (measured scatter, 0.25 / 0.23,
# solvers/digitize_wlm_meerkat.py) is now a sensitivity case in solvers/sensitivity_map.py.
# The MeerKAT readings keep their W1 errors; they never bind under this rule (0 of 841 points).
# Gas side (Dec 2 2026, PATTERNS Amendment 4): Leaman+2012's HI curve is not corrected for pressure support, so
# the rule's standard correction v_c^2 = v_rot^2 + sigma^2 (2r/R_d - 1) is applied, with R_d = 0.989 kpc (Leaman's
# exponential scale length) and sigma/v = 1/7 (Leaman: gas V/sigma about 7): D = -0.30 -> -0.27, -0.18 -> -0.10.
DWARF = {"WLM_rh": ("WLM", 9.95, 1.66, -0.27, 0.20), "WLM_out": ("WLM", 9.95, 2.87, -0.10, 0.20),
         "WLM_mk_rh": ("WLM", 9.95, 1.66, -0.06, 0.30), "WLM_mk_out": ("WLM", 9.95, 2.87, 0.29, 0.30),
         "IC1613": ("IC 1613", 9.5, 2.0, 0.0, 0.27), "ESO488": ("ESO 488-G049", 10.5, 2.0, 0.03, 0.37)}
# One WLM radius per reading (Dec 2 2026): the two radii share the stellar model and distance, so treating them
# as independent ("both") overstated the constraint (outside review 4). Each radius is its own test.
DWARF_READINGS = {"WLM r_h": ["WLM_rh", "IC1613", "ESO488"],
                  "WLM outer": ["WLM_out", "IC1613", "ESO488"],
                  "WLM-MeerKAT r_h": ["WLM_mk_rh", "IC1613", "ESO488"],
                  "WLM-MeerKAT outer": ["WLM_mk_out", "IC1613", "ESO488"]}
GRIDS = {
    # map: M every 0.125e-4 from 0.5e-4 to 4e-4; rho_c every 1/8 dex from 1000 down to the
    # last step above the cosmic mean Omega_m (10^-0.5 = 0.3162; rule E1, Nov 27 2026)
    "map": ([round(0.5e-4 + i * 0.125e-4, 8) for i in range(29)],
            [round(10 ** (1 + j / 8), 4) for j in range(-12, 17)]),
    "coarse": ([0.5e-4, 0.75e-4, 1.0e-4, 1.25e-4, 1.5e-4, 1.75e-4, 2.0e-4, 2.25e-4, 2.5e-4, 3.0e-4, 4.0e-4],
               [10, 20, 30, 50, 75, 100, 150, 200, 300, 500, 1000]),
}


def quad_form(ms):
    """sum ((k b - mu)/s)^2 = a b^2 - 2 c b + const  ->  (a, c)."""
    a = sum(k * k / s ** 2 for k, mu, s in ms)
    c = sum(k * mu / s ** 2 for k, mu, s in ms)
    return a, c


def b_limit(a, c, t=T95):
    """Largest b >= 0 with q(b) - min_{b'>=0} q(b') <= t, q = a b^2 - 2 c b."""
    qmin = -c * c / a if c > 0 else 0.0
    return (c + math.sqrt(c * c + a * (qmin + t))) / a


def task(args):
    m, k = args
    import cassini_window as cw
    import dwarf_sweep as ds
    out = dict(M=m, rho_c=k, ok=True)
    try:
        s, F, mu = cw.profile(m, k, tol=1e-9, bg=BG)
        _, Fm, _ = cw.profile(m, k, 2e11, 13.5, 2e9, 0.55, tol=1e-9, bg=BG)
        Fd, prof = {}, {}
        for key, (_, lm, r, _, _) in DWARF.items():
            if lm not in prof:      # one profile per galaxy, read at each radius
                prof[lm] = cw.profile(m, k, 10 ** lm, ds.conc(lm), 0, 0, tol=1e-9, bg=BG)[1]
            Fd[key] = float(prof[lm](r))
    except Exception as e:  # noqa: BLE001
        return dict(M=m, rho_c=k, ok=False, err=str(e)[:120])
    psi = float(s.sol(8.0)[0])
    qs = float(cw.Q_polytrope(cw.PHI_SUN, m))
    qe, qm = float(cw.Q_uniform(cw.PHI_EARTH, m)), float(cw.Q_uniform(PHI_MOON, m))
    qstar = cw.Q_STAR_BENCH * qs / float(cw.Q_polytrope(cw.PHI_SUN, 1e-3))
    A = 2 * psi ** 2 * qs * (qm - qe)            # LLR: pred = -A b
    E = 4 * psi ** 2 * qs * qe                   # Cassini: |gamma - 1| = E b, sign not derived
    Km = (1 - qstar) * float(Fm(5.0))            # MaNGA: Km b <= 0.1
    Kd = {key: (1 - qstar) * v for key, v in Fd.items()}
    # Range = Compton wavelength in the cosmic background: linearizing the field equation about the
    # background minimum psi^2 = s0 = 1 - BG/k gives mass^2 = 2 mu^2 s0 (fixed Dec 2 2026; before, the
    # factor 2 was missing and every range was sqrt(2) too long; caught by an outside review).
    rng = float(1 / (mu * math.sqrt(2 * (1 - BG / k))))
    out.update(range_kpc=rng, range_def="m0", isolated=bool(rng <= RANGE_MAX), background=BG, psi_sun=psi, Q_sun=qs, Q_earth=qe, Q_moon=qm, Q_star=qstar,
               A_llr=A, E_cassini=E, K_manga=Km, K_dwarf=Kd, F150=float(F(150.0)))
    return relimit(out)


def relimit(out):
    """Limits from the stored coefficients: rerun when a measurement changes, no new solve."""
    A, E, Km, Kd = out["A_llr"], out["E_cassini"], out["K_manga"], out["K_dwarf"]
    lim = {}
    for name, mu_, sg in LLR:
        lim["LLR " + name] = b_limit(*quad_form([(-A, mu_, sg)]))
    lim["Cassini"] = min(b_limit(*quad_form([(sgn * E, CASSINI[0], CASSINI[1])])) for sgn in (1, -1))
    lim["MaNGA"] = MANGA_MAX / Km if Km > 0 else math.inf
    for rd, keys in DWARF_READINGS.items():
        lim["dwarfs " + rd] = b_limit(*quad_form([(Kd[q], DWARF[q][3], DWARF[q][4]) for q in keys]))
    bind = min(lim, key=lim.get)
    b = lim[bind]
    out.update(limits=lim, binding=bind, b_lim=b, beta_lim=math.sqrt(b), signal150=b * out["F150"])
    return out


def merge(path, parts):
    """Join shard outputs; points computed on both machines must agree."""
    pts, seen, worst = [], {}, 0.0
    for f in parts:
        for r in json.load(open(f))["points"]:
            key = (r["M"], r["rho_c"])
            if key in seen:
                a, b = seen[key], r
                if a["ok"] and b["ok"]:
                    worst = max(worst, abs(a["b_lim"] / b["b_lim"] - 1))
                continue
            seen[key] = r
            pts.append(r)
    good = [r for r in pts if r["ok"]]
    MS = sorted({r["M"] for r in pts})
    KS = sorted({r["rho_c"] for r in pts})
    best = max(good, key=lambda r: r["signal150"])
    summary = dict(rule_T95=T95, grid="map", M_grid=MS, rho_c_grid=KS, n_points=len(pts),
                   n_failed=len(pts) - len(good), cross_machine_max_rel_diff_b_lim=worst,
                   best_M=best["M"], best_rho_c=best["rho_c"], best_binding=best["binding"],
                   best_beta_lim=best["beta_lim"],
                   best_on_edge=best["M"] in (MS[0], MS[-1]) or best["rho_c"] in (KS[0], KS[-1]))
    json.dump(dict(summary=summary, points=pts), open(path, "w"), indent=1)
    print(json.dumps(summary, indent=1))


def main():
    path = sys.argv[1]
    if "--merge" in sys.argv:
        return merge(path, sys.argv[sys.argv.index("--merge") + 1:])
    if "--relimit" in sys.argv:   # OUT.json --relimit IN.json: new data, same profiles
        data = json.load(open(sys.argv[sys.argv.index("--relimit") + 1]))
        for r in data["points"]:
            if r["ok"]:
                if r.get("range_def") != "m0":          # one-time fix: stored ranges lacked sqrt(2)
                    r["range_kpc"] /= math.sqrt(2)
                    r["range_def"] = "m0"
                r["isolated"] = bool(r["range_kpc"] <= RANGE_MAX)
                if "WLM_mk_rh" not in r["K_dwarf"]:     # same galaxy and radius as the Leaman reading
                    r["K_dwarf"]["WLM_mk_rh"] = r["K_dwarf"]["WLM_rh"]
                    r["K_dwarf"]["WLM_mk_out"] = r["K_dwarf"]["WLM_out"]
                relimit(r)
        json.dump(data, open(path, "w"), indent=1)
        return merge(path, [path])
    grid = sys.argv[sys.argv.index("--grid") + 1] if "--grid" in sys.argv else "coarse"
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 8
    if grid in GRIDS:
        MS, KS = GRIDS[grid]
    else:  # "fine:M0,dM,n,K0,K1,..." around a coarse optimum
        spec = grid.split(":")[1].split(",")
        m0, dm, n = float(spec[0]), float(spec[1]), int(spec[2])
        MS = [m0 + i * dm for i in range(-n, n + 1)]
        KS = [float(x) for x in spec[3:]]
    todo = [(m, k) for m in MS for k in KS]
    if "--shard" in sys.argv:   # i/n: every n-th point from i, plus the overlap set for the cross-check
        i, n = map(int, sys.argv[sys.argv.index("--shard") + 1].split("/"))
        overlap = todo[::50]
        todo = [t for j, t in enumerate(todo) if j % n == i or t in overlap]
    with ProcessPoolExecutor(jobs) as ex:
        rows = list(ex.map(task, todo))
    if "--shard" in sys.argv:
        json.dump(dict(points=rows), open(path, "w"), indent=1)
        print(f"{len(rows)} points -> {path}")
        return
    good = [r for r in rows if r["ok"]]
    best = max(good, key=lambda r: r["signal150"])
    edge = best["M"] in (MS[0], MS[-1]) or best["rho_c"] in (KS[0], KS[-1])
    beta = math.floor(best["beta_lim"] * 1000) / 1000
    summary = dict(rule_T95=T95, grid=grid, M_grid=MS, rho_c_grid=KS, n_points=len(rows),
                   n_failed=len(rows) - len(good), best_M=best["M"], best_rho_c=best["rho_c"],
                   best_binding=best["binding"], best_beta_lim=best["beta_lim"], beta_bench=beta,
                   signal150_at_beta_bench=beta ** 2 * best["F150"], best_on_edge=edge)
    with open(path, "w") as fh:
        json.dump(dict(summary=summary, points=rows), fh, indent=1)
    print(json.dumps(summary, indent=1))
    print("\n M        rho_c  range   beta_lim  binding                      signal150")
    for r in sorted(good, key=lambda r: -r["signal150"])[:12]:
        print(f" {r['M']:.3e} {r['rho_c']:6.0f} {r['range_kpc']:6.1f}  {r['beta_lim']:.4f}  "
              f"{r['binding']:28s} {100 * r['signal150']:.3f}%")
    for r in rows:
        if not r["ok"]:
            print("FAILED", r["M"], r["rho_c"], r["err"])


if __name__ == "__main__":
    main()
