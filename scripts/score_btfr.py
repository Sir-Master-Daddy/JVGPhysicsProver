#!/usr/bin/env python3
"""Score pre-registered test 3 (PATTERNS.md): BTFR gas rotation in unscreened halos.

Fits log V_f = a + b log M_b + k x_i by maximum likelihood, where
x_i = 0.5 log10(1 + beta_b^2 F_i) is the benchmark's predicted shift.
Benchmark k = 1, standard gravity k = 0.

Inputs: solvers/SPARC_Lelli2016c.mrt (SPARC galaxy table, Lelli, McGaugh &
Schombert 2016, astroweb.case.edu/SPARC, unmodified; sha256 in SHA below) and
solvers/btfr_grid_output.csv (solvers/btfr_grid.py). The environment
secondary uses NED (cached in solvers/btfr_ned_cache.json) and the RC3 list.

Usage: python3 scripts/score_btfr.py [--offline] [--boot N]

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import csv
import hashlib
import json
import math
import pathlib
import re
import sys

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import minimize

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "solvers"))
MRT = ROOT / "solvers" / "SPARC_Lelli2016c.mrt"
SHA = "5aa0501f6b0d881fa579030e315e7b5b6ef561a5bd3a07472f9929c7e5728243"
GRID = ROOT / "solvers" / "btfr_grid_output.csv"
CACHE = ROOT / "solvers" / "btfr_ned_cache.json"
BETA2 = 0.464 ** 2
G, H0 = 4.30091e-6, 0.070          # kpc (km/s)^2/Msun, km/s/kpc


def read_sparc():
    raw = MRT.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA, "SPARC table changed"
    rows = []
    for ln in raw.decode("latin-1").splitlines():
        f = ln.split()
        # data rows: name, T, D, e_D, f_D, Inc, e_Inc, L, e_L, Reff, SBeff, Rdisk, SBdisk, MHI, RHI, Vflat, e_Vflat, Q, [Ref]
        if len(f) < 18 or not f[1].isdigit() or not f[17].isdigit():
            continue
        try:
            v = [float(x) for x in f[2:17]]
        except ValueError:
            continue
        rows.append(dict(name=f[0], D=v[0], eD=v[1], inc=v[3], einc=v[4], L=v[5], Rdisk=v[9],
                         MHI=v[11], RHI=v[12], Vf=v[13], eVf=v[14], Q=int(f[17])))
    return rows


def load_grid():
    lm, rr, val = set(), set(), {}
    for r in csv.DictReader(GRID.open()):
        a, b = float(r["logM200"]), float(r["r_kpc"])
        lm.add(a); rr.add(b); val[(a, b)] = float(r["F"])
    lm, rr = sorted(lm), sorted(rr)
    arr = np.array([[val[(a, b)] for b in rr] for a in lm])
    f = RegularGridInterpolator((lm, rr), arr)
    return lambda m, r: float(f((min(max(m, lm[0]), lm[-1]), min(max(r, rr[0]), rr[-1]))))


def predictor(g, Fgrid):
    r = 0.5 * g["RHI"] if g["RHI"] > 0 else 3 * g["Rdisk"]
    eps = 0.0
    for _ in range(50):
        v200 = g["Vf"] / math.sqrt(1 + eps)
        lm = math.log10(v200 ** 3 / (10 * G * H0))
        new = BETA2 * Fgrid(lm, r)
        if abs(new - eps) < 1e-7:
            break
        eps = new
    return dict(r=r, logM200=lm, eps=eps, x=0.5 * math.log10(1 + eps))


def amend_mb(sample, Fgrid):
    """Amendment 1 (post-data): halo mass from M_b via the k = 0 BTFR mean, not from the galaxy's own V_f."""
    p, _, _ = fit(sample, nox=True)
    out = []
    for g in sample:
        v = 10 ** (p[0] + p[1] * (g["logMb"] - 10))
        lm = math.log10(v ** 3 / (10 * G * H0))
        e = BETA2 * Fgrid(lm, g["r"])
        out.append(dict(g, logM200=lm, eps=e, x=0.5 * math.log10(1 + e)))
    return out


def mock_null(sample, Fgrid, method, kin=0.0, n=30, seed=0):
    """Mean and spread of k recovered from mocks drawn with standard gravity (kin = 0) or the benchmark (kin = 1)."""
    p, _, _ = fit(sample, nox=True)
    a, b, sig = p[0], p[1], math.exp(p[-1])
    rng = np.random.default_rng(seed)
    ks = []
    for _ in range(n):
        mk = []
        for g in sample:
            lv = a + b * (g["logMb"] - 10) + rng.normal(0, sig)
            if kin:
                e = BETA2 * Fgrid(math.log10((10 ** lv) ** 3 / (10 * G * H0)), g["r"])
                lv += kin * 0.5 * math.log10(1 + e)
            lv += rng.normal(0, g["sV"])
            h = dict(g, Vf=10 ** lv, logV=lv, logMb=g["logMb"] + rng.normal(0, g["sMb"]))
            mk.append(dict(h, **predictor(h, Fgrid)) if method == "V" else h)
        if method != "V":
            mk = amend_mb(mk, Fgrid)
        ks.append(fit(mk)[0][2])
    return float(np.mean(ks)), float(np.std(ks))


def prepare(rows, Fgrid):
    out = []
    for g in rows:
        if g["Q"] > 2 or g["inc"] < 30 or g["Vf"] <= 0 or g["eVf"] <= 0:
            continue
        Ms, Mg = 0.5 * g["L"] * 1e9, 1.33 * g["MHI"] * 1e9
        Mb = Ms + Mg
        s_ms = math.hypot(2 * g["eD"] / g["D"] / math.log(10), 0.11)          # dex on stellar part
        s_mg = 2 * g["eD"] / g["D"] / math.log(10)
        s_logMb = math.hypot(Ms / Mb * s_ms, Mg / Mb * s_mg)
        s_logV = math.hypot(g["eVf"] / g["Vf"], math.radians(g["einc"]) / math.tan(math.radians(g["inc"]))) / math.log(10)
        out.append(dict(g, logMb=math.log10(Mb), logV=math.log10(g["Vf"]), sMb=s_logMb, sV=s_logV, **predictor(g, Fgrid)))
    return out


def nll(p, y, X, sV, sM):
    b, lsig = p[1], p[-1]
    var = sV ** 2 + (b * sM) ** 2 + math.exp(2 * lsig)
    mu = X @ p[:-1]
    return 0.5 * np.sum((y - mu) ** 2 / var + np.log(var))


def fit(sample, quad=False, nox=False):
    y = np.array([g["logV"] for g in sample])
    m = np.array([g["logMb"] for g in sample]) - 10
    x = np.array([g["x"] for g in sample])
    cols = [np.ones_like(m), m] + ([] if nox else [x]) + ([m ** 2] if quad else [])
    X = np.vstack(cols).T
    sV = np.array([g["sV"] for g in sample]); sM = np.array([g["sMb"] for g in sample])
    p0 = np.r_[np.linalg.lstsq(X, y, rcond=None)[0], math.log(0.03)]
    res = minimize(nll, p0, args=(y, X, sV, sM), method="Nelder-Mead", options=dict(maxiter=40000, xatol=1e-8, fatol=1e-10))
    res = minimize(nll, res.x, args=(y, X, sV, sM), method="BFGS")
    h = 1e-4; n = len(res.x); H = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            e_i, e_j = np.eye(n)[i] * h, np.eye(n)[j] * h
            H[i, j] = (nll(res.x + e_i + e_j, y, X, sV, sM) - nll(res.x + e_i - e_j, y, X, sV, sM)
                       - nll(res.x - e_i + e_j, y, X, sV, sM) + nll(res.x - e_i - e_j, y, X, sV, sM)) / (4 * h * h)
    cov = np.linalg.inv(H)
    return res.x, np.sqrt(np.diag(cov)), (y, X, sV, sM)


def bootstrap(sample, n, quad=False, seed=1):
    rng = np.random.default_rng(seed)
    ks = []
    for _ in range(n):
        s = [sample[i] for i in rng.integers(0, len(sample), len(sample))]
        try:
            ks.append(fit(s, quad)[0][2])
        except Exception:  # noqa: BLE001
            pass
    return float(np.std(ks)), len(ks)


def verdict(k, sk, n_strong):
    if n_strong < 10 or sk > 0.5:
        return "INCONCLUSIVE (too few unscreened galaxies or sigma_k > 0.5)"
    if k + 2 * sk < 1:
        return f"BENCHMARK EXCLUDED (k + 2 sigma = {k + 2 * sk:.2f} < 1); beta_cap = {math.sqrt(BETA2 * max(k + 2 * sk, 0)):.3f}"
    if k - 3 * sk > 0:
        return "STANDARD GRAVITY EXCLUDED (k - 3 sigma > 0)"
    return "INCONCLUSIVE"


def report(label, sample, nboot, quad=False):
    p, e, _ = fit(sample, quad)
    sb, nb = bootstrap(sample, nboot, quad) if nboot else (0.0, 0)
    sk = max(e[2], sb)
    strong = sum(g["eps"] >= 0.05 for g in sample)
    print(f"\n[{label}] N = {len(sample)}, with beta_b^2 F >= 0.05: {strong}")
    print(f"  a = {p[0]:.3f}, b = {p[1]:.3f} +- {e[1]:.3f}, sigma_int = {math.exp(p[-1]):.3f} dex"
          + (f", quad = {p[3]:.3f} +- {e[3]:.3f}" if quad else ""))
    print(f"  k = {p[2]:.2f} +- {e[2]:.2f} (curvature), +- {sb:.2f} (bootstrap, {nb}); used sigma_k = {sk:.2f}")
    print(f"  verdict: {verdict(p[2], sk, strong)}")
    return p[2], sk


def environment_flags(sample, offline):
    import score_cepheid_trgb as sc
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    flags = {}
    for g in sample:
        if g["D"] > 25:
            continue
        if g["name"] not in cache:
            if offline:
                continue
            try:
                cache[g["name"]] = sc.ned_main(g["name"])
            except Exception:  # noqa: BLE001
                cache[g["name"]] = None
            CACHE.write_text(json.dumps(cache, indent=1, sort_keys=True))
        info = cache[g["name"]]
        if not info or info.get("vel") is None:
            continue
        near = []
        for n in sc.RC3:
            if n["vel"] is None or n["mag"] is None or abs(n["vel"] - info["vel"]) > 300:
                continue
            if info.get("mag") is not None and n["mag"] >= info["mag"]:
                continue
            rp = sc.ang(info["ra"], info["dec"], n["ra"], n["dec"]) * g["D"] * 1000
            norm = lambda t: re.sub(r"(?<=[A-Za-z])0+(?=\d)", "", t.replace(" ", "").upper())
            alias = rp < 20 and abs(n["vel"] - info["vel"]) < 50           # same galaxy under another name
            if 10 < rp < 300 and norm(n["name"]) != norm(g["name"]) and norm(n["name"]) != norm(info["name"]) and not alias:
                near.append((round(rp), n["name"]))
        flags[g["name"]] = sorted(near)
    return flags


def main():
    offline = "--offline" in sys.argv
    nboot = int(sys.argv[sys.argv.index("--boot") + 1]) if "--boot" in sys.argv else 2000
    Fgrid = load_grid()
    sample = prepare(read_sparc(), Fgrid)
    print("Test 3 (BTFR): benchmark k = 1, standard gravity k = 0")
    print(f"predicted beta_b^2 F: median {np.median([g['eps'] for g in sample]):.3f}, max {max(g['eps'] for g in sample):.3f}")
    k, sk = report("PRIMARY", sample, nboot)
    if "--mocks" in sys.argv:
        for meth in ("V", "Mb"):
            for kin in (0.0, 1.0):
                m, sd = mock_null(sample, Fgrid, meth, kin)
                print(f"  mock ({'pre-registered halo from V_f' if meth == 'V' else 'Amendment 1, halo from M_b'}), injected k = {kin:.0f}: recovered {m:.2f} +- {sd:.2f}")
    amended = amend_mb(sample, Fgrid)
    report("AMENDMENT 1 (post-data): halo mass from M_b", amended, nboot)
    print("\n--- secondary (information only) ---")
    report("quadratic in log M_b", sample, nboot // 4, quad=True)
    report("Q = 1 only", [g for g in sample if g["Q"] == 1], nboot // 4)
    flags = environment_flags(sample, offline)
    flagged = {n for n, v in flags.items() if v}
    print(f"\nenvironment: {len(flags)} galaxies at D <= 25 Mpc checked, {len(flagged)} with a brighter neighbour < 300 kpc")
    for n in sorted(flagged):
        print(f"  {n}: {flags[n][:3]}")
    report("environment-cleaned", [g for g in sample if g["name"] not in flagged], nboot // 4)


if __name__ == "__main__":
    main()
