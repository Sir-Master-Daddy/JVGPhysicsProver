#!/usr/bin/env python3
"""Standard-Model CsI recoil spectrum in 0.5 keV bins, for the Lean event-rate bracket (Dec 3, 2026).

Theories/CEvNSRate.lean proves, for ANY non-negative recoil spectrum, that the event-weighted B-L
shift above a threshold lies between sum_k W_k s(T_{k+1}) / sum_k W_k and sum_k W_k s(T_k) / sum_k W_k,
because the exact tree-level shift s(T) = (1 + x(2MT))^2 - 1 falls with recoil energy. The only
numbers Lean takes from here are the bin weights of the SM spectrum shape (no B-L physics in them):
    V_n,k = integral over [T_k, T_k+1] of M F^2(q) K(T) dT,   K(T) = sum over the SNS flux of (1 - MT/2E^2 - T/E)_+,
with the Helm form factor and the flux of solvers/cevns_rate_check.py (prompt nu_mu line + Michel
nu_e and nu_mu-bar, one each per pion). The weak charge Q_W^2 is applied in Lean, so the
sin^2 theta_W dependence is all there. Bin edges: 0.1 keV steps from 3 to 13 keV, 0.25 keV to 25 keV,
0.5 keV to 48 keV (194 bins; 48 keV is above both kinematic endpoints, 45.1 keV for Cs and 47.3 keV
for I). The thresholds 3, 5, 8, 12 and 20 keV are edges.

Also reports the event-weighted shift from these bins (midpoint value) to compare with
cevns_rate_check.py, and how much dropping the form factor (F = 1) changes it.

Output: solvers/cevns_bins.json
Usage: python3 solvers/cevns_bins.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import sys

from scipy.integrate import quad

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cevns_rate_check as rc  # noqa: E402

SPEC = [(0.1, 13.0), (0.25, 25.0), (0.5, 48.0)]   # (step, up to), keV


def make_edges():
    e = [3.0]
    for step, upto in SPEC:
        while e[-1] < upto - 1e-9:
            e.append(round(e[-1] + step, 6))
    return e


EDGES = make_edges()
NBIN = len(EDGES) - 1
E_MAX = rc.M_MU / 2


def kin_flux(M, T):
    """K(T): the SNS flux folded with the SM kinematic factor (GeV units)."""
    def k(E):
        return max(0.0, 1 - M * T / (2 * E * E) - T / E)
    tot = k(rc.E_PROMPT)
    e_min = (T + math.sqrt(T * T + 2 * M * T)) / 2          # where 1 - MT/2E^2 - T/E = 0
    if e_min < E_MAX:
        def michel(E):
            y = E / rc.M_MU
            return (192 * y * y * (0.5 - y) + 64 * y * y * (0.75 - y)) / rc.M_MU * k(E)
        tot += quad(michel, e_min, E_MAX, epsabs=0, epsrel=1e-10, limit=200)[0]
    return tot


def shape(M, A, T_keV, ff=True):
    T = T_keV * 1e-6
    f2 = rc.helm(math.sqrt(2 * M * T), A) ** 2 if ff else 1.0
    return M * f2 * kin_flux(M, T)


def bins(name, ff=True):
    N, Z, A = rc.NUCLEI[name]
    M = A * rc.AMU
    out = []
    for k in range(NBIN):
        a, b = EDGES[k], EDGES[k + 1]
        pts = [x for x in (45.1, 47.3) if a < x < b]
        out.append(quad(lambda t: shape(M, A, t, ff), a, b, points=pts or None, epsabs=0, epsrel=1e-9, limit=200)[0])
    return out


def shift(name, T_keV, s2w):
    N, Z, A = rc.NUCLEI[name]
    M = A * rc.AMU
    x = rc.x_amp(N, Z, 2 * M * T_keV * 1e-6, s2w)
    return (1 + x) ** 2 - 1


def rate_mid(V, k0, s2w):
    num = den = 0.0
    for name in ("Cs", "I"):
        N, Z, _ = rc.NUCLEI[name]
        q2 = (N - (1 - 4 * s2w) * Z) ** 2
        for k in range(k0, NBIN):
            w = q2 * V[name][k]
            num += w * shift(name, (EDGES[k] + EDGES[k + 1]) / 2, s2w)
            den += w
    return num / den


def main():
    V = {n: bins(n) for n in ("Cs", "I")}
    scale = 1.0 / max(V["Cs"])
    V = {n: [v * scale for v in vs] for n, vs in V.items()}
    V1 = {n: bins(n, ff=False) for n in ("Cs", "I")}
    json.dump(dict(edges_keV=EDGES, nbin=NBIN, note="SM shape weights, arbitrary normalization; Q_W^2 applied in Lean",
                   V=V), open(os.path.join(HERE, "cevns_bins.json"), "w"), indent=1)
    for s2w in (0.2312, 0.2386):
        row = []
        for th in (3, 5, 8, 12, 20):
            k0 = EDGES.index(float(th))
            row.append(f"T>{th}: {100 * rate_mid(V, k0, s2w):.3f}% (F=1: {100 * rate_mid(V1, k0, s2w):.3f}%)")
        print(f"s2w={s2w}: " + ", ".join(row))
    print("last nonzero bins:", {n: max(k for k, v in enumerate(vs) if v > 0) for n, vs in V.items()})


if __name__ == "__main__":
    main()
