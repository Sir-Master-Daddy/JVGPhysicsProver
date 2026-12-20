#!/usr/bin/env python3
"""Galaxy-halo certificate, step H1 (float prototype): map point p365 (M = 2e-4 Mpl,
rho_c = 42.1697 rho_crit), Milky Way profile (NFW 1e12, c = 12 + Hernquist 1e10 / 0.7 kpc,
cosmic background Omega_m = 0.315, as solvers/benchmark_select.py via cassini_window.profile).

Plan (docs: scripts/halo/README.md):
  trial field psi_n = quintic Hermite pieces on [0, R_end] (C^2 by construction) joined C^2 to an
  exact large-r series tail v + sum c_k r^-k; then
      u = psi_n (1 - eps h),  U = psi_n (1 + eps h),  h = 1 + a/(r + b)
  are a sub- and a supersolution of  psi'' + (2/r) psi' = mu^2 (A psi + psi^3)  on [0, inf) when
  eps * (-L(psi_n h)/psi_n) > |residual(psi_n)| / psi_n  everywhere (L = linearized operator).
  u -> v (1 - eps) < v and U -> v (1 + eps) > v, so the true field (psi -> v) lies between them
  (Comparison.comparison_flux on [0, b] for every large b).

This file only measures, in floating point, the eps that the construction needs. The exact
check (rational arithmetic, then Lean) is step H2/H3.

Usage: python3 scripts/halo/proto_p365.py [target_eps]
Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import math
import os
import sys

import numpy as np
from scipy.integrate import solve_bvp, solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "solvers"))
import cassini_window as cw  # noqa: E402

P = np.polynomial.polynomial

# ---- the map point and the galaxy model (as the map solver) ----
m, k, bg = 2e-4, 42.1697, 0.315
M200, conc, Mb, ab = 1e12, 12, 1e10, 0.7
rhocrit = cw.rhocrit
rc = k * rhocrit
mu2 = ((1 / 148.37) * math.sqrt(k / 300) * (1e-3 / m)) ** 2
v2 = 1 - bg / k
v = math.sqrt(v2)
R200 = (3 * M200 / (4 * math.pi * 200 * rhocrit)) ** (1 / 3)
rs = R200 / conc
C1 = M200 / (4 * math.pi * (math.log(1 + conc) - conc / (1 + conc)))   # rho_s rs^3
C2 = Mb * ab / (2 * math.pi)
rho = lambda r: C1 / (r * (r + rs) ** 2) + C2 / (r * (r + ab) ** 3)
A = lambda r: rho(r) / rc - v2                 # (rho + rho_bg)/rho_c - 1
R_END = 2000.0


# ---- centre: power series psi = psi0 sum p_j r^j of the linear equation (psi^3 ~ 1e-36 there) ----
def rA_coeffs(n):
    out = []
    for j in range(n):
        t1 = C1 / rc * (-1) ** j * (j + 1) / rs ** (j + 2)
        t2 = C2 / rc * (-1) ** j * (j + 1) * (j + 2) / 2 / ab ** (j + 3)
        out.append(t1 + t2 - (v2 if j == 1 else 0))
    return out


def centre_series(n=60):
    a = rA_coeffs(n)
    p = [1.0]
    for j in range(n - 1):
        p.append(mu2 * sum(a[i] * p[j - i] for i in range(j + 1)) / ((j + 1) * (j + 2)))
    return np.array(p)


# ---- tail: psi = sum c_n s^n, s = 1/r; Laplacian = s^4 d^2/ds^2 ----
def tail_series(K=14):
    rr = np.zeros(K + 1)
    for j in range(K + 1):
        if j >= 3:
            rr[j] += C1 / rc * (-1) ** (j - 3) * (j - 2) * rs ** (j - 3)
        if j >= 4:
            rr[j] += C2 / rc * (-1) ** (j - 4) * (j - 3) * (j - 2) / 2 * ab ** (j - 4)
    c = np.zeros(K + 1)
    c[0] = v
    for n in range(1, K + 1):
        d = c.copy(); d[0] = 0; d[n:] = 0
        rg = P.polymul(rr, c)[n]
        d2 = P.polymul(d, d); d3 = P.polymul(d2, d)
        nl = 3 * v * (d2[n] if n < len(d2) else 0) + (d3[n] if n < len(d3) else 0)
        lap = (n - 2) * (n - 3) * c[n - 2] if n >= 2 else 0
        c[n] = (lap - mu2 * (rg + nl)) / (2 * mu2 * v2)
    return c


SER = centre_series()
TAIL = tail_series()


def tail_data(r):
    s = 1 / r
    g, gs, gss = P.polyval(s, TAIL), P.polyval(s, P.polyder(TAIL)), P.polyval(s, P.polyder(TAIL, 2))
    return g, -s * s * gs, s ** 4 * gss + 2 * s ** 3 * gs


# ---- reference solution in log form w = ln psi, z = psi'/psi (uniform relative accuracy) ----
RA = 1e-3


def reference(tol=1e-9):
    dser = P.polyder(SER)
    zra = P.polyval(RA, dser) / P.polyval(RA, SER)
    g, d1, _ = tail_data(R_END)

    def f(r, y):
        w, z = y
        return np.vstack([z, mu2 * (A(r) + np.exp(2 * w)) - z * z - 2 * z / r])
    bc = lambda a, b: np.array([a[1] - zra, b[0] - math.log(g)])
    r = np.logspace(math.log10(RA), math.log10(R_END), 4000)
    guess = cw.profile(m, k, tol=1e-9, bg=bg)[0]          # the map solver's own field, as a start
    w0 = np.log(np.maximum(guess.sol(r)[0], 1e-300))
    z0 = guess.sol(r)[1] / np.maximum(guess.sol(r)[0], 1e-300)
    s = solve_bvp(f, bc, r, np.vstack([w0, z0]), tol=tol, max_nodes=3_000_000)
    return s


def build_reference():
    cache = "/tmp/halo_p365_ref.npz"
    if os.path.exists(cache):
        d = np.load(cache)
        return d["x"], d["w"], d["z"], float(d["psi0"])
    s = reference()
    print("reference BVP:", s.status, s.message, s.x.size)
    assert s.status == 0, s.message
    psi0 = math.exp(s.sol(RA)[0]) / P.polyval(RA, SER)
    np.savez(cache, x=s.x, w=s.y[0], z=s.y[1], psi0=psi0)
    return s.x, s.y[0], s.y[1], psi0


XS, WS, ZS, PSI0 = build_reference()


def node_data(x):
    """(psi, psi', psi'') of the reference field at x: series below RA, tail at R_END, else a
    short high-accuracy IVP step from the nearest reference mesh node."""
    if x <= RA:
        return (PSI0 * P.polyval(x, SER), PSI0 * P.polyval(x, P.polyder(SER)),
                PSI0 * P.polyval(x, P.polyder(SER, 2)))
    if x >= R_END:
        return tail_data(x)
    j = max(np.searchsorted(XS, x) - 1, 0)
    f1 = lambda r, y: [y[1], mu2 * (A(r) + math.exp(2 * y[0])) - y[1] ** 2 - 2 * y[1] / r]
    so = solve_ivp(f1, [XS[j], x], [WS[j], ZS[j]], method="DOP853", rtol=1e-14, atol=1e-14)
    w, z = so.y[:, -1]
    p = math.exp(w)
    return p, z * p, mu2 * (A(x) * p + p ** 3) - 2 / x * z * p


def quintic(x0, x1, a, b):
    hh = x1 - x0
    M = np.array([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0],
                  [1, hh, hh**2, hh**3, hh**4, hh**5], [0, 1, 2 * hh, 3 * hh**2, 4 * hh**3, 5 * hh**4],
                  [0, 0, 2, 6 * hh, 12 * hh**2, 20 * hh**3]])
    return np.linalg.solve(M, np.array([*a, *b]))


def hfun(r, a_h, b_h):
    return 1 + a_h / (r + b_h), -a_h / (r + b_h) ** 2, 2 * a_h / (r + b_h) ** 3


def need_on(r, p, dp, ddp, a_h, b_h):
    res = ddp + 2 / r * dp - mu2 * (A(r) * p + p ** 3)
    h, hp, hpp = hfun(r, a_h, b_h)
    marg = 2 * mu2 * p ** 2 * h - (hpp + 2 / r * hp) - 2 * dp / p * hp
    return np.abs(res / p) / marg, marg


def run(N, a_h, b_h, verbose=True):
    data = [node_data(x) for x in N]
    worst = []
    for i in range(len(N) - 1):
        c = quintic(N[i], N[i + 1], data[i], data[i + 1])
        t = np.linspace(0, N[i + 1] - N[i], 11)[1:-1]
        r = N[i] + t
        need, marg = need_on(r, P.polyval(t, c), P.polyval(t, P.polyder(c)), P.polyval(t, P.polyder(c, 2)), a_h, b_h)
        assert marg.min() > 0
        j = need.argmax()
        worst.append((need[j], r[j], i))
    # tail r >= R_END
    rt = np.geomspace(R_END, 1e7, 400)
    g, d1, dd = tail_data(rt)
    need_t, _ = need_on(rt, g, d1, dd, a_h, b_h)
    worst.append((need_t.max(), rt[need_t.argmax()], -1))
    worst.sort(reverse=True)
    if verbose:
        print(f"cells {len(N) - 1}  eps_needed max {worst[0][0]:.3e} at r={worst[0][1]:.4g}; tail max {need_t.max():.2e}")
    return worst, data


def kap(r):
    return math.sqrt(max(mu2 * A(r), 2 * mu2 * v2))


def grid(frac):
    N = [0.0]
    while N[-1] < R_END:
        x = N[-1]
        st = frac * min(max(x, 1e-3), 1 / kap(max(x, 1e-6)))
        N.append(min(x + max(st, 1e-4), R_END))
    return N


def adapt(target, a_h=30.0, b_h=20.0, frac=0.5, it=14):
    N = grid(frac)
    for _ in range(it):
        worst, _ = run(np.array(N), a_h, b_h, verbose=False)
        bad = sorted({i for e, x, i in worst if e > target and i >= 0})
        if not bad:
            break
        for i in reversed(bad):
            N.insert(i + 1, 0.5 * (N[i] + N[i + 1]))
    return N


if __name__ == "__main__":
    target = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-7
    print(f"mu2={mu2:.6e} v={v:.12f} rs={rs:.6f} psi0={PSI0:.6e}")
    N = adapt(target)
    worst, data = run(np.array(N), 30.0, 20.0)
    i8 = min(range(len(N)), key=lambda i: abs(N[i] - 8))
    print(f"psi(8) reference = {node_data(8.0)[0]:.15e}; stored map value (solver tol 1e-9) = 9.49381e-06")
    print(f"relative bound on psi(8) at eps = 2 x needed: {2 * worst[0][0] * hfun(8.0, 30, 20)[0]:.2e}")
