#!/usr/bin/env python3
"""Independent re-computation of the Cassini-window inputs (review item 3.5).

Shares NO code with cassini_window.py or stellar_screening.py: its own mass
model, its own Lane-Emden integrator (fixed-step RK4), and a different method
for the galactic profile (Newton iteration on a finite-difference grid in
u = ln r, instead of scipy's collocation solve_bvp). Only the physical
definitions are the same:

  profile:  psi'' + 2 psi'/r = mu^2 [ (rho/rho_c - 1) psi + psi^3 ],
            psi'(0) = 0, psi -> 1 far away
  force:    F(r) = (M/Mpl)^2 psi psi' r^2 / (G Menc(r) / c^2)
  charge:   y'' + 2y'/x = k^2 rhohat(x) y in the star (y(0) = 1, mean rhohat = 1),
            Q = y'(1) / ((y(1) + y'(1)) k^2 / 3),  k^2 = 6 Phi (Mpl/M)^2
  Cassini:  |gamma - 1| = 4 beta^2 psi_sun^2 Q_sun Q_earth <= 2.3e-5

Usage: python3 solvers/independent_cassini_check.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

M, K = 5e-4, 300
H = 0.674
RHOCRIT = 2.775e11 * H**2 / 1e9          # Msun / kpc^3
G_C2 = 4.7857e-17                        # G/c^2, kpc / Msun
LAMBDA_1E3 = 148.37                      # 1/mu in kpc at M = 1e-3, rho_c = 300 (paper's convention)


def milky_way():
    """NFW 1e12 (c = 12) + Hernquist bulge 1e10 Msun, a = 0.7 kpc."""
    M200, c, Mb, ab = 1e12, 12.0, 1e10, 0.7
    R200 = (3 * M200 / (4 * np.pi * 200 * RHOCRIT)) ** (1 / 3)
    rs = R200 / c
    m = np.log(1 + c) - c / (1 + c)
    rho = lambda r: M200 / (4 * np.pi * rs**3 * m) / ((r / rs) * (1 + r / rs) ** 2) \
        + Mb * ab / (2 * np.pi * r * (r + ab) ** 3)
    Menc = lambda r: M200 * (np.log(1 + r / rs) - (r / rs) / (1 + r / rs)) / m + Mb * r**2 / (r + ab) ** 2
    return rho, Menc


def galactic_profile(N=6000):
    rho, Menc = milky_way()
    mu = (1 / LAMBDA_1E3) * np.sqrt(K / 300) * (1e-3 / M)
    u = np.linspace(np.log(1e-3), np.log(max(3000, 40 / mu)), N)
    du = u[1] - u[0]
    r = np.exp(u)
    c2 = (r * mu) ** 2
    eta = rho(r) / (K * RHOCRIT) - 1
    # r^2 lap psi = psi_uu + psi_u ; Neumann at the inner edge, psi = 1 at the outer edge
    lo = np.full(N - 1, 1 / du**2 - 1 / (2 * du))
    di = np.full(N, -2 / du**2)
    up = np.full(N - 1, 1 / du**2 + 1 / (2 * du))
    up[0] = 2 / du**2
    L = sp.diags([lo, di, up], [-1, 0, 1], format="lil")
    L[N - 1, :] = 0
    L = L.tocsr()
    psi = np.sqrt(np.clip(-eta, 1e-6, 1))
    psi[-1] = 1
    for _ in range(100):
        R = L @ psi - c2 * (eta * psi + psi**3)
        R[-1] = psi[-1] - 1
        J = (L - sp.diags(c2 * (eta + 3 * psi**2))).tolil()
        J[N - 1, :] = 0
        J[N - 1, N - 1] = 1
        d = spla.spsolve(J.tocsc(), -R)
        lam = 1.0
        while np.any(psi + lam * d < 0) and lam > 1e-4:
            lam /= 2
        psi += lam * d
        if np.max(np.abs(d)) < 1e-12:
            break
    dpsi = np.gradient(psi, r)
    at = lambda R0, f: float(np.interp(np.log(R0), u, f))
    F = lambda R0: M**2 * at(R0, psi) * at(R0, dpsi) * R0**2 / (G_C2 * Menc(R0))
    return (lambda R0: at(R0, psi)), F, 1 / mu


def rk4(f, y, x0, x1, n):
    h = (x1 - x0) / n
    x = x0
    for _ in range(n):
        k1 = f(x, y); k2 = f(x + h / 2, y + h / 2 * k1)
        k3 = f(x + h / 2, y + h / 2 * k2); k4 = f(x + h, y + h * k3)
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        x += h
    return y


def lane_emden(n, h=1e-5):
    """Return (xi1, theta(xi) on a grid, -xi1^2 theta'(xi1))."""
    x0 = 1e-6
    th, dth = 1 - x0**2 / 6, -x0 / 3
    xs, ts = [x0], [th]
    x = x0
    f = lambda x, y: np.array([y[1], -max(y[0], 0) ** n - 2 * y[1] / x])
    y = np.array([th, dth])
    while y[0] > 0:
        y_new = rk4(f, y, x, x + h, 1)
        if y_new[0] <= 0:  # linear interpolation to the root
            x1 = x + h * y[0] / (y[0] - y_new[0])
            dth1 = y[1] + (y_new[1] - y[1]) * (x1 - x) / h
            xs.append(x1); ts.append(0.0)
            return x1, np.array(xs), np.array(ts), dth1
        x += h; y = y_new
        xs.append(x); ts.append(y[0])


def Q_star(Phi, n, h=1e-4):
    """Scalar charge of a polytrope; rhohat normalised to mean density 1."""
    k2 = 6 * Phi / M**2
    x1, xs, ts, dth1 = lane_emden(n)
    central_over_mean = -x1 / (3 * dth1)
    rhohat = lambda s: central_over_mean * np.interp(s * x1, xs, ts) ** n
    f = lambda s, y: np.array([y[1], k2 * rhohat(s) * y[0] - 2 * y[1] / s])
    s0 = 1e-6
    y = rk4(f, np.array([1.0, k2 * rhohat(0) * s0 / 3]), s0, 1.0, int(1 / h))
    return y[1] / ((y[0] + y[1]) * k2 / 3)


def Q_uniform(Phi):
    k2 = 6 * Phi / M**2
    k = np.sqrt(k2)
    return 3 / k2 * (1 - np.tanh(k) / k)


if __name__ == "__main__":
    psi, F, lam = galactic_profile()
    Qs = Q_star(2.12e-6, 3)
    Qe = Q_uniform(6.95e-10)
    p8 = psi(8.0)
    beta = np.sqrt(2.3e-5 / (4 * p8**2 * Qs * Qe))
    paper = dict(range=74.185, psi=0.029886, Qs=0.030016, Qe=0.99337, beta=0.465, F150=0.289054)
    rows = [("range 1/mu [kpc]", lam, paper["range"]), ("psi_sun", p8, paper["psi"]),
            ("Q_sun", Qs, paper["Qs"]), ("Q_earth", Qe, paper["Qe"]),
            ("Cassini cap beta", beta, paper["beta"]), ("F(150 kpc)", F(150.0), paper["F150"])]
    print(f"{'quantity':20s} {'independent':>12s} {'paper':>10s} {'diff':>8s}")
    for name, a, b in rows:
        print(f"{name:20s} {a:12.6g} {b:10.6g} {100 * (a / b - 1):+7.3f}%")
    link = F(150.0) / (4 * p8**2 * Qs * Qe)
    print(f"{'halo-gamma link':20s} {link:12.6g} {2700:10d} {100 * (link / 2700 - 1):+7.3f}%")
