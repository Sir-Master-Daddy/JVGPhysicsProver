#!/usr/bin/env python3
"""Axisymmetric (2D) symmetron profile of the Milky Way with a thin stellar disk.

The 1D solver (cassini_window.py) is spherical; the disk enters it only as a
spherical average, which understates the density at the Sun. This solves

    r^2 nabla^2 psi = psi_uu + psi_u + d_x[(1 - x^2) psi_x]
                    = r^2 mu^2 [ (rho/rho_c - 1) psi + psi^3 ]

on u = ln r, x = cos(theta) in [0, 1] (mirror symmetry about the disk plane),
with psi_u = 0 at r = 0.01 kpc, psi = 1 at the outer edge, by Newton
iteration on a sparse finite-difference system. x is clustered at the plane.

Mass model: NFW 1e12 Msun (c = 12) + Hernquist bulge 1e10 Msun (a = 0.7 kpc),
as cassini_window.py, plus a double-exponential stellar disk
M_d = 5e10 Msun, R_d = 2.6 kpc, z_d = 0.3 kpc.

Checks printed: with the disk switched off it reproduces the 1D psi(8 kpc).

Usage: python3 solvers/disk2d.py [M_over_Mpl rho_c_over_crit]   (default 5e-4 300)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import os
import sys

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.interpolate import RegularGridInterpolator

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cassini_window as cw  # noqa: E402

MD, RD, ZD = 5e10, 2.6, 0.3


def rho_field(r, x, disk):
    rho_sph, _ = cw.galaxy(1e12, 12, 1e10, 0.7, False)
    out = rho_sph(r)
    if disk:
        R = r * np.sqrt(np.clip(1 - x**2, 0, 1))
        z = r * x
        out = out + MD / (4 * np.pi * RD**2 * ZD) * np.exp(-R / RD) * np.exp(-z / ZD)
    return out


def solve(m, k, disk, Nu=420, Nx=150, verbose=True):
    rho_c = k * cw.rhocrit
    mu = (1 / 148.37) * np.sqrt(k / 300) * (1e-3 / m)
    rmax = max(3000, 40 / mu)
    u = np.linspace(np.log(0.01), np.log(rmax), Nu)
    du = u[1] - u[0]
    s = np.linspace(0, 1, Nx)
    a = 7.0
    x = np.sinh(a * s) / np.sinh(a)
    r = np.exp(u)
    U, X = np.meshgrid(u, x, indexing="ij")
    Rr = np.exp(U)
    rho = rho_field(Rr, X, disk)
    c2 = Rr**2 * mu**2                         # r^2 mu^2
    eta = rho / rho_c - 1

    # x-operator d_x[(1-x^2) d_x] on a nonuniform grid, Neumann at x=0, (1-x^2)=0 at x=1
    xh = 0.5 * (x[1:] + x[:-1])
    w = 1 - xh**2
    dxh = x[1:] - x[:-1]
    cell = np.empty(Nx)
    cell[1:-1] = 0.5 * (x[2:] - x[:-2])
    cell[0] = 0.5 * dxh[0]
    cell[-1] = 0.5 * dxh[-1]
    Lx = sp.lil_matrix((Nx, Nx))
    for j in range(Nx):
        if j > 0:
            f = w[j - 1] / dxh[j - 1] / cell[j]
            Lx[j, j - 1] += f
            Lx[j, j] -= f
        if j < Nx - 1:
            f = w[j] / dxh[j] / cell[j]
            Lx[j, j + 1] += f
            Lx[j, j] -= f
    Lx = Lx.tocsr()

    # u-operator psi_uu + psi_u, Neumann at u0, Dirichlet psi = 1 at u_end
    Lu = sp.lil_matrix((Nu, Nu))
    for i in range(Nu - 1):
        if i == 0:
            Lu[0, 0] = -2 / du**2
            Lu[0, 1] = 2 / du**2
        else:
            Lu[i, i - 1] = 1 / du**2 - 1 / (2 * du)
            Lu[i, i] = -2 / du**2
            Lu[i, i + 1] = 1 / du**2 + 1 / (2 * du)
    Lu = Lu.tocsr()
    L = sp.kron(Lu, sp.identity(Nx)) + sp.kron(sp.identity(Nu), Lx)
    L = L.tocsr()

    n = Nu * Nx
    outer = np.zeros((Nu, Nx), bool)
    outer[-1, :] = True
    outer = outer.ravel()
    inner = ~outer

    # initial guess: the 1D spherical solution (with spherically averaged disk if disk)
    s1d, _, _ = cw.profile(m, k, disk=disk)
    psi = np.clip(s1d.sol(Rr.ravel())[0], 1e-4, 1.2)
    psi[outer] = 1.0
    c2f, etaf = c2.ravel(), eta.ravel()
    for it in range(40):
        Fres = L @ psi - c2f * (etaf * psi + psi**3)
        Fres[outer] = psi[outer] - 1
        J = L - sp.diags(c2f * (etaf + 3 * psi**2))
        J = J.tolil()
        J[np.where(outer)[0], :] = 0
        J = J.tocsr() + sp.diags(outer.astype(float))
        dpsi = spla.spsolve(J.tocsc(), -Fres)
        lam = 1.0
        while np.any(psi + lam * dpsi < -1e-3) and lam > 1e-3:
            lam /= 2
        psi = psi + lam * dpsi
        res = np.max(np.abs(Fres[inner]) / (1 + c2f[inner]))
        if verbose:
            print(f"  newton {it}: |dpsi| = {np.max(np.abs(dpsi)):.2e}, res = {res:.2e}", flush=True)
        if np.max(np.abs(dpsi)) < 1e-10:
            break
    P = psi.reshape(Nu, Nx)
    interp = RegularGridInterpolator((u, x), P)
    return interp, u, x, P, mu


def at(interp, R, z):
    r = np.hypot(R, z)
    return float(interp([[np.log(r), abs(z) / r]])[0])


if __name__ == "__main__":
    m = float(sys.argv[1]) if len(sys.argv) > 1 else 5e-4
    k = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    s1d, _, _ = cw.profile(m, k)
    print(f"M = {m:g} Mpl, rho_c = {k:g}: 1D halo+bulge psi(8 kpc) = {s1d.sol(8.0)[0]:.6f}")
    for disk in (False, True):
        interp, u, x, P, mu = solve(m, k, disk, verbose=False)
        print(f"2D, disk={'on ' if disk else 'off'}: psi(Sun: R=8, z=0) = {at(interp, 8, 0):.6f};"
              f" psi(R=8, z=1 kpc) = {at(interp, 8, 1):.6f}; psi(r=150 kpc, plane) = {at(interp, 150, 0):.5f},"
              f" pole = {at(interp, 0.001, 150):.5f}")
        if disk:
            psi_sun = at(interp, 8, 0)
            Qs, Qe = cw.Q_polytrope(cw.PHI_SUN, m), cw.Q_uniform(cw.PHI_EARTH, m)
            bC = np.sqrt(cw.CASSINI / 2 / (2 * psi_sun**2 * Qs * Qe))
            print(f"  with the 2D disk: Cassini cap beta < {bC:.3f} (1D halo-only: "
                  f"{np.sqrt(cw.CASSINI / 2 / (2 * s1d.sol(8.0)[0]**2 * Qs * Qe)):.3f})")
