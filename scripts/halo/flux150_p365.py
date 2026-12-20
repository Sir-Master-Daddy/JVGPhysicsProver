#!/usr/bin/env python3
"""Galaxy-halo certificate, step H5 (prototype + exact check): F(150 kpc) at map point p365,
Milky Way. Reads the trial field from the Lean data file itself (Validated/Halo/P365Data.lean),
so every check here is on exactly the cells Lean already used for the psi sandwich.

    F(R) = m^2 psi(R) p(R) / (G/c^2 Menc(R)),   p = r^2 psi' (the flux), R = 150 kpc.

psi(150) comes from the proved sandwich u <= psi <= U. For the flux: p(0) = 0 and
p' = g = mu2 r^2 (A psi + psi^3). On (0, 150] the density term A is positive (checked below), so
u <= psi <= U gives
    mu2 r^2 (A_lo u + u^3) <= g <= mu2 r^2 (A_hi U + U^3),
with A_lo / A_hi the thin / dense model brackets. Take the trial flux P(r) = r^2 S'(r) scaled:
    P_lo = (1 - delta) r^2 S',   P_hi = (1 + delta) r^2 S'.
If  P_lo' <= mu2 r^2 (A_lo u + u^3)  and  P_hi' >= mu2 r^2 (A_hi U + U^3)  on every cell meeting
(0, 150], then P_lo <= p <= P_hi on [0, 150] (all three vanish at 0). Each cell inequality times
D W^3 / r is one polynomial in t (the `fluxQ` of the Lean side); positivity is shown with the
same split-and-crude-bound check (`coverB`).

Rule for delta (no hand-picking): measure the largest needed value on a 41-point sample of
every cell, double it, round up to one significant digit. The exact check then has to pass
on every cell with no exception, or the script fails.

Usage: python3 scripts/halo/flux150_p365.py
Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import math
import os
import re
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_p365 as ex  # noqa: E402
from gen_halo_cert import (AB, AH, BH, C1hi, C1lo, C2hi, C2lo, EPS, MU2, RC, V2,  # noqa: E402
                           rshi, rslo, splits)

DATA = os.path.join(HERE, "..", "..", "JVGPhysicsProver", "Validated", "Halo", "P365Data.lean")
R150 = Fr(150)
M_OVER_MPL = Fr("2e-4")
GMC2 = Fr("4.7857e-17")         # G/c^2 in kpc per Msun, as solvers/cassini_window.py
M200, MB = Fr(10 ** 12), Fr(10 ** 10)
F150_STORED = 3.039429811581e-2  # Theories/MapPoints/Map14.lean, p365


def read_cells(path=DATA):
    txt = open(path).read()
    body = "".join(re.findall(r"def cells\d+ : List Seg := \[(.*?)\]\n\n", txt, re.S))
    segs = []
    for a, b, cs in re.findall(r"⟨([^,⟩]+), ([^,⟩]+), \[([^\]]*)\]⟩", body):
        segs.append((Fr(a.strip()), Fr(b.strip()), [Fr(x.strip()) for x in cs.replace("\n", " ").split(",")]))
    assert segs[0][0] == 0 and all(segs[i][1] == segs[i + 1][0] for i in range(len(segs) - 1))
    return segs


def flux_q(C, sigma, kappa, a, c):
    """The Lean `fluxQ`: D W^3 / r * [kappa (r^2 S'' + 2 r S') - mu2 r^2 (A u + u^3)], u = S m."""
    C1, C2, rs = C
    c1, c2 = ex.pd(c), ex.pd(ex.pd(c))
    R = [a, Fr(1)]
    W = [a + BH, Fr(1)]
    k = 1 + sigma * EPS
    L = ex.padd(ex.psc(k, W), [sigma * EPS * AH])
    g = ex.pmul(c, L)                                    # u W
    Rs, Ra = [a + rs, Fr(1)], [a + AB, Fr(1)]
    D = ex.pmul(ex.pmul(Rs, Rs), ex.pmul(Ra, ex.pmul(Ra, Ra)))
    rAD = ex.padd(ex.padd(ex.psc(C1 / RC, ex.pmul(Ra, ex.pmul(Ra, Ra))), ex.psc(C2 / RC, ex.pmul(Rs, Rs))),
                  ex.psc(-V2, ex.pmul(R, D)))
    W3 = ex.pmul(W, ex.pmul(W, W))
    lhs = ex.pmul(D, ex.pmul(W3, ex.psc(kappa, ex.padd(ex.pmul(R, c2), ex.psc(2, c1)))))
    rhs = ex.psc(MU2, ex.padd(ex.pmul(rAD, ex.pmul(g, ex.pmul(W, W))), ex.pmul(ex.pmul(R, D), ex.pmul(g, ex.pmul(g, g)))))
    return ex.padd(lhs, ex.psc(-1, rhs))


def fval(c, t):
    return sum(float(x) * t ** i for i, x in enumerate(c))


def dens(C, r):
    C1, C2, rs = (float(x) for x in C)
    return (C1 / (r * (r + rs) ** 2) + C2 / (r * (r + float(AB)) ** 3)) / float(RC) - float(V2)


def need(segs):
    """Largest delta needed on a 41-point sample (float), each side."""
    eps, ah, bh, mu2 = float(EPS), float(AH), float(BH), float(MU2)
    lo, hi = (C1lo, C2lo, rshi), (C1hi, C2hi, rslo)
    worst = [0.0, 0.0]
    for a, b, c in segs:
        if a > R150:
            break
        c1, c2 = ex.pd(c), ex.pd(ex.pd(c))
        w = float(b - a)
        for j in range(41):
            t = w * j / 40
            r = float(a) + t
            if r <= 0:
                continue
            S, S1, S2 = fval(c, t), fval(c1, t), fval(c2, t)
            base = r * r * S2 + 2 * r * S1
            u = S * (1 - eps - eps * ah / (r + bh))
            U = S * (1 + eps + eps * ah / (r + bh))
            glo = mu2 * r * r * (dens(lo, r) * u + u ** 3)
            ghi = mu2 * r * r * (dens(hi, r) * U + U ** 3)
            worst[0] = max(worst[0], 1 - glo / base)
            worst[1] = max(worst[1], ghi / base - 1)
    return worst


def round_up_1sig(x):
    e = math.floor(math.log10(x))
    m = math.ceil(x / 10 ** e - 1e-12)
    return Fr(m) * Fr(10) ** e if e >= 0 else Fr(m, 10 ** (-e))


def seg_at(segs, r):
    for a, b, c in segs:
        if r <= b:
            return a, b, c
    raise ValueError(r)


def peval(c, t):
    return ex.peval(c, t)


def log_dec(x, prec=50):
    getcontext().prec = prec
    return Decimal(x.numerator) / Decimal(x.denominator)


def menc_bracket():
    """Menc(150) for x = 150/rs over rs in [rslo, rshi], log to 50 digits (Lean proves its own)."""
    getcontext().prec = 60
    out = []
    for rs in (rshi, rslo):            # x increasing in 1/rs, and ln(1+x) - x/(1+x) is increasing
        x = R150 / rs
        X = Decimal(x.numerator) / Decimal(x.denominator)
        nfw = (1 + X).ln() - X / (1 + X)
        norm = Decimal(13).ln() - Decimal(12) / Decimal(13)
        out.append(Decimal(int(M200)) * nfw / norm + Decimal(int(MB)) * Decimal(150 ** 2) / (Decimal("150.7") ** 2))
    return out


def main():
    t0 = time.time()
    segs = read_cells()
    pre = [s for s in segs if s[0] <= R150]
    print(f"{len(segs)} cells read from P365Data.lean; {len(pre)} meet [0, 150] (last ends at {float(pre[-1][1])} kpc)")
    # A > 0 on (0, 150]: thin density at 150 (density is decreasing in r)
    a150 = ((C1lo / (R150 * (R150 + rshi) ** 2) + C2lo / (R150 * (R150 + AB) ** 3)) / RC - V2)
    print(f"A_lo(150) = {float(a150):.6f} (> 0 needed)")
    assert a150 > 0
    nl, nh = need(pre)
    dl, dh = round_up_1sig(2 * nl), round_up_1sig(2 * nh)
    print(f"needed delta (sample): lo {nl:.3e}, hi {nh:.3e}  ->  rule: lo {float(dl):.0e}, hi {float(dh):.0e}")
    lo, hi = (C1lo, C2lo, rshi), (C1hi, C2hi, rslo)
    fails, pieces, maxdeg = [], 0, 0
    for a, b, c in pre:
        for C, sigma, kappa, sg in ((lo, -1, 1 - dl, -1), (hi, 1, 1 + dh, 1)):
            Q = ex.psc(sg, flux_q(C, sigma, kappa, a, c))
            maxdeg = max(maxdeg, len(Q) - 1)
            p = splits(Q, b - a)
            if p is None:
                fails.append((float(a), "lo" if sg < 0 else "hi"))
            else:
                pieces += len(p) - 1
    print(f"exact flux check: {len(pre)} cells x 2, {pieces} pieces, max degree {maxdeg}, failures {len(fails)} {fails[:6]}"
          f"  ({time.time() - t0:.0f}s)")
    if fails:
        sys.exit(1)
    # mutation: one tenth of the rule delta must fail somewhere
    mut = 0
    for a, b, c in pre:
        if splits(ex.psc(-1, flux_q(lo, -1, 1 - dl / 10, a, c)), b - a) is None:
            mut += 1
    print(f"mutation delta_lo/10: {mut} cells fail (must be > 0)")
    # values at 150
    a, b, c = seg_at(segs, R150)
    t = R150 - a
    S, S1 = peval(c, t), peval(ex.pd(c), t)
    m = lambda sg: 1 + sg * EPS + sg * EPS * AH / (R150 + BH)
    psi_lo, psi_hi = S * m(-1), S * m(1)
    p_lo, p_hi = (1 - dl) * R150 ** 2 * S1, (1 + dh) * R150 ** 2 * S1
    Mlo, Mhi = menc_bracket()
    k = Decimal(M_OVER_MPL.numerator) ** 2 / Decimal(M_OVER_MPL.denominator) ** 2 / (
        Decimal(GMC2.numerator) / Decimal(GMC2.denominator))
    dec = lambda x: Decimal(x.numerator) / Decimal(x.denominator)
    Flo = k * dec(psi_lo) * dec(p_lo) / Mhi
    Fhi = k * dec(psi_hi) * dec(p_hi) / Mlo
    print(f"psi(150) in [{float(psi_lo):.12e}, {float(psi_hi):.12e}]")
    print(f"p(150) = 150^2 psi'(150) in [{float(p_lo):.12e}, {float(p_hi):.12e}]")
    print(f"Menc(150) in [{Mlo:.15e}, {Mhi:.15e}] Msun")
    print(f"F(150) in [{Flo:.10e}, {Fhi:.10e}]  (relative half-width {float((Fhi - Flo) / (Fhi + Flo)):.2e})")
    rel = (F150_STORED - float(Flo + Fhi) / 2) / (float(Flo + Fhi) / 2)
    inside = float(Flo) <= F150_STORED <= float(Fhi)
    print(f"stored map F150 = {F150_STORED:.12e}: {'INSIDE' if inside else 'OUTSIDE'} the interval, {rel:+.2e} relative to its centre")


if __name__ == "__main__":
    main()
