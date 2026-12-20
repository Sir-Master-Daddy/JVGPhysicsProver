#!/usr/bin/env python3
"""Galaxy-halo certificate, step H2: the EXACT check (rational arithmetic) that the Lean
certificate will re-run, for map point p365, Milky Way profile.

Model constants enter as rational brackets: rs in [rs_lo, rs_hi], C1 = rho_s rs^3 and
C2 = Mb ab/(2 pi) in [lo, hi] (pi to 20 digits; log 13 and the cube root to ~25 digits, to
be proved in Lean). The field is monotone in the density (comparison principle), so the
subsolution is checked against the high density rho_hi (C1_hi, C2_hi, rs_lo) and the
supersolution against rho_lo (C1_lo, C2_lo, rs_hi).

Per cell [x, x + w] (t = r - x), with u = psi_n (1 - eps h) and h = 1 + a/(r + b):
  sub:   (r+b)^3 D(r) [ r u'' + 2 u' ] - mu2 (r+b)^3 [ rA_D(r) u + r D(r) u^3 ] >= 0
where D = (r + rs)^2 (r + ab)^3 > 0 and rA_D = r A D is a polynomial. Everything is a
polynomial in t with rational coefficients. Positivity on [0, w] is shown the Lean way
(Poly.pe_ge_low): split [0, w] into pieces, Taylor-shift to each piece, and check
c0 - s * sum |c_{k+1}| s^k > 0.

Tail r >= R_END: s = 1/r in [0, 1/R_END]; Laplacian = s^4 d^2/ds^2; same inequality times
powers of (1 + b s), (1 + rs s), (1 + ab s), polynomial in s.

Usage: python3 scripts/halo/exact_p365.py [eps] [digits]
Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import sys
import time
from fractions import Fraction as Fr
from decimal import Decimal, getcontext

import proto_p365 as pr

getcontext().prec = 40


def q(x, digits):
    """Round a float to a short rational (digits significant)."""
    if x == 0:
        return Fr(0)
    return Fr(Decimal(repr(float(x))).normalize().__format__(f".{digits - 1}e"))


# ---------- polynomials as lists of Fractions (index = power) ----------
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def psc(s, a):
    return [s * x for x in a]


def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def pd(a):
    return [i * a[i] for i in range(1, len(a))] or [Fr(0)]


def ppow(a, n):
    out = [Fr(1)]
    for _ in range(n):
        out = pmul(out, a)
    return out


def peval(a, x):
    s = Fr(0)
    for c in reversed(a):
        s = s * x + c
    return s


def shift(a, d):
    """coefficients of a(t + d)."""
    out = [Fr(0)]
    for c in reversed(a):
        out = padd(pmul(out, [d, Fr(1)]), [c])
    return out


def low_bound(a, s):
    """Poly.pe_ge_low: a(t) >= c0 - s * sum |c_{k+1}| s^k on [0, s]."""
    tail = Fr(0)
    for c in reversed(a[1:]):
        tail = tail * s + abs(c)
    return a[0] - s * tail


def positive_on(a, w, max_depth=30):
    """Split [0, w] until every piece passes the crude bound; returns the number of pieces, or
    None if some piece cannot be certified (a(t) really <= 0 somewhere, or depth exhausted)."""
    stack = [(Fr(0), w, 0)]
    pieces = 0
    while stack:
        x0, s, dep = stack.pop()
        b = shift(a, x0) if x0 else a
        if low_bound(b, s) > 0:
            pieces += 1
            continue
        if b[0] <= 0 or dep >= max_depth:
            return None
        stack += [(x0, s / 2, dep + 1), (x0 + s / 2, s / 2, dep + 1)]
    return pieces


# ---------- the model brackets ----------
def brackets(digits=25):
    import math
    rel = Fr(1, 10 ** 15)        # bracket half-width used for the floats here (Lean proves its own)
    def br(x):
        c = q(x, 20)
        return c * (1 - rel), c * (1 + rel)
    return dict(C1=br(pr.C1), C2=br(pr.C2), rs=br(pr.rs))


def build(eps, digits):
    N = pr.adapt(float(sys.argv[3]) if len(sys.argv) > 3 else float(eps) / 2.5)
    nodes = [q(x, 6) for x in N]
    nodes[0] = Fr(0)
    nodes[-1] = Fr(int(pr.R_END))
    nodes = sorted(set(nodes))
    data = [tuple(q(y, digits) for y in pr.node_data(float(x))) for x in nodes]
    T = [q(c, digits) for c in pr.TAIL]
    sR = Fr(1) / nodes[-1]
    dT, ddT = pd(T), pd(pd(T))
    data[-1] = (peval(T, sR), -sR ** 2 * peval(dT, sR), sR ** 4 * peval(ddT, sR) + 2 * sR ** 3 * peval(dT, sR))
    return nodes, data, T


def hermite(x0, x1, a, b):
    """Exact quintic with (p, p', p'') = a at t = 0 and = b at t = w."""
    w = x1 - x0
    p0, d0, s0 = a
    p1, d1, s1 = b
    c0, c1, c2 = p0, d0, s0 / 2
    # remaining c3, c4, c5 from the three end conditions
    r0 = p1 - (c0 + c1 * w + c2 * w ** 2)
    r1 = d1 - (c1 + 2 * c2 * w)
    r2 = s1 - 2 * c2
    c3 = (20 * r0 - 8 * r1 * w + r2 * w ** 2) / (2 * w ** 3)
    c4 = (-30 * r0 + 14 * r1 * w - 2 * r2 * w ** 2) / (2 * w ** 4)
    c5 = (12 * r0 - 6 * r1 * w + r2 * w ** 2) / (2 * w ** 5)
    return [c0, c1, c2, c3, c4, c5]


def ineq_poly(c, x0, eps, sign, consts, mu2, v2, rc, a_h, b_h, ab):
    """sign = -1: sub (u = psi (1 - eps h)); +1: super. Returns the polynomial in t that must be
    >= 0 (sub) — for super the negated inequality is returned so both are '>= 0' checks."""
    C1, C2, rs = consts
    r = [x0, Fr(1)]
    rb = padd(r, [b_h])
    # u (r + b) = psi * ((r + b) + sign eps (r + b) + sign eps a) = psi * L
    L = padd(psc(1 + sign * eps, rb), [sign * eps * a_h])
    g = pmul(c, L)                                  # = u (r + b)
    # u = g / rb ; derivatives via quotient: work with G = u * rb^3 pieces
    # u' = (g' rb - g) / rb^2 ; u'' = (g'' rb^2 - 2 g' rb + 2 g) / rb^3
    g1, g2 = pd(g), pd(pd(g))
    U2 = padd(padd(pmul(g2, pmul(rb, rb)), psc(-2, pmul(g1, rb))), psc(2, g))   # u'' rb^3
    U1 = pmul(padd(pmul(g1, rb), psc(-1, g)), rb)                               # u' rb^3
    D = pmul(ppow(padd(r, [rs]), 2), ppow(padd(r, [ab]), 3))
    rAD = padd(padd(psc(C1 / rc, ppow(padd(r, [ab]), 3)), psc(C2 / rc, ppow(padd(r, [rs]), 2))),
               psc(-v2, pmul(r, D)))
    lhs = pmul(D, padd(pmul(r, U2), psc(2, U1)))
    rhs = psc(mu2, padd(pmul(rAD, pmul(g, pmul(rb, rb))), pmul(pmul(r, D), ppow(g, 3))))
    out = padd(lhs, psc(-1, rhs))
    return out if sign < 0 else psc(-1, out)


def tail_poly(T, eps, sign, consts, mu2, v2, rc, a_h, b_h, ab):
    """Tail r >= R_END in s = 1/r: E s^4 (G'' beta^2 - 2 b G' beta + 2 b^2 G)
    - mu2 [ (C1 s^3 (1+ab s)^3 + C2 s^4 (1+rs s)^2)/rc G beta^2 - v2 E G beta^2 + E G^3 ] >= 0 (sub),
    with beta = 1 + b s, G = u beta, E = (1 + rs s)^2 (1 + ab s)^3."""
    C1, C2, rs = consts
    beta = [Fr(1), b_h]
    L = padd(psc(1 + sign * eps, beta), [0, sign * eps * a_h])
    G = pmul(T, L)
    G1, G2 = pd(G), pd(pd(G))
    E = pmul(ppow([Fr(1), rs], 2), ppow([Fr(1), ab], 3))
    s4 = [0, 0, 0, 0, Fr(1)]
    lap = pmul(pmul(E, s4), padd(padd(pmul(G2, pmul(beta, beta)), psc(-2 * b_h, pmul(G1, beta))), psc(2 * b_h ** 2, G)))
    dens = padd(psc(C1 / rc, pmul([0, 0, 0, Fr(1)], ppow([Fr(1), ab], 3))),
                psc(C2 / rc, pmul(s4, ppow([Fr(1), rs], 2))))
    Gb2 = pmul(G, pmul(beta, beta))
    rhs = psc(mu2, padd(padd(pmul(dens, Gb2), psc(-v2, pmul(E, Gb2))), pmul(E, ppow(G, 3))))
    out = padd(lap, psc(-1, rhs))
    return out if sign < 0 else psc(-1, out)


def main():
    eps = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(3, 10 ** 7)
    digits = int(sys.argv[2]) if len(sys.argv) > 2 else 18
    t0 = time.time()
    nodes, data, T = build(eps, digits)
    B = brackets()
    mu2 = Fr(1, 1) / (Fr("148.37") ** 2) * Fr("42.1697") / 300 * (Fr(1, 1000) / Fr("2e-4")) ** 2
    v2 = 1 - Fr("0.315") / Fr("42.1697")
    h = Fr("0.674")
    rc = Fr("42.1697") * Fr("2.775e11") * h * h / Fr(10 ** 9)
    ab = Fr("0.7")
    a_h, b_h = Fr(30), Fr(20)
    hi = (B["C1"][1], B["C2"][1], B["rs"][0])
    lo = (B["C1"][0], B["C2"][0], B["rs"][1])
    print(f"{len(nodes) - 1} cells, eps = {float(eps):.1e}, node data {digits} digits; build {time.time() - t0:.1f}s")
    tot, fails, maxdeg, maxlen = 0, [], 0, 0
    for i in range(len(nodes) - 1):
        c = hermite(nodes[i], nodes[i + 1], data[i], data[i + 1])
        w = nodes[i + 1] - nodes[i]
        for sign, consts in ((-1, hi), (1, lo)):
            Q = ineq_poly(c, nodes[i], eps, sign, consts, mu2, v2, rc, a_h, b_h, ab)
            maxdeg = max(maxdeg, len(Q) - 1)
            maxlen = max(maxlen, max(len(str(x.numerator)) + len(str(x.denominator)) for x in Q))
            n = positive_on(Q, w)
            if n is None:
                fails.append((float(nodes[i]), sign))
            else:
                tot += n
    sR = Fr(1) / nodes[-1]
    for sign, consts in ((-1, hi), (1, lo)):
        Q = tail_poly(T, eps, sign, consts, mu2, v2, rc, a_h, b_h, ab)
        n = positive_on(Q, sR)
        print(f"tail {'sub' if sign < 0 else 'super'}: degree {len(Q) - 1}, pieces {n}")
        if n is None:
            fails.append(("tail", sign))
    print(f"cells checked in {time.time() - t0:.0f}s: pieces {tot}, failures {len(fails)} {fails[:6]}")
    print(f"max degree {maxdeg}, largest coefficient size {maxlen} digits")


if __name__ == "__main__":
    main()
