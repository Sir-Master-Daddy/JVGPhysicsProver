#!/usr/bin/env python3
"""Rigorous (exact-rational) enclosure of the n=3 Lane-Emden profile, mirroring the Lean
lemmas in JVGPhysicsProver/Validated/LaneEmden.lean (centre_bound, cell_step, gronwall_le).
All arithmetic is fractions.Fraction; floats are used only to choose parameters.
Output: per-cell polynomial coefficients and certified error bounds."""
from fractions import Fraction as Fr
import math, sys, json

def rnd(x, digits=30):
    """Round a Fraction to a decimal with the given significant digits (approximation only)."""
    if x == 0: return Fr(0)
    e = math.floor(math.log10(abs(float(x)))) if float(x) != 0 else 0
    s = 10 ** (digits - 1 - e) if digits - 1 - e >= 0 else None
    if s is None:
        d = 10 ** (e - digits + 1); return Fr(round(x / d)) * d
    return Fr(round(x * s), s)

def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    if not a or not b: return []
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return r
def pd(c): return [c[k] * k for k in range(1, len(c))]
def pabs_eval(c, h):
    v = Fr(0)
    for x in reversed(c): v = abs(x) + h * v
    return v
def peval(c, t):
    v = Fr(0)
    for x in reversed(c): v = x + t * v
    return v

def exp_upper(x, N=None, n=12):
    """exp(x) <= (taylor_n(x/N) + (x/N)^n (n+1)/(n! n))^N, x >= 0 (Mathlib Real.exp_bound)."""
    if N is None: N = max(1, math.ceil(float(x) * 4))
    y = x / N
    s = sum(y ** k / math.factorial(k) for k in range(n)) + y ** n * (n + 1) / (math.factorial(n) * n)
    return Fr(s) ** N, N, n

def centre(xi0, deg, digits=30):
    # theta = sum c_j xi^j; recurrence c_{k+2} = -s_k/((k+2)(k+3)), s = coeffs of theta^3
    c = [Fr(1), Fr(0)]
    while len(c) < deg + 1:
        k = len(c) - 2
        s = pmul(pmul(c, c), c)
        sk = s[k] if k < len(s) else 0
        c.append(-sk / ((k + 2) * (k + 3)))
    c = [rnd(x, digits) for x in c]
    # defect: xi*p2 + 2 p1 + xi p^3 = xi * rho(xi)
    R = padd(padd(pmul([0, 1], pd(pd(c))), [2 * x for x in pd(c)]), pmul([0, 1], pmul(pmul(c, c), c)))
    assert R[0] == 0
    rho_l = R[1:]
    rho = pabs_eval(rho_l, xi0)
    D = xi0 ** 2 * rho / (6 - 3 * xi0 ** 2)
    S = xi0 * (3 * D + rho) / 3
    return c, D, S

def local_taylor(a, th, th1, deg, digits=30):
    # (a+t) th'' + 2 th' + (a+t) th^3 = 0 ; c_{k+2} = -[(k+1)(k+2) c_{k+1} + a s_k + s_{k-1}]/(a(k+1)(k+2))
    c = [th, th1]
    while len(c) < deg + 1:
        k = len(c) - 2
        s = pmul(pmul(c, c), c)
        sk = s[k] if k < len(s) else 0
        skm = s[k - 1] if 0 <= k - 1 < len(s) else 0
        c.append(-((k + 1) * (k + 2) * c[k + 1] + a * sk + skm) / (a * (k + 1) * (k + 2)))
    return [rnd(x, digits) for x in c]

def run(xi0=Fr(1, 2), h=Fr(1, 8), deg=18, xend=Fr(69, 10), digits=32, verbose=False):
    c0, D, S = centre(xi0, 40, digits)
    p_xi0 = peval(c0, xi0); p1_xi0 = peval(pd(c0), xi0)
    e0, e1 = D, S                        # |theta - p| , |theta' - p'| at xi0
    cells = []
    a = xi0
    th, th1 = p_xi0, p1_xi0
    while a < xend:
        b = a + h
        c = local_taylor(a, th, th1, deg, digits)
        # junction: the new piece starts at its own rounded values; add the jump to the error
        e0 += abs(c[0] - th); e1 += abs(c[1] - th1)
        # defect R(t) = (a+t) p2 + 2 p1 + (a+t) p^3, |defect| <= |R|/a
        R = padd(padd(pmul([a, 1], pd(pd(c))), [2 * x for x in pd(c)]), pmul([a, 1], pmul(pmul(c, c), c)))
        rho = pabs_eval(R, h) / a
        pmax = pabs_eval(c, h)
        def step(B):
            w = Fr(1) / rnd(Fr(math.sqrt(3 * float(B) ** 2)), 6) if B > 0 else Fr(1)
            K = max(1 / w, w * 3 * B ** 2 + 2 / a)
            delta = max(e0, w * e1)
            E, N, n = exp_upper(K * h)
            G = delta * E + (w * rho) / K * (E - 1)
            return G, w, K
        G1, w1, K1 = step(Fr(1))
        B2 = min(Fr(1), pmax + G1)
        G2, w2, K2 = step(B2)
        G, w = (G2, w2) if G2 < G1 else (G1, w1)
        e0, e1 = G, G / w
        th, th1 = peval(c, h), peval(pd(c), h)
        cells.append(dict(a=a, b=b, rho=float(rho), K=float(K2), G=float(G), th_b=float(th)))
        if verbose: print(f"{float(a):.3f} rho={float(rho):.2e} K={float(K2):.2f} err={float(e0):.3e} th={float(th):.6f}")
        a = b
    return cells, (e0, e1), dict(D=float(D), S=float(S))

if __name__ == "__main__":
    import time
    for (h, deg) in [(Fr(1, 4), 16), (Fr(1, 8), 14), (Fr(1, 8), 18)]:
        t = time.time()
        cells, (e0, e1), c0 = run(h=h, deg=deg)
        print(f"h={h} deg={deg} cells={len(cells)} centre D={c0['D']:.2e} final |dθ|<={float(e0):.3e} |dθ'|<={float(e1):.3e}  max rho={max(c['rho'] for c in cells):.2e}  ({time.time()-t:.1f}s)")
