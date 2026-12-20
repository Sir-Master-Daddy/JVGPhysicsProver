#!/usr/bin/env python3
"""Generate JVGPhysicsProver/Validated/SunQ/M*.lean: log-slope certificates for the Sun's linear
screening field at every map mass (and at M = 1e-3, which normalizes Q_star).

Mirrors SunField.massOK exactly in Fractions and refuses to write a failing certificate.
Fixed rule (same for every mass): k2 = 6 Phi/M^2 (Phi = 2.12e-6), m2 = k2/10^25,
u-cells from u0 = 1e-4 inside the images of the Lane-Emden pieces, width
min(0.3/sqrt(k2 * 54.2 * theta^3), u/2) rounded down to 2 digits; theta re-expanded at
xh = (lo + hi)/2 to degree 6 (20 digits); Riccati Taylor polynomial of degree 12 (16 digits)
centred between the incoming bounds; offsets d0 + d1 t with the largest decay that passes.

Usage: python3 scripts/solar/gen_sun_field.py [--only INDEX]
"""
from fractions import Fraction as Fr
import json, math, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
from le_enclosure import padd, pmul, pd, pabs_eval, peval, rnd
import gen_le_cert

OUT = os.path.join(ROOT, "JVGPhysicsProver", "Validated", "SunQ")
PHI = Fr(212, 10 ** 8)
U0 = Fr(1, 10 ** 4)
CW, DS, SDIG, NV, VDIG = Fr(3, 10), 6, 20, 12, 16
SEG = 5   # cells per kernel check (kernel memory grows with the size of one check)


def psc(s, c): return [s * x for x in c]


def pcomp(c, g):
    r = []
    for a in reversed(c):
        r = padd([a], pmul(g, r))
    return r


def up(x, d=3):
    if x <= 0: return Fr(0)
    e = math.floor(math.log10(float(x))) - d + 1
    q = Fr(10) ** e
    return math.ceil(x / q) * q


def dn(x, d):
    """round down to d significant digits"""
    if x == 0: return Fr(0)
    e = math.floor(math.log10(abs(float(x)))) - d + 1
    q = Fr(10) ** e
    return math.floor(x / q) * q


def upd(x, d): return -dn(-x, d)


def plow(c, h):
    if len(c) == 0: return Fr(0)
    if len(c) == 1: return c[0]
    return min(c[0], c[0] + c[1] * h) - h * h * pabs_eval(c[2:], h)


def ricPoly(a, w, f):
    return padd(pmul([a, Fr(1)], padd(padd(pd(w), psc(-1, f)), pmul(w, w))), psc(2, w))


def cube(s): return pmul(pmul(s, s), s)


class LE:
    def __init__(self):
        c0, rho0, D0, S0, cells, surf = gen_le_cert.build()
        self.c0, self.D0, self.cells = c0, D0, cells
        self.lo, self.hi, self.slo, self.shi = surf["lo"], surf["hi"], surf["slo"], surf["shi"]
        self.xh, self.ex = (self.lo + self.hi) / 2, (self.hi - self.lo) / 2
        # pieces exactly as SunField.pieces
        self.pieces = [(Fr(0), Fr(1, 2), c0, D0)] + [(d["a"], gen_le_cert.H, d["c"], d["G"]) for d in cells]
        self.cenT = c0[1:]
        assert Fr(1, 2) + D0 <= 1 - Fr(1, 2) * pabs_eval(self.cenT, Fr(1, 2))


def grid(le, k2):
    kmax = float(k2) * 54.2
    out = []
    for i, (a, w, p, G) in enumerate(le.pieces):
        ua, ub = a / le.xh, min((a + w) / le.xh, Fr(1))
        if ub <= U0: continue
        ua = max(ua, U0)
        if ua >= 1: break
        s0 = ua
        while s0 < ub:
            th = float(peval(p, s0 * le.xh - a))
            hw = min(float(CW) / math.sqrt(kmax * max(th, 1e-9) ** 3), float(s0) / 2)
            e = math.floor(math.log10(hw)) - 1
            hs = Fr(math.floor(hw / 10 ** e)) * Fr(10) ** e
            if s0 + hs > ub or ub - (s0 + hs) < hs / 4: hs = ub - s0
            q = pcomp(p, [le.xh * s0 - a, le.xh])
            s = [rnd(x, SDIG) for x in q[:DS + 1]]
            sig = up(G + pabs_eval(padd(q, psc(-1, s)), hs) + le.ex * (s0 + hs), 3)
            # thetaOK
            assert a <= le.xh * s0 and le.xh * (s0 + hs) <= a + w and 0 <= s0 and 0 <= hs and s0 + hs <= 1
            out.append(dict(a=s0, h=hs, pi=i, s=s, sig=sig))
            s0 += hs
    assert out[0]["a"] == U0 and out[-1]["a"] + out[-1]["h"] == 1
    return out


def riccati_taylor(a, v0, f, n):
    v = [v0]
    for k in range(n):
        g = padd(f, psc(-1, pmul(v, v)))
        gk = g[k] if k < len(g) else 0
        gk1 = g[k - 1] if 0 <= k - 1 < len(g) else 0
        v.append((a * gk + gk1 - (k + 2) * v[k]) / (a * (k + 1)))
    return v


def mass(le, k2):
    Klo = dn(k2 * le.lo / (3 * (-le.slo)), 20)
    Khi = upd(k2 * le.hi / (3 * (-le.shi)), 20)
    m2 = k2 / 10 ** 25
    assert 0 <= Klo and Klo * 3 * (-le.slo) <= k2 * le.lo and k2 * le.hi <= Khi * 3 * (-le.shi)
    assert le.shi < 0 and le.hi * U0 <= Fr(1, 2) and m2 <= Klo / 8
    W, Z = Khi * U0 / 3, Fr(0)
    out, segs = [], []
    g = grid(le, k2)
    for j, c in enumerate(g):
        a, h, s, sig = c["a"], c["h"], c["s"], c["sig"]
        fhi = psc(Khi, cube(padd(s, [sig])))
        flo = padd(psc(Klo, cube(padd(s, [-sig]))), [-m2])
        fm = psc((Klo + Khi) / 2, cube(s))
        mid = rnd((W + Z) / 2, 20)
        vh = [rnd(x, VDIG) for x in riccati_taylor(a, mid, fm, NV)]
        vh[0] = mid
        d0 = up(max(W - mid, mid - Z), 4)
        rate = float(2 * mid + 2 / a)
        found = None
        for frac in (0.7, 0.5, 0.3, 0.15, 0.05, 0.0):
            for fl in [Fr(0)] + [Fr(1, 10 ** k) for k in (16, 14, 12, 10, 8, 6, 4)]:
                dend = max(up(d0 * Fr(math.exp(-frac * rate * float(h))).limit_denominator(10 ** 6)), fl)
                d1 = (dend - d0) / h
                d1 = upd(d1, 4) if d1 != 0 else Fr(0)
                w, z = padd(vh, [d0, d1]), padd(vh, [-d0, -d1])
                if plow(ricPoly(a, w, fhi), h) > 0 and plow(psc(-1, ricPoly(a, z, flo)), h) > 0:
                    found = (d1, w, z); break
            if found: break
        if not found:
            raise RuntimeError(f"k2={k2}: no Riccati bound at u={float(a)}")
        d1, w, z = found
        assert W <= peval(w, 0) and peval(z, 0) <= Z
        out.append(dict(c, v=vh, d0=d0, d1=d1))
        W, Z = peval(w, h), peval(z, h)
        if len(out) == SEG or j == len(g) - 1:      # segment end: round outward
            W, Z = upd(W, 20), dn(Z, 20)
            segs.append(dict(cells=out, e=a + h, We=W, Ze=Z))
            out = []
    Wf, Zf = upd(W, 16), dn(Z, 16)
    return dict(k2=k2, Klo=Klo, Khi=Khi, m2=m2, Wf=Wf, Zf=Zf, segs=segs,
                ncells=sum(len(sg["cells"]) for sg in segs))


def q(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def qlist(c):
    return "[" + ", ".join(q(x) for x in c) + "]"


def lean_file(name, M, r, imp):
    def cell(c):
        return (f"  {{ a := {q(c['a'])}, h := {q(c['h'])}, pi := {c['pi']}, σ := {q(c['sig'])}, "
                f"d0 := {q(c['d0'])}, d1 := {q(c['d1'])},\n    s := {qlist(c['s'])},\n    v := {qlist(c['v'])} }}")
    body, prev = [], ("u0", "(Khi * u0 / 3)", "0")
    for k, sg in enumerate(r["segs"]):
        body.append(f"def seg{k} : List SCell := [\n" + ",\n".join(cell(c) for c in sg["cells"]) + "]\n")
        body.append(f"def e{k} : ℚ := {q(sg['e'])}\ndef W{k} : ℚ := {q(sg['We'])}\ndef Z{k} : ℚ := {q(sg['Ze'])}\n")
        body.append(f"theorem ok{k} : SunField.chainOK Khi Klo m2 e{k} W{k} Z{k} {prev[0]} {prev[1]} {prev[2]} seg{k} = true := by\n"
                    f"  decide +kernel\n")
        prev = (f"e{k}", f"W{k}", f"Z{k}")
    n = len(r["segs"])
    segs = "[" + ", ".join(f"(seg{k}, e{k}, W{k}, Z{k})" for k in range(n)) + "]"
    proof = "".join(f"segsOK_cons ok{k} (" for k in range(n)) + "segsOK_nil (by decide +kernel)" + ")" * n
    I = r["k2"] / 3
    Q = lambda L: L / ((1 + L) * I)
    return f'''import {imp}

/-!
# Sun log-slope certificate at M = {M} M_Pl (generated)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

GENERATED by scripts/solar/gen_sun_field.py; do not edit by hand. k² = 6Φ/M² with
Φ = 2.12e-6; {r["ncells"]} u-cells in {n} segments, each re-checked by `decide +kernel`; `logslope`
then bounds the log slope u'(1)/u(1) of the linear problem (any m ∈ [0, m₂]) in [Zf, Wf], i.e.
Q = L/((1 + L) k²/3) ∈ [{float(Q(r["Zf"])):.15g}, {float(Q(r["Wf"])):.15g}].
-/

namespace JVGPhysicsProver.Validated.SunQ.{name}
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.SunField Set

set_option maxRecDepth 100000

def k2 : ℚ := {q(r["k2"])}
def Klo : ℚ := {q(r["Klo"])}
def Khi : ℚ := {q(r["Khi"])}
def m2 : ℚ := {q(r["m2"])}
def u0 : ℚ := {q(U0)}
def Wf : ℚ := {q(r["Wf"])}
def Zf : ℚ := {q(r["Zf"])}

theorem head : headOK k2 Klo Khi m2 u0 = true := by decide +kernel

{chr(10).join(body)}
def segs : List (List SCell × ℚ × ℚ × ℚ) := {segs}

theorem segs_ok : segsOK Khi Klo m2 Wf Zf u0 (Khi * u0 / 3) 0 segs :=
  {proof}

variable {{θ θ1 θ2 : ℝ → ℝ}} {{X : ℝ}}

/-- Log slope of the Sun's linear field at M = {M} M_Pl. -/
theorem logslope (L : LE θ θ1 θ2 X) (hX : 7 ≤ X) {{x1 : ℝ}}
    (hx1 : x1 ∈ Ioo (LEData.lo : ℝ) LEData.hi) (hz : θ x1 = 0)
    (hs : (LEData.slo : ℝ) ≤ θ1 x1 ∧ θ1 x1 ≤ LEData.shi) (hpos : ∀ x ∈ Ico 0 x1, 0 < θ x)
    {{m : ℝ}} (hm0 : 0 ≤ m) (hm : m ≤ m2)
    {{u p q : ℝ → ℝ}} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hq : ∀ r ∈ Ioo (0 : ℝ) 1,
      q r = r ^ 2 * (k2 * x1 / (3 * -θ1 x1) * θ (x1 * r) ^ 3 - m) * u r)
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0) :
    (Zf : ℝ) ≤ p 1 / u 1 ∧ p 1 / u 1 ≤ Wf :=
  SunField.logslope L hX hx1 hz hs hpos head segs_ok hm0 hm huc hpc hud hpd hq hup hp0

end JVGPhysicsProver.Validated.SunQ.{name}
'''


def masses():
    d = json.load(open(os.path.join(ROOT, "solvers", "benchmark_map.json")))
    ms = sorted({r["M"] for r in d["points"] if r["ok"]})
    return [Fr(m).limit_denominator(10 ** 9) for m in ms] + [Fr(1, 1000)]


def main():
    only = int(sys.argv[sys.argv.index("--only") + 1]) if "--only" in sys.argv else None
    le = LE()
    os.makedirs(OUT, exist_ok=True)
    summary = []
    for i, M in enumerate(masses()):
        if only is not None and i != only: continue
        t = time.time()
        k2 = 6 * PHI / M ** 2
        r = mass(le, k2)
        name = f"M{i:02d}"
        # two import chains (even / odd) so that at most two certificates are checked at once
        imp = "JVGPhysicsProver.Validated.SunField" if i < 2 else f"JVGPhysicsProver.Validated.SunQ.M{i - 2:02d}"
        open(os.path.join(OUT, name + ".lean"), "w").write(lean_file(name, f"{float(M):.4g}", r, imp))
        I = k2 / 3
        Q = lambda L: L / ((1 + L) * I)
        summary.append(dict(i=i, M=float(M), k2=float(k2), cells=r["ncells"], Zf=float(r["Zf"]),
                            Wf=float(r["Wf"]), Qlo=float(Q(r["Zf"])), Qhi=float(Q(r["Wf"]))))
        print(f"{name} M={float(M):.4g} k2={float(k2):.6g} cells={r['ncells']} "
              f"L in [{float(r['Zf']):.15g}, {float(r['Wf']):.15g}] "
              f"Q in [{float(Q(r['Zf'])):.15g}, {float(Q(r['Wf'])):.15g}] ({time.time() - t:.0f}s)", flush=True)
    if only is None:
        json.dump(summary, open(os.path.join(OUT, "summary.json"), "w"), indent=1)
        n = len(masses())
        open(os.path.join(OUT, "All.lean"), "w").write(
            "-- AUTO-GENERATED by scripts/solar/gen_sun_field.py: the ends of the two import chains.\n"
            f"import JVGPhysicsProver.Validated.SunQ.M{n - 2:02d}\nimport JVGPhysicsProver.Validated.SunQ.M{n - 1:02d}\n")


if __name__ == "__main__":
    main()
