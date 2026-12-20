#!/usr/bin/env python3
"""Generate MapPoints/CosmoNN.lean: at every map point, the domain-wall CMB bound, the size of λ, and
the Solar System margins, from the point's proved coupling bounds (Theories/CosmoChecks.lean).

Rules, fixed here:
  walls   every allowed coupling gives δT/T below a cap, the smallest of 1e-9, 1e-8, 5.8e-6 that the
          proved upper limit U satisfies (√2 and √(ρ_c/300) bounded above by rationals rounded up).
          At the point of largest δT/T, the proved allowed coupling L gives δT/T >= 5.6e-6.
  lambda  every coupling between the proved L and the proved U gives 1.0e-103 < λ < 1.1e-90.
  solar   with Q_p = 1: every b up to 73 U passes the perihelion test; the planetary pull at 22 U and the
          satellite-minus-Moon pull at 1.4e4 U stay inside their bounds; β_PPN − 1 < 5.72e-7 below U.
          At the point of largest β_PPN − 1, the allowed L gives β_PPN − 1 >= 5.71e-7.
Point M and ρ_c are the solver's values (benchmark_map.json, matched to the point by its docstring).

Usage: python3 scripts/gen_cosmo.py solvers/benchmark_map.json

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import pathlib
import re
import sys
from fractions import Fraction as Fr
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR

ROOT = pathlib.Path(__file__).resolve().parent.parent
MP = ROOT / "JVGPhysicsProver" / "Theories" / "MapPoints"
DOC = re.compile(r"/-- M = ([0-9.e+-]+) M_Pl, rho_c = ([0-9.e+-]+) rho_crit,0.*?\n(?:.*\n)*?def (p\d+) : Point")
UPPER = re.compile(r"theorem (p\d+)_upper \(b : ℝ\) \(h : allowed \1 b\) : b < ([0-9.e+-]+) :=")
LOWER = re.compile(r"theorem (p\d+)_lower : allowed \1 ([0-9.e+-]+) :=")
WCAPS = ["1e-9", "1e-8", "5.8e-6"]
H0 = Fr("0.70") * Fr("2.1332e-42")
IK = Fr("1.9733e-16") / Fr("3.0857e19")
MPL = Fr("2.435e18")


def sqrt_bound(x, up, d=9):
    v = Decimal(math.sqrt(float(x)))
    q = Decimal(1).scaleb(v.adjusted() - d + 1)
    s = (v / q).to_integral_value(rounding=ROUND_CEILING if up else ROUND_FLOOR) * q
    while (Fr(str(s)) ** 2 < x) if up else (Fr(str(s)) ** 2 > x):
        s += q if up else -q
    return str(s)


def lit(x):
    return f"{x:.12e}".replace("e-0", "e-").replace("e+0", "e").replace("e+", "e")


def main():
    pts = [r for r in json.load(open(sys.argv[1]))["points"] if r["ok"]]
    S2U, S2L = "1.41421357", "1.41421356"
    assert Fr(S2U) ** 2 >= 2 and Fr(S2L) ** 2 <= 2
    worst_w, worst_b, stats = None, None, []
    files = {}
    for f in sorted(MP.glob("Map[0-9][0-9].lean")):
        text = f.read_text()
        docs = {n: (float(m), float(k)) for m, k, n in DOC.findall(text)}
        ups, lows = dict(UPPER.findall(text)), dict(LOWER.findall(text))
        body = []
        for name in sorted(docs, key=lambda n: int(n[1:])):
            m4, k4 = docs[name]
            r = next(x for x in pts if abs(x["M"] / m4 - 1) < 1e-9 and abs(x["rho_c"] / k4 - 1) < 2e-4)
            ml = f"{m4:.4e}".replace("e-0", "e-")          # the grid value, exact (as in SolarSystemNN)
            m, rc = Fr(ml), Fr(lit(r["rho_c"]))
            rcl = lit(r["rho_c"])
            U, L = Fr(ups[name]), Fr(lows[name])
            srU, srL = sqrt_bound(rc / 300, True), sqrt_bound(rc / 300, False)
            mu_ub = Fr(1) / Fr("148.37") * Fr(srU) * (Fr("1e-3") / m) * IK
            dT_ub = Fr(S2U) / 6 * U * m ** 4 * mu_ub / H0
            cap = next(c for c in WCAPS if dT_ub <= Fr(c))
            mu_lb = Fr(1) / Fr("148.37") * Fr(srL) * (Fr("1e-3") / m) * IK
            dT_lb = Fr(S2L) / 6 * L * m ** 4 * mu_lb / H0
            C = (Fr(1) / Fr("148.37")) ** 2 * (rc / 300) * (Fr("1e-3") / m) ** 2 * IK ** 2
            assert Fr("1.0e-103") * (U * m ** 4 * MPL ** 2) <= C < Fr("1.1e-90") * (L * m ** 4 * MPL ** 2), name
            stats.append(dict(name=name, cap=cap, llr="LLR" in r["binding"], M=m4))
            if worst_w is None or dT_lb > worst_w[0]:
                worst_w = (dT_lb, name, ml, rcl, srL, lows[name])
            P = name
            body.append(
                f"/-- {P}: domain walls, λ and the Solar System margins at every allowed coupling. -/\n"
                f"theorem {P}_walls (b : ℝ) (h : allowed {P} b) : wallDT b {ml} {rcl} < {cap} :=\n"
                f"  wallDT_lt (s2 := {S2U}) (sr := {srU}) (by norm_num) (by norm_num) ({P}_upper b h) (by norm_num)\n"
                f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num [invKpc, H0])\n"
                f"theorem {P}_lam (b : ℝ) (hL : {lows[P]} ≤ b) (h : allowed {P} b) :\n"
                f"    1.0e-103 < quartic b {ml} {rcl} ∧ quartic b {ml} {rcl} < 1.1e-90 :=\n"
                f"  lam_bounds (by norm_num) (by norm_num) (by norm_num) hL ({P}_upper b h) (by norm_num)\n"
                f"    (by norm_num [invKpc, M_PL]) (by norm_num [invKpc, M_PL])\n"
                f"theorem {P}_margins :\n"
                f"    (∀ b, 0 ≤ b → b ≤ 73 * {ups[P]} → dchi2 (one (kBeta {P} {ml}) betaPPN) b ≤ T95.value) ∧\n"
                f"    kPlanet {P} * (22 * {ups[P]}) ≤ deltaEarth ∧ kOrbit {P} * (1.4e4 * {ups[P]}) ≤ 1e-8 ∧\n"
                f"    (∀ b, b < {ups[P]} → kBeta {P} {ml} * b < 5.72e-7) :=\n"
                f"  margins_of_upper (P := {P}) (m := {ml}) (U := {ups[P]}) (F := 73) (G := 22) (H := 1.4e4) (c := 5.72e-7)\n"
                f"    (by norm_num [kBeta, {P}]) (by norm_num [kBeta, {P}]) (by norm_num [kPlanet, deltaEarth, {P}])\n"
                f"    (by norm_num [kOrbit, {P}]) (by norm_num [kBeta, {P}])\n")
            kB = 2 * Fr(r["psi_sun"]) ** 2 * Fr(r["Q_sun"]) ** 2 / m ** 2  # only to choose the worst point
            if worst_b is None or kB * L > worst_b[0]:
                worst_b = (kB * L, name, ml, lows[name])
        files[f] = body
    for f, body in files.items():
        out = [f"-- AUTO-GENERATED by scripts/gen_cosmo.py from {f.name}. Do not edit by hand.",
               "import JVGPhysicsProver.Theories.CosmoChecks",
               f"import JVGPhysicsProver.Theories.MapPoints.{f.stem}", "",
               "namespace JVGPhysicsProver.Theories.MapPoints",
               "open JVGPhysicsProver.Theories.ProfileLimit JVGPhysicsProver.Theories.SolarSystemTests JVGPhysicsProver.Theories.CosmoChecks",
               "noncomputable section", ""] + body
        if worst_w[1] in "".join(body) and f"theorem {worst_w[1]}_walls" in "".join(body):
            _, P, ml, rcl, srL, Ll = worst_w
            out.append(f"/-- The largest δT/T on the map: at {P} the allowed coupling {Ll} gives δT/T ≥ 5.6e-6. -/\n"
                       f"theorem walls_worst : allowed {P} {Ll} ∧ (5.6e-6 : ℝ) ≤ wallDT {Ll} {ml} {rcl} :=\n"
                       f"  ⟨{P}_lower, wallDT_gt (s2 := 1.41421356) (sr := {srL}) (L := {Ll}) (by norm_num) le_rfl (by norm_num)\n"
                       f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [invKpc, H0])⟩\n")
        if f"theorem {worst_b[1]}_walls" in "".join(body):
            _, P, ml, Ll = worst_b
            out.append(f"/-- The largest β_PPN − 1 on the map: at {P} the allowed coupling {Ll} gives at least 5.71e-7. -/\n"
                       f"theorem ppn_worst : allowed {P} {Ll} ∧ (5.71e-7 : ℝ) ≤ kBeta {P} {ml} * {Ll} :=\n"
                       f"  ⟨{P}_lower, by norm_num [kBeta, {P}]⟩\n")
        out += ["end", "end JVGPhysicsProver.Theories.MapPoints", ""]
        (MP / f.name.replace("Map", "Cosmo")).write_text("\n".join(out))
    for c in WCAPS:
        print(f"walls cap {c}: {sum(s['cap'] == c for s in stats)} points")
    print("largest wall cap where LLR binds:", max((s["cap"] for s in stats if s["llr"]), key=WCAPS.index))
    print("largest wall cap for M >= 1e-4:", max((s["cap"] for s in stats if s["M"] >= 1e-4 - 1e-12), key=WCAPS.index))
    print("worst walls point", worst_w[1], float(worst_w[0]), "; worst PPN point", worst_b[1], float(worst_b[0]))


if __name__ == "__main__":
    main()
