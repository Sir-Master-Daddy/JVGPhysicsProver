#!/usr/bin/env python3
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. All rights reserved; see LICENSE-PIPELINE.
"""Re-check the structural patterns of PATTERNS.md against the Lean sources.

A pattern that stops holding is information, not necessarily an error, so
this script reports HOLDING / CHANGED per pattern and exits non-zero only if
something CHANGED, so CI shows the break and someone updates PATTERNS.md.

Usage: python3 scripts/check_patterns.py [audit-output.txt]

The audit file (from `lake env lean Audit.lean`) is used to confirm that every
theorem a pattern rests on is proved with standard axioms only.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
All rights reserved; see LICENSE-PIPELINE.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "JVGPhysicsProver"
STD = {"propext", "Classical.choice", "Quot.sound"}

FILES = {p.relative_to(SRC).with_suffix("").as_posix(): p.read_text() for p in SRC.rglob("*.lean")}
CODE = {k: re.sub(r"/-.*?-/", "", v, flags=re.S) for k, v in FILES.items()}  # strip docstrings/comments
CODE = {k: re.sub(r"--.*", "", v) for k, v in CODE.items()}

VECTOR_IDS = ["gB", "mB", "M_N", "cevnsShift", "brInv", "freezeIn", "psNN", "widthNN", "gLimMaj"]
SCALAR_IDS = ["gammaShift", "tracerExcess", "gasStar", "gasStarExcess", "dwarfOffset", "F150_w", "psi_sun_w", "Q_star_w",
              "betaOfA", "massOfA", "facSSB", "ssbFactor"]


def audited(path):
    if not path or not pathlib.Path(path).exists():
        return None
    txt = pathlib.Path(path).read_text().replace("\n ", " ")
    ok = {}
    for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", txt):
        axs = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
        ok[m.group(1).rsplit(".", 1)[-1]] = not (axs - STD)
    return ok


def defined(name, kind="theorem"):
    return [k for k, v in CODE.items() if re.search(rf"^{kind} {re.escape(name)}\b", v, re.M)]


def uses(name):
    """Files that use `name` other than where it is declared."""
    out = []
    for k, v in CODE.items():
        body = re.sub(rf"^(theorem|def) {re.escape(name)}\b.*$", "", v, flags=re.M)
        if re.search(rf"(?<![\w.']){re.escape(name)}(?![\w'])|\.{re.escape(name)}(?![\w'])", body):
            out.append(k)
    return out


def num(defname):
    for v in CODE.values():
        m = re.search(rf"def {re.escape(defname)} : Input := ⟨([-0-9.e]+)", v)
        if m:
            return float(m.group(1))
    raise KeyError(defname)


def mixed_decls():
    """Theorems whose statement or proof uses both a scalar and a vector quantity."""
    out = []
    for k, v in CODE.items():
        for m in re.finditer(r"^theorem (\S+)(.*?)(?=^(?:theorem|def|structure|end)\b|\Z)", v, re.M | re.S):
            body = m.group(2)
            has = lambda ids: any(re.search(rf"(?<![\w.']){re.escape(i)}(?![\w'])", body) for i in ids)
            if has(VECTOR_IDS) and has(SCALAR_IDS):
                out.append(f"{k}:{m.group(1)}")
    return out


def main():
    ok_ax = audited(sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "audit-output.txt"))
    results = []

    def need(*names):
        miss = [n for n in names if not defined(n)]
        bad = [n for n in names if ok_ax is not None and not ok_ax.get(n, False)]
        return miss, bad

    def report(num_, title, cond, detail):
        results.append((num_, title, cond, detail))

    # 1. coupling_bound carries the bounds
    users = sorted(set(uses("coupling_bound")))
    report(1, "one lemma carries most bounds", len(users) >= 3, f"coupling_bound used in {', '.join(users)}")

    # 2. scalar and vector sectors never share a parameter: no single theorem uses both
    cross = mixed_decls()
    report(2, "scalar and vector sectors factorize", not cross,
           "no theorem mixes β-sector and vector-sector quantities" if not cross else f"mixed: {cross}")

    # 3. the 50 MeV line closes NN decay; freeze-in evaluated only at M_N >= m_B/2
    miss, bad = need("psNN_zero", "widthNN_zero")
    f50 = num("freezeIn50")
    report(3, "one threshold does double duty (M_N = m_B/2)", not miss and not bad and f50 < 0.17 / 3,
           f"psNN_zero, widthNN_zero proved; R_max(50 MeV) = {f50}")

    # 4. hard switches
    miss, bad = need("psNN_zero", "off_above_zSSB", "boost_below_one_z0")
    step = any("def dNeff_RHN (τ : ℝ) : ℝ := if τ < 1 then 0 else 3" in v for v in CODE.values())
    report(4, "hard switches, not gradual turn-ons", not miss and not bad and step and num("boost027_z0") < 1,
           f"exact zeros proved, ΔN_eff step present, z=0 boost {num('boost027_z0')} (computed at β = 0.27, old benchmark)")

    # 5. B-L charge doubly determined
    miss, bad = need("anomaly_free_iff", "anomCubic_forces_one")
    report(5, "anomaly cancellation doubly determined", not miss and not bad, "anomaly_free_iff, anomCubic_forces_one proved")

    # 6. CEvNS: target ratio = nuclear-factor ratio; argon/cesium
    miss, bad = need("cevns_target_ratio", "argon_over_cesium", "shift_scales_g2")
    report(6, "one coupling fits every CEνNS target", not miss and not bad,
           "ratio of shifts = ratio of nuclear factors (g, m, q cancel); Ar/Cs in (1.075, 1.077)")

    # 7. freeze-in tighter than NA64
    miss, bad = need("freezeIn_tighter_than_na64")
    ceil = 1e-4 * (num("dNeff_max") / (3 * num("scanR_100_50_g1em4"))) ** 0.25
    na64 = num("scanNA64gLim100")
    report(7, "freeze-in is the tighter vector gate", not miss and not bad and ceil < na64,
           f"freeze-in ceiling {ceil:.3g} vs NA64 {na64:.3g} (benchmark 3.3e-5: margins {ceil / 3.3e-5:.2f}x, {na64 / 3.3e-5:.2f}x)")

    # 8. frontier = definitions + conditional lemmas; excluded_of_fail unused
    dead = uses("excluded_of_fail")
    report(8, "frontier is definitions + conditional lemmas", not dead,
           "excluded_of_fail still unused" if not dead else f"excluded_of_fail now used in {dead}")

    # 9. beta-free ratios
    miss, bad = need("halo_gamma_link", "dwarf_halo_link", "gas_star_ratio_beta_free")
    report(9, "β-free ratios between scalar observables", not miss and not bad,
           "halo/Cassini 2700–2720, dwarf/halo 5.5–5.6, gas/star 1/Q — all β-free")

    # 10. dwarf sweep: lighter dwarfs always show more, offsets never exceed 2 beta^2, knee ~ M^2.75
    sweep = ROOT / "solvers" / "dwarf_sweep_output.csv"
    if sweep.exists():
        import csv
        import math
        R = list(csv.DictReader(open(sweep)))
        F = {(float(r["M_over_Mpl"]), float(r["rho_c"]), float(r["logM200"]), float(r["cfac"])): float(r["F2kpc"])
             for r in R}
        L = sorted({k[2] for k in F})
        viol = sum(F[(m, k, b, c)] > F[(m, k, a, c)] for (m, k, a, c) in F for b in L if b > a and (m, k, b, c) in F)
        fmax = max(F.values())
        nan = sum(math.isnan(v) for v in F.values())
        ok = viol == 0 and fmax < 2 and nan == 0
        report(10, "dwarf offsets: monotone in halo mass, ceiling 2β²", ok,
               f"{len(F)} solves, {viol} monotonicity violations, max F = {fmax:.4f} (< 2), {nan} failed")
    else:
        report(10, "dwarf offsets: monotone in halo mass, ceiling 2β²", False, "dwarf_sweep_output.csv missing")

    # forward predictions proved in Lean
    miss, bad = need("dwarf_ratio_beta_free", "dwarf_ratio_benchmark", "neff_cevns_link", "cesium_excess_ceiling",
                     "wlm_predicted_gas_heavier", "wlm_observed_gas_lighter",
                     "csi_allows_every_freezeIn_coupling", "ge_excess_ceiling", "ge_allows_every_freezeIn_coupling")
    report(11, "forward predictions proved", not miss and not bad,
           "dwarf ratio β-free (1.92–1.93 at benchmark); ΔN_eff = 33 δ²; Cs excess < 7.2% (COHERENT CsI, Ge consistent); WLM sign check")

    changed = 0
    for n, title, cond, detail in results:
        print(f"Pattern {n}: {'HOLDING' if cond else 'CHANGED'}  {title}\n    {detail}")
        changed += not cond
    if ok_ax is None:
        print("(no audit-output.txt: theorem axioms not checked)")
    print(f"check_patterns: {len(results) - changed}/{len(results)} holding")
    sys.exit(1 if changed else 0)


if __name__ == "__main__":
    main()
