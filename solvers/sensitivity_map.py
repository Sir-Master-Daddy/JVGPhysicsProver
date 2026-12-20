#!/usr/bin/env python3
"""Sensitivity of the allowed-region map to the choices the reviewers questioned (Dec 2, 2026).

Reruns the limits from the stored profile coefficients in benchmark_map.json (no new solve),
with every rule of benchmark_select.py unchanged except the one varied:

  Dwarf treatment
    PREREG    the paper's primary: the pre-registered WLM error 0.20, the gas side corrected for pressure
              support by the rule's standard formula, one WLM radius per test (Leaman and MeerKAT).
    W1        WLM error from measured scatter (rule W1, chosen after the data were seen).
    UNCORR    WLM gas side without the pressure-support correction (D = -0.30, -0.18).
    BOTH      also the two-radius readings, treating WLM's correlated radii as independent.
    NOWLM     WLM dropped: IC 1613 and ESO 488-G049 only.
  Point set
    all       every solved point (the paper's Table I)
    isolated  only points whose range is below half the M31 distance (rule E2 unflagged)
  LLR combination
    the paper requires each of the five LLR solutions to pass. The five share most of their
    lunar-ranging data, so a joint fit that treats them as independent double-counts; its
    effect is reported as one ratio, which is the same at every point because every LLR
    prediction is -A_llr * b with one coefficient A_llr per point.

Output: solvers/sensitivity_map.json and a table on stdout.
Usage: python3 solvers/sensitivity_map.py solvers/benchmark_map.json

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from benchmark_select import CASSINI, DWARF, LLR, MANGA_MAX, b_limit, quad_form  # noqa: E402

# benchmark_select.DWARF is the primary: pre-registered WLM errors (0.20), gas side pressure-corrected by the
# rule's standard formula, one WLM radius per test (Dec 2, 2026).
SINGLE = {"Leaman r_h": ["WLM_rh", "IC1613", "ESO488"], "Leaman outer": ["WLM_out", "IC1613", "ESO488"],
          "MeerKAT r_h": ["WLM_mk_rh", "IC1613", "ESO488"], "MeerKAT outer": ["WLM_mk_out", "IC1613", "ESO488"]}
BOTH = dict(SINGLE, **{"Leaman both": ["WLM_rh", "WLM_out", "IC1613", "ESO488"],
                       "MeerKAT both": ["WLM_mk_rh", "WLM_mk_out", "IC1613", "ESO488"]})
PREREG = dict(DWARF)
W1 = dict(DWARF, WLM_rh=DWARF["WLM_rh"][:4] + (0.25,), WLM_out=DWARF["WLM_out"][:4] + (0.23,))
UNCORR = dict(DWARF, WLM_rh=DWARF["WLM_rh"][:3] + (-0.30, 0.20), WLM_out=DWARF["WLM_out"][:3] + (-0.18, 0.20))
READINGS = {
    "PREREG": (PREREG, SINGLE),     # the map's primary
    "W1": (W1, SINGLE),             # measured-scatter WLM errors (post hoc)
    "UNCORR": (UNCORR, SINGLE),     # WLM gas side without the pressure-support correction
    "BOTH": (PREREG, BOTH),         # with the correlated two-radius readings treated as independent
    "NOWLM": (DWARF, {"no WLM": ["IC1613", "ESO488"]}),
}


def limits(r, variant):
    table, readings = READINGS[variant]
    A, E, Km, Kd = r["A_llr"], r["E_cassini"], r["K_manga"], r["K_dwarf"]
    lim = {"LLR " + n: b_limit(*quad_form([(-A, mu, s)])) for n, mu, s in LLR}
    lim["Cassini"] = min(b_limit(*quad_form([(g * E, *CASSINI)])) for g in (1, -1))
    lim["MaNGA"] = MANGA_MAX / Km if Km > 0 else math.inf
    for rd, keys in readings.items():
        lim["dwarfs " + rd] = b_limit(*quad_form([(Kd[q], table[q][3], table[q][4]) for q in keys]))
    bind = min(lim, key=lim.get)
    return lim[bind], bind


def llr_joint_ratio():
    """Independent joint fit of the five LLR solutions, relative to the strictest single one."""
    single = min(b_limit(*quad_form([(-1.0, mu, s)])) for _, mu, s in LLR)
    joint = b_limit(*quad_form([(-1.0, mu, s) for _, mu, s in LLR]))
    return joint / single


def main():
    pts = [r for r in json.load(open(sys.argv[1]))["points"] if r["ok"]]
    for r in pts:
        r["K_dwarf"].setdefault("WLM_mk_rh", r["K_dwarf"]["WLM_rh"])
        r["K_dwarf"].setdefault("WLM_mk_out", r["K_dwarf"]["WLM_out"])
    Ms = sorted({r["M"] for r in pts})
    out = {"llr_joint_over_strictest": llr_joint_ratio(), "rows": []}
    for M in Ms:
        row = {"M": M}
        for v in READINGS:
            for sel in ("all", "isolated"):
                best = None
                for r in pts:
                    if r["M"] != M or (sel == "isolated" and not r["isolated"]):
                        continue
                    b, bind = limits(r, v)
                    s = b * r["F150"]
                    if best is None or s > best[0]:
                        best = (s, r["rho_c"], bind)
                row[f"{v}_{sel}"] = None if best is None else dict(
                    excess=best[0], rho_c=best[1], binding=best[2])
        out["rows"].append(row)
    json.dump(out, open(os.path.join(HERE, "sensitivity_map.json"), "w"), indent=1)
    print(f"LLR independent joint fit / strictest single = {out['llr_joint_over_strictest']:.3f}"
          " (the five solutions share data; not used)")
    print("\nRow maximum of the outer-halo excess at 150 kpc (%), binding test in brackets")
    hdr = f"{'M/1e-4':>7} " + " ".join(f"{v + ' ' + s:>22}" for v in READINGS for s in ("all", "isolated"))
    print(hdr)
    for row in out["rows"]:
        cells = []
        for v in READINGS:
            for s in ("all", "isolated"):
                c = row[f"{v}_{s}"]
                cells.append(f"{'-':>22}" if c is None else
                             f"{100 * c['excess']:11.4g} [{c['binding'].split()[0][:6]:>6}]   ")
        print(f"{row['M'] * 1e4:7.3f} " + " ".join(cells))


if __name__ == "__main__":
    main()
