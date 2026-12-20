#!/usr/bin/env python3
"""Digitize one exclusion curve from a log–log limit plot at a chosen mass.

Built for NA64 arXiv:2606.17320 Fig. 6 (top): unbroken B−L, Dirac ν,
90% C.L. g_B−L vs m_Z'. NA64 publishes no table/HEPData, so the 100 MeV
value enters Lean as a [COMPUTED] input whose source string names this script
and the exact calibration used.

Usage:
  python3 solvers/digitize_limit.py IMAGE.png \
      --x1 PX,VAL --x2 PX,VAL --y1 PY,VAL --y2 PY,VAL \
      --rgb R,G,B [--tol 60] --at 0.1 [--band 3]

  --x1/--x2  pixel column of two labelled x ticks and their values (GeV)
  --y1/--y2  pixel row of two labelled y ticks and their values
  --rgb      the curve's colour; pixels within --tol (Euclidean) count
  --at       mass to read (GeV); --band columns either side are pooled

Output: central value, and the low/high edge of the drawn line (its
thickness is the reading uncertainty), plus a ready Lean Input line.
Reading rule for a LIMIT: quote the LOWER edge (more conservative for the
question "is the benchmark excluded?" is the edge that makes exclusion most
likely: g_lim smaller). Both edges are printed; check_paper requires the
paper to cite the Lean theorem evaluated at the conservative edge.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import argparse
import math
import sys

import numpy as np

try:
    from PIL import Image
except ImportError:
    sys.exit("needs Pillow (pip install pillow)")


def pair(s):
    a, b = s.split(",")
    return float(a), float(b)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("image")
    for k in ("x1", "x2", "y1", "y2"):
        ap.add_argument("--" + k, type=pair, required=True)
    ap.add_argument("--rgb", type=lambda s: tuple(int(v) for v in s.split(",")), required=True)
    ap.add_argument("--tol", type=float, default=60.0)
    ap.add_argument("--at", type=float, default=0.1)
    ap.add_argument("--band", type=int, default=3)
    a = ap.parse_args()

    img = np.asarray(Image.open(a.image).convert("RGB")).astype(float)
    # log-axis calibration
    (px1, vx1), (px2, vx2) = a.x1, a.x2
    (py1, vy1), (py2, vy2) = a.y1, a.y2
    col = px1 + (math.log10(a.at) - math.log10(vx1)) * (px2 - px1) / (math.log10(vx2) - math.log10(vx1))
    c0 = int(round(col))
    dist = np.sqrt(((img - np.array(a.rgb)) ** 2).sum(axis=2))
    rows = []
    for c in range(c0 - a.band, c0 + a.band + 1):
        rows += list(np.where(dist[:, c] < a.tol)[0])
    if not rows:
        sys.exit(f"no pixels of colour {a.rgb} within tol {a.tol} at column {c0}")
    rows = np.array(rows)

    def val(py):
        return 10 ** (math.log10(vy1) + (py - py1) * (math.log10(vy2) - math.log10(vy1)) / (py2 - py1))

    lo, hi = val(rows.max()), val(rows.min())   # image rows grow downward
    mid = val(float(np.median(rows)))
    print(f"column {c0} (m = {a.at} GeV), {len(rows)} curve pixels")
    print(f"limit: central {mid:.4e}, line edges [{min(lo, hi):.4e}, {max(lo, hi):.4e}]")
    cal = f"x1={a.x1} x2={a.x2} y1={a.y1} y2={a.y2} rgb={a.rgb}"
    print("Lean input (conservative = lower edge):")
    print(f'def NA64_unbroken_100MeV : Input := ⟨{min(lo, hi):.3e}, .computed, '
          f'"digitize_limit.py on NA64 2606.17320 Fig.6 top, {cal}"⟩')


if __name__ == "__main__":
    main()
