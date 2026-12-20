#!/usr/bin/env python3
"""NA64 arXiv:2606.17320v2 Fig. 6 (top): the unbroken-B-L g limit, read from
the PDF's vector path.

The "NA64e- (this work)" curve is one stroked path (RGB 0.58,0,0.227, width
1.12 pt) on page 6. The axes are calibrated from the major tick marks
themselves (vector segments): x 1e-2 / 1e0 GeV at x = 95.18 / 283.18 pt,
y 1e-5 / 1e-4 at y = 197.71 / 118.78 pt. check_labels() then confirms every
tick label sits within 1 pt of the calibrated position, and the minor ticks
(2..9 × 10^n) are checked too.

Output:
  solvers/fig6_top_curve_points.csv  the path clipped to the frame (vertices + edge points)
  stdout: the limit at 100 MeV (centerline and line-width edges), and the
          Lean Input line used by NA64Condition.NA64_unbroken_100MeV_lo.

Reading rule: the line is 1.12 pt wide = ±0.56 pt = ±0.0071 dex = ±1.6%;
NA64Condition quotes the centerline minus 2% (the conservative edge for
"is the benchmark excluded?", rounded out).

Usage: python3 solvers/digitize_fig6.py PATH/na64-2606.17320.pdf
  (wget -O na64-2606.17320.pdf https://arxiv.org/pdf/2606.17320v2)
Run Nov 21 2026: 26 vertices + 2 frame-edge points; centerline 7.541e-05 at 100 MeV, edges [7.418e-05, 7.665e-05].

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pymupdf  # noqa: E402
import vector_digitize as vd  # noqa: E402

PDF_SHA256 = "a2517183be513b5a803bde65fe4c5bb8f962ae3c768d3f7f28fe41bc332ac3d4"
PAGE = 5                                  # 0-based: printed page 6
FRAME = pymupdf.Rect(95.18, 71.26, 283.18, 221.48)
CURVE_RGB = (0.58, 0.0, 0.227)
X = vd.LogAxis(95.18, 1e-2, 283.18, 1e0)   # m_Z' [GeV]
Y = vd.LogAxis(197.71, 1e-5, 118.78, 1e-4)  # g_B-L
M_READ = 0.1                               # GeV


def main():
    pdf = sys.argv[1] if len(sys.argv) > 1 else "na64-2606.17320.pdf"
    vd.require_pdf(pdf, PDF_SHA256)
    page = pymupdf.open(pdf)[PAGE]

    # calibration self-checks: labels and minor ticks
    vd.check_labels(page, X, Y,
                    xlabels=pymupdf.Rect(80, 222, 295, 234),
                    ylabels=pymupdf.Rect(70, 100, 93, 210))
    ticks = [d["rect"] for d in page.get_drawings()
             if d.get("fill") == (0.0, 0.0, 0.0) and d["rect"].width < 0.01
             and FRAME.x0 - 0.1 < d["rect"].x0 < FRAME.x1 + 0.1 and abs(d["rect"].y0 - FRAME.y1) < 0.1]
    ticks += [d["rect"] for d in page.get_drawings()
              if d.get("fill") == (0.0, 0.0, 0.0) and d["rect"].height < 0.01
              and FRAME.y0 - 0.1 < d["rect"].y0 < FRAME.y1 + 0.1 and abs(d["rect"].x1 - FRAME.x0) < 0.1]
    for r in ticks:                     # every tick must read k × 10^n, k integer
        v = X.value(r.x0) if r.width < 0.01 else Y.value(r.y0)
        mant = v / 10 ** math.floor(math.log10(v) + 1e-6)
        assert abs(mant - round(mant)) < 0.02, f"tick at {r} reads {v:.4g}"
    assert len(ticks) >= 30, f"only {len(ticks)} ticks found"

    ps = vd.paths(page, CURVE_RGB, kind="s", clip=FRAME, min_width=1.0)
    assert len(ps) == 1, f"expected one curve path, found {len(ps)}"
    width, pts = ps[0]
    inside, n_in, n_edge = vd.clip_polyline(pts, FRAME)

    here = os.path.dirname(os.path.abspath(__file__))
    vd.write_csv(os.path.join(here, "fig6_top_curve_points.csv"), ["m_GeV", "g_BL"],
                 vd.to_data(inside, X, Y),
                 f"NA64 arXiv:2606.17320v2 Fig. 6 top, 'NA64e- (this work)', unbroken B-L, Dirac nu, 90% CL\n"
                 f"vector path clipped to the frame: {n_in} vertices + {n_edge} frame-edge points; PDF sha256 {PDF_SHA256}\n"
                 f"line width {width:.2f} pt = +-{width / 2 / Y.per_decade():.4f} dex; written by digitize_fig6.py")

    ys = vd.crossings(pts, X.coord(M_READ))
    assert len(ys) == 1, f"curve crosses m = {M_READ} GeV {len(ys)} times"
    yc = ys[0]
    mid, lo, hi = Y.value(yc), Y.value(yc + width / 2), Y.value(yc - width / 2)
    print(f"{n_in} vertices + {n_edge} frame-edge points -> solvers/fig6_top_curve_points.csv")
    print(f"g limit at {M_READ * 1e3:.0f} MeV: centerline {mid:.4e}, line edges [{lo:.4e}, {hi:.4e}]"
          f" (+-{(hi / mid - 1) * 100:.1f}%)")
    print("Lean input (centerline minus 2%, conservative):")
    print(f'  NA64_unbroken_100MeV_lo := {mid * 0.98:.3e}')


if __name__ == "__main__":
    main()
