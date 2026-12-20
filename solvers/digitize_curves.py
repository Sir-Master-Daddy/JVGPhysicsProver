#!/usr/bin/env python3
"""Full-mass limit curves for the scanner, read from the PDFs' vector paths.

1. NA64 arXiv:2307.02404v1 Fig. 3: 90% CL epsilon limit vs m_A' (dark photon,
   invisible). One stroked path, RGB (0.27,0.47,0.58). ROOT frame = axis
   range: x 1e-3..10 GeV at 356.31..542.94 pt, y 1e-6..1e-2 at 513.58..368.74.
2. SN 1987A, arXiv:2610.35379v1 Fig. 5 (U(1)_B-L, SFHo-18.8): the excluded
   regions "SN1987A cooling" (fill 0.72,0.86,0.73) and "LESNe" (fill
   0.94,0.74,0.75), as closed polygons. Mathematica figure: the frame is not a
   separate path, so it is calibrated from the plot clip box (left edge 1 MeV
   at 204.06 pt, right edge 1000 MeV at 415.67 pt, top 1e-6 at 90.30 pt) and
   the y-label pitch (21.80 pt/decade); every tick label is checked to 1 pt.

The NA64 g_B-L curve (arXiv:2606.17320 Fig. 6 top) is digitize_fig6.py.

Outputs (solvers/):
  na64_eps_2307_fig3.csv        m_GeV, eps            (path clipped to the frame)
  sn1987a_bl_cooling_poly.csv   m_MeV, g_BL           (closed polygon)
  sn1987a_bl_lesne_poly.csv     m_MeV, g_BL           (closed polygon)
  sn1987a_bl_excluded_grid.csv  m_MeV, cooling_lo, cooling_hi, lesne_lo, lesne_hi
                                (excluded g interval at each grid mass; blank
                                 = no exclusion at that mass)

Usage: python3 solvers/digitize_curves.py REFS_DIR
  REFS_DIR holds na64-2307.02404.pdf and sn-2610.35379.pdf (sha256-checked).

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pymupdf  # noqa: E402
import vector_digitize as vd  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))

EPS_PDF = ("na64-2307.02404.pdf", "cc4b42a8789d5a9ca6f325c235239e45b64c1a9a5a1250f4cd81508af1575cc2")
SN_PDF = ("sn-2610.35379.pdf", "85c23bf405673eef3fc28472a53c2c2ecc004ee2280b9ba63c94a41c27caf698")


def na64_eps(refs):
    path = os.path.join(refs, EPS_PDF[0])
    vd.require_pdf(path, EPS_PDF[1])
    page = pymupdf.open(path)[2]
    frame = pymupdf.Rect(356.31, 368.74, 542.94, 513.58)
    X = vd.LogAxis(356.31, 1e-3, 542.94, 10.0)
    Y = vd.LogAxis(513.58, 1e-6, 368.74, 1e-2)
    vd.check_labels(page, X, Y, xlabels=pymupdf.Rect(340, 514, 560, 527),
                    ylabels=pymupdf.Rect(330, 360, 355, 520))
    ps = [p for p in vd.paths(page, (0.27, 0.47, 0.58), kind="s", clip=frame) if len(p[1]) > 20]
    assert len(ps) == 1, f"expected one NA64 eps path, found {len(ps)}"
    width, pts = ps[0]
    inside, n_in, n_edge = vd.clip_polyline(pts, frame)
    rows = vd.to_data(inside, X, Y)
    vd.write_csv(os.path.join(HERE, "na64_eps_2307_fig3.csv"), ["m_GeV", "eps"], rows,
                 f"NA64 arXiv:2307.02404v1 Fig. 3, 90% CL epsilon limit (A' -> invisible)\n"
                 f"vector path clipped to the frame: {n_in} vertices + {n_edge} frame-edge points; PDF sha256 {EPS_PDF[1]}\n"
                 f"line width {width:.2f} pt = +-{width / 2 / Y.per_decade():.4f} dex; written by digitize_curves.py")
    y100 = vd.crossings(pts, X.coord(0.1))
    assert len(y100) == 1
    print(f"NA64 eps: {n_in} vertices + {n_edge} edge points, m {rows[0][0]:.3g}..{rows[-1][0]:.3g} GeV;"
          f" eps(100 MeV) = {Y.value(y100[0]):.4e}  [library scanNA64epsLim100 = 2.09e-4]")


def intervals(poly, x):
    ys = sorted(vd.crossings(poly, x))
    return [(ys[i], ys[i + 1]) for i in range(0, len(ys) - 1, 2)]


def sn1987a(refs):
    path = os.path.join(refs, SN_PDF[0])
    vd.require_pdf(path, SN_PDF[1])
    page = pymupdf.open(path)[20]
    X = vd.LogAxis(204.06, 1.0, 415.67, 1000.0)          # MeV
    Y = vd.LogAxis(90.30, 1e-6, 90.30 + 6 * 21.80, 1e-12)
    vd.check_labels(page, X, Y, xlabels=pymupdf.Rect(195, 222, 430, 234),
                    ylabels=pymupdf.Rect(180, 80, 203, 228), x_power=False)
    frame = pymupdf.Rect(204.06, 90.30, 415.67, Y.coord(1e-12))
    out = {}
    for name, rgb in (("cooling", (0.72, 0.86, 0.73)), ("lesne", (0.94, 0.74, 0.75))):
        ps = vd.paths(page, rgb, kind="f", clip=frame)
        assert len(ps) == 1, f"{name}: expected one filled region, found {len(ps)}"
        poly = ps[0][1]
        if poly[0] != poly[-1]:
            poly = poly + [poly[0]]
        vd.write_csv(os.path.join(HERE, f"sn1987a_bl_{name}_poly.csv"), ["m_MeV", "g_BL"],
                     vd.to_data(poly, X, Y),
                     f"SN 1987A {name} excluded region, U(1)_B-L, arXiv:2610.35379v1 Fig. 5 (SFHo-18.8)\n"
                     f"closed polygon from the PDF fill path; PDF sha256 {SN_PDF[1]}\n"
                     f"calibration +-0.01 dex (clip box + label pitch); written by digitize_curves.py")
        out[name] = poly
    grid = [round(10 ** (k / 20), 4) for k in range(0, 61)]   # 1..1000 MeV, 20 per decade
    rows = []
    for m in grid:
        row = [m]
        for name in ("cooling", "lesne"):
            iv = intervals(out[name], X.coord(m))
            if len(iv) > 1:
                sys.exit(f"{name} at {m} MeV has {len(iv)} disjoint intervals; table assumes one")
            if iv:
                lo, hi = Y.value(iv[0][1]), Y.value(iv[0][0])   # larger y = smaller g
                row += [lo, hi]
            else:
                row += ["", ""]
        rows.append(row)
    vd.write_csv(os.path.join(HERE, "sn1987a_bl_excluded_grid.csv"),
                 ["m_MeV", "cooling_lo", "cooling_hi", "lesne_lo", "lesne_hi"], rows,
                 "excluded g_BL interval at each mass (blank: none), from the Fig. 5 polygons\n"
                 "arXiv:2610.35379v1; written by digitize_curves.py")
    for m in (10, 100, 145, 200, 300, 440):
        c = intervals(out["cooling"], X.coord(m))
        l = intervals(out["lesne"], X.coord(m))
        fmt = lambda iv: f"[{Y.value(iv[0][1]):.2e}, {Y.value(iv[0][0]):.2e}]" if iv else "none"
        print(f"SN 1987A at {m:>3} MeV: cooling {fmt(c)}, LESNe {fmt(l)}")
    xs = [X.value(x) for x, _ in out["cooling"]]
    xl = [X.value(x) for x, _ in out["lesne"]]
    print(f"SN 1987A mass reach: cooling to {max(xs):.0f} MeV, LESNe to {max(xl):.0f} MeV"
          f"  [library band SN1987A_BL: (1.7e-11, 4.6e-8), m <~ 145 MeV]")


if __name__ == "__main__":
    refs = sys.argv[1] if len(sys.argv) > 1 else "."
    na64_eps(refs)
    sn1987a(refs)
