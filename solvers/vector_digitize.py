#!/usr/bin/env python3
"""Read limit curves straight out of a PDF's vector graphics.

No pixels: the plotted path is the publisher's own geometry, so a reading
is limited only by the axis calibration and the drawn line width. Used by
digitize_fig6.py (NA64 g_B-L), digitize_curves.py (NA64 epsilon, SN 1987A).

  LogAxis      maps a PDF coordinate to a log10 data value from two anchors
  paths()      all subpaths whose stroke or fill colour matches, as point lists
  check_labels asserts that the tick labels sit where the calibration says
  crossings()  every place a path crosses a vertical line x = x_data

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import hashlib
import math
import re
import sys

try:
    import pymupdf
except ImportError:
    sys.exit("needs PyMuPDF (pip install pymupdf)")


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def require_pdf(path, expected_sha):
    got = sha256(path)
    if got != expected_sha:
        sys.exit(f"{path}: sha256 {got}\n  expected {expected_sha} (different arXiv version?)")


class LogAxis:
    """Linear map from PDF coordinate c to log10(value)."""

    def __init__(self, c1, v1, c2, v2):
        self.c1, self.l1 = c1, math.log10(v1)
        self.k = (math.log10(v2) - self.l1) / (c2 - c1)

    def value(self, c):
        return 10 ** (self.l1 + (c - self.c1) * self.k)

    def coord(self, v):
        return self.c1 + (math.log10(v) - self.l1) / self.k

    def per_decade(self):
        return abs(1 / self.k)


def _close(a, b, tol=0.006):
    return a is not None and all(abs(x - y) < tol for x, y in zip(a, b))


def _bezier(p0, p1, p2, p3, n=12):
    out = []
    for i in range(1, n + 1):
        t = i / n
        u = 1 - t
        out.append((u**3 * p0.x + 3 * u * u * t * p1.x + 3 * u * t * t * p2.x + t**3 * p3.x,
                    u**3 * p0.y + 3 * u * u * t * p1.y + 3 * u * t * t * p2.y + t**3 * p3.y))
    return out


def paths(page, rgb, kind="s", clip=None, min_width=None):
    """Subpaths of drawings whose stroke (kind='s') or fill (kind='f') is rgb.

    Returns a list of (width, [(x, y), ...]) in PDF coordinates, one entry per
    continuous subpath, in drawing order.
    """
    out = []
    for d in page.get_drawings():
        col = d.get("color") if kind == "s" else d.get("fill")
        if not _close(col, rgb):
            continue
        if kind == "s" and d["type"] == "f":
            continue
        if min_width is not None and (d.get("width") or 0) < min_width:
            continue
        if clip is not None and not pymupdf.Rect(d["rect"]).intersects(clip):
            continue
        cur = []
        for it in d["items"]:
            op = it[0]
            if op == "l":
                a, b = it[1], it[2]
                if cur and (abs(cur[-1][0] - a.x) > 1e-3 or abs(cur[-1][1] - a.y) > 1e-3):
                    out.append((d.get("width") or 0, cur))
                    cur = []
                if not cur:
                    cur.append((a.x, a.y))
                cur.append((b.x, b.y))
            elif op == "c":
                a = it[1]
                if cur and (abs(cur[-1][0] - a.x) > 1e-3 or abs(cur[-1][1] - a.y) > 1e-3):
                    out.append((d.get("width") or 0, cur))
                    cur = []
                if not cur:
                    cur.append((a.x, a.y))
                cur += _bezier(*it[1:5])
            elif op == "re":
                r = it[1]
                if cur:
                    out.append((d.get("width") or 0, cur))
                out.append((d.get("width") or 0, [(r.x0, r.y0), (r.x1, r.y0), (r.x1, r.y1), (r.x0, r.y1), (r.x0, r.y0)]))
                cur = []
        if cur:
            out.append((d.get("width") or 0, cur))
    return out


_SUP = str.maketrans("−-", "--")


def _label_value(text):
    """'10−2' -> 1e-2, '100' -> 1 (as a power-of-ten label), '50' -> 50."""
    t = text.translate(_SUP).strip()
    m = re.fullmatch(r"10(-?\d+)", t)
    if m and t not in ("10",):
        return 10.0 ** int(m.group(1))
    try:
        return float(t)
    except ValueError:
        return None


def check_labels(page, xaxis, yaxis, xlabels, ylabels, tol=1.0, x_power=True, y_power=True):
    """Assert tick labels sit at the calibrated positions (within tol pt).

    xlabels / ylabels: rects that fully contain the x / y tick labels. Label
    centres are compared with the calibrated coordinate of their value.
    x_power / y_power: labels are typeset powers of ten ("10" + superscript,
    extracted as e.g. "10−2" or "100" for 10^0); False reads them as plain
    numbers ("100" = 100).
    Returns the list of (text, value, offset_pt) checked.
    """
    report = []
    for axis, area, horiz, power in ((xaxis, xlabels, True, x_power), (yaxis, ylabels, False, y_power)):
        for w in page.get_text("words", clip=area):
            if not pymupdf.Rect(area).contains(pymupdf.Rect(w[:4])):
                continue
            txt = w[4]
            v = _label_value(txt) if power else None
            if v is None or v <= 0:
                try:
                    v = float(txt)
                except ValueError:
                    continue
            centre = (w[0] + w[2]) / 2 if horiz else (w[1] + w[3]) / 2
            off = centre - axis.coord(v)
            report.append((txt, v, off))
            if abs(off) > tol:
                sys.exit(f"calibration check failed: label {txt!r} is {off:+.2f} pt off")
    return report


def crossings(pts, x):
    """y values where the polyline pts crosses the vertical line at x."""
    ys = []
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x0 == x1:
            continue
        if (x0 - x) * (x1 - x) <= 0:
            t = (x - x0) / (x1 - x0)
            ys.append(y0 + t * (y1 - y0))
    return ys


def clip_polyline(pts, rect):
    """Visible part of a polyline: vertices inside rect plus the exact points
    where it crosses the frame (Liang-Barsky per segment). Returns
    (points, n_vertices_inside, n_edge_points)."""
    out, n_in, n_edge = [], 0, 0

    def inside(p):
        return rect.x0 - 1e-6 <= p[0] <= rect.x1 + 1e-6 and rect.y0 - 1e-6 <= p[1] <= rect.y1 + 1e-6

    for a, b in zip(pts, pts[1:]):
        dx, dy = b[0] - a[0], b[1] - a[1]
        t0, t1 = 0.0, 1.0
        ok = True
        for p, q in ((-dx, a[0] - rect.x0), (dx, rect.x1 - a[0]), (-dy, a[1] - rect.y0), (dy, rect.y1 - a[1])):
            if p == 0:
                if q < 0:
                    ok = False
                continue
            t = q / p
            if p < 0:
                t0 = max(t0, t)
            else:
                t1 = min(t1, t)
        if not ok or t0 > t1:
            continue
        pa = (a[0] + t0 * dx, a[1] + t0 * dy)
        pb = (a[0] + t1 * dx, a[1] + t1 * dy)
        if not out or abs(out[-1][0] - pa[0]) > 1e-6 or abs(out[-1][1] - pa[1]) > 1e-6:
            out.append(pa)
            if t0 > 0:
                n_edge += 1
            elif inside(a):
                n_in += 1
        out.append(pb)
        if t1 < 1:
            n_edge += 1
        else:
            n_in += 1
    return out, n_in, n_edge


def to_data(pts, xaxis, yaxis):
    return [(xaxis.value(px), yaxis.value(py)) for px, py in pts]


def write_csv(path, header, rows, comment):
    with open(path, "w") as f:
        for line in comment.strip().splitlines():
            f.write("# " + line + "\n")
        f.write(",".join(header) + "\n")
        for r in rows:
            f.write(",".join(f"{v:.6g}" if isinstance(v, float) else str(v) for v in r) + "\n")
