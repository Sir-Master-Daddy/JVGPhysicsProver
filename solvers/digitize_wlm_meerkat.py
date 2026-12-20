#!/usr/bin/env python3
"""WLM gas rotation from MeerKAT (arXiv:2602.02652v3, Fig. 7) and the measured WLM error (rule W1).

Fig. 7 of Kolhe et al. 2026 is the asymmetric-drift-corrected HI rotation curve of WLM,
fitted separately on the approaching (blue) and receding (red) sides, with error bars.
The figure is a raster (655 x 503 px); it is read by colour. The axes are calibrated
from the tick marks found in the image (x: 0-3 kpc, y: 0-50 km/s), about 0.14 km/s and
0.006 kpc per pixel.

Rule W1 (fixed Nov 27 2026, replaces the pre-registered 20% WLM error):
  * Radii: Leaman+2012's 1.656 and 2.865 kpc at 985 kpc are the same angles as
    1.570 and 2.717 kpc at MeerKAT's 934 kpc. Each side is linearly interpolated there
    (velocity and error bar) between the two nearest digitized bins.
  * Gas velocity error: sigma_v = sqrt((Delta/2)^2 + (s_a^2 + s_r^2)/4), Delta = receding
    minus approaching, s = half the plotted error bar. The two sides' disagreement is a
    measured systematic on any single gas velocity at that radius.
  * Stars: Leaman+2012 Table 3, M(<r) = 4.3 +- 0.3 and 8.5 +- 0.3 x 10^8 Msun.
  * D = v_gas^2 / v_star^2 - 1 and sigma_D = (1 + D) sqrt((2 sigma_v / v_gas)^2 + (sigma_M / M)^2).
  * Two readings of the gas: Leaman as published (v_gas from M_gas = 3 and 7 x 10^8,
    Kepley+2007 receding-side fit) and MeerKAT (mean of the two sides). Both enter the
    map; the strictest binds.

Usage: python3 solvers/digitize_wlm_meerkat.py PATH/wlm-2602.02652v3.pdf
  (wget -O wlm-2602.02652v3.pdf https://arxiv.org/pdf/2602.02652v3)
Writes solvers/wlm_meerkat_output.json.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import json
import math
import os
import subprocess
import sys
import tempfile

import hashlib

import numpy as np
from PIL import Image

PDF_SHA256 = "294357937554727553c6b197a92cf51e9e6ff68de3f3df4b21c3a314bf905952"
PAGE = 7                                   # 1-based, pdfimages convention
G = 4.30091e-6                             # kpc (km/s)^2 / Msun
D_LEAMAN, D_MEERKAT = 985.0, 934.0         # kpc
R_LEAMAN = {"rh": 1.656, "out": 2.865}     # kpc at 985 kpc
M_STAR = {"rh": (4.3e8, 0.3e8), "out": (8.5e8, 0.3e8)}   # Leaman+2012 Table 3
M_GAS_LEAMAN = {"rh": 3e8, "out": 7e8}                   # Leaman+2012 Sec. V.1 (no error quoted)
R_MIN = 0.4                                # kpc: inside this the legend overlaps the data


def calibrate(dark):
    """Tick marks on the left and bottom spines."""
    H, W = dark.shape
    left = int(np.argmax(dark.sum(0)[: W // 2]))
    bottom = int(np.argmax(dark.sum(1)[H // 2:])) + H // 2
    yt = [i for i in range(H) if dark[i, left - 8:left - 1].sum() >= 5]
    xt = [j for j in range(W) if dark[bottom + 2:bottom + 9, j].sum() >= 5]
    assert len(yt) == 6 and len(xt) == 7, (yt, xt)
    return (lambda c: (c - xt[0]) / ((xt[-1] - xt[0]) / 3.0)), (lambda r: (yt[-1] - r) / ((yt[-1] - yt[0]) / 50.0)), \
        (xt[0], xt[-1], yt[0], yt[-1])


def series(a, mask, X, Y, frame):
    x0, x1, y0, y1 = frame
    m = mask.copy()
    m[:, : x0 + 2] = False
    m[:, x1 - 1:] = False
    m[: y0 + 1] = False
    m[y1 - 1:] = False
    cnt = m.sum(0)
    groups = []
    for j in (j for j in range(m.shape[1]) if cnt[j] >= 6):
        if groups and j - groups[-1][-1] <= 2:
            groups[-1].append(j)
        else:
            groups.append([j])
    pts = []
    for g in groups:
        j = g[int(np.argmax(cnt[g]))]
        rows = np.where(m[:, j])[0]
        top, bot = rows.min(), rows.max()
        width = [m[r, j - 6:j + 7].sum() for r in range(top, bot + 1)]
        rc = top + int(np.argmax(width))
        r = X(j)
        if r >= R_MIN:
            pts.append((r, Y(rc), (Y(top) - Y(bot)) / 2))
    return pts


def interp(pts, r):
    lo = max((p for p in pts if p[0] <= r), key=lambda p: p[0])
    hi = min((p for p in pts if p[0] >= r), key=lambda p: p[0])
    if hi[0] == lo[0]:
        return lo[1], lo[2], (lo[0], hi[0])
    t = (r - lo[0]) / (hi[0] - lo[0])
    return lo[1] + t * (hi[1] - lo[1]), lo[2] + t * (hi[2] - lo[2]), (lo[0], hi[0])


def main():
    pdf = sys.argv[1] if len(sys.argv) > 1 else "wlm-2602.02652v3.pdf"
    got = hashlib.sha256(open(pdf, "rb").read()).hexdigest()
    if got != PDF_SHA256:
        sys.exit(f"{pdf}: sha256 {got}, expected {PDF_SHA256} (different arXiv version?)")
    with tempfile.TemporaryDirectory() as td:
        subprocess.run(["pdfimages", "-png", "-f", str(PAGE), "-l", str(PAGE), pdf, os.path.join(td, "f")], check=True)
        a = np.asarray(Image.open(os.path.join(td, "f-000.png")).convert("RGB")).astype(int)
    R, Gc, B = a[..., 0], a[..., 1], a[..., 2]
    X, Y, frame = calibrate(a.sum(2) < 200)
    sides = {"approaching": series(a, (B > 150) & (R < 90) & (Gc < 90), X, Y, frame),
             "receding": series(a, (R > 150) & (Gc < 90) & (B < 90), X, Y, frame)}
    out = dict(source="arXiv:2602.02652v3 Fig. 7", pdf_sha256=PDF_SHA256,
               digitized={k: [dict(r=round(r, 3), v=round(v, 2), s=round(s, 2)) for r, v, s in p] for k, p in sides.items()},
               points={})
    for key, rl in R_LEAMAN.items():
        rm = rl * D_MEERKAT / D_LEAMAN
        va, sa, ba = interp(sides["approaching"], rm)
        vr, sr, br = interp(sides["receding"], rm)
        sv = math.sqrt(((vr - va) / 2) ** 2 + (sa ** 2 + sr ** 2) / 4)
        ms, sms = M_STAR[key]
        vs2 = G * ms / rl
        res = dict(r_leaman=rl, r_meerkat=round(rm, 3), v_app=va, s_app=sa, bins_app=ba, v_rec=vr, s_rec=sr,
                   bins_rec=br, sigma_v=sv, v_star=math.sqrt(vs2), sigma_Mstar_rel=sms / ms)
        for name, vg in (("leaman", math.sqrt(G * M_GAS_LEAMAN[key] / rl)), ("meerkat", (va + vr) / 2)):
            Dv = vg ** 2 / vs2 - 1
            res[name] = dict(v_gas=vg, D=Dv, sigma_D=(1 + Dv) * math.sqrt((2 * sv / vg) ** 2 + (sms / ms) ** 2))
        out["points"][key] = res
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wlm_meerkat_output.json")
    json.dump(out, open(path, "w"), indent=1)
    for key, r in out["points"].items():
        print(f"{key}: r = {r['r_leaman']} kpc (MeerKAT {r['r_meerkat']}): approaching {r['v_app']:.2f} +- {r['s_app']:.2f}, "
              f"receding {r['v_rec']:.2f} +- {r['s_rec']:.2f}, sigma_v = {r['sigma_v']:.2f}; v_star = {r['v_star']:.2f}")
        for name in ("leaman", "meerkat"):
            q = r[name]
            print(f"   {name:8s} v_gas {q['v_gas']:.2f}  D = {q['D']:+.3f} +- {q['sigma_D']:.3f}")


if __name__ == "__main__":
    main()
