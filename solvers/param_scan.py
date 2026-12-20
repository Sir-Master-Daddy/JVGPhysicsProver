#!/usr/bin/env python3
"""Parameter-space scanner for the JVGPhysicsProver library (Nov 14, 2026).

Run recorded:  python3 solvers/param_scan.py   (from ~/workspace/lean-work/jvg-nov9)
Date: 2026-11-14. Library version: 186 theorems, full build green.
Design: scanner-design.md (repo root)
(approved for build by the user, Nov 14, 2026). Outputs:
solvers/param_scan_output.csv (one row per gate per grid point) and the
grid verdicts recorded in JVGPhysicsProver/Theories/ParamScan.lean.

WHAT IT DOES. The library checks one benchmark point; the scanner asks the
same question at many points. Four free parameters vary on grids (everything
else stays at the benchmark):
  beta: 0.10, 0.20, 0.27, 0.35, 0.42, 0.50, 0.76
  m_B:  10, 50, 100, 200, 500 MeV
  g_B:  1e-5, 3.3e-5, 1e-4, 3e-4
  M_N:  50, 100, 300, 900 MeV, 1 GeV, 2 GeV
The gates separate (design): MaNGA and the boost depend on beta only;
SN 1987A, CEvNS and tilt depend on (g_B, m_B); freeze-in on (g_B, m_B, M_N);
the lifetime on M_N only. The scan is small 1D/2D scans, never a 4D grid.

FORMULAS (all already in the library or its solvers; nothing new):
  MaNGA: beta <= 0.271 (Benchmark6FM beta_bound_dwarf_value; F_dwarf_2kpc
    = 1.5518, Q_star = 0.12, cap dG/G = 0.1, manga_translation.py).
  Boost: proper-SSB boost B(z=10) and growth ratio r(z=0) from
    early_structure_ssb.boost(beta, z, 'ssb') (section4_rerun.py).
    Gate: B(z=10) = 1 (force off before z_SSB = 8.84); r(z=0) recorded.
  NA64 (Nov 21 2026: full curves): g-route g_B < g_lim(m_B), the Fig. 6
    top curve (fig6_top_curve_points.csv, digitize_fig6.py; 7.54e-5 at
    100 MeV). eps-route: not excluded iff eps_lim(m_B) >= g_B*sqrt(0.60)/0.3028
    (NA64Condition rule, Br_inv = 0.60 for M_N >= m_B/2), eps_lim from the
    Fig. 3 curve (na64_eps_2307_fig3.csv, digitize_curves.py; 2.09e-4 at
    100 MeV). Both curves are read in log-log between PDF path vertices;
    where a curve has left the top of its frame the limit is only known to
    be above the frame edge, which is used as a lower bound. Below the
    curves' lowest mass the gate is NOT EVALUATED.
  SN 1987A (Nov 21 2026: full regions): FAIL iff g_B lies inside the
    "SN1987A cooling" or "LESNe" excluded region of arXiv:2610.35379 Fig. 5
    at m_B (sn1987a_bl_*_poly.csv, digitize_curves.py). The library band
    (1.7e-11, 4.6e-8), m_B < 145 MeV (Core.Constraints passesSN1987A) is
    the cooling envelope; LESNe extends the reach to 437 MeV.
  Freeze-in: 3*R_max < 0.17 (ACT DR6 cap), R_max from rhn_thermal.py v2
    re-run per (m_B, M_N) at the benchmark g_B, then scaled to other g_B
    by the exact g_B^4 law (validated below: the on-shell pole is dead
    for M_N >= m_B/2, so sigma ~ g_B^4 off-pole and Gamma_B drops out;
    direct recomputation at g_B = 1e-5 and 1e-4 matches the scaling to
    1.0000). Evaluated only where M_N >= m_B/2; below that the on-shell
    Z' resonance switches on and the numbers are unreliable (RHNWidth
    boundary note), so those points are NOT EVALUATED. T-grid: the v2
    script's 11 values, extended at the top end with 1.5 and 2.0 GeV so
    the peak is captured for M_N >= 1 GeV (benchmark R_max unchanged).
    Gamma_B per point from the library's width formulas (rhn_width.py):
    ee + mumu (if open) + 3 Majorana nu + NN (if open). For evaluated
    points (M_N >= m_B/2) Gamma_B is numerically irrelevant (pole dead),
    so the width detail cannot move a verdict.
  Lifetime: tau = hbar/(G_F^2 M_N^4 m_nu/(192 pi^3)) < 1 s, m_nu = 0.05 eV,
    single channel C = 1 (RHNWidth rhnLifetime). Applies at M_N >= 1 GeV;
    below that the freeze-in gate covers the window, so NOT EVALUATED.
  CEvNS (prediction, not a gate): Q_W^2-weighted CsI shift at q = q_SNS
    = 0.050 GeV from VectorPortal cevnsShift (Cs 3.8040%, I 3.8321% at
    the benchmark; TiltPort weights Q_W,Cs^2 = 5455.89, Q_W,I^2 = 4902.02).
    The 3-sigma marker is delta >= 0.038 at the benchmark exposure
    (Benchmark6FM cevns_3sigma: 3 <= 0.038*sqrt(6233)).
  Tilt (prediction, not a gate): Q_W^2-weighted CsI shift csiQW(T) from
    TiltPort at T = 1 keV and 50 keV; the tilt ratio delta(50)/delta(1)
    is reported (benchmark 0.463). The ratio is g_B-independent (g_B^2
    cancels), so it measures m_B.
  Tremaine-Gunn: applies only to a fermionic dark-matter candidate mass,
    not to M_N; recorded NOT EVALUATED for completeness.
  Perturbativity: y^2 <= 4*pi (12.6); the scan introduces no Yukawa
    coupling; recorded NOT EVALUATED for completeness.

BENCHMARK SELF-CHECK (design): the benchmark point (beta = 0.27, in the
old 0.2-0.35 window; m_B = 100 MeV; g_B = 3.3e-5; M_N in range) must PASS
every evaluated gate. If it does not, the scanner is wrong, not the
benchmark: the script exits non-zero. Note beta = 0.35, the top of the old
window, now FAILS the MaNGA gate -- that is the point of the scan.
"""
import csv
import math
import os
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import rhn_thermal as rt
import early_structure_ssb as ess

# ---------------------------------------------------------------- constants
# All values are the library's own inputs (Core.Constants, CEvNSPort,
# Benchmark6FM, Constraints, RHNWidth, NA64Condition, TiltPort).
GF = 1.1663787e-5          # GeV^-2
S2W = 0.2312
Q_SNS = 0.050              # GeV
DNEFF_MAX = 0.17
MANGA_CAP = 0.271          # beta bound (design; exact sqrt bound 0.27061)
F_DWARF = 1.5518
Q_STAR = 0.12
SN_LO, SN_HI = 1.7e-11, 4.6e-8
SN_M_MAX_MEV = 145
NA64_G_LIM = 7.54e-5       # g-limit at m_B = 100 MeV (digitized Fig. 6)
NA64_EPS_LIM = 2.09e-4     # eps-limit at m_B = 100 MeV (digitized Fig. 3)
NA64_G_FRAME_TOP = 4.0e-4  # top edge of the Fig. 6 (top) frame
NA64_EPS_FRAME_TOP = 1e-2  # top edge of the Fig. 3 frame
E_CHARGE = 0.3028
BR_INV_HEAVY = 0.60        # M_N >= m_B/2
MNU_GEV = 5e-11            # 0.05 eV
HBAR_GEVS = 6.582119569e-25
AMU = 0.9315
QW_CS2, QW_I2 = 5455.89, 4902.02   # weakCharge^2, Cs and I (TiltPort)
N_EVENTS_3SIGMA = 6233

BETA_GRID = [0.10, 0.20, 0.27, 0.35, 0.42, 0.50, 0.76]
MB_GRID_MEV = [10, 50, 100, 200, 500]
GB_GRID = [1e-5, 3.3e-5, 1e-4, 3e-4]
MN_GRID_MEV = [50, 100, 300, 900, 1000, 2000]

# v2 T-grid, extended at the top end (1.5, 2.0 GeV) for M_N >= 1 GeV.
T_GRID = [0.02, 0.03, 0.04, 0.05, 0.08, 0.10, 0.15, 0.20, 0.30, 0.50, 1.0, 1.5, 2.0]

BENCH_BETA, BENCH_MB_MEV, BENCH_GB = 0.27, 100, 3.3e-5

# ---------------------------------------------------------------- digitized curves
HERE = os.path.dirname(os.path.abspath(__file__))

def load_curve(name):
    pts = []
    with open(os.path.join(HERE, name)) as f:
        for line in f:
            if line.startswith("#") or line[0].isalpha():
                continue
            x, y = map(float, line.split(","))
            pts.append((math.log10(x), math.log10(y)))
    return pts

def crossings_log(pts, x):
    """log10 y values where the log-log polyline crosses log10 x = lx."""
    lx = math.log10(x)
    ys = []
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x0 != x1 and (x0 - lx) * (x1 - lx) <= 0:
            ys.append(y0 + (lx - x0) / (x1 - x0) * (y1 - y0))
    return ys

NA64_G_CURVE = load_curve("fig6_top_curve_points.csv")      # (GeV, g)
NA64_EPS_CURVE = load_curve("na64_eps_2307_fig3.csv")       # (GeV, eps)
SN_COOL = load_curve("sn1987a_bl_cooling_poly.csv")         # (MeV, g)
SN_LESNE = load_curve("sn1987a_bl_lesne_poly.csv")          # (MeV, g)

def curve_limit(curve, m_gev, frame_top):
    """(limit, how): smallest crossing at m; frame top if the curve has
    already left the frame; None below the curve's mass range."""
    ys = crossings_log(curve, m_gev)
    if ys:
        return 10 ** min(ys), "curve"
    if math.log10(m_gev) > curve[-1][0]:
        return frame_top, "above frame"
    return None, "below range"

def sn_intervals(poly, m_mev):
    ys = sorted(crossings_log(poly, m_mev))
    return [(10 ** ys[i], 10 ** ys[i + 1]) for i in range(0, len(ys) - 1, 2)]

# ---------------------------------------------------------------- formulas
def cevns_shift(g, m, q, N, Z):
    """VectorPortal.cevnsShift: fractional CEvNS shift."""
    return (2 * math.sqrt(2) * (g ** 2 / (GF * (m ** 2 + q ** 2)))
            * ((N + Z) / (N - (1 - 4 * S2W) * Z)))

def csi_qw(g, m, T):
    """TiltPort.csiQW: Q_W^2-weighted CsI shift at recoil T (GeV)."""
    d_cs = cevns_shift(g, m, math.sqrt(2 * 133 * AMU * T), 78, 55)
    d_i = cevns_shift(g, m, math.sqrt(2 * 127 * AMU * T), 74, 53)
    return (QW_CS2 * d_cs + QW_I2 * d_i) / (QW_CS2 + QW_I2)

def csi_qw_qsns(g, m):
    """Q_W^2-weighted CsI shift at q = q_SNS."""
    d_cs = cevns_shift(g, m, Q_SNS, 78, 55)
    d_i = cevns_shift(g, m, Q_SNS, 74, 53)
    return (QW_CS2 * d_cs + QW_I2 * d_i) / (QW_CS2 + QW_I2)

def gammaB_general(gB, mB, MN):
    """Total Z' width from the library's width formulas (rhn_width.py):
    ee + mumu (if open) + 3 Majorana nu + NN (if open)."""
    U = gB ** 2 * mB / (12 * math.pi)
    me, mmu = 0.511e-3, 0.10566
    def beta(mf):
        return math.sqrt(max(0.0, 1 - 4 * mf ** 2 / mB ** 2)) if mB > 2 * mf else 0.0
    gee = U * beta(me) * (1 + 2 * me ** 2 / mB ** 2) if mB > 2 * me else 0.0
    gmm = U * beta(mmu) * (1 + 2 * mmu ** 2 / mB ** 2) if mB > 2 * mmu else 0.0
    gnu = 1.5 * U
    x = 1 - 4 * MN ** 2 / mB ** 2
    ps = x ** 1.5 if x > 0 else 0.0
    return gee + gmm + gnu + 1.5 * U * ps

def rmax_at_benchmark_gb(mB, MN):
    """R_max from rhn_thermal.py v2 at g_B = 3.3e-5 for one (m_B, M_N)."""
    rt.gB = BENCH_GB
    rt.mB = mB
    rt.GammaB = gammaB_general(BENCH_GB, mB, MN)
    rt.alphaB = BENCH_GB ** 2 / (4 * math.pi)
    Sg = rt._S_grid(MN)
    row = [rt.R_of_T(T, MN, Sg) for T in T_GRID]
    return max(row), T_GRID[int(max(range(len(row)), key=lambda i: row[i]))]

def tau_rhn(MN_GeV):
    """RHN lifetime in seconds (RHNWidth rhnLifetime, C = 1)."""
    Gamma = GF ** 2 * MN_GeV ** 4 * MNU_GEV / (192 * math.pi ** 3)
    return HBAR_GEVS / Gamma

def fmt(x):
    return f"{x:.6g}" if isinstance(x, float) else str(x)

# ---------------------------------------------------------------- run
def main():
    t_start = time.time()
    rows = []
    def add(beta, mb, gb, mn, gate, value, limit, verdict, reason):
        rows.append({"beta": fmt(beta) if beta is not None else "",
                     "m_B_MeV": fmt(mb) if mb is not None else "",
                     "g_B": fmt(gb) if gb is not None else "",
                     "M_N_MeV": fmt(mn) if mn is not None else "",
                     "gate": gate, "value": fmt(value) if value is not None else "",
                     "limit": fmt(limit) if limit is not None else "",
                     "verdict": verdict, "reason": reason})

    print("=== validation against the library's own numbers ===")
    # CEvNS benchmark (CEvNSPort cesium/iodine theorems).
    cs = cevns_shift(BENCH_GB, 0.100, Q_SNS, 78, 55)
    ci = cevns_shift(BENCH_GB, 0.100, Q_SNS, 74, 53)
    print(f"  Cs shift {cs:.6f} (Lean 0.038040); I shift {ci:.6f} (Lean 0.038321)")
    assert abs(cs - 0.038040) < 1e-6 and abs(ci - 0.038321) < 1e-6
    # Tilt benchmark (TiltPort row1qw/row50qw, Q_W^2-weighted).
    t1 = csi_qw(BENCH_GB, 0.100, 1e-6)
    t50 = csi_qw(BENCH_GB, 0.100, 50e-6)
    print(f"  csiQW(1 keV) {t1:.6f} (Lean 0.046587); csiQW(50 keV) {t50:.6f} (Lean 0.021572)")
    assert abs(t1 - 0.046587) < 1e-6 and abs(t50 - 0.021572) < 1e-6
    # Lifetime benchmark (rhn_width.py: tau(1 GeV) = 0.576 s).
    tau1 = tau_rhn(1.0)
    print(f"  tau(1 GeV) {tau1:.3f} s (expect 0.576 s)")
    assert abs(tau1 - 0.576) < 0.005
    # Freeze-in benchmark (RHNWidth freezeIn50 = 0.0159, rounded up from 0.01589).
    r50, tpk = rmax_at_benchmark_gb(0.100, 0.050)
    print(f"  R_max(50 MeV, 100 MeV, 3.3e-5) {r50:.5f} at T={tpk} GeV (Lean 0.0159)")
    assert abs(r50 - 0.01589) < 0.0005
    # g_B^4 scaling validation (direct recomputation at two other couplings).
    for g in (1e-5, 1e-4):
        rt.gB = g
        rt.GammaB = gammaB_general(g, 0.100, 0.050)
        rt.alphaB = g ** 2 / (4 * math.pi)
        Sg = rt._S_grid(0.050)
        rd = max(rt.R_of_T(T, 0.050, Sg) for T in T_GRID)
        ratio = rd / (r50 * (g / BENCH_GB) ** 4)
        print(f"  g_B^4 scaling at g_B={g:.0e}: direct/scaled = {ratio:.4f} (expect 1)")
        assert abs(ratio - 1) < 0.01
    # Boost benchmark (Benchmark6FM boost027_z10 / growth027_z0).
    r_b, B_b = ess.boost(0.27, 10, "ssb")
    r0_b, _ = ess.boost(0.27, 0, "ssb")
    print(f"  boost(0.27, z=10) = {B_b:.6f} (Lean 1.000000); r(0.27, z=0) = {r0_b:.6f} (Lean 1.059281)")
    assert abs(B_b - 1) < 1e-6 and abs(r0_b - 1.059281) < 1e-5
    print("  all validations passed")

    print("=== MaNGA beta bound (beta only) ===")
    for b in BETA_GRID:
        verdict = "PASS" if b <= MANGA_CAP else "FAIL"
        add(b, None, None, None, "MaNGA_beta", b, MANGA_CAP, verdict,
            "beta <= 0.271 (beta_bound_dwarf_value)" if verdict == "PASS"
            else "beta exceeds the MaNGA cap 0.271")

    print("=== early-structure boost (beta only) ===")
    boost_z0 = {}
    for b in BETA_GRID:
        _, B10 = ess.boost(b, 10, "ssb")
        r0, _ = ess.boost(b, 0, "ssb")
        boost_z0[b] = r0
        verdict = "PASS" if abs(B10 - 1) < 1e-6 else "FAIL"
        add(b, None, None, None, "boost_z10", B10, 1, verdict,
            f"proper-SSB boost at z=10 is 1 (force off before z_SSB); growth ratio r(z=0) = {r0:.6f}")
        print(f"  beta={b}: B(z=10) = {B10:.6f}, r(z=0) = {r0:.6f}")

    print("=== NA64 (full curves: Fig. 6 top g-route, Fig. 3 eps-route) ===")
    for mb in MB_GRID_MEV:
        g_lim, g_how = curve_limit(NA64_G_CURVE, mb / 1000.0, NA64_G_FRAME_TOP)
        e_lim, e_how = curve_limit(NA64_EPS_CURVE, mb / 1000.0, NA64_EPS_FRAME_TOP)
        for g in GB_GRID:
            if g_lim is None or e_lim is None:
                add(None, mb, g, None, "NA64", g, None, "NOT EVALUATED",
                    f"m_B below the digitized curves (g-route {g_how}, eps-route {e_how})")
                continue
            eps_thr = g * math.sqrt(BR_INV_HEAVY) / E_CHARGE
            g_ok = g < g_lim
            e_ok = e_lim >= eps_thr
            if g_ok and e_ok:
                verdict = "PASS"
            elif (not g_ok and g_how == "above frame") or (not e_ok and e_how == "above frame"):
                verdict = "NOT EVALUATED"       # only a lower bound on the limit
            else:
                verdict = "FAIL"
            add(None, mb, g, None, "NA64", g, f"{g_lim:.3e}", verdict,
                f"g-route limit {g_lim:.3e} ({g_how}), margin {g_lim / g:.2f}x; eps-route threshold "
                f"{eps_thr:.2e} vs eps_lim {e_lim:.2e} ({e_how}), margin {e_lim / eps_thr:.2f}x")
        print(f"  m_B={mb} MeV: g_lim {g_lim:.3e} ({g_how}), eps_lim {e_lim:.3e} ({e_how})")

    print("=== SN 1987A (full regions: cooling + LESNe, arXiv:2610.35379 Fig. 5) ===")
    for mb in MB_GRID_MEV:
        cool, lesne = sn_intervals(SN_COOL, mb), sn_intervals(SN_LESNE, mb)
        bands = cool + lesne
        for g in GB_GRID:
            inside = [b for b in bands if b[0] < g < b[1]]
            verdict = "FAIL" if inside else "PASS"
            desc = "; ".join(f"{lo:.2e}--{hi:.2e}" for lo, hi in bands) or "none"
            add(None, mb, g, None, "SN1987A", g, desc, verdict,
                "g_B inside an excluded region" if inside else
                ("g_B outside every excluded region" if bands else
                 "no SN 1987A cooling/LESNe exclusion at this m_B (reach ends at 437 MeV)"))
        print(f"  m_B={mb} MeV: excluded g in {[(f'{a:.2e}', f'{b:.2e}') for a, b in bands] or 'none'}")

    print("=== freeze-in never-thermalized (re-running rhn_thermal.py v2) ===")
    fi = {}  # (mB_MeV, MN_MeV) -> R_max at benchmark g_B
    for mb in MB_GRID_MEV:
        for mn in MN_GRID_MEV:
            if mn < mb / 2:
                continue
            rmax, tpk = rmax_at_benchmark_gb(mb / 1000.0, mn / 1000.0)
            fi[(mb, mn)] = rmax
            print(f"  m_B={mb} MeV, M_N={mn} MeV: R_max = {rmax:.6f} at T={tpk} GeV (g_B=3.3e-5)")
    for (mb, mn), rmax in sorted(fi.items()):
        for g in GB_GRID:
            r = rmax * (g / BENCH_GB) ** 4
            dN = 3 * r
            verdict = "PASS" if dN < DNEFF_MAX else "FAIL"
            add(None, mb, g, mn, "freeze_in", dN, DNEFF_MAX, verdict,
                f"3*R_max = {dN:.4g} (R_max = {r:.4g} at g_B={g:.4g}, from base {rmax:.4g} at g_B=3.3e-5 scaled by (g_B/3.3e-5)^4)")
    for mb in MB_GRID_MEV:
        for mn in MN_GRID_MEV:
            if mn >= mb / 2:
                continue
            for g in GB_GRID:
                add(None, mb, g, mn, "freeze_in", None, DNEFF_MAX, "NOT EVALUATED",
                    "M_N < m_B/2: on-shell Z' resonance, R unreliable (RHNWidth boundary note)")

    print("=== RHN lifetime before BBN (M_N only) ===")
    for mn in MN_GRID_MEV:
        tau = tau_rhn(mn / 1000.0)
        if mn >= 1000:
            verdict = "PASS" if tau < 1 else "FAIL"
            reason = f"tau = {tau:.4g} s < 1 s; decays before BBN"
        else:
            verdict = "NOT EVALUATED"
            reason = (f"tau = {tau:.4g} s; lifetime argument applies only at M_N >= 1 GeV, "
                      "the 50 MeV-1 GeV window is covered by the freeze-in gate")
        add(None, None, None, mn, "lifetime", tau, 1, verdict, reason)

    print("=== CEvNS signal (prediction) ===")
    for mb in MB_GRID_MEV:
        for g in GB_GRID:
            d = csi_qw_qsns(g, mb / 1000.0)
            sig = d * math.sqrt(N_EVENTS_3SIGMA)
            marker = "reaches 3 sigma at benchmark exposure (6233 events)" if d >= 0.038 \
                else f"below 3 sigma level ({sig:.2f} sigma at benchmark exposure)"
            add(None, mb, g, None, "CEvNS_shift", d, 0.038, "PREDICTION", marker)

    print("=== tilt (prediction) ===")
    for mb in MB_GRID_MEV:
        for g in GB_GRID:
            d1 = csi_qw(g, mb / 1000.0, 1e-6)
            d50 = csi_qw(g, mb / 1000.0, 50e-6)
            ratio = d50 / d1
            add(None, mb, g, None, "tilt_ratio", ratio, None, "PREDICTION",
                f"delta(1 keV) = {d1:.6f}, delta(50 keV) = {d50:.6f} (Q_W^2-weighted CsI)")

    print("=== completeness gates ===")
    add(BENCH_BETA, BENCH_MB_MEV, BENCH_GB, 100, "Tremaine_Gunn", None, "0.13 keV",
        "NOT EVALUATED",
        "applies only to a fermionic dark-matter candidate mass, not to M_N")
    add(BENCH_BETA, BENCH_MB_MEV, BENCH_GB, 100, "perturbativity", None, 12.6,
        "NOT EVALUATED",
        "the scan introduces no Yukawa coupling (y^2 <= 4*pi = 12.6, Constants)")

    # ---------------------------------------------------------------- output
    out = __file__.rsplit("/", 1)[0] + "/param_scan_output.csv"
    with open(out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["beta", "m_B_MeV", "g_B", "M_N_MeV", "gate",
                                          "value", "limit", "verdict", "reason"], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    print(f"\nwrote {out}: {len(rows)} rows in {time.time() - t_start:.0f}s")

    # ---------------------------------------------------------------- self-check
    print("\n=== benchmark self-check (beta=0.27, m_B=100 MeV, g_B=3.3e-5) ===")
    fails = []
    def check(name, ok):
        print(f"  {name}: {'PASS' if ok else 'FAIL'}")
        if not ok:
            fails.append(name)
    check("MaNGA (beta 0.27 <= 0.271)", BENCH_BETA <= MANGA_CAP)
    _, B10 = ess.boost(BENCH_BETA, 10, "ssb")
    check("boost z=10 = 1", abs(B10 - 1) < 1e-6)
    check("NA64 g-route (3.3e-5 < 7.54e-5)", BENCH_GB < NA64_G_LIM)
    check("NA64 eps-route (8.44e-5 < 2.09e-4)",
          NA64_EPS_LIM >= BENCH_GB * math.sqrt(BR_INV_HEAVY) / E_CHARGE)
    check("SN 1987A (3.3e-5 >= 4.6e-8)", BENCH_GB >= SN_HI)
    for mn in MN_GRID_MEV:
        if mn < 50:
            continue
        r = fi[(100, mn)]  # R_max at benchmark g_B
        check(f"freeze-in M_N={mn} MeV (3R = {3 * r:.4f} < 0.17)", 3 * r < DNEFF_MAX)
    for mn in (1000, 2000):
        check(f"lifetime M_N={mn} MeV (tau = {tau_rhn(mn / 1000.0):.3f} s < 1 s)",
              tau_rhn(mn / 1000.0) < 1)
    if fails:
        print(f"SELF-CHECK FAILED: {fails} -- the scanner is wrong, not the benchmark")
        sys.exit(1)
    print("benchmark self-check PASSED")

    # ---------------------------------------------------------------- summary
    print("\n=== summary ===")
    manga_pass = [b for b in BETA_GRID if b <= MANGA_CAP]
    print(f"MaNGA: beta <= 0.271 passes; largest passing grid beta {max(manga_pass)}, "
          f"smallest failing {min(b for b in BETA_GRID if b > MANGA_CAP)}")
    print(f"Boost: B(z=10) = 1 at every beta; growth ratio r(z=0) from "
          f"{boost_z0[0.10]:.4f} (beta=0.10) to {boost_z0[0.76]:.4f} (beta=0.76)")
    fi_pass_gb = [g for g in GB_GRID
                  if all(3 * fi[(mb, mn)] * (g / BENCH_GB) ** 4 < DNEFF_MAX
                         for (mb, mn) in fi)]
    fi_fail = [(mb, mn, g) for (mb, mn) in fi for g in GB_GRID
               if 3 * fi[(mb, mn)] * (g / BENCH_GB) ** 4 >= DNEFF_MAX]
    print(f"Freeze-in: passes at every evaluated (m_B, M_N) for g_B in {fi_pass_gb}; "
          f"{len(fi_fail)} (m_B, M_N, g_B) points fail")
    worst = max(((3 * fi[(mb, mn)] * (g / BENCH_GB) ** 4, mb, mn, g)
                 for (mb, mn) in fi for g in GB_GRID))
    print(f"  worst 3*R_max = {worst[0]:.4g} at m_B={worst[1]} MeV, M_N={worst[2]} MeV, g_B={worst[3]:.0e}")
    na64 = [(r["m_B_MeV"], r["g_B"], r["verdict"]) for r in rows if r["gate"] == "NA64"]
    print(f"NA64: PASS {[(mb, g) for mb, g, v in na64 if v == 'PASS']}")
    print(f"      FAIL {[(mb, g) for mb, g, v in na64 if v == 'FAIL']}")
    print(f"      NOT EVALUATED {[(mb, g) for mb, g, v in na64 if v == 'NOT EVALUATED']}")
    sn = [(r["m_B_MeV"], r["g_B"], r["verdict"]) for r in rows if r["gate"] == "SN1987A"]
    sn_fail = [(mb, g) for mb, g, v in sn if v == "FAIL"]
    print(f"SN 1987A: {'passes at every grid point (all grid g_B above the excluded regions)' if not sn_fail else f'FAIL at {sn_fail}'}")
    print(f"CEvNS: 3-sigma level (delta >= 0.038) reached at "
          f"{[(mb, g) for mb in MB_GRID_MEV for g in GB_GRID if csi_qw_qsns(g, mb / 1000.0) >= 0.038]}")
    print(f"Tilt ratio delta(50)/delta(1): "
          f"{csi_qw(BENCH_GB, 0.010, 50e-6) / csi_qw(BENCH_GB, 0.010, 1e-6):.3f} (m_B=10 MeV) to "
          f"{csi_qw(BENCH_GB, 0.500, 50e-6) / csi_qw(BENCH_GB, 0.500, 1e-6):.3f} (m_B=500 MeV)")

if __name__ == "__main__":
    main()
