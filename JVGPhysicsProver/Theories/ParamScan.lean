import JVGPhysicsProver.Theories.Benchmark6FM
import JVGPhysicsProver.Models.RHNWidth
import JVGPhysicsProver.Theories.TiltPort
import JVGPhysicsProver.Theories.CEvNSPort
import JVGPhysicsProver.Theories.NA64Condition
import JVGPhysicsProver.Core.Constraints
import JVGPhysicsProver.Core.Constants

/-!
# JVGPhysicsProver.Theories.ParamScan — parameter-space scan (Nov 14, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The library checks one benchmark point (β = 0.27, m_B = 100 MeV,
g_B = 3.3e-5, M_N in range). This module records the grid verdicts of
the parameter-space scanner (solvers/param_scan.py, run Nov 14, 2026,
222 rows in solvers/param_scan_output.csv; design at
scanner-design.md (repo root)).
The scan varies the four free parameters on grids — β ∈ {0.10, 0.20,
0.27, 0.35, 0.42, 0.50, 0.76}, m_B ∈ {10, 50, 100, 200, 500} MeV,
g_B ∈ {1e-5, 3.3e-5, 1e-4, 3e-4}, M_N ∈ {50, 100, 300, 900 MeV, 1, 2 GeV}
— with everything else fixed at the benchmark. The gates separate
(design): MaNGA and the boost depend on β only; SN 1987A, CEvNS and
tilt on (g_B, m_B); freeze-in on (g_B, m_B, M_N); the lifetime on M_N
only. The scan is small 1D/2D scans, never a 4D grid.

SUMMARY (plain words). The viable region is β ≤ 0.271 AND g_B ≤ 3.3e-5,
at every evaluated m_B and M_N. The region is most sensitive to g_B:
freeze-in and NA64 both fail above 3.3e-5, while β has a wide passing
range below 0.271 and m_B / M_N pass everywhere at benchmark g_B.
In detail: MaNGA passes at β = 0.27 and fails at β = 0.35, so the
boundary lies between those grid points. The proper-SSB boost at
z = 10 is exactly 1 at every β (the force is off before z_SSB = 8.84);
the z = 0 growth ratio rises with β, from 1.008 at β = 0.10 to 1.531
at β = 0.76. NA64 at m_B = 100 MeV passes at g_B = 1e-5 and 3.3e-5
(g-route margin 2.28×, ε-route margin 2.48× at the benchmark) and
fails at 1e-4 and 3e-4. SN 1987A passes everywhere evaluated (all grid
g_B lie above the excluded band, on the trapping side). Freeze-in
passes at every evaluated (m_B, M_N) for g_B ≤ 3.3e-5 and fails at
39 (m_B, M_N, g_B) points above it; the worst is 3R_max = 325.6 at
m_B = 100 MeV, M_N = 50 MeV, g_B = 3e-4. R_max is lower at m_B = 10
and 50 MeV than at 100 MeV (resonant enhancement near 100–200 MeV).
CEvNS reaches the 3σ level (δ ≥ 0.038) at 12 (m_B, g_B) combinations,
including the benchmark (δ = 0.0382); the largest shift on the grid
is 15.17 at m_B = 10 MeV, g_B = 3e-4. The tilt ratio δ(50 keV)/δ(1 keV)
is steepest at small m_B (0.028 at 10 MeV) and flattest at large m_B
(0.955 at 500 MeV); at the benchmark it is 0.463. The RHN lifetime
falls with M_N: 0.576 s at 1 GeV, 0.036 s at 2 GeV, both under 1 s.

NOV 21 2026 RE-RUN (full limit curves; same 222 rows). NA64 and SN 1987A
are now evaluated at every grid m_B from curves read off the PDFs' vector
paths: NA64 g-route from arXiv:2606.17320 Fig. 6 top
(solvers/fig6_top_curve_points.csv, digitize_fig6.py), ε-route from
arXiv:2307.02404 Fig. 3 (solvers/na64_eps_2307_fig3.csv), SN 1987A cooling
and LESNe regions from arXiv:2610.35379 Fig. 5 (solvers/sn1987a_bl_*.csv,
digitize_curves.py). g limits: 6.43e-6 (10 MeV), 3.51e-5 (50), 7.54e-5
(100), 1.73e-4 (200), > 4.0e-4 (500, curve above the frame). Changes to
the summary above: NA64 FAILS at m_B = 10 MeV for every grid g_B,
including 3.3e-5, so the viable region excludes m_B = 10 MeV; at
m_B = 200 MeV NA64 passes up to g_B = 1e-4, and at 500 MeV at every
grid g_B. SN 1987A still passes at every grid point (every grid g_B lies
above both excluded regions; LESNe reaches 437 MeV). The 100 MeV values
and every theorem below are unchanged.

NOT EVALUATED (honesty record, from the CSV): freeze-in where M_N < m_B/2
(the on-shell Z' resonance makes R unreliable); the lifetime below
1 GeV (the freeze-in gate covers that window instead); Tremaine–Gunn
and perturbativity (they apply to a dark-matter candidate mass and to
Yukawa couplings, neither of which the scan introduces). The benchmark
point passes every evaluated gate (theorem `scan_benchmark_passes_all`
below); if it did not, the scanner would be wrong, not the benchmark.
Nothing here changes the paper.
-/

namespace JVGPhysicsProver.Theories.ParamScan
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Constraints
  JVGPhysicsProver.Theories.Benchmark6FM JVGPhysicsProver.Models.RHNWidth
  JVGPhysicsProver.Theories.TiltPort JVGPhysicsProver.Theories.CEvNSPort
  JVGPhysicsProver.Theories.NA64Condition
noncomputable section

/-! ## MaNGA β bound (β only) -/

/-- [COMPUTED] Largest grid β that passes the MaNGA cap 0.271. -/
def scanBetaMaxPass : Input := ⟨0.27, .computed, "param_scan.py: largest passing grid beta, MaNGA cap 0.271"⟩
/-- [COMPUTED] Smallest grid β that fails the MaNGA cap 0.271. -/
def scanBetaMinFail : Input := ⟨0.35, .computed, "param_scan.py: smallest failing grid beta, MaNGA cap 0.271"⟩

/-- The MaNGA boundary lies between the grid points 0.27 (passes) and
    0.35 (fails). -/
theorem scan_manga_grid_boundary :
    scanBetaMaxPass.value ≤ 0.271 ∧ 0.271 < scanBetaMinFail.value := by
  unfold scanBetaMaxPass scanBetaMinFail; norm_num

/-! ## Early-structure boost (β only) -/

/-- [COMPUTED] Proper-SSB boost at z = 10, the same value 1 at every
    grid β (force off before z_SSB = 8.84). -/
def scanBoostZ10 : Input := ⟨1.000000, .computed, "param_scan.py (section4_rerun.py): proper-SSB boost, z=10, all grid beta 0.10-0.76"⟩
/-- [COMPUTED] Growth ratio r(z=0) at β = 0.10, the smallest on the grid. -/
def scanGrowth010 : Input := ⟨1.008008, .computed, "param_scan.py (section4_rerun.py): proper-SSB D ratio, beta=0.10, z=0"⟩
/-- [COMPUTED] Growth ratio r(z=0) at β = 0.76, the largest on the grid. -/
def scanGrowth076 : Input := ⟨1.531074, .computed, "param_scan.py (section4_rerun.py): proper-SSB D ratio, beta=0.76, z=0"⟩

/-- The z = 10 boost is 1 at every grid β: no early-structure signal
    there, at any coupling scanned. -/
theorem scan_boost_z10_is_one : scanBoostZ10.value = 1 := by
  unfold scanBoostZ10; norm_num

/-- The growth ratio rises with β across the grid, from 1.008 (β = 0.10)
    through the library's 1.059 (β = 0.27) and 1.147 (β = 0.42) to
    1.531 (β = 0.76). -/
theorem scan_growth_increases_with_beta :
    scanGrowth010.value < growth027_z0.value ∧
    growth027_z0.value < growth042_z0.value ∧
    growth042_z0.value < scanGrowth076.value := by
  unfold scanGrowth010 scanGrowth076 growth027_z0 growth042_z0; norm_num

/-! ## NA64 (m_B = 100 MeV only) -/

/-- [GRAY] Digitized NA64 g limit at 100 MeV (Fig. 6, unbroken B−L),
    ±2%. This is a digitization of the published figure, not a value
    the library derives; the library's own [red] lower bound (5e-5)
    in LegacyPort is untouched. -/
def scanNA64gLim100 : Input := ⟨7.54e-5, .gray, "NA64-fig6-digitization-record.md: g limit at 100 MeV, arXiv:2606.17320v2 Fig. 6"⟩
/-- [GRAY] Digitized NA64 ε limit at 100 MeV (Fig. 3), ±1.5%. -/
def scanNA64epsLim100 : Input := ⟨2.09e-4, .gray, "NA64-fig3-epsilon-digitization-record.md: eps limit at 100 MeV, arXiv:2307.02404v1 Fig. 3"⟩

/-- At the benchmark the coupling is below the digitized g limit and
    the ε-route threshold is below the digitized ε limit: NA64 passes
    on both routes. -/
theorem scan_na64_benchmark_pass :
    (3.3e-5 : ℝ) < scanNA64gLim100.value ∧ epsThreshold < scanNA64epsLim100.value := by
  have hg : scanNA64gLim100.value = 7.54e-5 := rfl
  have he : scanNA64epsLim100.value = 2.09e-4 := rfl
  have ht := threshold_value.2
  rw [hg, he]
  constructor
  · norm_num
  · linarith

/-- At g_B = 1e-4 the digitized g limit is already exceeded: the
    g-route fails. -/
theorem scan_na64_g1em4_fails : scanNA64gLim100.value < 1e-4 := by
  have hg : scanNA64gLim100.value = 7.54e-5 := rfl
  rw [hg]; norm_num

/-- At g_B = 1e-4 the ε-route threshold (g·√0.60/e) also exceeds the
    digitized ε limit: the ε-route fails too. -/
theorem scan_na64_eps_1em4_fails :
    scanNA64epsLim100.value < 1e-4 * Real.sqrt 0.60 / eCharge := by
  have he : scanNA64epsLim100.value = 2.09e-4 := rfl
  have hs : (0.7745 : ℝ) < Real.sqrt 0.60 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hec : eCharge = 0.3028 := rfl
  rw [he, hec, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.3028)]
  have h2 : (2.09e-4 : ℝ) * 0.3028 < 1e-4 * 0.7745 := by norm_num
  linarith [hs, h2]

/-! ## SN 1987A (g_B, m_B < 145 MeV) -/

/-- Any coupling at or above the top of the excluded band passes
    SN 1987A (trapping side). -/
theorem scan_sn1987a_above_band (g : ℝ) (hg : SN1987A_BL_hi.value ≤ g) :
    passesSN1987A g := by
  unfold passesSN1987A
  exact Or.inr hg

/-- The smallest grid coupling (1e-5) and the benchmark (3.3e-5) both
    pass SN 1987A. -/
theorem scan_sn1987a_grid_pass : passesSN1987A 1e-5 ∧ passesSN1987A 3.3e-5 := by
  constructor
  · apply scan_sn1987a_above_band
    unfold SN1987A_BL_hi; norm_num
  · apply scan_sn1987a_above_band
    unfold SN1987A_BL_hi; norm_num

/-! ## Freeze-in never-thermalized (g_B, m_B, M_N)

R_max is re-run per (m_B, M_N) at the benchmark g_B (rhn_thermal.py v2)
and scaled to other g_B by the exact g_B^4 law (validated in
param_scan.py: direct recomputation at g_B = 1e-5 and 1e-4 matches the
scaling to 1.0000). Points with M_N < m_B/2 are NOT EVALUATED
(on-shell Z' resonance) and carry no input here. -/

/-- [COMPUTED] R_max at (m_B = 100 MeV, M_N = 50 MeV), g_B = 1e-5
    (benchmark value scaled by the exact g_B^4 law). -/
def scanR_100_50_g1em5 : Input := ⟨0.000135, .computed, "param_scan.py (rhn_thermal.py v2, g_B^4 scaling): R_max, m_B=100 MeV, M_N=50 MeV, g_B=1e-5"⟩
/-- [COMPUTED] R_max at (m_B = 100 MeV, M_N = 50 MeV), g_B = 1e-4. -/
def scanR_100_50_g1em4 : Input := ⟨1.341, .computed, "param_scan.py (rhn_thermal.py v2, g_B^4 scaling): R_max, m_B=100 MeV, M_N=50 MeV, g_B=1e-4"⟩
/-- [COMPUTED] R_max at (m_B = 100 MeV, M_N = 50 MeV), g_B = 3e-4. -/
def scanR_100_50_g3em4 : Input := ⟨108.54, .computed, "param_scan.py (rhn_thermal.py v2, g_B^4 scaling): R_max, m_B=100 MeV, M_N=50 MeV, g_B=3e-4"⟩
/-- [COMPUTED] Worst freeze-in value on the whole scan: 3 × R_max at
    (m_B = 100 MeV, M_N = 50 MeV, g_B = 3e-4). -/
def scanFreezeInWorst3R : Input := ⟨325.64, .computed, "param_scan.py: worst 3*R_max over the scan, m_B=100 MeV, M_N=50 MeV, g_B=3e-4"⟩

/-- [COMPUTED] R_max at (m_B = 10 MeV, M_N = 50 MeV), benchmark g_B. -/
def scanR_10_50 : Input := ⟨0.00649, .computed, "param_scan.py (rhn_thermal.py v2): R_max, m_B=10 MeV, M_N=50 MeV, g_B=3.3e-5"⟩
/-- [COMPUTED] R_max at (m_B = 50 MeV, M_N = 50 MeV), benchmark g_B. -/
def scanR_50_50 : Input := ⟨0.00708, .computed, "param_scan.py (rhn_thermal.py v2): R_max, m_B=50 MeV, M_N=50 MeV, g_B=3.3e-5"⟩
/-- [COMPUTED] R_max at (m_B = 10 MeV, M_N = 100 MeV), benchmark g_B. -/
def scanR_10_100 : Input := ⟨0.00297, .computed, "param_scan.py (rhn_thermal.py v2): R_max, m_B=10 MeV, M_N=100 MeV, g_B=3.3e-5"⟩
/-- [COMPUTED] R_max at (m_B = 50 MeV, M_N = 100 MeV), benchmark g_B. -/
def scanR_50_100 : Input := ⟨0.00307, .computed, "param_scan.py (rhn_thermal.py v2): R_max, m_B=50 MeV, M_N=100 MeV, g_B=3.3e-5"⟩
/-- [COMPUTED] R_max at (m_B = 200 MeV, M_N = 100 MeV), benchmark g_B
    (resonant enhancement: the largest R_max at M_N = 100 MeV). -/
def scanR_200_100 : Input := ⟨0.01049, .computed, "param_scan.py (rhn_thermal.py v2): R_max, m_B=200 MeV, M_N=100 MeV, g_B=3.3e-5"⟩

/-- At fixed (m_B = 100 MeV, M_N = 50 MeV) the production ratio grows
    with g_B, from below the benchmark value at 1e-5 to above it at
    1e-4 and 3e-4 — the g_B^4 law, on the numbers. -/
theorem scan_freezein_grows_with_gB :
    scanR_100_50_g1em5.value < freezeIn50.value ∧
    freezeIn50.value < scanR_100_50_g1em4.value ∧
    scanR_100_50_g1em4.value < scanR_100_50_g3em4.value := by
  unfold scanR_100_50_g1em5 freezeIn50 scanR_100_50_g1em4 scanR_100_50_g3em4
  norm_num

/-- The freeze-in gate flips with g_B at the worst point: it passes at
    1e-5 (3R under the cap) and fails at 1e-4 (3R over the cap). -/
theorem scan_freezein_pass_fail_gB :
    3 * scanR_100_50_g1em5.value < dNeff_max.value ∧
    dNeff_max.value < 3 * scanR_100_50_g1em4.value := by
  unfold scanR_100_50_g1em5 scanR_100_50_g1em4 dNeff_max; norm_num

/-- The worst point on the scan exceeds the N_eff cap by ~1900×. -/
theorem scan_freezein_worst_over_cap :
    dNeff_max.value < scanFreezeInWorst3R.value := by
  unfold dNeff_max scanFreezeInWorst3R; norm_num

/-- At M_N = 50 MeV the production ratio rises with m_B up to the
    benchmark value at 100 MeV: R_max is smaller at 10 and 50 MeV
    than at 100 MeV (resonant enhancement near 100–200 MeV). -/
theorem scan_freezein_mB_rises_50 :
    scanR_10_50.value < scanR_50_50.value ∧
    scanR_50_50.value < freezeIn50.value := by
  unfold scanR_10_50 scanR_50_50 freezeIn50; norm_num

/-- At M_N = 100 MeV the production ratio rises with m_B through the
    benchmark value and peaks at 200 MeV. -/
theorem scan_freezein_mB_rises_100 :
    scanR_10_100.value < scanR_50_100.value ∧
    scanR_50_100.value < freezeIn100.value ∧
    freezeIn100.value < scanR_200_100.value := by
  unfold scanR_10_100 scanR_50_100 freezeIn100 scanR_200_100; norm_num

/-! ## CEvNS signal (prediction, not a gate)

Q_W²-weighted CsI shift at q = q_SNS (VectorPortal cevnsShift with
TiltPort weights Q_W,Cs² = 5455.89, Q_W,I² = 4902.02). The 3σ marker
is δ ≥ 0.038 at the benchmark exposure of 6,233 events
(Benchmark6FM cevns_3sigma). -/

/-- [COMPUTED] Predicted CEvNS shift at the benchmark (m_B = 100 MeV,
    g_B = 3.3e-5): 0.0382, at the 3σ level. -/
def scanCEvNSBenchmark : Input := ⟨0.03818, .computed, "param_scan.py (cevnsShift, Q_W^2-weighted CsI at q_SNS): delta, m_B=100 MeV, g_B=3.3e-5"⟩
/-- [COMPUTED] Largest predicted CEvNS shift on the grid, at
    (m_B = 10 MeV, g_B = 3e-4). -/
def scanCEvNSMax : Input := ⟨15.17, .computed, "param_scan.py (cevnsShift, Q_W^2-weighted CsI at q_SNS): largest delta on the grid, m_B=10 MeV, g_B=3e-4"⟩

/-- The benchmark shift reaches the 3σ marker and is far below the
    largest shift on the grid. -/
theorem scan_cevns_benchmark_3sigma :
    0.038 ≤ scanCEvNSBenchmark.value ∧ scanCEvNSBenchmark.value < scanCEvNSMax.value := by
  unfold scanCEvNSBenchmark scanCEvNSMax; norm_num

/-! ## Tilt (prediction, not a gate)

Tilt ratio δ(50 keV)/δ(1 keV) from TiltPort csiQW at each m_B
(independent of g_B: the ratio cancels the coupling). -/

/-- [COMPUTED] Tilt ratio at m_B = 10 MeV: the steepest tilt. -/
def scanTiltRatio10 : Input := ⟨0.028025, .computed, "param_scan.py (TiltPort csiQW): delta(50 keV)/delta(1 keV), m_B=10 MeV"⟩
/-- [COMPUTED] Tilt ratio at m_B = 100 MeV (benchmark). -/
def scanTiltRatio100 : Input := ⟨0.463043, .computed, "param_scan.py (TiltPort csiQW): delta(50 keV)/delta(1 keV), m_B=100 MeV"⟩
/-- [COMPUTED] Tilt ratio at m_B = 500 MeV: the flattest tilt. -/
def scanTiltRatio500 : Input := ⟨0.954675, .computed, "param_scan.py (TiltPort csiQW): delta(50 keV)/delta(1 keV), m_B=500 MeV"⟩

/-- The tilt flattens with m_B: steepest at 10 MeV, flattest at 500 MeV. -/
theorem scan_tilt_flattens_with_mB :
    scanTiltRatio10.value < scanTiltRatio100.value ∧
    scanTiltRatio100.value < scanTiltRatio500.value := by
  unfold scanTiltRatio10 scanTiltRatio100 scanTiltRatio500; norm_num

/-- At m_B = 10 MeV the 50 keV shift is under 3% of the 1 keV shift. -/
theorem scan_tilt_steepest_small_mB : scanTiltRatio10.value < 0.03 := by
  unfold scanTiltRatio10; norm_num

/-! ## RHN lifetime before BBN (M_N only, M_N ≥ 1 GeV) -/

/-- [COMPUTED] RHN lifetime at M_N = 1 GeV (rhnLifetime), under 1 s. -/
def scanLifetime1GeV : Input := ⟨0.5761, .computed, "param_scan.py (RHNWidth rhnLifetime): tau, M_N=1 GeV"⟩
/-- [COMPUTED] RHN lifetime at M_N = 2 GeV, under 1 s. -/
def scanLifetime2GeV : Input := ⟨0.0361, .computed, "param_scan.py (RHNWidth rhnLifetime): tau, M_N=2 GeV"⟩

/-- The lifetime falls with M_N and is under 1 s at both 1 and 2 GeV:
    heavy RHNs decay before BBN. -/
theorem scan_lifetime_falls :
    scanLifetime2GeV.value < scanLifetime1GeV.value ∧
    scanLifetime1GeV.value < 1 := by
  unfold scanLifetime2GeV scanLifetime1GeV; norm_num

/-! ## Benchmark self-check -/

/-- The benchmark point (β = 0.27, m_B = 100 MeV, g_B = 3.3e-5)
    passes every evaluated gate: MaNGA (0.27 ≤ 0.271), NA64
    (g-route), freeze-in at 50 MeV (3R = 0.0477 < 0.17), and
    SN 1987A. This is the scanner's self-check from the design. -/
theorem scan_benchmark_passes_all :
    scanBetaMaxPass.value ≤ 0.271 ∧
    (3.3e-5 : ℝ) < scanNA64gLim100.value ∧
    dNeff_RHN_freezeIn freezeIn50.value < dNeff_max.value ∧
    passesSN1987A 3.3e-5 := by
  refine ⟨scan_manga_grid_boundary.1, scan_na64_benchmark_pass.1,
    freezeIn50_under_cap, scan_sn1987a_grid_pass.2⟩

end
end JVGPhysicsProver.Theories.ParamScan
