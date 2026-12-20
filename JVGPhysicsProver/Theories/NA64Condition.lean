import JVGPhysicsProver.Models.VectorPortal

/-!
# NA64 exclusion condition for the heavy-Majorana B−L benchmark (exact rules)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Source: NA64, arXiv:2606.17320 (v2, 2026-06-30). Missing-energy signal
∝ g² · Br_inv, so a limit set at Br_inv = B₀ rescales to Br_inv = B as
g_lim(B) = g_lim(B₀) · √(B₀/B).

ROUTE A (Fig. 6 top: unbroken B−L, Dirac ν, already in the (m, g_B−L) plane):
  Br₀ = 0.75, heavy-Majorana Br = 0.60 ⇒ g_lim(Maj) = √1.25 · g_u.
  Benchmark g = 3.3e-5 EXCLUDED ⇔ g_u(100 MeV) < 3.3e-5/√1.25 ≈ 2.952e-5.
ROUTE B (dark-photon-style ε limit, Br_inv = 1, g = eε):
  g_lim(Maj) = e · ε / √0.60. EXCLUDED ⇔ ε(100 MeV) < 8.442e-5.

Neither curve value at 100 MeV is encoded: NA64 publishes figures only (no
table, no HEPData). The values must be digitized and entered as [COMPUTED]
inputs with the digitization script named; until then every NA64 margin in
the paper is CONDITIONAL.
-/

namespace JVGPhysicsProver.Theories.NA64Condition
open JVGPhysicsProver.Models.VectorPortal
noncomputable section

def gBench : ℝ := 3.3e-5

/-! ## Route A — rescale the unbroken (Dirac) limit -/

/-- Heavy-Majorana limit from the unbroken limit g_u. -/
def gLimMajA (gu : ℝ) : ℝ := Real.sqrt (brInv 1 (1/3) / brInv (1/2) (1/3)) * gu

/-- The rescaling factor is exactly √1.25. -/
theorem brRatio_eq : brInv 1 (1/3) / brInv (1/2) (1/3) = 1.25 := by unfold brInv; norm_num

def guThreshold : ℝ := gBench / Real.sqrt 1.25

/-- Exact equivalence (Route A). -/
theorem excludedA_iff (gu : ℝ) : gLimMajA gu < gBench ↔ gu < guThreshold := by
  have hs : 0 < Real.sqrt 1.25 := Real.sqrt_pos.mpr (by norm_num)
  unfold gLimMajA guThreshold
  rw [brRatio_eq, lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith [mul_comm (Real.sqrt 1.25) gu]

/-- Route-A threshold = 2.95e-5 to three significant figures. -/
theorem guThreshold_value : 2.95e-5 < guThreshold ∧ guThreshold < 2.96e-5 := by
  have h1 : (1.1180 : ℝ) < Real.sqrt 1.25 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 1.25 < (1.1181 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  unfold guThreshold gBench
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Margin of the benchmark below the heavy-Majorana limit, as a function of
    the (to-be-digitized) unbroken limit g_u. -/
def marginA (gu : ℝ) : ℝ := gLimMajA gu / gBench

/-! ## Route A applied to the vector-path digitization (Oct 29 2026)

Fig. 6 top, "NA64e (this work)" curve, extracted from the PDF vector path
(PyMuPDF): centerline 7.54e-5 at 100 MeV, stated uncertainty ±2%. The input
below is the LOWER edge (7.54e-5 × 0.98 = 7.39e-5), the conservative choice
for the question "is the benchmark excluded?". Verified Nov 21 2026: the
extraction script (solvers/digitize_fig6.py), the CSV (26 path vertices + 2
frame-edge points, solvers/fig6_top_curve_points.csv) and the PDF sha256 are committed; the
script reproduces 7.541e-5 (line edges 7.418e-5 / 7.665e-5, i.e. ±1.6%). -/

def NA64_unbroken_100MeV_lo : Input :=
  ⟨7.39e-5, .computed,
   "NA64 2606.17320 Fig.6 top vector-path extraction (digitize_fig6.py), centerline 7.54e-5 minus 2%; CSV solvers/fig6_top_curve_points.csv, PDF sha256 a2517183…"⟩

/-- On the digitized lower edge the benchmark is NOT excluded by NA64. -/
theorem benchmark_survives_na64 : ¬ gLimMajA NA64_unbroken_100MeV_lo.value < gBench := by
  rw [excludedA_iff]
  have := guThreshold_value.2
  unfold NA64_unbroken_100MeV_lo; push_neg; linarith

/-- Margin on the digitized lower edge: the heavy-Majorana limit sits more
    than 2.5× above the island coupling (2.55× on the centerline). -/
theorem margin_digitized : 2.5 < marginA NA64_unbroken_100MeV_lo.value := by
  have h1 : (1.1180 : ℝ) < Real.sqrt 1.25 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold marginA gLimMajA NA64_unbroken_100MeV_lo gBench
  rw [brRatio_eq, lt_div_iff₀ (by norm_num)]; nlinarith

/-! ## Route B — convert an ε limit -/

def eCharge : ℝ := 0.3028
def gLimMaj (ε : ℝ) : ℝ := eCharge * ε / Real.sqrt 0.60
def epsThreshold : ℝ := gBench * Real.sqrt 0.60 / eCharge

/-- Exact equivalence (Route B). -/
theorem excluded_iff (ε : ℝ) : gLimMaj ε < gBench ↔ ε < epsThreshold := by
  have hs : 0 < Real.sqrt 0.60 := Real.sqrt_pos.mpr (by norm_num)
  unfold gLimMaj epsThreshold eCharge gBench
  rw [div_lt_iff₀ hs, lt_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Route-B threshold = 8.44e-5 to three significant figures. -/
theorem threshold_value : 8.44e-5 < epsThreshold ∧ epsThreshold < 8.45e-5 := by
  have h1 : (0.7745 : ℝ) < Real.sqrt 0.60 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.60 < (0.7746 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  unfold epsThreshold eCharge gBench
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end
end JVGPhysicsProver.Theories.NA64Condition
