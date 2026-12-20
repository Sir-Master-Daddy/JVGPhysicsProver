import JVGPhysicsProver.Theories.CEvNSPort
import JVGPhysicsProver.Theories.ProfileLimit

/-!
# The B−L island against the 2026 germanium CEνNS data (checked Nov 27, 2026)

Two germanium measurements, one at a stopped-pion source and one at a reactor:

* [LIT] COHERENT Ge-Mini, Phys. Rev. Lett. 137, 171801 (2026) (arXiv:2603.17951):
  measured / SM = 0.98 ± 0.10 (stat) ± 0.10 (syst). The published central value is 0.98
  (the preprint gave 1.00).
* [LIT] CONUS+ (arXiv:2610.37318v2): 1565 ± 155 CEνNS events observed, 1701 ± 198
  expected in the Standard Model.

Rule (the paper's likelihood rule, no new choices): each measurement is Gaussian;
the CONUS+ prediction for a rate x times the SM is 1701 x events with error 198 x,
added in quadrature to the 155-event measurement error. The island is allowed
when its total χ² over both data sets is below the one-sided 95% point T95.
Total χ² bounds Δχ² from above, so this is stricter than the profile test.

The island shift depends on the momentum transfer q. For every q it is at most its
q = 0 value, 5.02% for natural Ge, so the test is proved for every q at once.
-/

namespace JVGPhysicsProver.Theories.NeutrinoData2026
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal
open JVGPhysicsProver.Theories.CEvNSPort JVGPhysicsProver.Theories.ProfileLimit
noncomputable section

/-- [LIT] COHERENT Ge, PRL 137, 171801: measured / SM. -/
def ge_prl : Input := ⟨0.98, .gray, "COHERENT Ge-Mini, PRL 137, 171801 (2026): measured / SM"⟩
/-- [LIT] COHERENT Ge: stat 0.10 and syst 0.10 in quadrature, variance 0.02. -/
def ge_prl_var : Input := ⟨0.02, .gray, "COHERENT Ge-Mini: 0.10² + 0.10²"⟩
/-- [LIT] CONUS+ observed events. -/
def conus_obs : Input := ⟨1565, .gray, "CONUS+ arXiv:2610.37318v2: observed CEvNS events"⟩
def conus_obs_err : Input := ⟨155, .gray, "CONUS+ arXiv:2610.37318v2: error on observed events"⟩
/-- [LIT] CONUS+ Standard Model expectation. -/
def conus_sm : Input := ⟨1701, .gray, "CONUS+ arXiv:2610.37318v2: SM expected events"⟩
def conus_sm_err : Input := ⟨198, .gray, "CONUS+ arXiv:2610.37318v2: error on SM expectation"⟩

/-- χ² of a rate x times the Standard Model against both germanium measurements. -/
def chi2Ge (x : ℝ) : ℝ :=
  (x - ge_prl.value) ^ 2 / ge_prl_var.value +
    (conus_sm.value * x - conus_obs.value) ^ 2 /
      (conus_obs_err.value ^ 2 + (conus_sm_err.value * x) ^ 2)

/-- The island shift on natural Ge (N = 40.63, Z = 32) is largest at q = 0. -/
theorem ge_shift_le_q0 (q : ℝ) :
    cevnsShift gB.value mB.value q G_F.value s2w.value 40.63 32 ≤
      cevnsShift gB.value mB.value 0 G_F.value s2w.value 40.63 32 := by
  unfold cevnsShift gB mB G_F s2w
  have hq : (0 : ℝ) ≤ q ^ 2 := sq_nonneg q
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hd : (1.1663787e-5 : ℝ) * (0.100 ^ 2 + 0 ^ 2) ≤ 1.1663787e-5 * (0.100 ^ 2 + q ^ 2) := by nlinarith
  have hfrac : (3.3e-5 : ℝ) ^ 2 / (1.1663787e-5 * (0.100 ^ 2 + q ^ 2)) ≤
      (3.3e-5 : ℝ) ^ 2 / (1.1663787e-5 * (0.100 ^ 2 + 0 ^ 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hn : (0 : ℝ) < (40.63 + 32) / (40.63 - (1 - 4 * 0.2312) * 32) := by norm_num
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity : (0:ℝ) ≤ 2 * Real.sqrt 2)) hn.le
  simpa [mul_assoc] using this

/-- At q = 0 the Ge shift is 5.018%, below 5.02%. -/
theorem ge_shift_q0 :
    0 < cevnsShift gB.value mB.value 0 G_F.value s2w.value 40.63 32 ∧
    cevnsShift gB.value mB.value 0 G_F.value s2w.value 40.63 32 < 0.0502 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold cevnsShift gB mB G_F s2w; simp only
  constructor <;> nlinarith

/-- Every rate between the SM and SM + 5.02% has total χ² below T95 against the two
    germanium data sets (the largest value, at x = 1.0502, is 0.975). -/
theorem chi2Ge_lt (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 1.0502) : chi2Ge x < T95.value := by
  unfold chi2Ge ge_prl ge_prl_var conus_sm conus_obs conus_obs_err conus_sm_err T95
  simp only
  have hden : (0 : ℝ) < 155 ^ 2 + (198 * x) ^ 2 := by positivity
  have hA : (x - 0.98) ^ 2 / 0.02 ≤ 0.2465 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hB : (1701 * x - 1565) ^ 2 / (155 ^ 2 + (198 * x) ^ 2) < 0.73 := by
    rw [div_lt_iff₀ hden]; nlinarith
  linarith

/-- The B−L island is allowed by the combined 2026 germanium data at every momentum
    transfer: its total χ² is below T95 (and so is the Standard Model's). -/
theorem island_allowed_by_ge2026 (q : ℝ) :
    chi2Ge (1 + cevnsShift gB.value mB.value q G_F.value s2w.value 40.63 32) < T95.value ∧
    chi2Ge 1 < T95.value := by
  obtain ⟨h0, hq0⟩ := ge_shift_q0
  have hle := ge_shift_le_q0 q
  have hpos : 0 ≤ cevnsShift gB.value mB.value q G_F.value s2w.value 40.63 32 := by
    unfold cevnsShift gB mB G_F s2w; positivity
  exact ⟨chi2Ge_lt _ (by linarith) (by linarith), chi2Ge_lt 1 le_rfl (by norm_num)⟩

/-- Neither measurement is decisive: the island's shift (≤ 5.02%) is below one
    standard deviation of either (0.1414 for COHERENT Ge, 155/1701 = 0.091 statistical
    alone for CONUS+). -/
theorem not_decisive :
    (0.0502 : ℝ) < Real.sqrt ge_prl_var.value ∧ (0.0502 : ℝ) < conus_obs_err.value / conus_sm.value := by
  unfold ge_prl_var conus_obs_err conus_sm
  refine ⟨?_, by norm_num⟩
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-! ## The island against the COHERENT germanium measurement itself (Dec 18, 2026)

[COMPUTED] `solvers/cevns_rate_check.py`: event-weighted over the SNS stopped-pion spectrum
(Helm form factor, natural-like Ge 72/74, sin²θ_W = 0.2312) the island raises the Ge rate by
4.28% above a 3 keV nuclear-recoil threshold and less above any higher threshold (3.59% above
20 keV), because the shift falls with recoil energy. The prediction quoted is the 3 keV value
rounded up, 4.3%, so it is an upper end. A consistency check only: `island_allowed_by_ge2026`
already allows the island for every momentum transfer, so no bound changes. -/

/-- [COMPUTED] Largest event-weighted island shift for COHERENT Ge (threshold 3 keV, rounded up). -/
def gemini_island_shift : Input :=
  ⟨0.043, .computed, "cevns_rate_check.py: Ge 72/74 at the SNS, T > 3 keV, 4.28% rounded up"⟩

/-- The island's predicted ratio 1.043 lies 0.45σ above the published 0.98
    (σ = √0.02 = 0.1414): the distance is between 0.445 and 0.455. -/
theorem gemini_island_sigma :
    (0.445 : ℝ) < (1 + gemini_island_shift.value - ge_prl.value) / Real.sqrt ge_prl_var.value ∧
    (1 + gemini_island_shift.value - ge_prl.value) / Real.sqrt ge_prl_var.value < 0.455 := by
  unfold gemini_island_shift ge_prl ge_prl_var
  have hs : (0 : ℝ) < Real.sqrt 0.02 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (0.14142 : ℝ) < Real.sqrt 0.02 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.02 < (0.14143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- The Standard Model (ratio 1) lies 0.14σ from the published 0.98: between 0.135 and 0.145. -/
theorem gemini_sm_sigma :
    (0.135 : ℝ) < (1 - ge_prl.value) / Real.sqrt ge_prl_var.value ∧
    (1 - ge_prl.value) / Real.sqrt ge_prl_var.value < 0.145 := by
  unfold ge_prl ge_prl_var
  have hs : (0 : ℝ) < Real.sqrt 0.02 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (0.14142 : ℝ) < Real.sqrt 0.02 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.02 < (0.14143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- The predicted shift is inside the proved q = 0 ceiling (5.02%) used by every other
    germanium statement, so the island's allowance is unchanged. -/
theorem gemini_shift_below_ceiling : gemini_island_shift.value < 0.0502 := by
  unfold gemini_island_shift; norm_num

/-! ## The island against Borexino Phase II (Dec 19, 2026)

[LIT] P. Coloma, M. C. Gonzalez-Garcia, M. Maltoni, J. P. Pinheiro, S. Urrea, "Constraining new
physics with Borexino Phase-II spectral data", JHEP 07 (2022) 138, arXiv:2204.03011, Eq. (5.2),
read verbatim from the PDF: |g_{Z'}^{B−L}| / M_{Z'} ≤ 1.4 × 10⁻⁶ MeV⁻¹ for M_{Z'} ≳ few MeV,
at 90% CL (1 d.o.f., one-sided), from the full Phase-II spectral fit of solar-neutrino
elastic scattering on electrons. Their Eq. (2.15) and Table 1 use the same convention as this
library: L = g_{Z'} Z'_μ (q^e ē γ^μ e + Σ_α q^{ν_α} ν̄_{α,L} γ^μ ν_{α,L}) with q^e = q^ν = −1 for
B − L, so their g_{Z'} is g_B here. The island mass, 100 MeV, is in the contact regime the bound
is stated for (momentum transfer √(2 m_e T) ≈ 1 MeV). A 90% CL exclusion contains the 95% one,
so passing it also passes at 95%. In GeV units the bound is 1.4 × 10⁻³ GeV⁻¹ (mB is in GeV). -/

/-- [LIT] Borexino Phase II bound on |g_B| / m_B in the contact regime, in GeV⁻¹. -/
def borexino_bl_gm : Input :=
  ⟨1.4e-3, .gray, "Coloma et al., JHEP 07 (2022) 138, Eq. (5.2): |g|/M ≤ 1.4e-6 /MeV, 90% CL one-sided, M ≳ few MeV"⟩

/-- The island point (g_B = 3.3e-5, m_B = 100 MeV) is below the Borexino Phase II bound. -/
theorem island_passes_borexino : gB.value / mB.value < borexino_bl_gm.value := by
  unfold gB mB borexino_bl_gm; norm_num

/-- Margin in the coupling at the island mass: the bound is 4.24 times the island's g_B / m_B
    (1.4e-3 / 3.3e-4 = 4.2424...). -/
theorem borexino_margin :
    (4.24 : ℝ) < borexino_bl_gm.value / (gB.value / mB.value) ∧
    borexino_bl_gm.value / (gB.value / mB.value) < 4.25 := by
  unfold gB mB borexino_bl_gm; constructor <;> norm_num

/-- Every point of the quoted island box (0 ≤ g_B ≤ 5e-5, m_B ≥ 100 MeV) passes Borexino. -/
theorem borexino_island_box (gCoupling mMass : ℝ) (hgc : gCoupling ≤ 5e-5) (hmm : 0.1 ≤ mMass) :
    gCoupling / mMass < borexino_bl_gm.value := by
  unfold borexino_bl_gm
  have hpos : (0 : ℝ) < mMass := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

end
end JVGPhysicsProver.Theories.NeutrinoData2026
