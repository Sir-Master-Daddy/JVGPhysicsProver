import JVGPhysicsProver.Models.VectorPortal
import JVGPhysicsProver.Models.ScreenedScalar

/-!
# Port: CEνNS core + screened-scalar checks rebuilt on JVGPhysicsProver

Same results as CevNS/Basic.lean and PaperChecks.lean, now derived from the
general model definitions and the shared Constants.
-/

namespace JVGPhysicsProver.Theories.CEvNSPort
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal JVGPhysicsProver.Models.ScreenedScalar
noncomputable section

def gB : Input := ⟨3.3e-5, .red, "6FM island coupling"⟩
def mB : Input := ⟨0.100, .red, "6FM island mass (GeV)"⟩
def qSNS : Input := ⟨0.050, .gray, "stopped-pion momentum transfer (GeV)"⟩
def s2w : Input := ⟨0.2312, .red, "declared sin²θ_W reproducing the draft numbers"⟩

theorem sqrt2_bounds : (1.4142135 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142136 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

/-- Iodine (N = 74, Z = 53): 3.83%. -/
theorem iodine : |cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 74 53 - 0.038321| < 1e-6 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold cevnsShift gB mB qSNS G_F s2w; simp only
  rw [abs_lt]; constructor <;> nlinarith
/-- Cesium (N = 78, Z = 55): 3.80%. -/
theorem cesium : |cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 - 0.038040| < 1e-6 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold cevnsShift gB mB qSNS G_F s2w; simp only
  rw [abs_lt]; constructor <;> nlinarith
/-- Argon (N = 22, Z = 18): 4.09%. -/
theorem argon : |cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 22 18 - 0.040930| < 1e-6 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold cevnsShift gB mB qSNS G_F s2w; simp only
  rw [abs_lt]; constructor <;> nlinarith

/-- Halving the coupling quarters every prediction (general lemma applied). -/
theorem half_coupling_quarter :
    cevnsShift ((1/2) * gB.value) mB.value qSNS.value G_F.value s2w.value 74 53 =
    (1/4) * cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 74 53 := by
  rw [shift_scales_g2]; norm_num

/-- Breaking scale v ≈ 1.5 TeV. -/
theorem vev_value : 1500 < vev gB.value mB.value ∧ vev gB.value mB.value < 1520 := by
  unfold vev gB mB; norm_num

/-- NA64: heavy-Majorana Br_inv = 0.6 vs unbroken 0.75. -/
theorem na64_brs : brInv (1/2) (1/3) = 0.6 ∧ brInv 1 (1/3) = 0.75 := by
  unfold brInv; norm_num

/-- Symmetron benchmark: field fraction exactly 3e-4 at β = 1 with
    ρ_c = 300 ρ_crit and M/M_Pl = 1e-3 (general identity applied). -/
theorem field_fraction (μ M MPl : ℝ) (hP : MPl ≠ 0) (hM : M / MPl = 1e-3) (ρcrit : ℝ)
    (hρ : rhoC μ M = 300 * ρcrit) :
    μ ^ 2 * phi0 1 M MPl ^ 2 = 3e-4 * ρcrit := by
  rw [field_energy 1 μ M MPl hP, hρ, hM]; ring

/-- Milky Way gas excess in the solver's convention (β² F): at β = 0.5,
    F(50 kpc) = 0.4316 → 10.8%; F(100 kpc) = 0.6526 → 16.3%. -/
theorem mw_excess_beta05 :
    |tracerExcess 0.5 0.4316 1 - 0.108| < 0.001 ∧ |tracerExcess 0.5 0.6526 1 - 0.163| < 0.001 := by
  unfold tracerExcess; norm_num [abs_lt]

end
end JVGPhysicsProver.Theories.CEvNSPort
