import JVGPhysicsProver.Theories.CEvNSPort

/-!
# Port: recoil-tilt table (7 rows + 4 bins) and new targets, on JVGPhysicsProver
Inputs as in CevNS/Tilt.lean: M = A × 0.9315 GeV, q² = 2MT.

Oct 29 2026 FIX: CsI is now the PHYSICAL rate-weighted mixture
(`mixRate2`, weights Q_W²), not the plain average of shifts. Numerically the
difference is < 2e-5 at every row, so the published 3-s.f. table is unchanged,
but the theorem now states the quantity a detector measures. The equal-weight
version is kept as `csiPlain` with a theorem bounding the difference.
-/

namespace JVGPhysicsProver.Theories.TiltPort
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal JVGPhysicsProver.Theories.CEvNSPort
noncomputable section

def amu : Input := ⟨0.9315, .gray, "atomic mass unit in GeV (table convention)"⟩
def keV : ℝ := 1e-6

def dCs (T : ℝ) : ℝ :=
  cevnsShiftQ2 gB.value mB.value (q2Recoil (133 * amu.value) T) G_F.value s2w.value 78 55
def dI (T : ℝ) : ℝ :=
  cevnsShiftQ2 gB.value mB.value (q2Recoil (127 * amu.value) T) G_F.value s2w.value 74 53

/-- CsI shift at recoil T (GeV): rate-weighted by the SM weak charges. -/
def csi (T : ℝ) : ℝ :=
  mixRate2 (weakCharge s2w.value 78 55) (weakCharge s2w.value 74 53) (dCs T) (dI T)

/-- Old equal-weight convention, kept for the comparison theorem. -/
def csiPlain (T : ℝ) : ℝ := mix2 (dCs T) (dI T)

def bin (a b : ℝ) : ℝ := (csi a + csi b) / 2

/-! ### √2 factored out: every shift is √2 × (an exact rational number), so
rows reduce to a rational window check (`norm_num`) plus the √2 bounds. -/

/-- Rational part of a single-nucleus shift. -/
def ratQ2 (g m q2 GF s2w N Z : ℝ) : ℝ := 2 * (g ^ 2 / (GF * (m ^ 2 + q2))) * ((N + Z) / (N - (1 - 4 * s2w) * Z))

theorem shiftQ2_sqrt2 (g m q2 GF s2w N Z : ℝ) :
    cevnsShiftQ2 g m q2 GF s2w N Z = Real.sqrt 2 * ratQ2 g m q2 GF s2w N Z := by
  unfold cevnsShiftQ2 ratQ2; ring

theorem mixRate2_smul (c Q₁ Q₂ a b : ℝ) : mixRate2 Q₁ Q₂ (c * a) (c * b) = c * mixRate2 Q₁ Q₂ a b := by
  unfold mixRate2; ring

def rCs (T : ℝ) : ℝ := ratQ2 gB.value mB.value (q2Recoil (133 * amu.value) T) G_F.value s2w.value 78 55
def rI (T : ℝ) : ℝ := ratQ2 gB.value mB.value (q2Recoil (127 * amu.value) T) G_F.value s2w.value 74 53
def rCsI (T : ℝ) : ℝ := mixRate2 (weakCharge s2w.value 78 55) (weakCharge s2w.value 74 53) (rCs T) (rI T)

theorem csi_eq (T : ℝ) : csi T = Real.sqrt 2 * rCsI T := by
  unfold csi rCsI dCs dI rCs rI; rw [shiftQ2_sqrt2, shiftQ2_sqrt2, mixRate2_smul]

theorem bin_eq (a b : ℝ) : bin a b = Real.sqrt 2 * ((rCsI a + rCsI b) / 2) := by
  unfold bin; rw [csi_eq, csi_eq]; ring

theorem csiPlain_eq (T : ℝ) : csiPlain T = Real.sqrt 2 * mix2 (rCs T) (rI T) := by
  unfold csiPlain mix2 dCs dI rCs rI; rw [shiftQ2_sqrt2, shiftQ2_sqrt2]; ring

/-- Window lemma: a rational r inside (t−e)/1.4142135 … (t+e)/1.4142136 gives
    |√2·r − t| < e. -/
theorem sqrt2_window (r t e : ℝ) (hr : 0 < r)
    (h : (t - e) / 1.4142135 < r ∧ r < (t + e) / 1.4142136) : |Real.sqrt 2 * r - t| < e := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  obtain ⟨hl, hu⟩ := h
  rw [div_lt_iff₀ (by norm_num)] at hl
  rw [lt_div_iff₀ (by norm_num)] at hu
  rw [abs_lt]; constructor <;> nlinarith

macro "tilt_num" : tactic => `(tactic| (
  first
  | (rw [JVGPhysicsProver.Theories.TiltPort.csi_eq])
  | (rw [JVGPhysicsProver.Theories.TiltPort.bin_eq])
  apply JVGPhysicsProver.Theories.TiltPort.sqrt2_window <;>
  norm_num [rCsI, rCs, rI, ratQ2, mixRate2, weakCharge, q2Recoil, gB, mB, G_F, s2w, amu, keV]))

theorem row1  : |csi (1 * keV) - 0.047| < 0.0005 := by tilt_num
theorem row5  : |csi (5 * keV) - 0.043| < 0.0005 := by tilt_num
theorem row10 : |csi (10 * keV) - 0.038| < 0.0005 := by tilt_num
theorem row15 : |csi (15 * keV) - 0.035| < 0.0005 := by tilt_num
theorem row20 : |csi (20 * keV) - 0.032| < 0.0005 := by tilt_num
theorem row30 : |csi (30 * keV) - 0.028| < 0.0005 := by tilt_num
theorem row50 : |csi (50 * keV) - 0.022| < 0.0005 := by tilt_num
theorem bin5_10  : |bin (5 * keV) (10 * keV) - 0.040| < 0.0005 := by tilt_num
theorem bin10_15 : |bin (10 * keV) (15 * keV) - 0.037| < 0.0005 := by tilt_num
theorem bin15_20 : |bin (15 * keV) (20 * keV) - 0.034| < 0.0005 := by tilt_num
theorem bin20_30 : |bin (20 * keV) (30 * keV) - 0.030| < 0.0005 := by tilt_num

/-- The weighting convention changes the 10 keV row by less than 5e-5:
    the old table was numerically right, now it is also the right quantity. -/
theorem weighting_immaterial_10keV : |csi (10 * keV) - csiPlain (10 * keV)| < 5e-5 := by
  rw [csi_eq, csiPlain_eq, ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  obtain ⟨_, h2⟩ := sqrt2_bounds
  have hd : |rCsI (10 * keV) - mix2 (rCs (10 * keV)) (rI (10 * keV))| < 3e-5 := by
    norm_num [rCsI, rCs, rI, ratQ2, mixRate2, mix2, weakCharge, q2Recoil, gB, mB, G_F, s2w, amu, keV, abs_lt]
  have h0 := abs_nonneg (rCsI (10 * keV) - mix2 (rCs (10 * keV)) (rI (10 * keV)))
  nlinarith

macro "cevns_num" : tactic => `(tactic| (
  obtain ⟨h1, h2⟩ := JVGPhysicsProver.Theories.CEvNSPort.sqrt2_bounds
  simp only [cevnsShiftQ2, gB, mB, G_F, s2w, qSNS]
  rw [abs_lt]; constructor <;> nlinarith))

/-! ## New targets at q = 50 MeV and in the contact limit (q → 0) -/
def at50 (N Z : ℝ) : ℝ := cevnsShiftQ2 gB.value mB.value (qSNS.value ^ 2) G_F.value s2w.value N Z
def contact (N Z : ℝ) : ℝ := cevnsShiftQ2 gB.value mB.value 0 G_F.value s2w.value N Z

theorem ge74 : |at50 42 32 - 0.039485| < 1e-6 := by simp only [at50]; cevns_num
theorem xe131 : |at50 77 54 - 0.037943| < 1e-6 := by simp only [at50]; cevns_num
theorem si28 : |at50 14 14 - 0.045688| < 1e-6 := by simp only [at50]; cevns_num
theorem ge74_contact : |contact 42 32 - 0.049356| < 1e-6 := by simp only [contact]; cevns_num
theorem xe131_contact : |contact 77 54 - 0.047429| < 1e-6 := by simp only [contact]; cevns_num
theorem si28_contact : |contact 14 14 - 0.057110| < 1e-6 := by simp only [contact]; cevns_num

/-- Natural silicon, abundance-weighted: 4.55%. -/
theorem natural_si :
    |(0.92223 * at50 14 14 + 0.04685 * at50 15 14 + 0.03092 * at50 16 14)
      / (0.92223 + 0.04685 + 0.03092) - 0.045504| < 1e-6 := by
  simp only [at50]; cevns_num

end
end JVGPhysicsProver.Theories.TiltPort
