import JVGPhysicsProver.Core.Lemmas

/-!
# JVGPhysicsProver.Models.VectorPortal — a massive vector coupled to a U(1) current

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Parameterized for ANY coupling g and mass m. Covers CEνNS rate shifts,
recoil tilt, invisible branching, and the breaking scale. Units: GeV.
-/

namespace JVGPhysicsProver.Models.VectorPortal
noncomputable section

/-- Fractional CEνNS shift from a B−L-type vector (couples to A = N+Z):
    δσ/σ = 2√2 g² / (G_F (m² + q²)) · (N+Z) / (N − (1 − 4 s_W²) Z). -/
def cevnsShift (g m q GF s2w N Z : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (g ^ 2 / (GF * (m ^ 2 + q ^ 2))) * ((N + Z) / (N - (1 - 4 * s2w) * Z))

/-- The shift scales exactly as g²: halving g quarters the signal. -/
theorem shift_scales_g2 (g m q GF s2w N Z c : ℝ) :
    cevnsShift (c * g) m q GF s2w N Z = c ^ 2 * cevnsShift g m q GF s2w N Z := by
  unfold cevnsShift; ring

/-- SANITY: no coupling, no signal (guards against a mis-typed definition). -/
theorem shift_zero_coupling (m q GF s2w N Z : ℝ) : cevnsShift 0 m q GF s2w N Z = 0 := by
  unfold cevnsShift; simp

/-- SANITY: the shift is positive for g ≠ 0, positive weak charge and A > 0
    (constructive interference, as the paper states). -/
theorem shift_pos (g m q GF s2w N Z : ℝ) (hg : g ≠ 0) (hm : 0 < m) (hGF : 0 < GF)
    (hA : 0 < N + Z) (hQ : 0 < N - (1 - 4 * s2w) * Z) : 0 < cevnsShift g m q GF s2w N Z := by
  unfold cevnsShift
  have : 0 < g ^ 2 := by positivity
  have : 0 < GF * (m ^ 2 + q ^ 2) := by positivity
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- RECOIL TILT (general): with a positive nuclear factor, the shift falls
    monotonically with momentum transfer. Any flat spectrum rules out a
    finite-mass propagator. -/
theorem tilt_decreasing (g m q₁ q₂ GF K : ℝ) (hm : 0 < m) (hGF : 0 < GF) (hK : 0 ≤ K)
    (hq : q₁ ^ 2 ≤ q₂ ^ 2) :
    2 * Real.sqrt 2 * (g ^ 2 / (GF * (m ^ 2 + q₂ ^ 2))) * K ≤
    2 * Real.sqrt 2 * (g ^ 2 / (GF * (m ^ 2 + q₁ ^ 2))) * K := by
  have hs : 0 ≤ 2 * Real.sqrt 2 := by positivity
  have h1 : 0 < GF * (m ^ 2 + q₁ ^ 2) := by positivity
  have : g ^ 2 / (GF * (m ^ 2 + q₂ ^ 2)) ≤ g ^ 2 / (GF * (m ^ 2 + q₁ ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) h1
    nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs) hK

/-- Invisible branching ratio from partial widths (any model). -/
def brInv (wInv wVis : ℝ) : ℝ := wInv / (wInv + wVis)

/-- Missing-energy limits scale as Br^(−1/2): from g² · Br ≤ C,
    g ≤ √(C/Br). Lower Br (e.g. heavy RHNs) weakens the limit. -/
theorem missing_energy_limit {g Br C : ℝ} (hg : 0 ≤ g) (hBr : 0 < Br) (h : g ^ 2 * Br ≤ C) :
    g ≤ Real.sqrt (C / Br) := JVGPhysicsProver.Core.Lemmas.coupling_bound hg hBr h

/-- Breaking scale for a charge-2 Higgs: m = 2 g v ⇒ v = m / (2g). -/
def vev (g m : ℝ) : ℝ := m / (2 * g)

theorem vev_spec (g m : ℝ) (hg : g ≠ 0) : 2 * g * vev g m = m := by
  unfold vev; field_simp

/-! ## Recoil dependence and target mixtures -/

/-- Shift at an explicit momentum transfer squared. -/
def cevnsShiftQ2 (g m q2 GF s2w N Z : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (g ^ 2 / (GF * (m ^ 2 + q2))) * ((N + Z) / (N - (1 - 4 * s2w) * Z))

theorem shift_eq_Q2 (g m q GF s2w N Z : ℝ) :
    cevnsShift g m q GF s2w N Z = cevnsShiftQ2 g m (q ^ 2) GF s2w N Z := rfl

/-- Elastic kinematics: q² = 2 M T for nuclear mass M and recoil energy T. -/
def q2Recoil (M T : ℝ) : ℝ := 2 * M * T

/-- Higher recoil energy ⇒ smaller shift (for a massive mediator and a
    positive nuclear factor): the tilt has a definite sign. -/
theorem recoil_tilt_sign (g m M T₁ T₂ GF s2w N Z : ℝ) (hm : 0 < m) (hGF : 0 < GF)
    (hM : 0 ≤ M) (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂)
    (hK : 0 ≤ (N + Z) / (N - (1 - 4 * s2w) * Z)) :
    cevnsShiftQ2 g m (q2Recoil M T₂) GF s2w N Z ≤ cevnsShiftQ2 g m (q2Recoil M T₁) GF s2w N Z := by
  unfold cevnsShiftQ2 q2Recoil
  have hs : 0 ≤ 2 * Real.sqrt 2 := by positivity
  have h1 : 0 < GF * (m ^ 2 + 2 * M * T₁) := by
    have : 0 ≤ 2 * M * T₁ := by positivity
    have : 0 < m ^ 2 := by positivity
    positivity
  have : g ^ 2 / (GF * (m ^ 2 + 2 * M * T₂)) ≤ g ^ 2 / (GF * (m ^ 2 + 2 * M * T₁)) := by
    apply div_le_div_of_nonneg_left (by positivity) h1
    have hMT : M * T₁ ≤ M * T₂ := mul_le_mul_of_nonneg_left hT hM
    nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs) hK

/-- Two-target average (e.g. CsI) is bounded by its components. -/
def mix2 (a b : ℝ) : ℝ := (a + b) / 2

theorem mix2_between (a b : ℝ) (h : a ≤ b) : a ≤ mix2 a b ∧ mix2 a b ≤ b := by
  unfold mix2; constructor <;> linarith

/-- Weak charge Q_W = N − (1 − 4 s_W²) Z. -/
def weakCharge (s2w N Z : ℝ) : ℝ := N - (1 - 4 * s2w) * Z

/-- PHYSICAL target mixture: the observed fractional rate shift of a
    compound with equal numbers of each nucleus is the Q_W²-weighted mean of
    the per-nucleus shifts (SM rate ∝ Q_W², form factors equal to first
    order). This replaces the equal-weight `mix2` for CsI. -/
def mixRate2 (Q₁ Q₂ δ₁ δ₂ : ℝ) : ℝ := (Q₁ ^ 2 * δ₁ + Q₂ ^ 2 * δ₂) / (Q₁ ^ 2 + Q₂ ^ 2)

/-- The rate-weighted mixture also lies between its components. -/
theorem mixRate2_between (Q₁ Q₂ δ₁ δ₂ : ℝ) (hQ : 0 < Q₁ ^ 2 + Q₂ ^ 2) (h : δ₁ ≤ δ₂) :
    δ₁ ≤ mixRate2 Q₁ Q₂ δ₁ δ₂ ∧ mixRate2 Q₁ Q₂ δ₁ δ₂ ≤ δ₂ := by
  unfold mixRate2
  have h1 : 0 ≤ Q₁ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Q₂ ^ 2 := sq_nonneg _
  constructor
  · rw [le_div_iff₀ hQ]; nlinarith
  · rw [div_le_iff₀ hQ]; nlinarith

/-- Equal weak charges ⇒ the rate weighting reduces to the plain average. -/
theorem mixRate2_equal (Q δ₁ δ₂ : ℝ) (hQ : Q ≠ 0) : mixRate2 Q Q δ₁ δ₂ = mix2 δ₁ δ₂ := by
  unfold mixRate2 mix2
  have : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  field_simp; ring

/-- Rate-weighting cancellation: if each isotope's shift is P·Aᵢ/Q_Wᵢ, the
    Q_W²-weighted average equals P·(Σ fᵢAᵢQ_Wᵢ)/(Σ fᵢQ_Wᵢ²) (two-isotope
    instance; extends termwise). -/
theorem rate_weight_cancel (P f₁ f₂ A₁ A₂ Q₁ Q₂ : ℝ) (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) :
    (f₁ * Q₁ ^ 2 * (P * A₁ / Q₁) + f₂ * Q₂ ^ 2 * (P * A₂ / Q₂)) =
    P * (f₁ * A₁ * Q₁ + f₂ * A₂ * Q₂) := by
  field_simp

end
end JVGPhysicsProver.Models.VectorPortal
