import JVGPhysicsProver.Core.Constants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# JVGPhysicsProver.Core.Lemmas — general results, proved once for all parameter values

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Nothing here depends on any particular theory's numbers. Each lemma is a
reusable tool: plug in a new theory's parameters and get its consequence.
-/

namespace JVGPhysicsProver.Core.Lemmas
noncomputable section

/-! ## 1. Coupling bounds from observational caps -/

/-- If a coupling enters an observable as β² · S ≤ B with sensitivity S > 0,
    then β ≤ √(B/S). The universal "cap ⇒ coupling bound" step. -/
theorem coupling_bound {β S B : ℝ} (hβ : 0 ≤ β) (hS : 0 < S) (hcap : β ^ 2 * S ≤ B) :
    β ≤ Real.sqrt (B / S) := by
  have hBS : β ^ 2 ≤ B / S := by rw [le_div_iff₀ hS]; exact hcap
  calc β = Real.sqrt (β ^ 2) := (Real.sqrt_sq hβ).symm
    _ ≤ Real.sqrt (B / S) := Real.sqrt_le_sqrt hBS

/-- Screened two-body fifth force relative to Newton: 2β²ψ²Q₁Q₂, with ψ the
    ambient field (in units of its vacuum value) and Qᵢ the screening
    charges (0 ≤ Q ≤ 1). -/
def twoBodyRatio (β ψ Q₁ Q₂ : ℝ) : ℝ := 2 * β ^ 2 * ψ ^ 2 * Q₁ * Q₂

/-- Screening can only weaken the two-body force. -/
theorem twoBody_le_unscreened (β ψ Q₁ Q₂ : ℝ) (h1 : 0 ≤ Q₁) (h1' : Q₁ ≤ 1)
    (h2 : 0 ≤ Q₂) (h2' : Q₂ ≤ 1) :
    twoBodyRatio β ψ Q₁ Q₂ ≤ 2 * β ^ 2 * ψ ^ 2 := by
  unfold twoBodyRatio
  have hb : 0 ≤ 2 * β ^ 2 * ψ ^ 2 := by positivity
  have hq : Q₁ * Q₂ ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h1 h2]

/-- Differential (gas minus star) fifth-force excess: unscreened tracer
    feels β²F, a tracer of charge Q feels β²FQ. The gas/star ratio is 1/Q,
    independent of β. -/
theorem gas_star_ratio_beta_free (β F Q : ℝ) (hβ : β ≠ 0) (hF : F ≠ 0) (hQ : Q ≠ 0) :
    (β ^ 2 * F) / (β ^ 2 * F * Q) = 1 / Q := by
  field_simp

/-! ## 2. Symmetry-breaking (screened-scalar) phase -/

/-- A density-triggered scalar with threshold ρ_c = k·ρ_crit,0 is in its
    symmetric (force-off) phase at redshift z when the mean matter density
    exceeds the threshold: Ω_m (1+z)³ > k. -/
def symmetricPhase (Ωm k z : ℝ) : Prop := k < Ωm * (1 + z) ^ 3

/-- The symmetric phase persists to all higher redshifts. -/
theorem symmetric_mono (Ωm k z z' : ℝ) (hΩ : 0 ≤ Ωm) (hz : 0 ≤ z) (hzz : z ≤ z')
    (h : symmetricPhase Ωm k z) : symmetricPhase Ωm k z' := by
  unfold symmetricPhase at *
  have : (1 + z) ^ 3 ≤ (1 + z') ^ 3 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  nlinarith

/-! ## 3. Linear growth with enhanced gravity (matter era) -/

/-- Growing-mode exponent for δ'' + δ'/2 = (3/2) η δ in ln a. -/
def pPlus (η : ℝ) : ℝ := (Real.sqrt (1 + 24 * η) - 1) / 4
/-- Decaying-mode exponent. -/
def pMinus (η : ℝ) : ℝ := (-Real.sqrt (1 + 24 * η) - 1) / 4

/-- Both exponents solve the characteristic equation 2p² + p = 3η. -/
theorem pPlus_char (η : ℝ) (hη : 0 ≤ η) : 2 * pPlus η ^ 2 + pPlus η = 3 * η := by
  unfold pPlus
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 24 * η by linarith)
  nlinarith [hs]
theorem pMinus_char (η : ℝ) (hη : 0 ≤ η) : 2 * pMinus η ^ 2 + pMinus η = 3 * η := by
  unfold pMinus
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 24 * η by linarith)
  nlinarith [hs]

/-- Standard gravity (η = 1) gives δ ∝ a. -/
theorem pPlus_LCDM : pPlus 1 = 1 := by
  unfold pPlus
  rw [show (1 + 24 * 1 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Sudden switch-on: a perturbation on the old growing mode (δ'/δ = 1)
    splits into the new modes with weights c₊ = (1 − p₋)/(p₊ − p₋),
    c₋ = 1 − c₊. They reproduce δ and δ' at switch-on. Using only the
    growing mode overstates the enhancement (the 1.212 vs 1.078 dispute). -/
theorem mode_projection (pp pm : ℝ) (h : pp ≠ pm) :
    let cp := (1 - pm) / (pp - pm)
    let cm := 1 - cp
    cp + cm = 1 ∧ pp * cp + pm * cm = 1 := by
  intro cp cm
  have hd : pp - pm ≠ 0 := sub_ne_zero.mpr h
  refine ⟨by ring, ?_⟩
  simp only [cm, cp]; field_simp; ring

/-! ## 4. Counting statistics -/

/-- A fractional excess δ is detected at kσ (statistics only) once
    N ≥ (k/δ)². -/
theorem stat_detection (δ k N : ℝ) (hδ : 0 < δ) (hk : 0 ≤ k) (hN : (k / δ) ^ 2 ≤ N) :
    k ≤ δ * Real.sqrt N := by
  have h1 : k / δ ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hN
  rw [div_le_iff₀ hδ] at h1; linarith

/-! ## 5. Anomaly cancellation for a gauged U(1)_{B−L} -/

/-- Linear B−L anomaly of one SM generation plus a left-handed field of
    charge x: equals x − 1. -/
def anomLinear (x : ℝ) : ℝ := 6 * (1/3) + 3 * (-1/3) + 3 * (-1/3) + 2 * (-1) + 1 + x
def anomCubic (x : ℝ) : ℝ :=
  6 * (1/3)^3 + 3 * (-1/3)^3 + 3 * (-1/3)^3 + 2 * (-1)^3 + 1 + x ^ 3

theorem anomaly_free_iff (x : ℝ) : anomLinear x = 0 ∧ anomCubic x = 0 ↔ x = 1 := by
  unfold anomLinear anomCubic
  constructor
  · rintro ⟨h, _⟩; linarith
  · rintro rfl; norm_num

/-- Without the extra field (x = 0) gauged B−L is anomalous. -/
theorem SM_alone_anomalous : anomLinear 0 ≠ 0 ∧ anomCubic 0 ≠ 0 := by
  unfold anomLinear anomCubic; norm_num

/-- The cubic condition ALONE also forces x = 1 (independent cross-check). -/
theorem anomCubic_forces_one (x : ℝ) (h : anomCubic x = 0) : x = 1 := by
  unfold anomCubic at h
  have h3 : x ^ 3 = 1 := by norm_num at h; linarith
  have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by ring_nf; linarith
  have hpos : x ^ 2 + x + 1 ≠ 0 := by nlinarith [sq_nonneg (x + 1/2)]
  rcases mul_eq_zero.mp hfac with h1 | h1
  · linarith
  · exact absurd h1 hpos

/-- A nonzero charge and its antiparticle's charge: exactly one is negative.
    Any rule acting on the SIGN of a charge splits every particle/antiparticle
    pair. -/
theorem pair_sign_splits (q : ℝ) (hq : q ≠ 0) :
    (q < 0 ∧ ¬ (-q < 0)) ∨ (-q < 0 ∧ ¬ (q < 0)) := by
  rcases lt_or_gt_of_ne hq with h | h
  · left; exact ⟨h, not_lt.mpr (by linarith)⟩
  · right; exact ⟨by linarith, not_lt.mpr (by linarith)⟩

/-! ## 6. Dark-matter budget and phase space -/

/-- Neutrino density from their mass sum: Ω_ν h² = Σm / c (c = 93.14 eV). -/
theorem nu_budget (S c sm : ℝ) (hc : 0 < c) (hm : sm ≤ S) : sm / c ≤ S / c :=
  div_le_div_of_nonneg_right hm hc.le

/-- Pauli cap on fermion mass density scales as m⁴: lighter fermions fit
    strictly less mass into the same phase space. -/
theorem pauli_mono (C m m₀ : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m) (hmm : m ≤ m₀) :
    C * m ^ 4 ≤ C * m₀ ^ 4 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmm 4) hC

/-- Pauli cap on the mass density of a g = 2 fermion of mass m (eV) bound
    below speed v (units of c): ρ_max = m⁴ v³ / (3 π² (ħc)³), in eV/cm³ when
    ħc is in eV·cm. π is a parameter `piv`; theorems are stated for every
    piv > 3, so they hold for π without importing bounds on π. -/
def rhoPauli (piv m v hc : ℝ) : ℝ := m ^ 4 * v ^ 3 / (3 * piv ^ 2 * hc ^ 3)

/-! ## 7. Kinematics -/

/-- Squared speed (c = 1) after kinetic energy K on mass m. -/
def beta2 (K m : ℝ) : ℝ := 1 - 1 / (1 + K / m) ^ 2

theorem beta2_pos (K m : ℝ) (hm : 0 < m) (hK : 0 < K) : 0 < beta2 K m := by
  unfold beta2
  have hx : 0 < K / m := div_pos hK hm
  have h2 : 1 < (1 + K / m) ^ 2 := by nlinarith
  have h3 : 1 / (1 + K / m) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact h2
  linarith

/-- Any positive kick makes a cold (w = 0) gas warm: w = β²/3 > 0. -/
theorem kicked_not_cold (K m : ℝ) (hm : 0 < m) (hK : 0 < K) : beta2 K m / 3 ≠ 0 := by
  have := beta2_pos K m hm hK; positivity

end
end JVGPhysicsProver.Core.Lemmas
