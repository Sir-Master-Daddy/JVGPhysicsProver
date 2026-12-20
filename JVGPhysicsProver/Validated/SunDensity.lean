import JVGPhysicsProver.Validated.SunCharge
import JVGPhysicsProver.Theories.BodyCertificates
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Sun-charge hypothesis μ²R² ≤ k²/10²⁵ holds on the whole map (Dec 10, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

`SunMap.M*.charge` (the Sun's true nonlinear charge at each map mass) assumed μ²R² ≤ k²/10²⁵.
Here it is derived from the physics instead of assumed.

* The symmetron's linear coefficient is μ²R²(A + 1) with A + 1 = ρ/ρ_c, and the n = 3 polytrope
  has ρ(r)/ρ̄ = K(1) θ(ξ₁ r)³ (`Polytrope.K` with k² = 1 is ξ₁/(3(−θ'(ξ₁)))). The solver's
  coefficient is K(k²) θ³ = k² ρ/ρ̄. Matching the two at one interior point gives
  μ²R² = k² ρ_c/ρ̄ exactly (`mu2_eq`).
* On the map ρ_c ≤ 1000 ρ_crit,0 ≤ 1.879 × 10⁻²⁶ g cm⁻³ (`BodyCertificates.rhoCritMax`, h ≤ 1)
  and ρ̄⊙ ≥ 1.40 g cm⁻³ [LIT], so ρ_c/ρ̄ < 1.35 × 10⁻²⁶ and μ²R² ≤ k²/10²⁵ with a factor 7.4
  to spare (`mu2_le`, `margin`).

Rule for the density bound: ρ̄⊙ = M⊙/(4/3 π R⊙³) with M⊙ = 1.9884 × 10³³ g (PDG 2026) and the
IAU 2015 nominal R⊙ = 6.957 × 10¹⁰ cm gives 1.4098; rounded DOWN to two digits (1.40), since a
smaller ρ̄ only weakens the bound.
-/

namespace JVGPhysicsProver.Validated.SunDensity
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.SunCharge JVGPhysicsProver.Theories
open Set

/-- [LIT] Lower bound on the Sun's mean density, g cm⁻³ (rule in the header). -/
noncomputable def rhoSunMin : ℝ := 1.40

/-- The rule's arithmetic: 1.9884e33 / (4/3 · π · 6.957e10³) ≥ 1.40, using π < 3.1416. -/
theorem rhoSunMin_le : rhoSunMin ≤ 1.9884e33 / (4 / 3 * Real.pi * 6.957e10 ^ 3) := by
  have hπ := Real.pi_lt_d4
  have hp := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  unfold rhoSunMin
  nlinarith

/-- The density ratio K(1) = ξ₁/(3(−θ'(ξ₁))) is positive, and K(k²) = k² K(1). -/
theorem K_one_pos (S : Polytrope) : 0 < S.K 1 := S.K_pos (by norm_num)
theorem K_eq (S : Polytrope) (k2 : ℚ) : S.K k2 = (k2 : ℝ) * S.K 1 := by
  unfold Polytrope.K; push_cast; ring

/-- **μ²R² = k² ρ_c/ρ̄.** If the solver's coefficient equals μ²R²(A + 1) and A + 1 = ρ/ρ_c with the
polytrope density ρ = ρ̄ K(1) θ³, the two agree only for this μ². -/
theorem mu2_eq (S : Polytrope) {k2 : ℚ} {μ2 ρc ρbar : ℝ} (hρc : 0 < ρc) {A : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, μ2 * (A r + 1) = S.K k2 * S.θ (S.x1 * r) ^ 3)
    (hρ : ∀ r ∈ Ioo (0 : ℝ) 1, A r + 1 = ρbar * S.K 1 * S.θ (S.x1 * r) ^ 3 / ρc) :
    μ2 * ρbar = k2 * ρc := by
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hx, -, -⟩ := S.cert
  have hx0 : (0 : ℝ) < S.x1 := SunField.lo_pos.trans hx.1
  have hθ : 0 < S.θ (S.x1 * (1 / 2)) := S.hpos _ ⟨by positivity, by linarith⟩
  set c := S.K 1 * S.θ (S.x1 * (1 / 2)) ^ 3 with hcdef
  have hc : 0 < c := mul_pos (K_one_pos S) (pow_pos hθ 3)
  have h1 := hA _ hr
  rw [hρ _ hr, K_eq S k2] at h1
  have e1 : μ2 * (ρbar * S.K 1 * S.θ (S.x1 * (1 / 2)) ^ 3 / ρc) * ρc = (μ2 * ρbar) * c := by
    rw [hcdef]; field_simp
  have e2 : (k2 : ℝ) * S.K 1 * S.θ (S.x1 * (1 / 2)) ^ 3 * ρc = (k2 * ρc) * c := by
    rw [hcdef]; ring
  have h2 : (μ2 * ρbar) * c = (k2 * ρc) * c := by rw [← e1, ← e2, h1]
  exact mul_right_cancel₀ hc.ne' h2

/-- **The hypothesis of `SunMap.M*.charge` holds on the map**: ρ_c ≤ 1000 ρ_crit,0 and
ρ̄ ≥ `rhoSunMin` give μ²R² ≤ k²/10²⁵. -/
theorem mu2_le (S : Polytrope) {k2 : ℚ} (hk : 0 ≤ k2) {μ2 ρc ρbar : ℝ} (hρc : 0 < ρc)
    (hmap : ρc ≤ 1000 * BodyCertificates.rhoCritMax) (hbar : rhoSunMin ≤ ρbar) {A : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, μ2 * (A r + 1) = S.K k2 * S.θ (S.x1 * r) ^ 3)
    (hρ : ∀ r ∈ Ioo (0 : ℝ) 1, A r + 1 = ρbar * S.K 1 * S.θ (S.x1 * r) ^ 3 / ρc) :
    μ2 ≤ (k2 : ℝ) / 10 ^ 25 := by
  have h := mu2_eq S hρc hA hρ
  have hb : (0 : ℝ) < ρbar := lt_of_lt_of_le (by norm_num [rhoSunMin]) hbar
  have hk' : (0 : ℝ) ≤ k2 := by exact_mod_cast hk
  have hmap' : ρc ≤ ρbar / 10 ^ 25 := by
    unfold BodyCertificates.rhoCritMax at hmap; unfold rhoSunMin at hbar
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  rw [le_div_iff₀ (by norm_num)]
  have : μ2 * ρbar * 10 ^ 25 ≤ k2 * ρbar := by
    rw [h, mul_assoc]; apply mul_le_mul_of_nonneg_left _ hk'
    rw [le_div_iff₀ (by norm_num)] at hmap'; linarith
  nlinarith

/-- The bound has room: ρ_c/ρ̄ ≤ 1000 ρ_crit,max/1.40 < 10⁻²⁵/7.4. -/
theorem margin : 1000 * BodyCertificates.rhoCritMax / rhoSunMin * 7.4 < 1e-25 := by
  norm_num [BodyCertificates.rhoCritMax, rhoSunMin]

/-- Mutation check: the bound does NOT hold with a 7.5× margin. -/
theorem margin_tight : ¬ (1000 * BodyCertificates.rhoCritMax / rhoSunMin * 7.5 < 1e-25) := by
  norm_num [BodyCertificates.rhoCritMax, rhoSunMin]

end JVGPhysicsProver.Validated.SunDensity
