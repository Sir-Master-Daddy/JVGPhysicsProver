import JVGPhysicsProver.Theories.Comparison
import JVGPhysicsProver.Theories.BodyCharges
import JVGPhysicsProver.Theories.CosmoChecks

/-!
# Earth and Moon: the map's linear charges certified against the nonlinear field (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map models the Earth and the Moon as uniform spheres and uses the linearized charge
Q(κ) = `Screening.screenCharge` (`BodyCharges` proves the declared numbers match it to 10⁻¹¹).
`Comparison.linear_charge_exact` shows the true charge of the full nonlinear field satisfies
(1 − ρ_c/ρ)·Q(κ) ≤ C/C_u ≤ Q(κ). This file supplies the size of ρ_c/ρ and carries the
bound to the LLR coefficient.

* On the map ρ_c ≤ 1000 ρ_crit,0 ≤ 1000 × 1.879 × 10⁻²⁹ g cm⁻³ for any h ≤ 1, and the mean
  densities are ρ_⊕ = 5.513, ρ_☾ = 3.344 g cm⁻³ [lit], so ρ_c/ρ < 6 × 10⁻²⁷ for both bodies
  (`eps_moon`, `eps_earth`).
* Hence each true charge is the linear one to 6 parts in 10²⁷ (`charge_certified`), and the
  true Earth–Moon gap Q_☾ − Q_⊕ equals the declared one to 4 parts in 10⁹ (`llr_gap_certified`,
  dominated by the 10⁻¹¹ rounding of the declared values, not by the linearization).

Assumed, not proved: existence of the nonlinear solution, and the exterior model ψ_bg − C/r
(the same matching as `Screening.charge_from_matching`).
-/

namespace JVGPhysicsProver.Theories.BodyCertificates
open Set JVGPhysicsProver.Theories
noncomputable section

/-- [LIT] Critical density 1.8785 × 10⁻²⁹ h² g cm⁻³, bounded with h ≤ 1. -/
def rhoCritMax : ℝ := 1.879e-29
/-- [LIT] Mean densities, g cm⁻³. -/
def rhoEarth : ℝ := 5.513
def rhoMoon : ℝ := 3.344

/-- The largest ρ_c on the map, 1000 ρ_crit,0, over the Moon's mean density. -/
theorem eps_moon : 1000 * rhoCritMax / rhoMoon < 6e-27 := by norm_num [rhoCritMax, rhoMoon]
theorem eps_earth : 1000 * rhoCritMax / rhoEarth < 6e-27 := by norm_num [rhoCritMax, rhoEarth]

/-- `CosmoChecks.rhoCrit` (h = 0.70) is below the h ≤ 1 bound used here. -/
theorem rhoCrit_le : CosmoChecks.rhoCrit ≤ rhoCritMax := by
  norm_num [CosmoChecks.rhoCrit, rhoCritMax]

/-- From A + 1 = ρ/ρ_c with ρ_c/ρ ≤ ε: A/(A+1) = 1 − ρ_c/ρ ≥ 1 − ε. -/
theorem ratio_ge {A ε : ℝ} (hA : 0 < A + 1) (h : 1 / (A + 1) ≤ ε) : 1 - ε ≤ A / (A + 1) := by
  have : A / (A + 1) = 1 - 1 / (A + 1) := by field_simp; ring
  rw [this]; linarith

/-- **Certified body charge.** For a uniform body with ρ_c/ρ = 1/(A+1) ≤ ε, the true
nonlinear charge Qt = C/C_u satisfies (1 − ε)Q(κ) ≤ Qt ≤ Q(κ). -/
theorem charge_certified {μ2 A κ κ' ψbg C ε : ℝ} (hμ : 0 < μ2) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκ2 : κ ^ 2 = μ2 * (A + 1)) (hκ'2 : κ' ^ 2 = μ2 * A) (hε : 1 / (A + 1) ≤ ε)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hbg : 0 < ψbg)
    (hval : ψ 1 = ψbg - C) (hslope : P 1 = C) :
    (1 - ε) * Screening.screenCharge κ ≤ C / (ψbg * κ ^ 2 / 3) ∧
      C / (ψbg * κ ^ 2 / 3) ≤ Screening.screenCharge κ := by
  obtain ⟨hlo, hhi⟩ := Comparison.linear_charge_exact hμ hκ hκ' hκ2 hκ'2 hψc hPc hψd hPd heq
    hψp hP0 hψ1 hψd1 hbg hval hslope
  have hA1 : 0 < A + 1 := by
    have : 0 < κ ^ 2 := by positivity
    rw [hκ2] at this; exact pos_of_mul_pos_right this hμ.le
  have hQ := Screening.Q_pos κ hκ
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (ratio_ge hA1 hε) hQ.le) hlo, hhi⟩

/-- **LLR gap, certified.** Let the declared charges qe, qm be within 10⁻¹¹ of Q(κ_⊕), Q(κ_☾)
(as `BodyCharges` proves at every map mass), the declared gap be ≥ 0.0098, and the true
charges obey the sandwich with ε ≤ 6 × 10⁻²⁷. Then the true gap matches the declared one to
4 parts in 10⁹. -/
theorem llr_gap_certified {qe qm κE κM Te Tm ε : ℝ} (hE : 0 < κE) (hM : 0 < κM)
    (he : |qe - Screening.screenCharge κE| ≤ 1e-11) (hm : |qm - Screening.screenCharge κM| ≤ 1e-11)
    (hgap : 0.0098 ≤ qm - qe) (hε0 : 0 ≤ ε) (hε : ε ≤ 6e-27)
    (hTe : (1 - ε) * Screening.screenCharge κE ≤ Te ∧ Te ≤ Screening.screenCharge κE)
    (hTm : (1 - ε) * Screening.screenCharge κM ≤ Tm ∧ Tm ≤ Screening.screenCharge κM) :
    |(Tm - Te) - (qm - qe)| ≤ 4e-9 * (qm - qe) := by
  have hlin := BodyCharges.gap_rel qe qm _ _ he hm hgap
  have hQE1 := (Screening.Q_lt_one κE hE).le
  have hQM1 := (Screening.Q_lt_one κM hM).le
  have hQE0 := (Screening.Q_pos κE hE).le
  have hQM0 := (Screening.Q_pos κM hM).le
  have h1 : ε * Screening.screenCharge κE ≤ 6e-27 := by nlinarith
  have h2 : ε * Screening.screenCharge κM ≤ 6e-27 := by nlinarith
  rw [abs_le] at hlin ⊢
  obtain ⟨hTe1, hTe2⟩ := hTe
  obtain ⟨hTm1, hTm2⟩ := hTm
  constructor <;> nlinarith

end
end JVGPhysicsProver.Theories.BodyCertificates
