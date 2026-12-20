import JVGPhysicsProver.Models.ScreenedScalar
import Mathlib.Tactic

/-!
# From the trace coupling to the paper's V_eff (Nov 30, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The conformal coupling A(φ) = 1 + φ²/2M² enters the field equation through the trace T of
the matter stress tensor: V_eff = V − T (A − 1). `MatterCoupling` showed which particles
have a trace. This file shows what that means for a cosmic fluid, and so for the paper.

* A perfect fluid with energy density ρ and pressure p has T = −ρ + 3p (`fluid_trace`,
  computed from T^{μν} = diag(ρ, p, p, p) and η = diag(−1, 1, 1, 1)). Radiation (p = ρ/3)
  has T = 0 (`radiation_traceless`); cold matter (p = 0) has T = −ρ (`dust_trace`).
* With cold matter the trace coupling gives exactly the paper's
  V_eff = ½(ρ/M² − μ²)φ² + ¼λφ⁴ (`veff_from_trace`), and adding radiation changes nothing
  (`veff_radiation_free`).
* Any other species with 0 ≤ 3p ≤ ρ (a partly relativistic gas) adds between 0 and its full
  energy density (`species_contribution_bounds`). So the effective density is at least the
  cold-matter density (`matter_le_effective`), and the paper's "field off while the matter
  density exceeds ρ_c" is conservative: other species can only keep it off longer
  (`pinned_with_any_species`).
* After symmetry breaking, with ρ_m ∝ a⁻³ and radiation exactly traceless, the φ²
  coefficient is −μ² s(a) with s(a) = 1 − (a_SSB/a)³ (`mass_coeff_ssb`), the growth law the
  paper uses.

Not covered: the matter trace of nucleons comes mostly from the QCD trace anomaly; here a
cold nonrelativistic fluid is taken to have T = −ρ, the standard fluid result.
-/

namespace JVGPhysicsProver.Theories.TraceCoupling
open JVGPhysicsProver.Models.ScreenedScalar
noncomputable section

/-- Minkowski signs (−, +, +, +). -/
def eta : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- Perfect fluid at rest: T^{μν} = diag(ρ, p, p, p). -/
def fluidT (ρ p : ℝ) : Fin 4 → ℝ := ![ρ, p, p, p]

/-- The trace T^μ_μ = Σ η_μμ T^{μμ}. -/
def fluidTrace (ρ p : ℝ) : ℝ := ∑ μ, eta μ * fluidT ρ p μ

theorem fluid_trace (ρ p : ℝ) : fluidTrace ρ p = -ρ + 3 * p := by
  simp [fluidTrace, eta, fluidT, Fin.sum_univ_four]; ring

theorem radiation_traceless (ρ : ℝ) : fluidTrace ρ (ρ / 3) = 0 := by
  rw [fluid_trace]; ring

theorem dust_trace (ρ : ℝ) : fluidTrace ρ 0 = -ρ := by
  rw [fluid_trace]; ring

/-- The symmetron potential V = −½μ²φ² + ¼λφ⁴. -/
def V (μ lam φ : ℝ) : ℝ := -(1/2) * μ ^ 2 * φ ^ 2 + (1/4) * lam * φ ^ 4

/-- The coupling function A(φ) = 1 + φ²/2M². -/
def A (M φ : ℝ) : ℝ := 1 + φ ^ 2 / (2 * M ^ 2)

/-- Effective potential from the trace coupling: V − T (A − 1). -/
def traceVeff (μ M lam T φ : ℝ) : ℝ := V μ lam φ - T * (A M φ - 1)

/-- Cold matter of density ρ gives the paper's V_eff exactly. -/
theorem veff_from_trace (ρ μ M lam φ : ℝ) (hM : M ≠ 0) :
    traceVeff μ M lam (fluidTrace ρ 0) φ = Veff ρ μ M lam φ := by
  rw [dust_trace]; unfold traceVeff V A Veff; field_simp; ring

/-- Adding radiation of any density leaves V_eff unchanged. -/
theorem veff_radiation_free (ρm ρr μ M lam φ : ℝ) (hM : M ≠ 0) :
    traceVeff μ M lam (fluidTrace ρm 0 + fluidTrace ρr (ρr / 3)) φ = Veff ρm μ M lam φ := by
  rw [radiation_traceless, add_zero, veff_from_trace ρm μ M lam φ hM]

/-- A species with 0 ≤ 3p ≤ ρ contributes −T = ρ − 3p, between 0 and ρ. -/
theorem species_contribution_bounds (ρ p : ℝ) (hp : 0 ≤ p) (hpr : 3 * p ≤ ρ) :
    0 ≤ -fluidTrace ρ p ∧ -fluidTrace ρ p ≤ ρ := by
  rw [fluid_trace]; constructor <;> linarith

/-- Effective density: cold matter ρm plus k further species (ρ_i, p_i). -/
def rhoEff {k : ℕ} (ρm : ℝ) (ρ p : Fin k → ℝ) : ℝ :=
  -(fluidTrace ρm 0 + ∑ i, fluidTrace (ρ i) (p i))

/-- The effective density lies between the cold-matter density and the total density. -/
theorem matter_le_effective {k : ℕ} (ρm : ℝ) (ρ p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpr : ∀ i, 3 * p i ≤ ρ i) :
    ρm ≤ rhoEff ρm ρ p ∧ rhoEff ρm ρ p ≤ ρm + ∑ i, ρ i := by
  unfold rhoEff
  rw [dust_trace, neg_add, neg_neg, ← Finset.sum_neg_distrib]
  constructor
  · have : 0 ≤ ∑ i, -fluidTrace (ρ i) (p i) :=
      Finset.sum_nonneg (fun i _ => (species_contribution_bounds _ _ (hp i) (hpr i)).1)
    linarith
  · have : ∑ i, -fluidTrace (ρ i) (p i) ≤ ∑ i, ρ i :=
      Finset.sum_le_sum (fun i _ => (species_contribution_bounds _ _ (hp i) (hpr i)).2)
    linarith

/-- If cold matter alone is above ρ_c = μ²M², the φ² coefficient stays non-negative (field
    pinned at zero) whatever radiation or partly relativistic species are added. -/
theorem pinned_with_any_species {k : ℕ} (μ M ρm : ℝ) (ρ p : Fin k → ℝ) (hM : M ≠ 0)
    (hm : rhoC μ M ≤ ρm) (hp : ∀ i, 0 ≤ p i) (hpr : ∀ i, 3 * p i ≤ ρ i) :
    0 ≤ rhoEff ρm ρ p / M ^ 2 - μ ^ 2 := by
  have hM2 : 0 < M ^ 2 := by positivity
  have h1 := (matter_le_effective ρm ρ p hp hpr).1
  unfold rhoC at hm
  rw [sub_nonneg, le_div_iff₀ hM2]
  linarith

/-- After symmetry breaking, ρ_m = ρ_c (a_SSB/a)³ (radiation drops out of the trace): the φ²
    coefficient is −μ² s(a). -/
theorem mass_coeff_ssb (μ M aSSB a : ℝ) (hM : M ≠ 0) :
    rhoC μ M * (aSSB / a) ^ 3 / M ^ 2 - μ ^ 2 = -μ ^ 2 * ssbFactor aSSB a := by
  unfold rhoC ssbFactor; field_simp; ring

end
end JVGPhysicsProver.Theories.TraceCoupling
