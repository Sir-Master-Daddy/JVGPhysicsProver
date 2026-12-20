import JVGPhysicsProver.Theories.TraceCoupling

/-!
# Bound bodies couple through their total mass (Nov 30, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

`MatterCoupling` gives the trace for free quarks, gluons and photons at tree level. A proton
is not free quarks: most of its mass comes from gluon field energy, which reaches the trace
through the QCD trace anomaly. This file does not formalize the anomaly. It replaces it with
one named, standard assumption and shows what follows.

**Assumption (von Laue condition).** A stable body at rest has zero total internal stress:
Σᵢ ∫T^{ii} d³x = 0. This is the condition for a static, isolated system (von Laue 1911); it
is what makes a bound state's energy transform as a rest mass.

From it:
* the integrated trace of the body is −E, minus its total rest energy, whatever it is made of
  (`bodyTrace_vonLaue`): quark masses, gluon energy via the anomaly, binding energy;
* so however the nucleon mass splits between the anomaly and the quark mass terms, the
  coupling sees only the total (`split_irrelevant`);
* a dilute gas of such bodies at rest has trace −ρ with ρ its mass density, which is exactly
  the paper's cold matter (`gas_trace_eq_dust`, `gas_veff`);
* two gases with the same mass density but different composition give the same V_eff
  (`composition_independent`): at this level the coupling is universal, and any
  equivalence-principle signal comes from screening, not from composition.
-/

namespace JVGPhysicsProver.Theories.NucleonCoupling
open JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Theories.TraceCoupling
noncomputable section

/-- A body at rest, through its integrated stress tensor: rest energy E = ∫T^{00} and
    integrated diagonal stresses Sᵢ = ∫T^{ii}. -/
structure Body where
  E : ℝ
  S : Fin 3 → ℝ

/-- Integrated trace ∫T^μ_μ = −E + Σᵢ Sᵢ (signs −, +, +, +). -/
def bodyTrace (b : Body) : ℝ := -b.E + ∑ i, b.S i

/-- Von Laue condition: zero total internal stress. -/
def vonLaue (b : Body) : Prop := ∑ i, b.S i = 0

theorem bodyTrace_vonLaue (b : Body) (h : vonLaue b) : bodyTrace b = -b.E := by
  unfold bodyTrace; rw [h, add_zero]

/-- The rest energy is a sum of parts: a gluon (anomaly) part plus quark mass terms. If the
    body obeys von Laue, the trace is minus that sum, whatever the split. -/
theorem split_irrelevant {k : ℕ} (b : Body) (h : vonLaue b) (anomaly : ℝ) (sigma : Fin k → ℝ)
    (hsplit : b.E = anomaly + ∑ q, sigma q) :
    bodyTrace b = -(anomaly + ∑ q, sigma q) := by
  rw [bodyTrace_vonLaue b h, hsplit]

/-- A dilute gas of identical bodies at rest, n per unit volume: trace density n · ∫T. -/
def gasTrace (n : ℝ) (b : Body) : ℝ := n * bodyTrace b

/-- With von Laue, the gas is cold matter of density ρ = n E. -/
theorem gas_trace_eq_dust (n : ℝ) (b : Body) (h : vonLaue b) :
    gasTrace n b = fluidTrace (n * b.E) 0 := by
  rw [gasTrace, bodyTrace_vonLaue b h, dust_trace]; ring

/-- The gas gives the paper's V_eff with ρ = n E. -/
theorem gas_veff (n μ M lam φ : ℝ) (b : Body) (h : vonLaue b) (hM : M ≠ 0) :
    traceVeff μ M lam (gasTrace n b) φ = Veff (n * b.E) μ M lam φ := by
  rw [gas_trace_eq_dust n b h, veff_from_trace _ _ _ _ _ hM]

/-- Same mass density, different bodies: same V_eff. -/
theorem composition_independent (n₁ n₂ μ M lam φ : ℝ) (b₁ b₂ : Body)
    (h₁ : vonLaue b₁) (h₂ : vonLaue b₂) (hM : M ≠ 0) (hρ : n₁ * b₁.E = n₂ * b₂.E) :
    traceVeff μ M lam (gasTrace n₁ b₁) φ = traceVeff μ M lam (gasTrace n₂ b₂) φ := by
  rw [gas_veff _ _ _ _ _ _ h₁ hM, gas_veff _ _ _ _ _ _ h₂ hM, hρ]

/-- Without von Laue the conclusion can fail: a body with net internal stress has a trace
    different from −E. -/
theorem vonLaue_needed : bodyTrace ⟨1, ![1, 0, 0]⟩ ≠ -1 := by
  simp [bodyTrace, Fin.sum_univ_three]

end
end JVGPhysicsProver.Theories.NucleonCoupling
