import SMLib.AngularMomentum
import JVGPhysicsProver.Theories.PhotonHelicity

/-!
# The scalar sees mass, not light (Nov 29, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The symmetron couples to matter through the trace of the stress tensor, T = T^μ_μ
(conformal coupling, A(φ) = 1 + φ²/2M²). This file computes that trace for the fields of
the Standard Model at tree level, using SMLib's Dirac field (built on PhysLean) and the
Maxwell result of `PhotonHelicity`.

* Dirac fermions: on solutions of the Dirac equation the trace of SMLib's canonical
  energy–momentum tensor is m ψ̄ψ (`diracTrace_onshell`). It is linear in the mass and
  vanishes for a massless fermion (`dirac_massless_traceless`).
* Gauge fields: every component of a Yang–Mills field strength has a trace-free stress
  tensor in four dimensions, so the sum over gauge components is zero
  (`yangMills_traceless_4d`), for photons and gluons alike.

So at tree level the scalar couples to each particle in proportion to its mass and not at
all to massless gauge fields. Two limits, stated, not proved here: quantum corrections
(the trace anomaly) give gauge fields a small trace, which is where most of a nucleon's
mass comes from; and SMLib's tensor is the canonical one, which equals the symmetric
(Belinfante) tensor up to a term with zero divergence, as is standard.
-/

namespace JVGPhysicsProver.Theories.MatterCoupling
open SMLib minkowskiMatrix
open _root_.Fermion.Dirac (gamma)
noncomputable section

/-- The trace T^μ_μ = Σ_μ η_μμ T^{μμ} of SMLib's Dirac energy–momentum tensor. -/
def diracTrace {n : ℕ} (m : ℝ) (jet : FermionJet n) : ℂ :=
  ∑ μ, (minkowskiMatrix μ μ : ℂ) * diracEMT m jet μ μ

/-- Off shell: T = i Σ ψ̄ γ^μ ∂_μ ψ − 4 ℒ (four from the four spacetime directions). -/
theorem diracTrace_eq {n : ℕ} (m : ℝ) (jet : FermionJet n) :
    diracTrace m jet =
      Complex.I * ∑ i, ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ)) -
        4 * diracLagrangian m jet := by
  have hη : ∀ μ : STIdx, (minkowskiMatrix μ μ : ℂ) * (minkowskiMatrix μ μ : ℂ) = 1 := by
    intro μ; exact_mod_cast η_apply_mul_η_apply_diag μ
  have hterm : ∀ μ : STIdx, (minkowskiMatrix μ μ : ℂ) * diracEMT m jet μ μ =
      Complex.I * ∑ i, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ)) - diracLagrangian m jet := by
    intro μ
    unfold diracEMT
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.mul_sum]
    linear_combination
      (Complex.I * ∑ i, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ)) - diracLagrangian m jet) * hη μ
  unfold diracTrace
  rw [Finset.sum_congr rfl (fun μ _ => hterm μ), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp

/-- On solutions of the Dirac equation the trace is m ψ̄ψ. -/
theorem diracTrace_onshell {n : ℕ} (m : ℝ) (jet : FermionJet n)
    (hE : diracEquation m jet.toFermionConfig) :
    diracTrace m jet = (m : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.ψ i) := by
  rw [diracTrace_eq, diracLagrangian_eq_zero m jet hE]
  have hstep : ∀ i, ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ)) =
      (-Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (jet.ψ i) := by
    intro i
    rw [← map_sum, hE i, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]
  linear_combination (-(m : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.ψ i)) * Complex.I_mul_I

/-- A massless fermion on shell has zero trace: the scalar does not couple to it at tree
    level. -/
theorem dirac_massless_traceless {n : ℕ} (jet : FermionJet n)
    (hE : diracEquation 0 jet.toFermionConfig) : diracTrace 0 jet = 0 := by
  rw [diracTrace_onshell 0 jet hE]; simp

/-- The trace scales with the mass: two solutions with the same ψ̄ψ and masses m₁, m₂ have
    traces in the ratio m₁ : m₂. -/
theorem diracTrace_linear_in_mass {n : ℕ} (m₁ m₂ : ℝ) (j₁ j₂ : FermionJet n)
    (h₁ : diracEquation m₁ j₁.toFermionConfig) (h₂ : diracEquation m₂ j₂.toFermionConfig)
    (hs : ∑ i, diracAdjoint (j₁.ψ i) (j₁.ψ i) = ∑ i, diracAdjoint (j₂.ψ i) (j₂.ψ i)) :
    (m₂ : ℂ) * diracTrace m₁ j₁ = (m₁ : ℂ) * diracTrace m₂ j₂ := by
  rw [diracTrace_onshell m₁ j₁ h₁, diracTrace_onshell m₂ j₂ h₂, hs]; ring

/-- Yang–Mills: summing the Maxwell trace over gauge components a = 1..k gives
    (1 − n/4) Σ_a F^a_{ab}F^{a,ab}, zero in four dimensions (photons, gluons, W, Z field
    strengths at tree level). -/
theorem yangMills_traceless_4d {k : ℕ} (g : Fin 4 → ℝ) (F : Fin k → Fin 4 → Fin 4 → ℝ)
    (hg : ∀ i, g i ^ 2 = 1) :
    ∑ a, PhotonHelicity.maxwellTrace g (F a) = 0 := by
  simp [PhotonHelicity.maxwell_traceless_4d g _ hg]

/-! ## A massive fermion at rest really couples

On-shell results are only useful if a solution with ψ̄ψ ≠ 0 exists. Here is one: a spinor
fixed by γ⁰ with ∂₀ψ = −i m ψ. Its trace is m ψ̄ψ ≠ 0 for every m ≠ 0. -/


/-- Rest-frame spinor: b + γ⁰b with b the first chiral basis vector, so γ⁰ψ = ψ. -/
def restSpinor : Fermion.Dirac := Fermion.Dirac.chiralBasis 0 + gamma (Sum.inl 0) (Fermion.Dirac.chiralBasis 0)

theorem gamma0_restSpinor : gamma (Sum.inl 0) restSpinor = restSpinor := by
  unfold restSpinor
  rw [map_add, ← Module.End.mul_apply, Fermion.Dirac.gamma_inl_zero_mul_self, Module.End.one_apply, add_comm]

theorem restSpinor_repr0 : Fermion.Dirac.chiralBasis.repr restSpinor 0 = 1 := by
  unfold restSpinor
  rw [map_add, Finsupp.add_apply,
    show (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) from rfl, chiralBasis_repr_gamma0_castAdd]
  simp [Module.Basis.repr_self]

theorem restSpinor_inner_ne : diracInner restSpinor restSpinor ≠ 0 := by
  unfold diracInner
  have h : ∀ i, starRingEnd ℂ (Fermion.Dirac.chiralBasis.repr restSpinor i) * Fermion.Dirac.chiralBasis.repr restSpinor i
      = ((Complex.normSq (Fermion.Dirac.chiralBasis.repr restSpinor i) : ℝ) : ℂ) := fun i =>
    (Complex.normSq_eq_conj_mul_self).symm
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  have h0 : (1 : ℝ) ≤ ∑ i, Complex.normSq (Fermion.Dirac.chiralBasis.repr restSpinor i) := by
    have := Finset.single_le_sum (f := fun i => Complex.normSq (Fermion.Dirac.chiralBasis.repr restSpinor i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    simpa [restSpinor_repr0] using this
  linarith

/-- A massive fermion at rest: one spinor, ∂₀ψ = −i m ψ, other derivatives zero. -/
def restJet (m : ℝ) : FermionJet 1 where
  ψ := fun _ => restSpinor
  dψ := fun _ μ => if μ = Sum.inl 0 then (-Complex.I * (m : ℂ)) • restSpinor else 0
  hessψ := fun _ _ _ => 0

theorem restJet_dirac (m : ℝ) : diracEquation m (restJet m).toFermionConfig := by
  intro i
  simp [restJet, Fintype.sum_sum_type, gamma0_restSpinor]

theorem restJet_trace_ne (m : ℝ) (hm : m ≠ 0) : diracTrace m (restJet m) ≠ 0 := by
  rw [diracTrace_onshell m _ (restJet_dirac m)]
  simp only [restJet, Finset.univ_unique, Finset.sum_singleton, diracAdjoint_apply,
    gamma0_restSpinor]
  exact mul_ne_zero (by exact_mod_cast hm) restSpinor_inner_ne

end
end JVGPhysicsProver.Theories.MatterCoupling
