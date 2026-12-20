import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import SMLib.GaugeKinetic
import Mathlib.Tactic

namespace SMLib

open _root_.Fermion
open Fermion.Dirac
open Complex
open Matrix
open minkowskiMatrix

/-! ### The Dirac space -/

/-- Finite-dimensionality of the Dirac space, from the chiral basis. -/
noncomputable instance : Module.Finite ℂ Dirac := Module.Finite.of_basis chiralBasis

/-- Freeness of the Dirac space, from the chiral basis. -/
noncomputable instance : Module.Free ℂ Dirac := Module.Free.of_basis chiralBasis

/-- The Dirac space is 4-dimensional. -/
theorem dirac_finrank : Module.finrank ℂ Dirac = 4 := by
  rw [Module.finrank_eq_card_basis chiralBasis]
  simp

/-! ### Clifford algebra: trace identities -/

/-- Cyclicity of the trace for three endomorphisms. -/
theorem trace_mul_cycle3 (f g h : Module.End ℂ Dirac) :
    LinearMap.trace ℂ Dirac (f * g * h) = LinearMap.trace ℂ Dirac (h * f * g) := by
  calc LinearMap.trace ℂ Dirac (f * g * h)
      = LinearMap.trace ℂ Dirac ((f * g) * h) := rfl
    _ = LinearMap.trace ℂ Dirac (h * (f * g)) :=
      LinearMap.trace_mul_comm ℂ (f * g) h
    _ = LinearMap.trace ℂ Dirac (h * f * g) := by rw [mul_assoc]

/-- The Clifford anticommutator: `{γ^μ, γ^ν} = 2η^μν`. -/
theorem clifford_anticomm (μ ν : STIdx) :
    gamma μ * gamma ν + gamma ν * gamma μ
      = (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Module.End ℂ Dirac) :=
  gamma_anticomm μ ν

/-- Trace of a product of two gamma matrices: `Tr(γ^μ γ^ν) = 4 η^μν`. -/
theorem gamma_trace_mul (μ ν : STIdx) :
    LinearMap.trace ℂ Dirac (gamma μ * gamma ν)
      = 4 * (minkowskiMatrix μ ν : ℂ) := by
  have hfin : Module.finrank ℂ Dirac = 4 := dirac_finrank
  have hcomm : LinearMap.trace ℂ Dirac (gamma μ * gamma ν)
      = LinearMap.trace ℂ Dirac (gamma ν * gamma μ) :=
    LinearMap.trace_mul_comm ℂ (gamma μ) (gamma ν)
  have hanti := gamma_anticomm μ ν
  have htrace : LinearMap.trace ℂ Dirac
      (gamma μ * gamma ν + gamma ν * gamma μ)
      = (2 * (minkowskiMatrix μ ν : ℂ)) * 4 := by
    rw [hanti, map_smul, LinearMap.trace_one, hfin, smul_eq_mul]
    norm_num
  rw [map_add, hcomm] at htrace
  rw [hcomm]
  linear_combination htrace / 2

/-- Trace of a single gamma matrix vanishes. -/
theorem gamma_trace (μ : STIdx) :
    LinearMap.trace ℂ Dirac (gamma μ) = 0 := by
  have hcycle : LinearMap.trace ℂ Dirac (gamma5 * gamma μ * gamma5)
      = LinearMap.trace ℂ Dirac (gamma μ) := by
    calc LinearMap.trace ℂ Dirac (gamma5 * gamma μ * gamma5)
        = LinearMap.trace ℂ Dirac ((gamma5 * gamma μ) * gamma5) := rfl
      _ = LinearMap.trace ℂ Dirac (gamma5 * (gamma5 * gamma μ)) :=
        LinearMap.trace_mul_comm ℂ (gamma5 * gamma μ) gamma5
      _ = LinearMap.trace ℂ Dirac ((gamma5 * gamma5) * gamma μ) := by
        rw [mul_assoc]
      _ = LinearMap.trace ℂ Dirac (gamma μ) := by
        rw [gamma5_mul_self, one_mul]
  have hanti : gamma5 * gamma μ * gamma5 = -(gamma μ) := by
    rw [gamma5_mul_gamma, neg_mul, mul_assoc, gamma5_mul_self, mul_one]
  have hself : LinearMap.trace ℂ Dirac (gamma μ)
      = -LinearMap.trace ℂ Dirac (gamma μ) := by
    calc LinearMap.trace ℂ Dirac (gamma μ)
        = LinearMap.trace ℂ Dirac (gamma5 * gamma μ * gamma5) := hcycle.symm
      _ = LinearMap.trace ℂ Dirac (-(gamma μ)) := by rw [hanti]
      _ = -LinearMap.trace ℂ Dirac (gamma μ) := map_neg _ _
  linear_combination hself / 2

/-- Trace of the chirality matrix vanishes. -/
theorem gamma5_trace : LinearMap.trace ℂ Dirac gamma5 = 0 := by
  have hcycle : LinearMap.trace ℂ Dirac (gamma (Sum.inl 0) * gamma5 * gamma (Sum.inl 0))
      = LinearMap.trace ℂ Dirac gamma5 := by
    calc LinearMap.trace ℂ Dirac (gamma (Sum.inl 0) * gamma5 * gamma (Sum.inl 0))
        = LinearMap.trace ℂ Dirac ((gamma (Sum.inl 0) * gamma5) * gamma (Sum.inl 0)) := rfl
      _ = LinearMap.trace ℂ Dirac (gamma (Sum.inl 0) * (gamma (Sum.inl 0) * gamma5)) :=
        LinearMap.trace_mul_comm ℂ (gamma (Sum.inl 0) * gamma5) (gamma (Sum.inl 0))
      _ = LinearMap.trace ℂ Dirac ((gamma (Sum.inl 0) * gamma (Sum.inl 0)) * gamma5) := by
        rw [mul_assoc]
      _ = LinearMap.trace ℂ Dirac gamma5 := by
        rw [gamma_inl_zero_mul_self, one_mul]
  have hanti : gamma (Sum.inl 0) * gamma5 * gamma (Sum.inl 0) = -gamma5 := by
    have h0 : gamma (Sum.inl 0) * gamma5 = -(gamma5 * gamma (Sum.inl 0)) :=
      ((neg_eq_iff_eq_neg).mpr (gamma5_mul_gamma (Sum.inl 0))).symm
    rw [h0, neg_mul, mul_assoc, gamma_inl_zero_mul_self, mul_one]
  have hself : LinearMap.trace ℂ Dirac gamma5
      = -LinearMap.trace ℂ Dirac gamma5 := by
    calc LinearMap.trace ℂ Dirac gamma5
        = LinearMap.trace ℂ Dirac (gamma (Sum.inl 0) * gamma5 * gamma (Sum.inl 0)) :=
          hcycle.symm
      _ = LinearMap.trace ℂ Dirac (-gamma5) := by rw [hanti]
      _ = -LinearMap.trace ℂ Dirac gamma5 := map_neg _ _
  linear_combination hself / 2

/-! ### The Dirac adjoint -/

/-- The standard Hermitian inner product on `Dirac`, from the chiral basis
    (which is orthonormal for it). Linear in the second argument. -/
noncomputable def diracInner (ψ φ : Dirac) : ℂ :=
  ∑ i, starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ i

/-- The inner product is additive in the second argument. -/
theorem diracInner_add_right (ψ φ₁ φ₂ : Dirac) :
    diracInner ψ (φ₁ + φ₂) = diracInner ψ φ₁ + diracInner ψ φ₂ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr (φ₁ + φ₂) i
        = starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ₁ i
        + starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ₂ i := by
    intro i
    have happ : (chiralBasis.repr φ₁ + chiralBasis.repr φ₂) i
        = chiralBasis.repr φ₁ i + chiralBasis.repr φ₂ i := rfl
    rw [map_add, happ, mul_add]
  simp only [diracInner]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]

/-- The inner product is linear in the second argument. -/
theorem diracInner_smul_right (ψ φ : Dirac) (c : ℂ) :
    diracInner ψ (c • φ) = c * diracInner ψ φ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr (c • φ) i
        = c * (starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ i) := by
    intro i
    have happ : (c • chiralBasis.repr φ) i = c • (chiralBasis.repr φ i) := rfl
    rw [map_smul, happ, smul_eq_mul]
    ring
  simp only [diracInner]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.mul_sum]

/-- The inner product is conjugate-linear in the first argument. -/
theorem diracInner_smul_left (ψ φ : Dirac) (c : ℂ) :
    diracInner (c • ψ) φ = starRingEnd ℂ c * diracInner ψ φ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (chiralBasis.repr (c • ψ) i) * chiralBasis.repr φ i
        = starRingEnd ℂ c * (starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ i) := by
    intro i
    have happ : (c • chiralBasis.repr ψ) i = c • (chiralBasis.repr ψ i) := rfl
    rw [map_smul, happ, smul_eq_mul, map_mul]
    ring
  simp only [diracInner]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.mul_sum]

/-- The inner product is conjugate-symmetric. -/
theorem diracInner_conj_symm (ψ φ : Dirac) :
    starRingEnd ℂ (diracInner ψ φ) = diracInner φ ψ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (starRingEnd ℂ (chiralBasis.repr ψ i) * chiralBasis.repr φ i)
        = starRingEnd ℂ (chiralBasis.repr φ i) * chiralBasis.repr ψ i := by
    intro i
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  simp only [diracInner, map_sum]
  rw [Finset.sum_congr rfl (fun i _ => h i)]

/-- The Dirac adjoint `ψ̄`, as a linear functional: `ψ̄ φ = ⟪ψ, γ⁰ φ⟫`. -/
noncomputable def diracAdjoint (ψ : Dirac) : Dirac →ₗ[ℂ] ℂ where
  toFun φ := diracInner ψ (gamma (Sum.inl 0) φ)
  map_add' φ₁ φ₂ := by
    show diracInner ψ (gamma (Sum.inl 0) (φ₁ + φ₂))
      = diracInner ψ (gamma (Sum.inl 0) φ₁) + diracInner ψ (gamma (Sum.inl 0) φ₂)
    rw [map_add, diracInner_add_right]
  map_smul' c φ := by
    show diracInner ψ (gamma (Sum.inl 0) (c • φ))
      = c * diracInner ψ (gamma (Sum.inl 0) φ)
    rw [map_smul, diracInner_smul_right]

/-- Applying the Dirac adjoint. -/
theorem diracAdjoint_apply (ψ φ : Dirac) :
    diracAdjoint ψ φ = diracInner ψ (gamma (Sum.inl 0) φ) := rfl

/-! ### Representations and the covariant derivative -/

/-- A representation of a Lie algebra (given by structure constants) on a
    finite-dimensional complex vector space: matrices `T^a` satisfying
    the Lie bracket relation `[T^a, T^b] = i f^abc T^c`. -/
structure Representation {m : ℕ} (n : ℕ) (f : StructureConstants m) where
  T : Fin m → Matrix (Fin n) (Fin n) ℂ
  lie : ∀ a b, T a * T b - T b * T a
    = Complex.I • ∑ c, (f.f a b c : ℂ) • T c

/-- A fermion field configuration at a point: the spinor components
    (one Dirac spinor per internal index) and their derivatives `∂_μ ψ`. -/
structure FermionConfig (n : ℕ) where
  ψ : Fin n → Dirac
  dψ : Fin n → STIdx → Dirac

/-- The zero fermion configuration. -/
def FermionConfig.zero (n : ℕ) : FermionConfig n where
  ψ _ := 0
  dψ _ _ := 0

/-- The covariant derivative `D_μ ψ_i = ∂_μ ψ_i − i g A^a_μ T^a_{ij} ψ_j`. -/
noncomputable def covDeriv {m n : ℕ} (f : StructureConstants m) (rep : Representation n f)
    (g : ℝ) (gcfg : GaugeConfig m) (fcfg : FermionConfig n) :
    Fin n → STIdx → Dirac :=
  fun i μ => fcfg.dψ i μ
    - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j) • fcfg.ψ j

/-! ### The kinetic term -/

/-- The fermion kinetic term `i Σ_i ψ̄_i γ^μ (D_μ ψ)_i`, summed over the
    internal indices and spacetime indices. -/
noncomputable def fermionKineticTerm {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (fcfg : FermionConfig n) : ℂ :=
  Complex.I * ∑ i, ∑ μ, diracAdjoint (fcfg.ψ i)
    (gamma μ (covDeriv f rep g gcfg fcfg i μ))

/-- The free fermion kinetic term `i Σ ψ̄ γ^μ ∂_μ ψ` (no gauge field). -/
noncomputable def fermionFreeKineticTerm {n : ℕ} (fcfg : FermionConfig n) : ℂ :=
  Complex.I * ∑ i, ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))

/-- The gauge-interaction part `g Σ ψ̄ γ^μ A^a_μ T^a ψ`. -/
noncomputable def fermionInteractionTerm {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (fcfg : FermionConfig n) : ℂ :=
  (g : ℂ) * ∑ i, ∑ μ, ∑ a, ∑ j,
    (gcfg.A a μ : ℂ) * rep.T a i j * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))

/-- The kinetic term splits into the free part and the gauge interaction. -/
theorem fermionKineticTerm_split {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (fcfg : FermionConfig n) :
    fermionKineticTerm f rep g gcfg fcfg
      = fermionFreeKineticTerm fcfg + fermionInteractionTerm f rep g gcfg fcfg := by
  have hsummand : ∀ i : Fin n, ∀ μ : STIdx,
      diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))
        = diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j)) := by
    intro i μ
    show diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j) • fcfg.ψ j))
      = diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))
    rw [map_sub, map_sub]
    congr 1
    simp only [map_sum, map_smul, smul_eq_mul]
  have hB : Complex.I * (∑ i, ∑ μ, ∑ a, ∑ j,
        (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j)))
      = -((g : ℂ) * ∑ i, ∑ μ, ∑ a, ∑ j,
        (gcfg.A a μ : ℂ) * rep.T a i j * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro j _
    simp only [← mul_assoc, Complex.I_mul_I]
    ring
  have hsplit : (∑ i, ∑ μ, (diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))))
      = (∑ i, ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ)))
      - (∑ i, ∑ μ, ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
  unfold fermionKineticTerm fermionFreeKineticTerm fermionInteractionTerm
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => hsummand i μ))]
  rw [hsplit, mul_sub, hB, sub_neg_eq_add]

/-- The kinetic term of the zero configuration vanishes. -/
theorem fermionKineticTerm_zero {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m) :
    fermionKineticTerm f rep g gcfg (FermionConfig.zero n) = 0 := by
  unfold fermionKineticTerm covDeriv
  simp [FermionConfig.zero]

/-! ### Axiom audit -/

#print axioms dirac_finrank
#print axioms trace_mul_cycle3
#print axioms clifford_anticomm
#print axioms gamma_trace_mul
#print axioms gamma_trace
#print axioms gamma5_trace
#print axioms diracInner_add_right
#print axioms diracInner_smul_right
#print axioms diracInner_smul_left
#print axioms diracInner_conj_symm
#print axioms diracAdjoint_apply
#print axioms fermionKineticTerm_split
#print axioms fermionKineticTerm_zero

end SMLib
