import SMLib.FermionKinetic
import SMLib.FermionContent
import SMLib.Lagrangian
import SMLib.LorentzInvariance
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Noether currents for the Standard Model Lagrangian

The spacetime-level consequences of the Lorentz invariance of the assembled
Lagrangian `lagrangianSM` (proved in `SMLib.LorentzInvariance` at a point)
and of its gauge symmetries.

## Scope and conventions

Everything here is at a single spacetime point, on the jet data stored in
the library's configurations (`FermionConfig`, `FullFermionSector`,
`HiggsConfig`): a field configuration carries the field value `ψ` and its
derivatives `∂_μ ψ` as data, and the divergence `∂_μ J^μ` is computed
directly from that data. This is the correct formalization of a conservation
law at the level of the library: the Euler–Lagrange equations are
statements about this jet data, and "on-shell" means the Dirac (or
Klein–Gordon) equation holds for that data.

No numerical result is claimed as a Lean theorem. Noether's theorem in its
full form (a symmetry of the action implies a conserved current, as a
statement about *all* field configurations) is not formalized: it would
require the calculus of variations on the space of fields, which is not in
the library. What is formalized is the computational core that Noether's
theorem is used for: for each symmetry, the explicit current, and the proof
that its divergence vanishes on-shell (resp. equals the expected mass term
for the axial current).

The classical axial Ward identity `∂_μ J_5^μ = 2 i m ψ̄ γ⁵ ψ` is proved
here; the axial *anomaly* (the `F ∧ F` term) is a quantum effect and is
explicitly out of scope.

The module also covers the full Standard Model fermion sectors (all three
gauge groups at once, with the colour, weak and hypercharge cancellations
proved separately), the scalar U(1) current of the Higgs doublet (via a
`ScalarJet` carrying the diagonal second derivatives), and the spacetime
action: the action is defined as the integral of `lagrangianSM` over a
region, and its integrand is proved Lorentz invariant pointwise.

## What resisted formalization

* The Lorentz (angular momentum) current `M^{μνρ}`: it needs the
  energy–momentum tensor `T^{μν}` (not in the library — it would require
  the metric variation of the Lagrangian), the infinitesimal Lorentz
  generators on spinors and on configurations (the library has only finite
  Lorentz transformations), and the orbital part `x^ν T^{μρ} − x^ρ T^{μν}`,
  which needs the field as a function of spacetime rather than jet data at
  a point.
* Invariance of the action integral under a Lorentz change of variables:
  the integrand is proved invariant, but the Jacobian-1 change of
  variables for the Lorentz action on spacetime is measure theory that is
  not in the library, so it is stated as the explicit gap, not faked.
* The axial anomaly: a quantum effect, out of scope by design.
-/

namespace SMLib

open _root_.Fermion
open Fermion.Dirac
open Matrix
open minkowskiMatrix

/-! ### The Dirac adjoint: algebra -/

/-- Coordinate expansion of an arbitrary Dirac endomorphism in the chiral
    basis. -/
theorem repr_end_apply (A : Module.End ℂ Dirac) (θ : Dirac) (i : Fin 4) :
    chiralBasis.repr (A θ) i
      = ∑ j, (LinearMap.toMatrix chiralBasis chiralBasis A) i j
          * chiralBasis.repr θ j := by
  have h := LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis A θ
  rw [← h]
  exact Matrix.mulVec_apply_eq_sum _ _ _

/-- The gamma matrices are self-adjoint for the Dirac adjoint:
    `ψ̄ γ^μ φ = (γ^μ ψ)̄ φ`. This is the algebraic heart of the
    conservation proofs: it is what lets the derivative move from one
    factor to the other. -/
theorem diracAdjoint_gamma (μ : STIdx) (χ ψ : Dirac) :
    diracAdjoint χ (gamma μ ψ) = diracAdjoint (gamma μ χ) ψ := by
  rw [diracAdjoint_apply, diracAdjoint_apply]
  simp only [diracInner, repr_end_apply]
  simp only [map_sum, map_mul]
  fin_cases μ <;>
    simp only [gamma_toMatrix, Fin.sum_univ_four] <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three] <;>
    ring_nf

/-- `γ⁵` is anti-self-adjoint for the Dirac adjoint:
    `ψ̄ γ⁵ φ = −(γ⁵ ψ)̄ φ`. -/
theorem diracAdjoint_gamma5 (χ ψ : Dirac) :
    diracAdjoint χ (gamma5 ψ) = -diracAdjoint (gamma5 χ) ψ := by
  rw [diracAdjoint_apply, diracAdjoint_apply]
  simp only [diracInner, repr_end_apply]
  simp only [map_sum, map_mul]
  simp only [gamma_toMatrix, gamma5_toMatrix, Fin.sum_univ_four]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.diagonal]
  ring_nf

/-- `γ^μ γ⁵ = −γ⁵ γ^μ` applied to a spinor. -/
theorem gamma_mul_gamma5_apply (μ : STIdx) (θ : Dirac) :
    gamma μ (gamma5 θ) = -gamma5 (gamma μ θ) := by
  have h := congrArg (fun f : Module.End ℂ Dirac => f θ) (gamma5_mul_gamma μ)
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- The Dirac inner product is additive in the first argument. -/
theorem diracInner_add_left (ψ₁ ψ₂ φ : Dirac) :
    diracInner (ψ₁ + ψ₂) φ = diracInner ψ₁ φ + diracInner ψ₂ φ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (chiralBasis.repr (ψ₁ + ψ₂) i) * chiralBasis.repr φ i
        = starRingEnd ℂ (chiralBasis.repr ψ₁ i) * chiralBasis.repr φ i
        + starRingEnd ℂ (chiralBasis.repr ψ₂ i) * chiralBasis.repr φ i := by
    intro i
    have happ : (chiralBasis.repr ψ₁ + chiralBasis.repr ψ₂) i
        = chiralBasis.repr ψ₁ i + chiralBasis.repr ψ₂ i := rfl
    simp only [map_add, happ, add_mul]
  simp only [diracInner]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]

/-- The Dirac inner product subtracts in the first argument. -/
theorem diracInner_sub_left (ψ₁ ψ₂ φ : Dirac) :
    diracInner (ψ₁ - ψ₂) φ = diracInner ψ₁ φ - diracInner ψ₂ φ := by
  have h : ∀ i : Fin 4,
      starRingEnd ℂ (chiralBasis.repr (ψ₁ - ψ₂) i) * chiralBasis.repr φ i
        = starRingEnd ℂ (chiralBasis.repr ψ₁ i) * chiralBasis.repr φ i
        - starRingEnd ℂ (chiralBasis.repr ψ₂ i) * chiralBasis.repr φ i := by
    intro i
    have happ : (chiralBasis.repr ψ₁ - chiralBasis.repr ψ₂) i
        = chiralBasis.repr ψ₁ i - chiralBasis.repr ψ₂ i := rfl
    simp only [map_sub, happ, sub_mul]
  simp only [diracInner]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]

/-- The Dirac adjoint is additive in the first argument. -/
theorem diracAdjoint_add_left (ψ₁ ψ₂ φ : Dirac) :
    diracAdjoint (ψ₁ + ψ₂) φ = diracAdjoint ψ₁ φ + diracAdjoint ψ₂ φ := by
  simp only [diracAdjoint_apply, diracInner_add_left]

/-- The Dirac adjoint subtracts in the first argument. -/
theorem diracAdjoint_sub_left (ψ₁ ψ₂ φ : Dirac) :
    diracAdjoint (ψ₁ - ψ₂) φ = diracAdjoint ψ₁ φ - diracAdjoint ψ₂ φ := by
  simp only [diracAdjoint_apply, diracInner_sub_left]

/-- The Dirac adjoint is conjugate-linear in the first argument. -/
theorem diracAdjoint_smul_left (ψ φ : Dirac) (c : ℂ) :
    diracAdjoint (c • ψ) φ = starRingEnd ℂ c * diracAdjoint ψ φ := by
  simp only [diracAdjoint_apply, diracInner_smul_left]

/-- The Dirac adjoint negates in the first argument. -/
theorem diracAdjoint_neg_left (ψ φ : Dirac) :
    diracAdjoint (-ψ) φ = -diracAdjoint ψ φ := by
  have h := diracAdjoint_smul_left ψ φ (-1 : ℂ)
  simp only [neg_one_smul, map_neg, map_one, neg_one_mul] at h
  exact h

/-- The Dirac adjoint of a finite sum, in the first argument. -/
theorem diracAdjoint_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ψ : ι → Dirac) (φ : Dirac) :
    diracAdjoint (∑ i ∈ s, ψ i) φ = ∑ i ∈ s, diracAdjoint (ψ i) φ := by
  induction s using Finset.induction with
  | empty => simp [diracAdjoint_apply, diracInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, diracAdjoint_add_left, Finset.sum_insert ha, ih]

/-! ### The free Dirac current -/

/-- The free Dirac equation at a point: `γ^μ ∂_μ ψ_i = −i m ψ_i` for each
    internal index. -/
def diracEquation {n : ℕ} (m : ℝ) (fcfg : FermionConfig n) : Prop :=
  ∀ i, ∑ μ, gamma μ (fcfg.dψ i μ) = (-Complex.I * (m : ℂ)) • fcfg.ψ i

/-- The adjoint Dirac equation at a point, as a single scalar identity:
    `∑_{μ,i} (∂_μ ψ_i)̄ γ^μ ψ_i = i m ∑_i ψ̄_i ψ_i`. -/
def diracAdjointEquation {n : ℕ} (m : ℝ) (fcfg : FermionConfig n) : Prop :=
  ∑ μ, ∑ i, diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
    = Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i)

/-- The adjoint Dirac equation follows from the Dirac equation. -/
theorem diracAdjointEquation_of_diracEquation {n : ℕ} (m : ℝ) (fcfg : FermionConfig n)
    (hE : diracEquation m fcfg) : diracAdjointEquation m fcfg := by
  have hstep : ∀ i : Fin n,
      ∑ μ, diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
        = Complex.I * (m : ℂ) * diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
    intro i
    have h1 : ∑ μ, diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
        = diracAdjoint (∑ μ, gamma μ (fcfg.dψ i μ)) (fcfg.ψ i) := by
      rw [diracAdjoint_sum_left]
      apply Finset.sum_congr rfl
      intro μ _
      exact diracAdjoint_gamma μ (fcfg.dψ i μ) (fcfg.ψ i)
    rw [h1, hE i, diracAdjoint_smul_left]
    have hconj : starRingEnd ℂ (-Complex.I * (m : ℂ)) = Complex.I * (m : ℂ) := by
      simp [map_neg, map_mul]
    rw [hconj]
  unfold diracAdjointEquation
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]

/-- The vector current `J^μ = ∑_i ψ̄_i γ^μ ψ_i` of a fermion configuration. -/
noncomputable def vectorCurrent {n : ℕ} (fcfg : FermionConfig n) (μ : STIdx) : ℂ :=
  ∑ i, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ i))

/-- The divergence `∂_μ J^μ` of the vector current, computed from the
    jet data (`∂_μ ψ` stored in the configuration). -/
noncomputable def vectorCurrentDiv {n : ℕ} (fcfg : FermionConfig n) : ℂ :=
  ∑ μ, ∑ i, (diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
    + diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ)))

/-- The vector current is conserved on-shell: `∂_μ J^μ = 0`. -/
theorem vectorCurrent_conserved {n : ℕ} (m : ℝ) (fcfg : FermionConfig n)
    (hE : diracEquation m fcfg) : vectorCurrentDiv fcfg = 0 := by
  have hA : ∑ μ, ∑ i, diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
      = Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i) :=
    diracAdjointEquation_of_diracEquation m fcfg hE
  have hsecond : ∑ μ, ∑ i, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
      = (-Complex.I * (m : ℂ)) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
    have hstep : ∀ i : Fin n,
        ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
          = (-Complex.I * (m : ℂ)) * diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
      intro i
      have h1 : ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
          = diracAdjoint (fcfg.ψ i) (∑ μ, gamma μ (fcfg.dψ i μ)) := by
        rw [map_sum]
      rw [h1, hE i, map_smul, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]
  show ∑ μ, ∑ i, (diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
      + diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))) = 0
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib, hA, hsecond]
  ring

/-! ### The axial current and its Ward identity -/

/-- The axial current `J_5^μ = ∑_i ψ̄_i γ^μ γ⁵ ψ_i`. -/
noncomputable def axialCurrent {n : ℕ} (fcfg : FermionConfig n) (μ : STIdx) : ℂ :=
  ∑ i, diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.ψ i)))

/-- The divergence `∂_μ J_5^μ`, from the jet data. -/
noncomputable def axialCurrentDiv {n : ℕ} (fcfg : FermionConfig n) : ℂ :=
  ∑ μ, ∑ i, (diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
    + diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.dψ i μ))))

/-- The axial Ward identity: `∂_μ J_5^μ = 2 i m ∑_i ψ̄_i γ⁵ ψ_i`
    (the classical axial Ward identity; the anomaly is a quantum effect
    and is not part of this statement). -/
theorem axialCurrent_div_eq {n : ℕ} (m : ℝ) (fcfg : FermionConfig n)
    (hE : diracEquation m fcfg) :
    axialCurrentDiv fcfg
      = 2 * Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i)) := by
  have hconj : starRingEnd ℂ (-Complex.I * (m : ℂ)) = Complex.I * (m : ℂ) := by
    simp [map_neg, map_mul]
  have hT2i : ∀ i : Fin n,
      ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.dψ i μ)))
        = Complex.I * (m : ℂ) * diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i)) := by
    intro i
    have h1 : ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.dψ i μ)))
        = -diracAdjoint (fcfg.ψ i) (gamma5 (∑ μ, gamma μ (fcfg.dψ i μ))) := by
      rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro μ _
      rw [gamma_mul_gamma5_apply, map_neg]
    rw [h1, hE i, map_smul, map_smul, smul_eq_mul]
    ring
  have hT1i : ∀ i : Fin n,
      ∑ μ, diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
        = Complex.I * (m : ℂ) * diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i)) := by
    intro i
    have h1 : ∀ μ, diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
        = diracAdjoint (gamma μ (gamma5 (fcfg.dψ i μ))) (fcfg.ψ i) := by
      intro μ
      rw [gamma_mul_gamma5_apply, map_neg, diracAdjoint_gamma5, neg_neg,
        diracAdjoint_gamma]
    have h2 : ∑ μ, diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
        = diracAdjoint (∑ μ, gamma μ (gamma5 (fcfg.dψ i μ))) (fcfg.ψ i) := by
      rw [diracAdjoint_sum_left]
      exact Finset.sum_congr rfl (fun μ _ => h1 μ)
    have h3 : ∑ μ, gamma μ (gamma5 (fcfg.dψ i μ))
        = -gamma5 (∑ μ, gamma μ (fcfg.dψ i μ)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro μ _
      exact gamma_mul_gamma5_apply μ (fcfg.dψ i μ)
    rw [h2, h3, hE i, map_smul, diracAdjoint_neg_left, diracAdjoint_smul_left,
      hconj]
    have h5 := diracAdjoint_gamma5 (fcfg.ψ i) (fcfg.ψ i)
    linear_combination (-(Complex.I * (m : ℂ))) * h5
  have hT1 : ∑ μ, ∑ i, diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
      = Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hT1i i), ← Finset.mul_sum]
  have hT2 : ∑ μ, ∑ i, diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.dψ i μ)))
      = Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hT2i i), ← Finset.mul_sum]
  show ∑ μ, ∑ i, (diracAdjoint (fcfg.dψ i μ) (gamma μ (gamma5 (fcfg.ψ i)))
      + diracAdjoint (fcfg.ψ i) (gamma μ (gamma5 (fcfg.dψ i μ))))
      = 2 * Complex.I * (m : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (gamma5 (fcfg.ψ i))
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib, hT1, hT2]
  ring

/-- The axial current is conserved for massless fermions. -/
theorem axialCurrent_conserved {n : ℕ} (fcfg : FermionConfig n)
    (hE : diracEquation 0 fcfg) : axialCurrentDiv fcfg = 0 := by
  rw [axialCurrent_div_eq 0 fcfg hE]
  simp

/-! ### The gauge-coupled current -/

/-- For a Hermitian matrix, the double sum with conjugated entries and
    swapped spinors equals the un-conjugated sum. This is the
    representation-theoretic fact that makes the gauge terms cancel. -/
theorem hermitian_sum_swap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : Tᴴ = T) (μ : STIdx) (ψ : Fin n → Dirac) :
    ∑ i, ∑ j, starRingEnd ℂ (T i j) * diracAdjoint (ψ j) (gamma μ (ψ i))
      = ∑ i, ∑ j, T i j * diracAdjoint (ψ i) (gamma μ (ψ j)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h : starRingEnd ℂ (T j i) = T i j := by
    have h2 : Tᴴ i j = T i j := by rw [hT]
    simpa [Matrix.conjTranspose_apply] using h2
  rw [h]

/-- The covariant divergence of the vector current. -/
noncomputable def vectorCurrentCovDiv {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (fcfg : FermionConfig n) : ℂ :=
  ∑ μ, ∑ i, (diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
    + diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ)))

/-- The gauge terms in the covariant divergence cancel when the
    representation is Hermitian: the covariant divergence equals the
    partial divergence. -/
theorem vectorCurrentCovDiv_eq {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (fcfg : FermionConfig n)
    (hermitian : ∀ a, (rep.T a)ᴴ = rep.T a) :
    vectorCurrentCovDiv f rep g gcfg fcfg = vectorCurrentDiv fcfg := by
  have hcov : ∀ i : Fin n, ∀ μ : STIdx,
      covDeriv f rep g gcfg fcfg i μ
        = fcfg.dψ i μ
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j) • fcfg.ψ j := by
    intro i μ
    rfl
  have hexpand1 : ∀ μ : STIdx, ∀ i : Fin n,
      diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
        = diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
        - ∑ a, ∑ j, starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i)) := by
    intro μ i
    rw [hcov, diracAdjoint_sub_left]
    simp only [diracAdjoint_sum_left]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro j _
    rw [diracAdjoint_smul_left]
  have hexpand2 : ∀ μ : STIdx, ∀ i : Fin n,
      diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))
        = diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ))
        - ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j)) := by
    intro μ i
    rw [hcov, map_sub, map_sub]
    simp only [map_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, map_smul, smul_eq_mul]
  have hcancel : ∀ μ : STIdx,
      (∑ i, ∑ a, ∑ j, starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i)))
        + (∑ i, ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) = 0 := by
    intro μ
    have hconj : ∀ a : Fin m, ∀ i j : Fin n,
        starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          = -(Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ))
            * starRingEnd ℂ (rep.T a i j) := by
      intro a i j
      simp [map_mul]
    have hG1 : (∑ i, ∑ a, ∑ j, starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i)))
        = ∑ a, (-(Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ)))
          * (∑ i, ∑ j, starRingEnd ℂ (rep.T a i j)
            * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i))) := by
      have hsum : ∀ i : Fin n, ∀ a : Fin m, ∀ j : Fin n,
          starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i))
          = (-(Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ)))
            * (starRingEnd ℂ (rep.T a i j)
              * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i))) := by
        intro i a j
        rw [hconj]
        ring
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun j _ => hsum i a j)))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      simp only [← Finset.mul_sum]
    have hG2 : (∑ i, ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
          * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j)))
        = ∑ a, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ))
          * (∑ i, ∑ j, rep.T a i j * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) := by
      have hsum : ∀ i : Fin n, ∀ a : Fin m, ∀ j : Fin n,
          (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
            * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))
          = (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ))
            * (rep.T a i j * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) := by
        intro i a j
        ring
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun j _ => hsum i a j)))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      simp only [← Finset.mul_sum]
    have hswap : ∀ a : Fin m,
        (-(Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ)))
          * (∑ i, ∑ j, starRingEnd ℂ (rep.T a i j)
            * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i)))
        = (-(Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ)))
          * (∑ i, ∑ j, rep.T a i j * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) := by
      intro a
      rw [hermitian_sum_swap (rep.T a) (hermitian a) μ fcfg.ψ]
    rw [hG1, hG2, Finset.sum_congr rfl (fun a _ => hswap a), ← Finset.sum_add_distrib]
    simp
  have hT : (∑ μ, ∑ i, ∑ a, ∑ j, starRingEnd ℂ (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
        * diracAdjoint (fcfg.ψ j) (gamma μ (fcfg.ψ i)))
      + (∑ μ, ∑ i, ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a μ : ℂ) * rep.T a i j)
        * diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.ψ j))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro μ _
    exact hcancel μ
  show ∑ μ, ∑ i, (diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
      + diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ)))
      = ∑ μ, ∑ i, (diracAdjoint (fcfg.dψ i μ) (gamma μ (fcfg.ψ i))
      + diracAdjoint (fcfg.ψ i) (gamma μ (fcfg.dψ i μ)))
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun i _ => by
    rw [hexpand1 μ i, hexpand2 μ i]))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination -hT

/-! ### The covariant Dirac equation and the gauge Ward identity -/

/-- The covariant Dirac equation at a point:
    `γ^μ (D_μ ψ)_i = −i m ψ_i`. -/
def covDiracEquation {m n : ℕ} (f : StructureConstants m) (rep : Representation n f)
    (g : ℝ) (gcfg : GaugeConfig m) (mf : ℝ) (fcfg : FermionConfig n) : Prop :=
  ∀ i, ∑ μ, gamma μ (covDeriv f rep g gcfg fcfg i μ)
    = (-Complex.I * (mf : ℂ)) • fcfg.ψ i

/-- The adjoint covariant Dirac equation at a point. -/
def covDiracAdjointEquation {m n : ℕ} (f : StructureConstants m) (rep : Representation n f)
    (g : ℝ) (gcfg : GaugeConfig m) (mf : ℝ) (fcfg : FermionConfig n) : Prop :=
  ∑ μ, ∑ i, diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
    = Complex.I * (mf : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i)

/-- The adjoint covariant Dirac equation follows from the covariant Dirac
    equation (same argument as the free case, with `D_μ ψ` in place of
    `∂_μ ψ`). -/
theorem covDiracAdjointEquation_of_covDiracEquation {m n : ℕ}
    (f : StructureConstants m) (rep : Representation n f)
    (g : ℝ) (gcfg : GaugeConfig m) (mf : ℝ) (fcfg : FermionConfig n)
    (hE : covDiracEquation f rep g gcfg mf fcfg) :
    covDiracAdjointEquation f rep g gcfg mf fcfg := by
  have hstep : ∀ i : Fin n,
      ∑ μ, diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
        = Complex.I * (mf : ℂ) * diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
    intro i
    have h1 : ∑ μ, diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
        = diracAdjoint (∑ μ, gamma μ (covDeriv f rep g gcfg fcfg i μ)) (fcfg.ψ i) := by
      rw [diracAdjoint_sum_left]
      apply Finset.sum_congr rfl
      intro μ _
      exact diracAdjoint_gamma μ (covDeriv f rep g gcfg fcfg i μ) (fcfg.ψ i)
    rw [h1, hE i, diracAdjoint_smul_left]
    have hconj : starRingEnd ℂ (-Complex.I * (mf : ℂ)) = Complex.I * (mf : ℂ) := by
      simp [map_neg, map_mul]
    rw [hconj]
  unfold covDiracAdjointEquation
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]

/-- The gauge Ward identity: the vector current coupled to a gauge field
    is conserved on-shell, when the representation is Hermitian (unitary).
    This is the Noether current of the gauge symmetry at the level of the
    fermion kinetic term. -/
theorem vectorCurrent_conserved_gauge {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m)
    (mf : ℝ) (fcfg : FermionConfig n)
    (hermitian : ∀ a, (rep.T a)ᴴ = rep.T a)
    (hE : covDiracEquation f rep g gcfg mf fcfg) :
    vectorCurrentDiv fcfg = 0 := by
  have hA : ∑ μ, ∑ i, diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
      = Complex.I * (mf : ℂ) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i) :=
    covDiracAdjointEquation_of_covDiracEquation f rep g gcfg mf fcfg hE
  have hsecond : ∑ μ, ∑ i, diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))
      = (-Complex.I * (mf : ℂ)) * ∑ i, diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
    have hstep : ∀ i : Fin n,
        ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))
          = (-Complex.I * (mf : ℂ)) * diracAdjoint (fcfg.ψ i) (fcfg.ψ i) := by
      intro i
      have h1 : ∑ μ, diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))
          = diracAdjoint (fcfg.ψ i) (∑ μ, gamma μ (covDeriv f rep g gcfg fcfg i μ)) := by
        rw [map_sum]
      rw [h1, hE i, map_smul, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]
  have hcov : vectorCurrentCovDiv f rep g gcfg fcfg = 0 := by
    show ∑ μ, ∑ i, (diracAdjoint (covDeriv f rep g gcfg fcfg i μ) (gamma μ (fcfg.ψ i))
        + diracAdjoint (fcfg.ψ i) (gamma μ (covDeriv f rep g gcfg fcfg i μ))) = 0
    rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_add_distrib),
      Finset.sum_add_distrib, hA, hsecond]
    ring
  rw [← vectorCurrentCovDiv_eq f rep g gcfg fcfg hermitian]
  exact hcov

/-! ### The full Standard Model fermion sectors

The vector current of a *full* fermion sector (all three gauge
interactions at once), its covariant divergence, and the gauge Ward
identity for the sector. The three gauge groups contribute three
separately cancelling pieces: colour, weak, and hypercharge. -/

/-- The vector current of a full fermion sector. -/
noncomputable def fullVectorCurrent (s : FullFermionSector) (μ : STIdx) : ℂ :=
  ∑ ij, diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))

/-- The divergence of the vector current of a full fermion sector. -/
noncomputable def fullVectorCurrentDiv (s : FullFermionSector) : ℂ :=
  ∑ μ, ∑ ij, (diracAdjoint (s.fcfg.dψ ij μ) (gamma μ (s.fcfg.ψ ij))
    + diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ)))

/-- The covariant divergence of the vector current of a full fermion sector. -/
noncomputable def fullVectorCurrentCovDiv (s : FullFermionSector) : ℂ :=
  ∑ μ, ∑ ij, (diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
    + diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ)))

/-- The colour gauge terms cancel for a full sector, per spacetime index. -/
theorem fullColorCancel (s : FullFermionSector) (μ : STIdx)
    (h3 : ∀ a, (s.rep3.T a)ᴴ = s.rep3.T a) :
    (∑ ij, ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij)))
      + (∑ ij, ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))) = 0 := by
  have hconj : ∀ a : Fin 8, ∀ i i' : Fin (colorDim s.field),
      starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a i i')
        = -(Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ))
          * starRingEnd ℂ (s.rep3.T a i i') := by
    intro a i i'
    simp [map_mul]
  have hG1 : (∑ ij, ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij)))
      = ∑ a, (-(Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ)))
        * (∑ j, ∑ i, ∑ i', starRingEnd ℂ (s.rep3.T a i i')
          * diracAdjoint (s.fcfg.ψ ⟨i', j⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩))) := by
    simp only [hconj]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
  have hG2 : (∑ ij, ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
      = ∑ a, (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ))
        * (∑ j, ∑ i, ∑ i', s.rep3.T a i i'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i', j⟩))) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
  have hswap : ∀ a : Fin 8, ∀ j : Fin (weakDim s.field),
      (∑ i, ∑ i', starRingEnd ℂ (s.rep3.T a i i')
          * diracAdjoint (s.fcfg.ψ ⟨i', j⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩)))
        = ∑ i, ∑ i', s.rep3.T a i i'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i', j⟩)) := by
    intro a j
    exact hermitian_sum_swap (s.rep3.T a) (h3 a) μ (fun i => s.fcfg.ψ ⟨i, j⟩)
  have hcombine : (∑ a, (-(Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ)))
        * (∑ j, ∑ i, ∑ i', starRingEnd ℂ (s.rep3.T a i i')
          * diracAdjoint (s.fcfg.ψ ⟨i', j⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩))))
      = ∑ a, (-(Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ)))
        * (∑ j, ∑ i, ∑ i', s.rep3.T a i i'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i', j⟩))) := by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact hswap a j
  rw [hG1, hG2, hcombine, ← Finset.sum_add_distrib]
  simp

/-- The weak gauge terms cancel for a full sector, per spacetime index. -/
theorem fullWeakCancel (s : FullFermionSector) (μ : STIdx)
    (h2 : ∀ a, (s.rep2.T a)ᴴ = s.rep2.T a) :
    (∑ ij, ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij)))
      + (∑ ij, ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))) = 0 := by
  have hconj : ∀ a : Fin 3, ∀ j j' : Fin (weakDim s.field),
      starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a j j')
        = -(Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ))
          * starRingEnd ℂ (s.rep2.T a j j') := by
    intro a j j'
    simp [map_mul]
  have hG1 : (∑ ij, ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij)))
      = ∑ a, (-(Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ)))
        * (∑ i, ∑ j, ∑ j', starRingEnd ℂ (s.rep2.T a j j')
          * diracAdjoint (s.fcfg.ψ ⟨i, j'⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩))) := by
    simp only [hconj]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
  have hG2 : (∑ ij, ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
      = ∑ a, (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ))
        * (∑ i, ∑ j, ∑ j', s.rep2.T a j j'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i, j'⟩))) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
  have hswap : ∀ a : Fin 3, ∀ i : Fin (colorDim s.field),
      (∑ j, ∑ j', starRingEnd ℂ (s.rep2.T a j j')
          * diracAdjoint (s.fcfg.ψ ⟨i, j'⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩)))
        = ∑ j, ∑ j', s.rep2.T a j j'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i, j'⟩)) := by
    intro a i
    exact hermitian_sum_swap (s.rep2.T a) (h2 a) μ (fun j => s.fcfg.ψ ⟨i, j⟩)
  have hcombine : (∑ a, (-(Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ)))
        * (∑ i, ∑ j, ∑ j', starRingEnd ℂ (s.rep2.T a j j')
          * diracAdjoint (s.fcfg.ψ ⟨i, j'⟩) (gamma μ (s.fcfg.ψ ⟨i, j⟩))))
      = ∑ a, (-(Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ)))
        * (∑ i, ∑ j, ∑ j', s.rep2.T a j j'
          * diracAdjoint (s.fcfg.ψ ⟨i, j⟩) (gamma μ (s.fcfg.ψ ⟨i, j'⟩))) := by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact hswap a i
  rw [hG1, hG2, hcombine, ← Finset.sum_add_distrib]
  simp

/-- The hypercharge gauge terms cancel for a full sector, per spacetime
    index. Hypercharge is a scalar (one generator), so the cancellation
    is just `conj(i g₁ Y B) = −i g₁ Y B`. -/
theorem fullHyperCancel (s : FullFermionSector) (μ : STIdx) :
    (∑ ij, starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)))
      + (∑ ij, (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))) = 0 := by
  have hconj : starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
      = -(Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ)) := by
    simp [map_mul]
  rw [Finset.sum_congr rfl (fun ij _ => by rw [hconj])]
  rw [← Finset.sum_add_distrib]
  simp

/-- The gauge terms in the covariant divergence of a full sector cancel:
    the covariant divergence equals the partial divergence. -/
theorem fullVectorCurrentCovDiv_eq (s : FullFermionSector)
    (h3 : ∀ a, (s.rep3.T a)ᴴ = s.rep3.T a)
    (h2 : ∀ a, (s.rep2.T a)ᴴ = s.rep2.T a) :
    fullVectorCurrentCovDiv s = fullVectorCurrentDiv s := by
  have hcov : ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∀ μ : STIdx,
      fullSectorCovDeriv s ij μ
        = s.fcfg.dψ ij μ
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i') • s.fcfg.ψ ⟨i', ij.2⟩
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j') • s.fcfg.ψ ⟨ij.1, j'⟩
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ)) • s.fcfg.ψ ij := by
    intro ij μ
    rfl
  have hexpand1 : ∀ μ : STIdx, ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
      diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
        = diracAdjoint (s.fcfg.dψ ij μ) (gamma μ (s.fcfg.ψ ij))
        - ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij))
        - ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij))
        - starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)) := by
    intro μ ij
    rw [hcov, diracAdjoint_sub_left, diracAdjoint_sub_left, diracAdjoint_sub_left]
    simp only [diracAdjoint_sum_left, diracAdjoint_smul_left]
  have hexpand2 : ∀ μ : STIdx, ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
      diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
        = diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ))
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)) := by
    intro μ ij
    rw [hcov]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hcancel : ∀ μ : STIdx,
      (∑ ij, ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
          * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij)))
        + (∑ ij, ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
        + (∑ ij, ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
          * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij)))
        + (∑ ij, ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
        + (∑ ij, starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)))
        + (∑ ij, (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))) = 0 := by
    intro μ
    have hc3 := fullColorCancel s μ h3
    have hc2 := fullWeakCancel s μ h2
    have hc1 := fullHyperCancel s μ
    linear_combination hc3 + hc2 + hc1
  have hT : (∑ μ, ∑ ij, ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij)))
      + (∑ μ, ∑ ij, ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
      + (∑ μ, ∑ ij, ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij)))
      + (∑ μ, ∑ ij, ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
      + (∑ μ, ∑ ij, starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)))
      + (∑ μ, ∑ ij, (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
        * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))) = 0 := by
    have hP : (∑ μ, ((∑ ij, ∑ a, ∑ i', starRingEnd ℂ (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ⟨i', ij.2⟩) (gamma μ (s.fcfg.ψ ij)))
          + (∑ ij, ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
          + (∑ ij, ∑ a, ∑ j', starRingEnd ℂ (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ⟨ij.1, j'⟩) (gamma μ (s.fcfg.ψ ij)))
          + (∑ ij, ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
          + (∑ ij, starRingEnd ℂ (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)))
          + (∑ ij, (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))))) = 0 := by
      apply Finset.sum_eq_zero
      intro μ _
      exact hcancel μ
    simp only [Finset.sum_add_distrib] at hP
    exact hP
  show ∑ μ, ∑ ij, (diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
      + diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ)))
      = ∑ μ, ∑ ij, (diracAdjoint (s.fcfg.dψ ij μ) (gamma μ (s.fcfg.ψ ij))
      + diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ)))
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ij _ => by
    rw [hexpand1 μ ij, hexpand2 μ ij]))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination -hT

/-- The covariant Dirac equation for a full fermion sector, with the
    Yukawa mass `m = y v / √2`. -/
def fullCovDiracEquation (s : FullFermionSector) (v : ℝ) : Prop :=
  ∀ ij, ∑ μ, gamma μ (fullSectorCovDeriv s ij μ)
    = (-Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ)) • s.fcfg.ψ ij

/-- The adjoint covariant Dirac equation for a full fermion sector. -/
def fullCovDiracAdjointEquation (s : FullFermionSector) (v : ℝ) : Prop :=
  ∑ μ, ∑ ij, diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
    = Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ)
      * ∑ ij, diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij)

/-- The adjoint covariant Dirac equation follows from the covariant Dirac
    equation for a full sector. -/
theorem fullCovDiracAdjointEquation_of (s : FullFermionSector) (v : ℝ)
    (hE : fullCovDiracEquation s v) : fullCovDiracAdjointEquation s v := by
  have hstep : ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
      ∑ μ, diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
        = Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ)
          * diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij) := by
    intro ij
    have h1 : ∑ μ, diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
        = diracAdjoint (∑ μ, gamma μ (fullSectorCovDeriv s ij μ)) (s.fcfg.ψ ij) := by
      rw [diracAdjoint_sum_left]
      apply Finset.sum_congr rfl
      intro μ _
      exact diracAdjoint_gamma μ (fullSectorCovDeriv s ij μ) (s.fcfg.ψ ij)
    rw [h1, hE ij, diracAdjoint_smul_left]
    have hconj : starRingEnd ℂ (-Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ))
        = Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ) := by
      simp [map_neg, map_mul]
    rw [hconj]
  unfold fullCovDiracAdjointEquation
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun ij _ => hstep ij), ← Finset.mul_sum]

/-- The vector current of a full Standard Model fermion sector is
    conserved on-shell (the gauge Ward identity for that sector), when
    the colour and weak representations are Hermitian (unitary). -/
theorem fullVectorCurrent_conserved (s : FullFermionSector) (v : ℝ)
    (h3 : ∀ a, (s.rep3.T a)ᴴ = s.rep3.T a)
    (h2 : ∀ a, (s.rep2.T a)ᴴ = s.rep2.T a)
    (hE : fullCovDiracEquation s v) :
    fullVectorCurrentDiv s = 0 := by
  have hA : ∑ μ, ∑ ij, diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
      = Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ)
        * ∑ ij, diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij) :=
    fullCovDiracAdjointEquation_of s v hE
  have hsecond : ∑ μ, ∑ ij, diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
      = (-Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ))
        * ∑ ij, diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij) := by
    have hstep : ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
        ∑ μ, diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
          = (-Complex.I * ((yukawaMass s.yukawa v : ℝ) : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij) := by
      intro ij
      have h1 : ∑ μ, diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
          = diracAdjoint (s.fcfg.ψ ij) (∑ μ, gamma μ (fullSectorCovDeriv s ij μ)) := by
        rw [map_sum]
      rw [h1, hE ij, map_smul, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun ij _ => hstep ij), ← Finset.mul_sum]
  have hcov : fullVectorCurrentCovDiv s = 0 := by
    show ∑ μ, ∑ ij, (diracAdjoint (fullSectorCovDeriv s ij μ) (gamma μ (s.fcfg.ψ ij))
        + diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))) = 0
    rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_add_distrib),
      Finset.sum_add_distrib, hA, hsecond]
    ring
  rw [← fullVectorCurrentCovDiv_eq s h3 h2]
  exact hcov

/-! ### The scalar (Higgs) U(1) current

The Higgs doublet is a complex scalar, so its phase rotation gives a
U(1) Noether current, conserved on-shell by the Klein–Gordon equation.
`HiggsDoubletConfig` only stores first derivatives, so the current needs
its own jet type carrying the diagonal second derivatives `∂_μ² φ`. -/

/-- A complex scalar field jet at a point: the value, first derivatives,
    and diagonal second derivatives `∂_μ² φ`. The diagonal second
    derivatives are exactly what the divergence of the U(1) current
    needs (through the d'Alembertian `□ φ = ∑_μ η^{μμ} ∂_μ² φ`). -/
structure ScalarJet (n : ℕ) where
  φ : Fin n → ℂ
  dφ : STIdx → (Fin n → ℂ)
  ddφ : STIdx → (Fin n → ℂ)

/-- The Klein–Gordon equation at a point: `□ φ = −m² φ`. -/
def kleinGordonEquation {n : ℕ} (m : ℝ) (jet : ScalarJet n) : Prop :=
  ∀ i, ∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i = (-(m ^ 2 : ℂ)) * jet.φ i

/-- The U(1) Noether current `J^μ = i (φ† ∂^μ φ − (∂^μ φ)† φ)` of a
    complex scalar field (the phase-rotation symmetry). -/
noncomputable def scalarCurrent {n : ℕ} (jet : ScalarJet n) (μ : STIdx) : ℂ :=
  Complex.I * (minkowskiMatrix μ μ : ℂ)
    * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.dφ μ i
      - starRingEnd ℂ (jet.dφ μ i) * jet.φ i)

/-- The divergence `∂_μ J^μ`, computed from the jet data. -/
noncomputable def scalarCurrentDiv {n : ℕ} (jet : ScalarJet n) : ℂ :=
  ∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
    * ∑ i, (starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i
      + starRingEnd ℂ (jet.φ i) * jet.ddφ μ i
      - starRingEnd ℂ (jet.ddφ μ i) * jet.φ i
      - starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i)

/-- The U(1) current of a complex scalar field is conserved on-shell. -/
theorem scalarCurrent_conserved {n : ℕ} (m : ℝ) (jet : ScalarJet n)
    (hKG : kleinGordonEquation m jet) : scalarCurrentDiv jet = 0 := by
  have hstep : ∀ μ : STIdx,
      Complex.I * (minkowskiMatrix μ μ : ℂ)
        * ∑ i, (starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i
          + starRingEnd ℂ (jet.φ i) * jet.ddφ μ i
          - starRingEnd ℂ (jet.ddφ μ i) * jet.φ i
          - starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i)
      = Complex.I * (minkowskiMatrix μ μ : ℂ)
        * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i
          - starRingEnd ℂ (jet.ddφ μ i) * jet.φ i) := by
    intro μ
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfirst : ∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
        * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i)
      = Complex.I * ∑ i, starRingEnd ℂ (jet.φ i)
        * (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i) := by
    have hperi : ∀ i : Fin n,
        (∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
            * (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i))
          = Complex.I * (starRingEnd ℂ (jet.φ i)
            * ∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i) := by
      intro i
      have hμ : ∀ μ : STIdx,
          Complex.I * (minkowskiMatrix μ μ : ℂ) * (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i)
            = Complex.I * starRingEnd ℂ (jet.φ i) * ((minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i) := by
        intro μ
        ring
      rw [Finset.sum_congr rfl (fun μ _ => hμ μ), ← Finset.mul_sum, mul_assoc]
    have hpush : ∀ μ : STIdx,
        Complex.I * (minkowskiMatrix μ μ : ℂ)
          * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i)
        = ∑ i, Complex.I * (minkowskiMatrix μ μ : ℂ)
          * (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i) := by
      intro μ
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun μ _ => hpush μ), Finset.sum_comm,
      Finset.sum_congr rfl (fun i _ => hperi i), ← Finset.mul_sum]
  have hsecond : ∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
        * ∑ i, (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i)
      = Complex.I * ∑ i, starRingEnd ℂ (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i)
        * jet.φ i := by
    have hperi : ∀ i : Fin n,
        (∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
            * (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i))
          = Complex.I * (starRingEnd ℂ (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i)
            * jet.φ i) := by
      intro i
      have hconj_sum : starRingEnd ℂ (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i)
          = ∑ μ, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.ddφ μ i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro μ _
        rw [map_mul]
        congr 1
        simp
      rw [hconj_sum]
      have hμ : ∀ μ : STIdx,
          Complex.I * (minkowskiMatrix μ μ : ℂ) * (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i)
            = Complex.I * ((minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.ddφ μ i)) * jet.φ i := by
        intro μ
        ring
      rw [Finset.sum_congr rfl (fun μ _ => hμ μ), ← Finset.sum_mul, ← Finset.mul_sum,
        mul_assoc]
    have hpush : ∀ μ : STIdx,
        Complex.I * (minkowskiMatrix μ μ : ℂ)
          * ∑ i, (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i)
        = ∑ i, Complex.I * (minkowskiMatrix μ μ : ℂ)
          * (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i) := by
      intro μ
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun μ _ => hpush μ), Finset.sum_comm,
      Finset.sum_congr rfl (fun i _ => hperi i), ← Finset.mul_sum]
  have hconj_m : starRingEnd ℂ (-(m ^ 2 : ℂ)) = -(m ^ 2 : ℂ) := by simp
  have hsub : ∀ μ : STIdx,
      Complex.I * (minkowskiMatrix μ μ : ℂ)
        * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i
          - starRingEnd ℂ (jet.ddφ μ i) * jet.φ i)
      = Complex.I * (minkowskiMatrix μ μ : ℂ) * ∑ i, (starRingEnd ℂ (jet.φ i) * jet.ddφ μ i)
        - Complex.I * (minkowskiMatrix μ μ : ℂ) * ∑ i, (starRingEnd ℂ (jet.ddφ μ i) * jet.φ i) := by
    intro μ
    rw [Finset.sum_sub_distrib]
    ring
  show ∑ μ, Complex.I * (minkowskiMatrix μ μ : ℂ)
      * ∑ i, (starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i
        + starRingEnd ℂ (jet.φ i) * jet.ddφ μ i
        - starRingEnd ℂ (jet.ddφ μ i) * jet.φ i
        - starRingEnd ℂ (jet.dφ μ i) * jet.dφ μ i) = 0
  rw [Finset.sum_congr rfl (fun μ _ => hstep μ),
    Finset.sum_congr rfl (fun μ _ => hsub μ),
    Finset.sum_sub_distrib, hfirst, hsecond]
  have hS1 : (∑ i, starRingEnd ℂ (jet.φ i) * (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i))
      = ∑ i, starRingEnd ℂ (jet.φ i) * ((-(m ^ 2 : ℂ)) * jet.φ i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hKG i]
  have hS2 : (∑ i, starRingEnd ℂ (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.ddφ μ i) * jet.φ i)
      = ∑ i, starRingEnd ℂ ((-(m ^ 2 : ℂ)) * jet.φ i) * jet.φ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hKG i]
  rw [hS1, hS2]
  have hS : (∑ i, starRingEnd ℂ (jet.φ i) * ((-(m ^ 2 : ℂ)) * jet.φ i))
      = ∑ i, starRingEnd ℂ ((-(m ^ 2 : ℂ)) * jet.φ i) * jet.φ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hconj_m]
    ring
  rw [hS]
  ring

/-! ### The spacetime action

The action is the integral of the Lagrangian density over a region of
spacetime. Its integrand is Lorentz invariant pointwise (the theorem
below, a direct corollary of `lagrangianSM_lorentz_invariant`). The
remaining step — invariance of the *integral* under a Lorentz change of
variables, which needs the Jacobian of a Lorentz transformation to be 1 —
is NOT formalized here: it requires the measure-theoretic change of
variables for the Lorentz action on spacetime, which is not in the
library. So the action's invariance is set up and its integrand proved
invariant, and the change-of-variables step is stated as the explicit
gap rather than faked. -/

/-- A spacetime field configuration: an `SMConfig` at each spacetime point. -/
def SMField := (STIdx → ℝ) → SMConfig

/-- The action of a field configuration over a region `R`, as the integral
    of the Lagrangian density. -/
noncomputable def smAction (R : Set (STIdx → ℝ)) (F : SMField) : ℂ :=
  ∫ x in R, lagrangianSM (F x)

/-- The integrand of the action is Lorentz invariant pointwise: at each
    spacetime point, the Lagrangian density of the Lorentz-transformed
    configuration equals that of the original configuration. -/
theorem lagrangianSM_integrand_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1)
    (F : SMField) (x : STIdx → ℝ) :
    lagrangianSM (smConfigLorentz Λ S (F x)) = lagrangianSM (F x) :=
  lagrangianSM_lorentz_invariant Λ S h (F x)

/-! ### Axiom audit -/

#print axioms diracAdjoint_gamma
#print axioms diracAdjoint_gamma5
#print axioms vectorCurrent_conserved
#print axioms axialCurrent_div_eq
#print axioms axialCurrent_conserved
#print axioms vectorCurrentCovDiv_eq
#print axioms vectorCurrent_conserved_gauge
#print axioms fullVectorCurrentCovDiv_eq
#print axioms fullCovDiracAdjointEquation_of
#print axioms fullVectorCurrent_conserved
#print axioms scalarCurrent_conserved
#print axioms lagrangianSM_integrand_invariant

end SMLib
