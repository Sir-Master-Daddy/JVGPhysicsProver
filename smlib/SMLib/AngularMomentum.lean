import SMLib.Noether
import Mathlib.Tactic

/-!
# The Lorentz angular-momentum current

The spacetime-level consequences of Lorentz invariance, continued from
`SMLib/Noether.lean`: the canonical energy–momentum tensor `T^{μν}` and
the angular-momentum current `M^{μνρ} = x^ν T^{μρ} − x^ρ T^{μν}` plus,
for fermions, the spin current `S^{μνρ}`.

## Scope and conventions

As in `SMLib/Noether.lean`, everything is at a single spacetime point, on
jet data. The energy–momentum tensor is the *canonical* one,
`T^{μν} = (∂ℒ/∂(∂_μ φ)) ∂^ν φ − η^{μν} ℒ`, computed from jet data; it
does NOT need metric variation of the Lagrangian. Its divergence
`∂_μ T^{μν}` is defined by the product-rule expansion from the jet data,
and is proved to vanish on-shell.

Two new jet types carry the second derivatives that the divergence of
`T^{μν}` needs:

* `ScalarJet2`: a complex scalar jet with the full Hessian
  `∂_μ∂_ν φ` (the `ScalarJet` of `SMLib/Noether.lean` only stores the
  diagonal second derivatives, which suffice for the U(1) current but not
  for `T^{μν}`).
* `FermionJet`: a `FermionConfig` with the full Hessian `∂_μ∂_ν ψ`.

The symmetry of mixed partials (`∂_μ∂_ν = ∂_ν∂_μ`, Clairaut's theorem)
is not available at jet level, so it is taken as an explicit hypothesis
where needed. Likewise "on-shell" for a jet means the field equation
*and* its differentiated form hold for the jet data: the differentiated
Dirac equation is independent jet data, not a consequence of the Dirac
equation itself.

## Results

* Scalar sector: `T^{μν}` is symmetric (`scalarEMT_symm`) and conserved
  on-shell (`scalarEMT_conserved`); the orbital current `M^{μνρ}` is
  conserved on-shell (`scalarOrbital_conserved`).
* Free Dirac sector: `T^{μν}` is conserved on-shell
  (`diracEMT_conserved`); the orbital current's divergence equals the
  antisymmetric part of `T` (`diracOrbitalDiv_eq`); the spin current
  `S^{μνρ}` built from `σ^{νρ} = (i/2)[γ^ν, γ^ρ]` has divergence
  `∂_μ S^{μνρ} = T^{ρν} − T^{νρ}` (`diracSpinDiv_eq`), so the total
  angular-momentum current `J = M + S` is conserved on-shell
  (`diracAngularMomentum_conserved`).

## What resisted formalization

* The gauge-coupled energy–momentum tensor (with `D_μ` and `F_{μν}`):
  only the free Dirac sector is covered here.
* The Belinfante–Rosenfeld symmetric tensor: the spin current is given
  in its canonical form; the improvement term is not constructed.
* Noether's theorem in full generality is not formalized (as in
  `SMLib/Noether.lean`): the currents are explicit and their divergences
  are proved to vanish on-shell.
-/

namespace SMLib

open _root_.Fermion
open Fermion.Dirac
open Matrix
open minkowskiMatrix

/-! ### Minkowski-matrix helpers -/

/-- The Minkowski matrix is symmetric. -/
theorem minkowskiMatrix_symm (μ ν : STIdx) :
    (minkowskiMatrix μ ν : ℂ) = (minkowskiMatrix ν μ : ℂ) := by
  have h : (minkowskiMatrix (d := 3)) μ ν = (minkowskiMatrix (d := 3)) ν μ := by
    have h2 := congrFun (congrFun (minkowskiMatrix.eq_transpose (d := 3)) ν) μ
    rwa [Matrix.transpose_apply] at h2
  rw [h]

/-- Contracting a function against a row of the Minkowski matrix picks out
    the diagonal entry: `∑_μ η^{μν} f μ = η^{νν} f ν`. This is the
    diagonality of `η` at the level of sums. -/
theorem eta_sum_smul {α : Type*} [AddCommGroup α] [Module ℂ α] (ν : STIdx)
    (f : STIdx → α) :
    ∑ μ, (minkowskiMatrix μ ν : ℂ) • f μ = (minkowskiMatrix ν ν : ℂ) • f ν := by
  apply Finset.sum_eq_single ν
  · intro μ _ hμν
    have hz : (minkowskiMatrix μ ν : ℂ) = 0 := by
      have h : (minkowskiMatrix (d := 3)) μ ν = 0 := by
        rw [minkowskiMatrix.as_diagonal]
        exact Matrix.diagonal_apply_ne _ hμν
      rw [h]
      simp
    rw [hz, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ ν) h

/-! ### The scalar sector: energy–momentum tensor -/

/-- A complex scalar field jet at a point, with the full Hessian
    `∂_μ∂_ν φ`. The `ScalarJet` of `SMLib/Noether.lean` stores only the
    diagonal second derivatives; the divergence of `T^{μν}` needs the
    mixed ones too. -/
structure ScalarJet2 (n : ℕ) where
  φ : Fin n → ℂ
  dφ : STIdx → (Fin n → ℂ)
  hessφ : STIdx → STIdx → (Fin n → ℂ)

/-- The Klein–Gordon equation at a point for a `ScalarJet2`:
    `□ φ = −m² φ`. -/
def scalarJet2KG {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) : Prop :=
  ∀ i, ∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.hessφ μ μ i = (-(m ^ 2 : ℂ)) * jet.φ i

/-- The free complex-scalar Lagrangian
    `ℒ = ∑_μ η^{μμ} (∂_μ φ)† (∂_μ φ) − m² φ† φ`
    (the quadratic part of the Higgs Lagrangian at zero gauge field). -/
noncomputable def scalarLagrangian {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) : ℂ :=
  ∑ i, (∑ α, (minkowskiMatrix α α : ℂ) * starRingEnd ℂ (jet.dφ α i) * jet.dφ α i
    - (m : ℂ) ^ 2 * starRingEnd ℂ (jet.φ i) * jet.φ i)

/-- The derivative `∂_μ ℒ` of the scalar Lagrangian, from the jet data. -/
noncomputable def scalarLagrangianDerivAt {n : ℕ} (m : ℝ) (jet : ScalarJet2 n)
    (μ : STIdx) : ℂ :=
  ∑ i, (∑ α, (minkowskiMatrix α α : ℂ)
      * (starRingEnd ℂ (jet.hessφ μ α i) * jet.dφ α i
        + starRingEnd ℂ (jet.dφ α i) * jet.hessφ μ α i)
    - (m : ℂ) ^ 2 * (starRingEnd ℂ (jet.dφ μ i) * jet.φ i
      + starRingEnd ℂ (jet.φ i) * jet.dφ μ i))

/-- The canonical energy–momentum tensor of the free complex scalar,
    `T^{μν} = ∂^μ φ† ∂^ν φ + ∂^μ φ ∂^ν φ† − η^{μν} ℒ`. -/
noncomputable def scalarEMT {n : ℕ} (m : ℝ) (jet : ScalarJet2 n)
    (μ ν : STIdx) : ℂ :=
  ∑ i, ((minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
      * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i)
    + (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
      * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i)))
  - (minkowskiMatrix μ ν : ℂ) * scalarLagrangian m jet

/-- The scalar energy–momentum tensor is symmetric. -/
theorem scalarEMT_symm {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) (μ ν : STIdx) :
    scalarEMT m jet μ ν = scalarEMT m jet ν μ := by
  show (∑ i, ((minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i)
      + (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i))))
      - (minkowskiMatrix μ ν : ℂ) * scalarLagrangian m jet
    = (∑ i, ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i)
        * ((minkowskiMatrix μ μ : ℂ) * jet.dφ μ i)
      + (minkowskiMatrix ν ν : ℂ) * jet.dφ ν i
        * ((minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i))))
      - (minkowskiMatrix ν μ : ℂ) * scalarLagrangian m jet
  rw [minkowskiMatrix_symm μ ν]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The divergence `∂_μ T^{μν}` of the scalar energy–momentum tensor,
    defined by the product-rule expansion from the jet data. The
    `η^{μν} ℒ` term contributes `−∂^ν ℒ = −η^{νν} ∂_ν ℒ` by diagonality
    of `η` (see `eta_sum_smul`). -/
noncomputable def scalarEMTDiv {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) (ν : STIdx) : ℂ :=
  ∑ μ, ∑ i,
    ((minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.hessφ μ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i)
      + (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.hessφ μ ν i)
      + (minkowskiMatrix μ μ : ℂ) * jet.hessφ μ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i))
      + (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.hessφ μ ν i)))
  - (minkowskiMatrix ν ν : ℂ) * scalarLagrangianDerivAt m jet ν

/-- The second product-rule term, reindexed by Hessian symmetry: the
    mixed second derivatives collapse onto the `∂^ν ℒ` term. -/
theorem scalarEMTDiv_term2 {n : ℕ} (jet : ScalarJet2 n) (ν : STIdx)
    (hsymm : ∀ μ ν' i, jet.hessφ μ ν' i = jet.hessφ ν' μ i) :
    ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.hessφ μ ν i)
      = (minkowskiMatrix ν ν : ℂ) * ∑ i, ∑ α, (minkowskiMatrix α α : ℂ)
        * starRingEnd ℂ (jet.dφ α i) * jet.hessφ ν α i := by
  have hstep : ∀ μ : STIdx, ∀ i : Fin n,
      (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
          * ((minkowskiMatrix ν ν : ℂ) * jet.hessφ μ ν i)
        = (minkowskiMatrix ν ν : ℂ) * ((minkowskiMatrix μ μ : ℂ)
          * starRingEnd ℂ (jet.dφ μ i) * jet.hessφ ν μ i) := by
    intro μ i
    rw [hsymm μ ν i]
    ring
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun i _ => hstep μ i))]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The fourth product-rule term, reindexed by Hessian symmetry. -/
theorem scalarEMTDiv_term4 {n : ℕ} (jet : ScalarJet2 n) (ν : STIdx)
    (hsymm : ∀ μ ν' i, jet.hessφ μ ν' i = jet.hessφ ν' μ i) :
    ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.hessφ μ ν i))
      = (minkowskiMatrix ν ν : ℂ) * ∑ i, ∑ α, (minkowskiMatrix α α : ℂ)
        * starRingEnd ℂ (jet.hessφ ν α i) * jet.dφ α i := by
  have hstep : ∀ μ : STIdx, ∀ i : Fin n,
      (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
          * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.hessφ μ ν i))
        = (minkowskiMatrix ν ν : ℂ) * ((minkowskiMatrix μ μ : ℂ)
          * starRingEnd ℂ (jet.hessφ ν μ i) * jet.dφ μ i) := by
    intro μ i
    rw [hsymm μ ν i]
    ring
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun i _ => hstep μ i))]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The `∂^ν ℒ` term, expanded: the mixed second derivatives appear
    here, and cancel against the second and fourth product-rule terms
    of the divergence. -/
theorem scalarLagrangianDerivAt_eq {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) (ν : STIdx) :
    (minkowskiMatrix ν ν : ℂ) * scalarLagrangianDerivAt m jet ν
      = (∑ i, (minkowskiMatrix ν ν : ℂ) * ∑ α, (minkowskiMatrix α α : ℂ)
            * starRingEnd ℂ (jet.hessφ ν α i) * jet.dφ α i)
        + (∑ i, (minkowskiMatrix ν ν : ℂ) * ∑ α, (minkowskiMatrix α α : ℂ)
            * starRingEnd ℂ (jet.dφ α i) * jet.hessφ ν α i)
        - ∑ i, (m : ℂ) ^ 2 * (minkowskiMatrix ν ν : ℂ)
            * (starRingEnd ℂ (jet.dφ ν i) * jet.φ i
              + starRingEnd ℂ (jet.φ i) * jet.dφ ν i) := by
  simp only [scalarLagrangianDerivAt]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hXi : (∑ α, (minkowskiMatrix α α : ℂ)
        * (starRingEnd ℂ (jet.hessφ ν α i) * jet.dφ α i
          + starRingEnd ℂ (jet.dφ α i) * jet.hessφ ν α i))
      = (∑ α, (minkowskiMatrix α α : ℂ) * starRingEnd ℂ (jet.hessφ ν α i) * jet.dφ α i)
        + (∑ α, (minkowskiMatrix α α : ℂ) * starRingEnd ℂ (jet.dφ α i) * jet.hessφ ν α i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    ring
  rw [mul_sub, hXi, mul_add]
  ring

/-- The divergence of the scalar energy–momentum tensor reduces, by
    Hessian symmetry, to the Klein–Gordon combination: the mixed second
    derivatives cancel against `∂^ν ℒ`, leaving the d'Alembertian terms
    and the mass terms. -/
theorem scalarEMTDiv_eq {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) (ν : STIdx)
    (hsymm : ∀ μ ν' i, jet.hessφ μ ν' i = jet.hessφ ν' μ i) :
    scalarEMTDiv m jet ν
      = ∑ i, ((∑ μ, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.hessφ μ μ i))
          * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i)
        + (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.hessφ μ μ i)
          * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i))
        + (m : ℂ) ^ 2 * (minkowskiMatrix ν ν : ℂ)
          * (starRingEnd ℂ (jet.dφ ν i) * jet.φ i
            + starRingEnd ℂ (jet.φ i) * jet.dφ ν i)) := by
  have hT2' : ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.dφ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.hessφ μ ν i)
      = ∑ i, (minkowskiMatrix ν ν : ℂ) * ∑ α, (minkowskiMatrix α α : ℂ)
        * starRingEnd ℂ (jet.dφ α i) * jet.hessφ ν α i := by
    rw [scalarEMTDiv_term2 jet ν hsymm, Finset.mul_sum]
  have hT4' : ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * jet.dφ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.hessφ μ ν i))
      = ∑ i, (minkowskiMatrix ν ν : ℂ) * ∑ α, (minkowskiMatrix α α : ℂ)
        * starRingEnd ℂ (jet.hessφ ν α i) * jet.dφ α i := by
    rw [scalarEMTDiv_term4 jet ν hsymm, Finset.mul_sum]
  have hT1 : ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.hessφ μ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i)
      = ∑ i, (∑ μ, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.hessφ μ μ i))
        * ((minkowskiMatrix ν ν : ℂ) * jet.dφ ν i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hT3 : ∑ μ, ∑ i, (minkowskiMatrix μ μ : ℂ) * jet.hessφ μ μ i
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i))
      = ∑ i, (∑ μ, (minkowskiMatrix μ μ : ℂ) * jet.hessφ μ μ i)
        * ((minkowskiMatrix ν ν : ℂ) * starRingEnd ℂ (jet.dφ ν i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hB' := scalarLagrangianDerivAt_eq m jet ν
  simp only [scalarEMTDiv, Finset.sum_add_distrib]
  rw [hT1, hT2', hT3, hT4', hB']
  ring

/-- The scalar energy–momentum tensor is conserved on-shell:
    `∂_μ T^{μν} = 0`. -/
theorem scalarEMT_conserved {n : ℕ} (m : ℝ) (jet : ScalarJet2 n) (ν : STIdx)
    (hsymm : ∀ μ ν' i, jet.hessφ μ ν' i = jet.hessφ ν' μ i)
    (hKG : scalarJet2KG m jet) : scalarEMTDiv m jet ν = 0 := by
  rw [scalarEMTDiv_eq m jet ν hsymm]
  have hKGc : ∀ i, ∑ μ, (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (jet.hessφ μ μ i)
      = (-(m : ℂ) ^ 2) * starRingEnd ℂ (jet.φ i) := by
    intro i
    have h := hKG i
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [map_sum, map_mul] at h2
    have hreal : ∀ μ : STIdx, starRingEnd ℂ (minkowskiMatrix μ μ : ℂ)
        = (minkowskiMatrix μ μ : ℂ) := by
      intro μ
      simp
    rw [Finset.sum_congr rfl (fun μ _ => by rw [hreal μ])] at h2
    have hm : starRingEnd ℂ (-(m : ℂ) ^ 2) = -(m : ℂ) ^ 2 := by simp
    rw [hm] at h2
    exact h2
  apply Finset.sum_eq_zero
  intro i _
  rw [hKGc i, hKG i]
  ring

/-! ### The scalar orbital angular-momentum current -/

/-- The orbital angular-momentum current of the scalar sector,
    `M^{μνρ} = x^ν T^{μρ} − x^ρ T^{μν}`, with `x` a spacetime-point
    parameter. -/
noncomputable def scalarOrbital {n : ℕ} (m : ℝ) (jet : ScalarJet2 n)
    (x : STIdx → ℝ) (μ ν ρ : STIdx) : ℂ :=
  (x ν : ℂ) * scalarEMT m jet μ ρ - (x ρ : ℂ) * scalarEMT m jet μ ν

/-- The divergence `∂_μ M^{μνρ}`, defined by the product rule with
    `∂_μ x^ν = δ_μ^ν`: the `x`-derivative terms give `T^{νρ} − T^{ρν}`,
    and the `T`-derivative terms are the EMT divergences. -/
noncomputable def scalarOrbitalDiv {n : ℕ} (m : ℝ) (jet : ScalarJet2 n)
    (x : STIdx → ℝ) (ν ρ : STIdx) : ℂ :=
  scalarEMT m jet ν ρ - scalarEMT m jet ρ ν
  + (x ν : ℂ) * scalarEMTDiv m jet ρ - (x ρ : ℂ) * scalarEMTDiv m jet ν

/-- The scalar orbital angular-momentum current is conserved on-shell:
    the `T^{νρ} − T^{ρν}` term vanishes by symmetry of `T`, and the
    `x`-terms vanish by conservation of `T`. -/
theorem scalarOrbital_conserved {n : ℕ} (m : ℝ) (jet : ScalarJet2 n)
    (x : STIdx → ℝ) (ν ρ : STIdx)
    (hsymm : ∀ μ ν' i, jet.hessφ μ ν' i = jet.hessφ ν' μ i)
    (hKG : scalarJet2KG m jet) : scalarOrbitalDiv m jet x ν ρ = 0 := by
  show scalarEMT m jet ν ρ - scalarEMT m jet ρ ν
    + (x ν : ℂ) * scalarEMTDiv m jet ρ - (x ρ : ℂ) * scalarEMTDiv m jet ν = 0
  rw [scalarEMT_symm m jet ν ρ, scalarEMT_conserved m jet ρ hsymm hKG,
    scalarEMT_conserved m jet ν hsymm hKG]
  ring

/-! ### The Dirac sector: energy–momentum tensor -/

/-- A fermion field jet at a point: a `FermionConfig` with the full
    Hessian `∂_μ∂_ν ψ`. The divergence of the Dirac `T^{μν}` needs the
    mixed second derivatives. -/
structure FermionJet (n : ℕ) extends FermionConfig n where
  hessψ : Fin n → STIdx → STIdx → Dirac

/-- The free Dirac Lagrangian `ℒ = ψ̄ (i γ^μ ∂_μ − m) ψ`. -/
noncomputable def diracLagrangian {n : ℕ} (m : ℝ) (jet : FermionJet n) : ℂ :=
  Complex.I * ∑ i, ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ))
  - (m : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.ψ i)

/-- The free Dirac Lagrangian vanishes on-shell. -/
theorem diracLagrangian_eq_zero {n : ℕ} (m : ℝ) (jet : FermionJet n)
    (hE : diracEquation m jet.toFermionConfig) : diracLagrangian m jet = 0 := by
  show Complex.I * ∑ i, ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ))
    - (m : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.ψ i) = 0
  have hstep : ∀ i : Fin n,
      ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ))
        = (-Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (jet.ψ i) := by
    intro i
    have h1 : ∑ μ, diracAdjoint (jet.ψ i) (gamma μ (jet.dψ i μ))
        = diracAdjoint (jet.ψ i) (∑ μ, gamma μ (jet.dψ i μ)) := by
      rw [map_sum]
    rw [h1, hE i, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum]
  have hI : Complex.I * (-Complex.I * (m : ℂ)) = (m : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [← mul_assoc, hI, sub_self]

/-- The uncontracted adjoint Dirac equation: `∑_μ (∂_μ ψ̄) γ^μ χ
    = i m ψ̄ χ` for any spinor `χ`. This follows from the Dirac equation
    by moving `γ^μ` across the adjoint. -/
theorem diracAdjoint_gamma_sum {n : ℕ} (m : ℝ) (jet : FermionJet n)
    (hE : diracEquation m jet.toFermionConfig) (i : Fin n) (χ : Dirac) :
    ∑ μ, diracAdjoint (jet.dψ i μ) (gamma μ χ)
      = Complex.I * (m : ℂ) * diracAdjoint (jet.ψ i) χ := by
  have h1 : ∀ μ : STIdx, diracAdjoint (jet.dψ i μ) (gamma μ χ)
      = diracAdjoint (gamma μ (jet.dψ i μ)) χ :=
    fun μ => diracAdjoint_gamma μ (jet.dψ i μ) χ
  rw [Finset.sum_congr rfl (fun μ _ => h1 μ), ← diracAdjoint_sum_left, hE i,
    diracAdjoint_smul_left]
  have hconj : starRingEnd ℂ (-Complex.I * (m : ℂ)) = Complex.I * (m : ℂ) := by
    simp [map_neg, map_mul]
  rw [hconj]

/-- The differentiated Dirac equation at a point: differentiating
    `γ^μ ∂_μ ψ = −i m ψ` in the `ν` direction. At jet level this is
    independent data (it follows for actual smooth solutions by
    differentiating, but the jet does not know that). -/
def diracEquationDiff {n : ℕ} (m : ℝ) (jet : FermionJet n) : Prop :=
  ∀ i, ∀ ν, ∑ μ, gamma μ (jet.hessψ i ν μ)
    = (-Complex.I * (m : ℂ)) • jet.dψ i ν

/-- The canonical energy–momentum tensor of the free Dirac field,
    `T^{μν} = i ψ̄ γ^μ ∂^ν ψ − η^{μν} ℒ`. -/
noncomputable def diracEMT {n : ℕ} (m : ℝ) (jet : FermionJet n) (μ ν : STIdx) : ℂ :=
  Complex.I * ∑ i, diracAdjoint (jet.ψ i) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
  - (minkowskiMatrix μ ν : ℂ) * diracLagrangian m jet

/-- The derivative `∂^ν ℒ` of the Dirac Lagrangian, from the jet data. -/
noncomputable def diracLagrangianDeriv {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx) : ℂ :=
  ∑ i, (Complex.I * diracAdjoint ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν)
        (∑ μ, gamma μ (jet.dψ i μ))
    + Complex.I * diracAdjoint (jet.ψ i)
        (∑ μ, gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i ν μ))
    - (m : ℂ) * (diracAdjoint ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν) (jet.ψ i)
        + diracAdjoint (jet.ψ i) ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν)))

/-- The divergence `∂_μ T^{μν}` of the Dirac energy–momentum tensor,
    defined by the product-rule expansion from the jet data. -/
noncomputable def diracEMTDiv {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx) : ℂ :=
  Complex.I * ∑ μ, ∑ i, (diracAdjoint (jet.dψ i μ) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
    + diracAdjoint (jet.ψ i) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i μ ν)))
  - diracLagrangianDeriv m jet ν

/-- `∂^ν ℒ = 0` on-shell: the derivative of the Dirac Lagrangian
    vanishes by the Dirac equation and its differentiated form. -/
theorem diracLagrangianDeriv_eq_zero {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx)
    (hE : diracEquation m jet.toFermionConfig) (hE2 : diracEquationDiff m jet) :
    diracLagrangianDeriv m jet ν = 0 := by
  have hη : starRingEnd ℂ (minkowskiMatrix ν ν : ℂ) = (minkowskiMatrix ν ν : ℂ) := by simp
  have hI1 : Complex.I * (-Complex.I * (m : ℂ)) = (m : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hp1 : Complex.I * diracAdjoint ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν)
        (∑ μ, gamma μ (jet.dψ i μ))
      = (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.dψ i ν) (jet.ψ i) := by
    rw [hE i, map_smul, smul_eq_mul, diracAdjoint_smul_left, hη]
    rw [← mul_assoc, hI1]
    ring
  have hp2 : Complex.I * diracAdjoint (jet.ψ i)
        (∑ μ, gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i ν μ))
      = (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
    have hsum : (∑ μ, gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i ν μ))
        = (minkowskiMatrix ν ν : ℂ) • ∑ μ, gamma μ (jet.hessψ i ν μ) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      rw [map_smul]
    rw [hsum, hE2 i ν, smul_smul, map_smul, smul_eq_mul]
    linear_combination (↑(η ν ν) * diracAdjoint (jet.ψ i) (jet.dψ i ν)) * hI1
  have hp3 : (m : ℂ) * (diracAdjoint ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν) (jet.ψ i)
        + diracAdjoint (jet.ψ i) ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
      = (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.dψ i ν) (jet.ψ i)
        + (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
    rw [diracAdjoint_smul_left, hη, map_smul, smul_eq_mul]
    ring
  rw [hp1, hp2, hp3]
  ring

/-- The first half of `∂_μ T^{μν}`: `i ∑_μ (∂_μ ψ̄) γ^μ ∂^ν ψ
    = −m η^{νν} ψ̄ ∂_ν ψ`. -/
theorem diracEMTDiv_first {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx)
    (hE : diracEquation m jet.toFermionConfig) :
    Complex.I * ∑ μ, ∑ i, diracAdjoint (jet.dψ i μ) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
      = -(m : ℂ) * (minkowskiMatrix ν ν : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
  have hII : Complex.I * (Complex.I * (m : ℂ)) = -(m : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]
    simp
  have hstep : ∀ i : Fin n,
      ∑ μ, Complex.I * diracAdjoint (jet.dψ i μ) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
        = -(m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
    intro i
    rw [← Finset.mul_sum, diracAdjoint_gamma_sum m jet hE i ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν),
      map_smul, smul_eq_mul]
    linear_combination (↑(η ν ν) * diracAdjoint (jet.ψ i) (jet.dψ i ν)) * hII
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i)]

/-- The second half of `∂_μ T^{μν}`: `i ∑_μ ψ̄ γ^μ ∂_μ∂^ν ψ
    = m η^{νν} ψ̄ ∂_ν ψ` (uses Hessian symmetry and the differentiated
    Dirac equation). -/
theorem diracEMTDiv_second {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx)
    (hE2 : diracEquationDiff m jet)
    (hsymm : ∀ μ ν' i, jet.hessψ i μ ν' = jet.hessψ i ν' μ) :
    Complex.I * ∑ μ, ∑ i, diracAdjoint (jet.ψ i) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i μ ν))
      = (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
  have hI1 : Complex.I * (-Complex.I * (m : ℂ)) = (m : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hstep : ∀ i : Fin n,
      ∑ μ, Complex.I * diracAdjoint (jet.ψ i) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i μ ν))
        = (m : ℂ) * (minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (jet.dψ i ν) := by
    intro i
    have hsum : (∑ μ, gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i μ ν))
        = (minkowskiMatrix ν ν : ℂ) • ∑ μ, gamma μ (jet.hessψ i ν μ) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      rw [hsymm μ ν i, map_smul]
    rw [← Finset.mul_sum, ← map_sum, hsum, hE2 i ν, smul_smul, map_smul, smul_eq_mul]
    linear_combination (↑(η ν ν) * diracAdjoint (jet.ψ i) (jet.dψ i ν)) * hI1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i)]

/-- The Dirac energy–momentum tensor is conserved on-shell:
    `∂_μ T^{μν} = 0`. -/
theorem diracEMT_conserved {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν : STIdx)
    (hE : diracEquation m jet.toFermionConfig) (hE2 : diracEquationDiff m jet)
    (hsymm : ∀ μ ν' i, jet.hessψ i μ ν' = jet.hessψ i ν' μ) :
    diracEMTDiv m jet ν = 0 := by
  have hder := diracLagrangianDeriv_eq_zero m jet ν hE hE2
  have hfirst := diracEMTDiv_first m jet ν hE
  have hsecond := diracEMTDiv_second m jet ν hE2 hsymm
  show Complex.I * ∑ μ, ∑ i, (diracAdjoint (jet.dψ i μ) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
      + diracAdjoint (jet.ψ i) (gamma μ ((minkowskiMatrix ν ν : ℂ) • jet.hessψ i μ ν)))
    - diracLagrangianDeriv m jet ν = 0
  rw [hder]
  simp only [Finset.sum_add_distrib]
  rw [mul_add, hfirst, hsecond]
  ring

/-- The orbital angular-momentum current of the free Dirac field,
    `M^{μνρ} = x^ν T^{μρ} − x^ρ T^{μν}`. -/
noncomputable def diracOrbital {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ)
    (μ ν ρ : STIdx) : ℂ :=
  (x ν : ℂ) * diracEMT m jet μ ρ - (x ρ : ℂ) * diracEMT m jet μ ν

/-- The divergence `∂_μ M^{μνρ}` of the Dirac orbital current, by the
    product-rule expansion from the jet data. Unlike the scalar case,
    the torque `T^{νρ} − T^{ρν}` does not vanish: the Dirac EMT is not
    symmetric, and it is cancelled by the spin current instead. -/
noncomputable def diracOrbitalDiv {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ)
    (ν ρ : STIdx) : ℂ :=
  diracEMT m jet ν ρ - diracEMT m jet ρ ν
  + (x ν : ℂ) * diracEMTDiv m jet ρ - (x ρ : ℂ) * diracEMTDiv m jet ν

/-- The orbital divergence reduces to the torque `T^{νρ} − T^{ρν}`
    on-shell. -/
theorem diracOrbitalDiv_eq {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ) (ν ρ : STIdx)
    (hE : diracEquation m jet.toFermionConfig) (hE2 : diracEquationDiff m jet)
    (hsymm : ∀ μ ν' i, jet.hessψ i μ ν' = jet.hessψ i ν' μ) :
    diracOrbitalDiv m jet x ν ρ = diracEMT m jet ν ρ - diracEMT m jet ρ ν := by
  show diracEMT m jet ν ρ - diracEMT m jet ρ ν
    + (x ν : ℂ) * diracEMTDiv m jet ρ - (x ρ : ℂ) * diracEMTDiv m jet ν
    = diracEMT m jet ν ρ - diracEMT m jet ρ ν
  rw [diracEMT_conserved m jet ρ hE hE2 hsymm, diracEMT_conserved m jet ν hE hE2 hsymm]
  simp

/-! ### The spin current

The spin part needs one Clifford-algebra identity: the commutator of a
gamma matrix with a product of two, `[γ^μ, γ^νγ^ρ] = 2η^{μν}γ^ρ − 2η^{μρ}γ^ν`,
proved from the anticommutator `clifford_anticomm` by the identity
`[A, BC] = {A,B}C − B{A,C}`. `ring`/`linear_combination` do not apply
here (`Module.End ℂ Dirac` is noncommutative), so the steps are done by
explicit rewrites. -/

/-- `[γ^μ, γ^νγ^ρ] = 2η^{μν}γ^ρ − 2η^{μρ}γ^ν`. -/
theorem gamma_comm_gamma_mul (μ ν ρ : STIdx) :
    gamma μ * (gamma ν * gamma ρ) - (gamma ν * gamma ρ) * gamma μ
      = (2 * (minkowskiMatrix μ ν : ℂ)) • gamma ρ
        - (2 * (minkowskiMatrix μ ρ : ℂ)) • gamma ν := by
  have h1 : gamma μ * gamma ν
      = (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Module.End ℂ Dirac) - gamma ν * gamma μ := by
    have h := clifford_anticomm μ ν
    rw [eq_sub_iff_add_eq]
    exact h
  have h3 : gamma ρ * gamma μ
      = (2 * (minkowskiMatrix μ ρ : ℂ)) • (1 : Module.End ℂ Dirac) - gamma μ * gamma ρ := by
    have h := clifford_anticomm ρ μ
    rw [minkowskiMatrix_symm ρ μ] at h
    rw [eq_sub_iff_add_eq]
    exact h
  calc gamma μ * (gamma ν * gamma ρ) - (gamma ν * gamma ρ) * gamma μ
      = (gamma μ * gamma ν) * gamma ρ - gamma ν * (gamma ρ * gamma μ) := by noncomm_ring
    _ = ((2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Module.End ℂ Dirac) - gamma ν * gamma μ) * gamma ρ
        - gamma ν * ((2 * (minkowskiMatrix μ ρ : ℂ)) • (1 : Module.End ℂ Dirac) - gamma μ * gamma ρ) := by
        rw [h1, h3]
    _ = (2 * (minkowskiMatrix μ ν : ℂ)) • gamma ρ
        - (2 * (minkowskiMatrix μ ρ : ℂ)) • gamma ν := by
        rw [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one, mul_assoc]
        abel

/-- The spin matrix `σ^{νρ} = (i/2)[γ^ν, γ^ρ]`. -/
noncomputable def sigmaMatrix (ν ρ : STIdx) : Module.End ℂ Dirac :=
  (Complex.I / 2 : ℂ) • (gamma ν * gamma ρ - gamma ρ * gamma ν)

/-- `[γ^μ, σ^{νρ}] = 2i(η^{μν}γ^ρ − η^{μρ}γ^ν)`. -/
theorem gamma_comm_sigma (μ ν ρ : STIdx) :
    gamma μ * sigmaMatrix ν ρ - sigmaMatrix ν ρ * gamma μ
      = (2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
        - (minkowskiMatrix μ ρ : ℂ) • gamma ν) := by
  have hA := gamma_comm_gamma_mul μ ν ρ
  have hB := gamma_comm_gamma_mul μ ρ ν
  show gamma μ * ((Complex.I / 2 : ℂ) • (gamma ν * gamma ρ - gamma ρ * gamma ν))
      - ((Complex.I / 2 : ℂ) • (gamma ν * gamma ρ - gamma ρ * gamma ν)) * gamma μ
      = (2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
        - (minkowskiMatrix μ ρ : ℂ) • gamma ν)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, smul_sub]
  have hab : (Complex.I / 2 : ℂ) • (gamma μ * (gamma ν * gamma ρ))
        - (Complex.I / 2 : ℂ) • (gamma μ * (gamma ρ * gamma ν))
        - ((Complex.I / 2 : ℂ) • ((gamma ν * gamma ρ) * gamma μ)
          - (Complex.I / 2 : ℂ) • ((gamma ρ * gamma ν) * gamma μ))
      = ((Complex.I / 2 : ℂ) • (gamma μ * (gamma ν * gamma ρ))
          - (Complex.I / 2 : ℂ) • ((gamma ν * gamma ρ) * gamma μ))
        - ((Complex.I / 2 : ℂ) • (gamma μ * (gamma ρ * gamma ν))
          - (Complex.I / 2 : ℂ) • ((gamma ρ * gamma ν) * gamma μ)) := by abel
  rw [hab, ← smul_sub, ← smul_sub, hA, hB]
  module

/-- The spin angular-momentum current `S^{μνρ} = (1/2) ψ̄ γ^μ σ^{νρ} ψ`. -/
noncomputable def diracSpinCurrent {n : ℕ} (jet : FermionJet n) (μ ν ρ : STIdx) : ℂ :=
  (1 / 2 : ℂ) * ∑ i, diracAdjoint (jet.ψ i) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))

/-- The divergence `∂_μ S^{μνρ}` of the spin current, by the product-rule
    expansion from the jet data. -/
noncomputable def diracSpinDiv {n : ℕ} (jet : FermionJet n) (ν ρ : STIdx) : ℂ :=
  (1 / 2 : ℂ) * ∑ μ, ∑ i, (diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))
    + diracAdjoint (jet.ψ i) (gamma μ (sigmaMatrix ν ρ (jet.dψ i μ))))

/-- The first half of `∂_μ S^{μνρ}`: the adjoint Dirac equation turns
    `(∂_μ ψ̄) γ^μ σ^{νρ} ψ` into `im ψ̄ σ^{νρ} ψ`. -/
theorem diracSpinDiv_first {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν ρ : STIdx)
    (hE : diracEquation m jet.toFermionConfig) :
    (1 / 2 : ℂ) * ∑ μ, ∑ i, diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))
      = (1 / 2 : ℂ) * ∑ i, (Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (jet.ψ i)) := by
  have hstep : ∀ i : Fin n,
      ∑ μ, (1 / 2 : ℂ) * diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))
        = (1 / 2 : ℂ) * ((Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (jet.ψ i))) := by
    intro i
    rw [← Finset.mul_sum, diracAdjoint_gamma_sum m jet hE i (sigmaMatrix ν ρ (jet.ψ i))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i)]

/-- The `σ`-part of the second half of `∂_μ S^{μνρ}`: moving `σ^{νρ}`
    past `∑_μ γ^μ ∂_μ` and using the Dirac equation gives `−im ψ̄ σ^{νρ} ψ`,
    cancelling the first half. -/
theorem diracSpinDiv_second_sigma {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν ρ : STIdx)
    (hE : diracEquation m jet.toFermionConfig) :
    (1 / 2 : ℂ) * ∑ μ, ∑ i, diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (gamma μ (jet.dψ i μ)))
      = -((1 / 2 : ℂ) * ∑ i, (Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (jet.ψ i))) := by
  have hstep : ∀ i : Fin n,
      ∑ μ, (1 / 2 : ℂ) * diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (gamma μ (jet.dψ i μ)))
        = (1 / 2 : ℂ) * ((-Complex.I * (m : ℂ)) * diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (jet.ψ i))) := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    rw [← map_sum, ← map_sum, hE i, map_smul, map_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- `γ^μ σ^{νρ} = σ^{νρ} γ^μ + [γ^μ, σ^{νρ}]`, from the commutator. -/
theorem gamma_sigma_eq (μ ν ρ : STIdx) :
    gamma μ * sigmaMatrix ν ρ
      = sigmaMatrix ν ρ * gamma μ
        + (2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
          - (minkowskiMatrix μ ρ : ℂ) • gamma ν) := by
  have h := gamma_comm_sigma μ ν ρ
  rw [sub_eq_iff_eq_add, add_comm] at h
  exact h

/-- The commutator part of the second half of `∂_μ S^{μνρ}`: it is the
    torque `T^{ρν} − T^{νρ}`. -/
theorem diracSpinDiv_second_comm {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν ρ : STIdx) :
    (1 / 2 : ℂ) * ∑ μ, ∑ i, diracAdjoint (jet.ψ i)
        (((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
          - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ))
      = diracEMT m jet ρ ν - diracEMT m jet ν ρ := by
  have hper : ∀ μ : STIdx, ∀ i : Fin n,
      diracAdjoint (jet.ψ i)
          (((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
            - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ))
        = (2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • diracAdjoint (jet.ψ i) (gamma ρ (jet.dψ i μ))
          - (minkowskiMatrix μ ρ : ℂ) • diracAdjoint (jet.ψ i) (gamma ν (jet.dψ i μ))) := by
    intro μ i
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, map_sub, map_smul, map_smul]
  have hstep : ∀ i : Fin n,
      ∑ μ, (1 / 2 : ℂ) * diracAdjoint (jet.ψ i)
          (((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
            - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ))
        = Complex.I * ((minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (gamma ρ (jet.dψ i ν))
          - (minkowskiMatrix ρ ρ : ℂ) * diracAdjoint (jet.ψ i) (gamma ν (jet.dψ i ρ))) := by
    intro i
    rw [← Finset.mul_sum, Finset.sum_congr rfl (fun μ _ => hper μ i),
      ← Finset.smul_sum, Finset.sum_sub_distrib, eta_sum_smul, eta_sum_smul,
      smul_sub, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hstep i)]
  show ∑ i, Complex.I * ((minkowskiMatrix ν ν : ℂ) * diracAdjoint (jet.ψ i) (gamma ρ (jet.dψ i ν))
      - (minkowskiMatrix ρ ρ : ℂ) * diracAdjoint (jet.ψ i) (gamma ν (jet.dψ i ρ)))
    = (Complex.I * ∑ i, diracAdjoint (jet.ψ i) (gamma ρ ((minkowskiMatrix ν ν : ℂ) • jet.dψ i ν))
      - (minkowskiMatrix ρ ν : ℂ) * diracLagrangian m jet)
    - (Complex.I * ∑ i, diracAdjoint (jet.ψ i) (gamma ν ((minkowskiMatrix ρ ρ : ℂ) • jet.dψ i ρ))
      - (minkowskiMatrix ν ρ : ℂ) * diracLagrangian m jet)
  rw [minkowskiMatrix_symm ρ ν]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The spin divergence is the negative orbital torque:
    `∂_μ S^{μνρ} = T^{ρν} − T^{νρ}` on-shell. -/
theorem diracSpinDiv_eq {n : ℕ} (m : ℝ) (jet : FermionJet n) (ν ρ : STIdx)
    (hE : diracEquation m jet.toFermionConfig) :
    diracSpinDiv jet ν ρ = diracEMT m jet ρ ν - diracEMT m jet ν ρ := by
  have hfirst := diracSpinDiv_first m jet ν ρ hE
  have hsig := diracSpinDiv_second_sigma m jet ν ρ hE
  have hcomm := diracSpinDiv_second_comm m jet ν ρ
  have hper : ∀ μ : STIdx, ∀ i : Fin n,
      diracAdjoint (jet.ψ i) (gamma μ (sigmaMatrix ν ρ (jet.dψ i μ)))
        = diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (gamma μ (jet.dψ i μ)))
          + diracAdjoint (jet.ψ i)
              (((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
                - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ)) := by
    intro μ i
    have hγ : gamma μ (sigmaMatrix ν ρ (jet.dψ i μ))
        = sigmaMatrix ν ρ (gamma μ (jet.dψ i μ))
          + ((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
              - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ) := by
      rw [← Module.End.mul_apply, gamma_sigma_eq, LinearMap.add_apply, Module.End.mul_apply]
    rw [hγ, map_add]
  have hsplit : (∑ μ, ∑ i, (diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))
      + diracAdjoint (jet.ψ i) (gamma μ (sigmaMatrix ν ρ (jet.dψ i μ)))))
      = (∑ μ, ∑ i, diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i))))
        + (∑ μ, ∑ i, diracAdjoint (jet.ψ i) (sigmaMatrix ν ρ (gamma μ (jet.dψ i μ))))
        + (∑ μ, ∑ i, diracAdjoint (jet.ψ i)
            (((2 * Complex.I : ℂ) • ((minkowskiMatrix μ ν : ℂ) • gamma ρ
              - (minkowskiMatrix μ ρ : ℂ) • gamma ν)) (jet.dψ i μ))) := by
    simp only [hper, Finset.sum_add_distrib]
    abel
  show (1 / 2 : ℂ) * ∑ μ, ∑ i, (diracAdjoint (jet.dψ i μ) (gamma μ (sigmaMatrix ν ρ (jet.ψ i)))
      + diracAdjoint (jet.ψ i) (gamma μ (sigmaMatrix ν ρ (jet.dψ i μ))))
    = diracEMT m jet ρ ν - diracEMT m jet ν ρ
  rw [hsplit, mul_add, mul_add, hfirst, hsig, hcomm]
  ring

/-- The total angular-momentum current `J^{μνρ} = M^{μνρ} + S^{μνρ}`
    of the free Dirac field. -/
noncomputable def diracAngularMomentum {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ)
    (μ ν ρ : STIdx) : ℂ :=
  diracOrbital m jet x μ ν ρ + diracSpinCurrent jet μ ν ρ

/-- The divergence of the total angular-momentum current: the orbital
    torque and the spin divergence cancel. -/
noncomputable def diracAngularMomentumDiv {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ)
    (ν ρ : STIdx) : ℂ :=
  diracOrbitalDiv m jet x ν ρ + diracSpinDiv jet ν ρ

/-- The total angular-momentum current is conserved on-shell. -/
theorem diracAngularMomentum_conserved {n : ℕ} (m : ℝ) (jet : FermionJet n) (x : STIdx → ℝ)
    (ν ρ : STIdx)
    (hE : diracEquation m jet.toFermionConfig) (hE2 : diracEquationDiff m jet)
    (hsymm : ∀ μ ν' i, jet.hessψ i μ ν' = jet.hessψ i ν' μ) :
    diracAngularMomentumDiv m jet x ν ρ = 0 := by
  show diracOrbitalDiv m jet x ν ρ + diracSpinDiv jet ν ρ = 0
  rw [diracOrbitalDiv_eq m jet x ν ρ hE hE2 hsymm, diracSpinDiv_eq m jet ν ρ hE]
  ring

/-! ### Axiom audit -/

#print axioms minkowskiMatrix_symm
#print axioms eta_sum_smul
#print axioms scalarEMT_symm
#print axioms scalarEMTDiv_term2
#print axioms scalarEMTDiv_term4
#print axioms scalarLagrangianDerivAt_eq
#print axioms scalarEMTDiv_eq
#print axioms scalarEMT_conserved
#print axioms scalarOrbital_conserved
#print axioms diracLagrangian_eq_zero
#print axioms diracAdjoint_gamma_sum
#print axioms diracLagrangianDeriv_eq_zero
#print axioms diracEMTDiv_first
#print axioms diracEMTDiv_second
#print axioms diracEMT_conserved
#print axioms diracOrbitalDiv_eq
#print axioms gamma_comm_gamma_mul
#print axioms gamma_comm_sigma
#print axioms gamma_sigma_eq
#print axioms diracSpinDiv_first
#print axioms diracSpinDiv_second_sigma
#print axioms diracSpinDiv_second_comm
#print axioms diracSpinDiv_eq
#print axioms diracAngularMomentum_conserved

end SMLib
