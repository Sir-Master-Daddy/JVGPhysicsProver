import Physlib.Relativity.PauliMatrices.Basic
import Physlib.Relativity.LorentzGroup.Basic
import Physlib.Relativity.Fermions.Dirac.Basic
import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import Physlib.Relativity.SL2C.Basic
import SMLib.HiggsKinetic
import SMLib.FermionKinetic
import SMLib.FermionContent
import Mathlib.Tactic

namespace SMLib

open Matrix Complex
open PauliMatrix
open minkowskiMatrix
open LorentzGroup

/-! ### The Higgs covariant derivative is a covector

Under a Lorentz transformation the Higgs covariant derivative transforms
as a covector: `D'_μ H = Σ_ν Λ_μν D_ν H`. The Higgs field itself is a
scalar (unchanged); the derivative and the gauge fields mix by `Λ`. -/

/-- The Higgs covariant derivative transforms as a covector. -/
theorem higgsCovDeriv_lorentz (Λ : Matrix STIdx STIdx ℝ) (g g' : ℝ)
    (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ) (cfg : HiggsDoubletConfig) (μ : STIdx) :
    higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B) (higgsDoubletLorentz Λ cfg) μ
      = ∑ ν, (Λ μ ν : ℂ) • higgsCovDeriv g g' W B cfg ν := by
  have hW : ∀ a : Fin 3, ((↑(∑ ν, Λ μ ν * W a ν) : ℝ) : ℂ) • su2Generator a *ᵥ cfg.H
      = ∑ ν, (Λ μ ν : ℂ) • ((W a ν : ℂ) • su2Generator a *ᵥ cfg.H) := by
    intro a
    push_cast
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [mul_smul]
  have hWsum : (∑ a, ((↑(∑ ν, Λ μ ν * W a ν) : ℝ) : ℂ) • su2Generator a *ᵥ cfg.H)
      = ∑ ν, (Λ μ ν : ℂ) • (∑ a, (W a ν : ℂ) • su2Generator a *ᵥ cfg.H) := by
    simp only [hW]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    rw [← Finset.smul_sum]
  have hB : ((↑g' : ℂ) * ↑(∑ ν, Λ μ ν * B ν)) • ((1/2 : ℂ) • cfg.H)
      = ∑ ν, (Λ μ ν : ℂ) • (((↑g' : ℂ) * ↑(B ν)) • ((1/2 : ℂ) • cfg.H)) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [show (↑g' : ℂ) * (↑(Λ μ ν) * ↑(B ν)) = ↑(Λ μ ν) * (↑g' * ↑(B ν)) by ring, mul_smul]
  have h1 : (↑g : ℂ) • (∑ a, ((↑(∑ ν, Λ μ ν * W a ν) : ℝ) : ℂ) • su2Generator a *ᵥ cfg.H)
      = ∑ ν, (Λ μ ν : ℂ) • ((↑g : ℂ) • ∑ a, (W a ν : ℂ) • su2Generator a *ᵥ cfg.H) := by
    rw [hWsum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [smul_comm]
  have hgauge : ((↑g : ℂ) • ∑ a, ((↑(∑ ν, Λ μ ν * W a ν) : ℝ) : ℂ) • su2Generator a *ᵥ cfg.H
        + ((↑g' : ℂ) * ↑(∑ ν, Λ μ ν * B ν)) • ((1/2 : ℂ) • cfg.H))
      = ∑ ν, (Λ μ ν : ℂ) • ((↑g : ℂ) • ∑ a, (W a ν : ℂ) • su2Generator a *ᵥ cfg.H
        + ((↑g' : ℂ) * ↑(B ν)) • ((1/2 : ℂ) • cfg.H)) := by
    simp only [h1, hB, ← Finset.sum_add_distrib, ← smul_add]
  funext i
  simp only [higgsCovDeriv, higgsDoubletLorentz, higgsWLorentz, higgsBLorentz,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hgauge_i := congrFun hgauge i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgauge_i
  rw [hgauge_i, Finset.mul_sum]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-! ### The metric identity for Lorentz transformations

For `Λ` in the Lorentz group, `Σ_μ η_μμ Λ_μν Λ_μρ = η_νρ`: the
contraction of two Lorentz matrices against the Minkowski metric is
the metric itself. This is the `(ν, ρ)` entry of `Λᵀ η Λ = η`. -/

/-- The metric identity, from `Λᵀ η Λ = η`. -/
theorem lorentz_metric_identity {Λ : Matrix STIdx STIdx ℝ} (hΛ : Λ ∈ LorentzGroup 3)
    (ν ρ : STIdx) :
    ∑ μ, ((minkowskiMatrix μ μ : ℝ) * Λ μ ν * Λ μ ρ) = minkowskiMatrix ν ρ := by
  have hη := (LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ).mp hΛ
  have hentry : (Λᵀ * (minkowskiMatrix (d := 3)) * Λ) ν ρ = (minkowskiMatrix (d := 3)) ν ρ :=
    congrFun (congrFun hη ν) ρ
  rw [Matrix.mul_apply] at hentry
  have hexp : ∀ μ : STIdx, (Λᵀ * (minkowskiMatrix (d := 3))) ν μ
      = Λ μ ν * minkowskiMatrix μ μ := by
    intro μ
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single μ]
    · rw [Matrix.transpose_apply]
    · intro τ _ hτμ
      have h0 : minkowskiMatrix τ μ = 0 := by
        simp only [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal,
          Matrix.diagonal_apply_ne _ hτμ]
      rw [Matrix.transpose_apply, h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  simp only [hexp] at hentry
  rw [← hentry]
  apply Finset.sum_congr rfl
  intro μ _
  ring

/-! ### Lorentz invariance of the Higgs kinetic term

The kinetic term `(D_μ H)† (D^μ H)` is invariant: the covariant
derivative transforms as a covector, and the metric identity contracts
the two Lorentz matrices back to the metric. -/

/-- The Higgs kinetic term is Lorentz invariant. -/
theorem higgsKineticTerm_lorentz_invariant (Λ : Matrix STIdx STIdx ℝ) (g g' : ℝ)
    (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ) (cfg : HiggsDoubletConfig)
    (hΛ : Λ ∈ LorentzGroup 3) :
    higgsKineticTerm g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B) (higgsDoubletLorentz Λ cfg)
      = higgsKineticTerm g g' W B cfg := by
  have hD : ∀ μ : STIdx, ∀ i : Fin 2,
      higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B) (higgsDoubletLorentz Λ cfg) μ i
        = ∑ ν, (Λ μ ν : ℂ) * higgsCovDeriv g g' W B cfg ν i := by
    intro μ i
    have h := congrFun (higgsCovDeriv_lorentz Λ g g' W B cfg μ) i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hconj : ∀ μ : STIdx, ∀ i : Fin 2,
      starRingEnd ℂ (higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
          (higgsDoubletLorentz Λ cfg) μ i)
        = ∑ ν, (Λ μ ν : ℂ) * starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i) := by
    intro μ i
    rw [hD μ i, map_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [map_mul, Complex.conj_ofReal]
  have hmetric : ∀ ν ρ : STIdx,
      ∑ μ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ))
        = (minkowskiMatrix ν ρ : ℂ) := by
    intro ν ρ
    have h := lorentz_metric_identity hΛ ν ρ
    have h2 : (((∑ μ, (minkowskiMatrix μ μ : ℝ) * Λ μ ν * Λ μ ρ : ℝ)) : ℂ)
        = ((minkowskiMatrix ν ρ : ℝ) : ℂ) := congrArg _ h
    push_cast at h2
    convert h2 using 2
  have hdiag : ∀ ν ρ : STIdx, ν ≠ ρ → (minkowskiMatrix ν ρ : ℂ) = 0 := by
    intro ν ρ hνρ
    have h0 : minkowskiMatrix ν ρ = 0 := by
      simp only [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal,
        Matrix.diagonal_apply_ne _ hνρ]
    rw [h0]
    simp
  unfold higgsKineticTerm
  have hA : ∀ μ : STIdx,
      (minkowskiMatrix μ μ : ℂ)
        * ∑ i, starRingEnd ℂ (higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
              (higgsDoubletLorentz Λ cfg) μ i)
            * higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
              (higgsDoubletLorentz Λ cfg) μ i
      = ∑ ν, ∑ ρ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ))
          * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
              * higgsCovDeriv g g' W B cfg ρ i) := by
    intro μ
    calc (minkowskiMatrix μ μ : ℂ)
          * ∑ i, starRingEnd ℂ (higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
                (higgsDoubletLorentz Λ cfg) μ i)
              * higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
                (higgsDoubletLorentz Λ cfg) μ i
        = ∑ i, (minkowskiMatrix μ μ : ℂ)
            * (starRingEnd ℂ (higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
                  (higgsDoubletLorentz Λ cfg) μ i)
              * higgsCovDeriv g g' (higgsWLorentz Λ W) (higgsBLorentz Λ B)
                (higgsDoubletLorentz Λ cfg) μ i) := by
          rw [Finset.mul_sum]
      _ = ∑ i, (minkowskiMatrix μ μ : ℂ)
            * ((∑ ν, (Λ μ ν : ℂ) * starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i))
              * (∑ ρ, (Λ μ ρ : ℂ) * higgsCovDeriv g g' W B cfg ρ i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hconj μ i, hD μ i]
      _ = ∑ i, ∑ ν, ∑ ρ, (minkowskiMatrix μ μ : ℂ)
            * (((Λ μ ν : ℂ) * starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i))
              * ((Λ μ ρ : ℂ) * higgsCovDeriv g g' W B cfg ρ i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ ν, ∑ ρ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ))
            * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
                * higgsCovDeriv g g' W B cfg ρ i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ρ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  rw [Finset.sum_congr rfl (fun μ _ => hA μ)]
  have hLHS : (∑ μ, ∑ ν, ∑ ρ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ))
        * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
            * higgsCovDeriv g g' W B cfg ρ i))
      = ∑ ν, (minkowskiMatrix ν ν : ℂ)
        * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
            * higgsCovDeriv g g' W B cfg ν i) := by
    calc (∑ μ, ∑ ν, ∑ ρ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ))
            * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
                * higgsCovDeriv g g' W B cfg ρ i))
        = ∑ ν, ∑ ρ, (∑ μ, ((minkowskiMatrix μ μ : ℂ) * (Λ μ ν : ℂ) * (Λ μ ρ : ℂ)))
            * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
                * higgsCovDeriv g g' W B cfg ρ i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ρ _
          rw [← Finset.sum_mul]
      _ = ∑ ν, ∑ ρ, (minkowskiMatrix ν ρ : ℂ)
            * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
                * higgsCovDeriv g g' W B cfg ρ i) := by
          apply Finset.sum_congr rfl
          intro ν _
          apply Finset.sum_congr rfl
          intro ρ _
          rw [hmetric ν ρ]
      _ = ∑ ν, (minkowskiMatrix ν ν : ℂ)
            * (∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg ν i)
                * higgsCovDeriv g g' W B cfg ν i) := by
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.sum_eq_single ν]
          · intro ρ _ hρν
            rw [hdiag ν ρ (Ne.symm hρν)]
            simp
          · intro h
            exact absurd (Finset.mem_univ ν) h
  rw [hLHS]

/-! ### Axiom audit -/

#print axioms higgsCovDeriv_lorentz
#print axioms lorentz_metric_identity
#print axioms higgsKineticTerm_lorentz_invariant


/-! ### The fermion covariant derivative and the Dirac adjoint

The spinor Lorentz action is the `SL(2,ℂ)` representation on Dirac
spinors. The covariant derivative transforms as a covector, and the
Dirac adjoint bilinear is invariant. -/

open _root_.Fermion
open Fermion.Dirac
open Module


/-- The contraction of the covector transform with the spinor vector law:
    under the condition `toLorentzGroup S = (Λ⁻¹)ᵀ`, `∑_μ Λ_{μν} (Λ_S)^μ_ρ = δ_{νρ}`. -/
theorem lorentz_contraction (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1 = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1)
    (ν ρ : STIdx) :
    ∑ μ, (Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ)
      = if ν = ρ then 1 else 0 := by
  have hS : ∀ μ ρ : STIdx, (Lorentz.SL2C.toLorentzGroup S).1 μ ρ
      = (Λ⁻¹ : LorentzGroup 3).1 ρ μ := by
    intro μ ρ
    rw [h, Matrix.transpose_apply]
  have hmul : (∑ μ, (Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
      = ((Λ⁻¹ : LorentzGroup 3).1 * Λ.1) ρ ν := by
    rw [Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro μ _
    rw [hS]
    ring
  rw [hmul]
  have h1 : (Λ⁻¹ : LorentzGroup 3).1 * Λ.1 = 1 := by
    rw [LorentzGroup.coe_inv]
    exact Matrix.inv_mul_of_invertible Λ.1
  rw [h1, Matrix.one_apply]
  by_cases h : ρ = ν
  · subst h; simp
  · have h' : ν ≠ ρ := Ne.symm h
    simp [h, h']

/-- The Lorentz transform of a fermion configuration: the spinor transforms
    by the SL(2,ℂ) action and the derivative as a covector. -/
noncomputable def fermionConfigLorentz (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (Λ : Matrix STIdx STIdx ℝ) {n : ℕ} (fcfg : FermionConfig n) : FermionConfig n where
  ψ i := Fermion.Dirac.rep S (fcfg.ψ i)
  dψ i μ := ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fcfg.dψ i ν)

/-- The fermion covariant derivative transforms as a covector. -/
theorem covDeriv_lorentz {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m) (fcfg : FermionConfig n)
    (Λ : Matrix STIdx STIdx ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i : Fin n) (μ : STIdx) :
    covDeriv f rep g (lorentzTransform Λ gcfg) (fermionConfigLorentz S Λ fcfg) i μ
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (covDeriv f rep g gcfg fcfg i ν) := by
  have hgauge : ∀ a : Fin m, ∀ j : Fin n,
      (Complex.I * (g : ℂ) * ((lorentzTransform Λ gcfg).A a μ : ℂ) * rep.T a i j)
          • Fermion.Dirac.rep S (fcfg.ψ j)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j)
                • Fermion.Dirac.rep S (fcfg.ψ j)) := by
    intro a j
    show (Complex.I * (g : ℂ) * ((∑ ν, Λ μ ν * gcfg.A a ν : ℝ) : ℂ) * rep.T a i j)
        • Fermion.Dirac.rep S (fcfg.ψ j)
      = ∑ ν, (Λ μ ν : ℂ)
          • ((Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j)
              • Fermion.Dirac.rep S (fcfg.ψ j))
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [show Complex.I * (g : ℂ) * ((Λ μ ν : ℂ) * (gcfg.A a ν : ℂ)) * rep.T a i j
        = (Λ μ ν : ℂ) * (Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j) by ring,
      mul_smul]
  have hS : ∀ ν : STIdx, Fermion.Dirac.rep S
        (∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j) • fcfg.ψ j)
      = ∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j)
          • Fermion.Dirac.rep S (fcfg.ψ j) := by
    intro ν
    simp only [map_sum, map_smul]
  have hgaugesum : (∑ a, ∑ j, (Complex.I * (g : ℂ)
        * ((lorentzTransform Λ gcfg).A a μ : ℂ) * rep.T a i j)
        • Fermion.Dirac.rep S (fcfg.ψ j))
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S
          (∑ a, ∑ j, (Complex.I * (g : ℂ) * (gcfg.A a ν : ℂ) * rep.T a i j) • fcfg.ψ j) := by
    simp only [hgauge]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    simp only [← Finset.smul_sum]
    simp only [hS]
  show (fermionConfigLorentz S Λ fcfg).dψ i μ
      - ∑ a, ∑ j, (Complex.I * (g : ℂ) * ((lorentzTransform Λ gcfg).A a μ : ℂ)
          * rep.T a i j) • (fermionConfigLorentz S Λ fcfg).ψ j
    = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (covDeriv f rep g gcfg fcfg i ν)
  show (∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fcfg.dψ i ν))
      - ∑ a, ∑ j, (Complex.I * (g : ℂ) * ((lorentzTransform Λ gcfg).A a μ : ℂ)
          * rep.T a i j) • Fermion.Dirac.rep S (fcfg.ψ j)
    = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (covDeriv f rep g gcfg fcfg i ν)
  rw [hgaugesum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  rw [← smul_sub, ← map_sub]
  rfl

/-- The left coordinates of a Dirac spinor are the left-handed Weyl coordinates. -/
theorem chiralBasis_repr_castAdd (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr ψ (Fin.castAdd 2 i) = LeftHandedWeyl.basis.repr ψ.1 i := by
  conv_lhs => rw [show ψ = Fermion.Dirac.decomposeLinEquiv.symm
    (Fermion.Dirac.decomposeLinEquiv ψ) by simp]
  rw [show chiralBasis
      = ((LeftHandedWeyl.basis.prod DualRightHandedWeyl.basis).reindex finSumFinEquiv).map
          Fermion.Dirac.decomposeLinEquiv.symm from rfl, Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    Module.Basis.repr_reindex_apply]
  rw [show finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i by simp [finSumFinEquiv]]
  rw [show Fermion.Dirac.decomposeLinEquiv ψ = (ψ.1, ψ.2) from rfl]
  exact Module.Basis.prod_repr_inl _ _ _ i

/-- The right coordinates of a Dirac spinor are the dual right-handed Weyl coordinates. -/
theorem chiralBasis_repr_natAdd (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr ψ (Fin.natAdd 2 i) = DualRightHandedWeyl.basis.repr ψ.2 i := by
  conv_lhs => rw [show ψ = Fermion.Dirac.decomposeLinEquiv.symm
    (Fermion.Dirac.decomposeLinEquiv ψ) by simp]
  rw [show chiralBasis
      = ((LeftHandedWeyl.basis.prod DualRightHandedWeyl.basis).reindex finSumFinEquiv).map
          Fermion.Dirac.decomposeLinEquiv.symm from rfl, Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    Module.Basis.repr_reindex_apply]
  rw [finSumFinEquiv_symm_apply_natAdd]
  rw [show Fermion.Dirac.decomposeLinEquiv ψ = (ψ.1, ψ.2) from rfl]
  exact Module.Basis.prod_repr_inr _ _ _ i

/-- The coordinates of a left-handed Weyl spinor in its basis are its components. -/
theorem leftHandedWeyl_basis_repr (ψ : LeftHandedWeyl) (i : Fin 2) :
    LeftHandedWeyl.basis.repr ψ i = ψ.1 i := by
  unfold LeftHandedWeyl.basis
  rw [Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- The coordinates of a dual right-handed Weyl spinor in its basis are its components. -/
theorem dualRightHandedWeyl_basis_repr (ψ : DualRightHandedWeyl) (i : Fin 2) :
    DualRightHandedWeyl.basis.repr ψ i = ψ.1 i := by
  unfold DualRightHandedWeyl.basis
  rw [Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- The spinor action acts on the left coordinates by `S.1`. -/
theorem chiralBasis_repr_rep_castAdd (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.castAdd 2 i)
      = ∑ j, S.1 i j * chiralBasis.repr ψ (Fin.castAdd 2 j) := by
  obtain ⟨ψL, ψR⟩ := ψ
  rw [Fermion.Dirac.rep_apply_mk, chiralBasis_repr_castAdd,
    LeftHandedWeyl.rep_apply_eq_sum_basis, map_sum]
  have hrhs : (∑ j, S.1 i j * chiralBasis.repr (⟨ψL, ψR⟩ : Dirac) (Fin.castAdd 2 j))
      = ∑ j, S.1 i j * ψL.1 j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [chiralBasis_repr_castAdd, leftHandedWeyl_basis_repr]
  rw [hrhs]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The spinor action acts on the right coordinates by `(S.1⁻¹).conjTranspose`. -/
theorem chiralBasis_repr_rep_natAdd (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.natAdd 2 i)
      = ∑ j, (S.1⁻¹).conjTranspose i j * chiralBasis.repr ψ (Fin.natAdd 2 j) := by
  obtain ⟨ψL, ψR⟩ := ψ
  rw [Fermion.Dirac.rep_apply_mk, chiralBasis_repr_natAdd,
    DualRightHandedWeyl.rep_apply_eq_sum_basis, map_sum]
  have hrhs : (∑ j, (S.1⁻¹).conjTranspose i j
        * chiralBasis.repr (⟨ψL, ψR⟩ : Dirac) (Fin.natAdd 2 j))
      = ∑ j, (S.1⁻¹).conjTranspose i j * ψR.1 j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [chiralBasis_repr_natAdd, dualRightHandedWeyl_basis_repr]
  rw [hrhs]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- γ⁰ swaps the left and right coordinates (left part). -/
theorem chiralBasis_repr_gamma0_castAdd (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr (gamma (Sum.inl 0) ψ) (Fin.castAdd 2 i)
      = chiralBasis.repr ψ (Fin.natAdd 2 i) := by
  rw [← LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis (gamma (Sum.inl 0)) ψ]
  have hγ : gamma (Sum.inl 0) = gammaMatrix (Lorentz.Vector.basis (Sum.inl 0)) := by
    show minkowskiMatrix (Sum.inl 0) (Sum.inl 0)
        • gammaMatrix (Lorentz.Vector.basis (Sum.inl 0))
      = gammaMatrix (Lorentz.Vector.basis (Sum.inl 0))
    rw [show minkowskiMatrix (Sum.inl 0) (Sum.inl 0) = 1 by rfl, one_smul]
  rw [hγ, Fermion.Dirac.gammaMatrix_basis_toMatrix]
  fin_cases i <;>
    simp [Matrix.mulVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_fin_const] <;>
    rfl

/-- γ⁰ swaps the left and right coordinates (right part). -/
theorem chiralBasis_repr_gamma0_natAdd (ψ : Dirac) (i : Fin 2) :
    chiralBasis.repr (gamma (Sum.inl 0) ψ) (Fin.natAdd 2 i)
      = chiralBasis.repr ψ (Fin.castAdd 2 i) := by
  rw [← LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis (gamma (Sum.inl 0)) ψ]
  have hγ : gamma (Sum.inl 0) = gammaMatrix (Lorentz.Vector.basis (Sum.inl 0)) := by
    show minkowskiMatrix (Sum.inl 0) (Sum.inl 0)
        • gammaMatrix (Lorentz.Vector.basis (Sum.inl 0))
      = gammaMatrix (Lorentz.Vector.basis (Sum.inl 0))
    rw [show minkowskiMatrix (Sum.inl 0) (Sum.inl 0) = 1 by rfl, one_smul]
  rw [hγ, Fermion.Dirac.gammaMatrix_basis_toMatrix]
  fin_cases i <;>
    simp [Matrix.mulVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_fin_const] <;>
    rfl

/-- The inverse of an SL(2,ℂ) matrix, as a matrix, is the matrix inverse. -/
theorem sl_inv_coe (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    S.1⁻¹ = (S⁻¹).1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, Matrix.SpecialLinearGroup.det_coe]
  simp

/-- `S⁻¹ S = 1` for the matrix of an SL(2,ℂ) element. -/
theorem sl_inv_mul_self (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    S.1⁻¹ * S.1 = 1 := by
  rw [sl_inv_coe, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one]

/-- Column orthogonality of an SL(2,ℂ) matrix with its inverse (left form). -/
theorem sl_conj_sum_left (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (j k : Fin 2) :
    ∑ i, starRingEnd ℂ (S.1 i j) * (S.1⁻¹).conjTranspose i k
      = if k = j then 1 else 0 := by
  have h1 : ∀ i : Fin 2, starRingEnd ℂ (S.1 i j) * (S.1⁻¹).conjTranspose i k
      = starRingEnd ℂ (S.1 i j * (S.1⁻¹) k i) := by
    intro i
    rw [Matrix.conjTranspose_apply, ← starRingEnd_apply, ← map_mul]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← map_sum]
  have h : (∑ i, S.1 i j * (S.1⁻¹) k i) = (S.1⁻¹ * S.1) k j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [h, sl_inv_mul_self, Matrix.one_apply]
  by_cases h : k = j <;> simp [h]

/-- Column orthogonality of an SL(2,ℂ) matrix with its inverse (right form). -/
theorem sl_conj_sum_right (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (j k : Fin 2) :
    ∑ i, starRingEnd ℂ ((S.1⁻¹).conjTranspose i j) * S.1 i k
      = if j = k then 1 else 0 := by
  have h1 : ∀ i : Fin 2, starRingEnd ℂ ((S.1⁻¹).conjTranspose i j) * S.1 i k
      = (S.1⁻¹) j i * S.1 i k := by
    intro i
    rw [starRingEnd_apply, Matrix.conjTranspose_apply, star_star]
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  have h : (∑ i, (S.1⁻¹) j i * S.1 i k) = (S.1⁻¹ * S.1) j k := by
    rw [Matrix.mul_apply]
  rw [h, sl_inv_mul_self, Matrix.one_apply]

/-- Split a sum over `Fin 4` into the left and right halves. -/
theorem fin4_sum_split (f : Fin 4 → ℂ) :
    ∑ i, f i = (∑ i : Fin 2, f (Fin.castAdd 2 i)) + ∑ i : Fin 2, f (Fin.natAdd 2 i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  show f 0 + f 1 + f 2 + f 3
    = (f (Fin.castAdd 2 (0 : Fin 2)) + f (Fin.castAdd 2 (1 : Fin 2)))
      + (f (Fin.natAdd 2 (0 : Fin 2)) + f (Fin.natAdd 2 (1 : Fin 2)))
  rw [show Fin.castAdd 2 (0 : Fin 2) = 0 from rfl, show Fin.castAdd 2 (1 : Fin 2) = 1 from rfl,
    show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl, show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl]
  ring

/-- Swap a triple sum (outer two indices). -/
theorem sum_swap_ijk (F : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ j, ∑ k, ∑ i, F i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

/-- The left block of the Dirac adjoint bilinear is invariant. -/
theorem diracAdjoint_rep_invariant_castAdd (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ φ : Dirac) :
    ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.castAdd 2 i))
        * chiralBasis.repr (gamma (Sum.inl 0) (Fermion.Dirac.rep S φ)) (Fin.castAdd 2 i)
      = ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 i))
          * chiralBasis.repr φ (Fin.natAdd 2 i) := by
  have hterm : ∀ i j k : Fin 2,
      (starRingEnd ℂ (S.1 i j) * starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j)))
        * ((S.1⁻¹).conjTranspose i k * chiralBasis.repr φ (Fin.natAdd 2 k))
      = (starRingEnd ℂ (S.1 i j) * (S.1⁻¹).conjTranspose i k)
        * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
            * chiralBasis.repr φ (Fin.natAdd 2 k)) := by
    intro i j k
    ring
  calc ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.castAdd 2 i))
          * chiralBasis.repr (gamma (Sum.inl 0) (Fermion.Dirac.rep S φ)) (Fin.castAdd 2 i)
      = ∑ i : Fin 2, (∑ j, starRingEnd ℂ (S.1 i j)
            * starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j)))
          * (∑ k, (S.1⁻¹).conjTranspose i k * chiralBasis.repr φ (Fin.natAdd 2 k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [chiralBasis_repr_rep_castAdd, chiralBasis_repr_gamma0_castAdd,
          chiralBasis_repr_rep_natAdd, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul]
    _ = ∑ j, ∑ k, ∑ i, (starRingEnd ℂ (S.1 i j) * (S.1⁻¹).conjTranspose i k)
          * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
              * chiralBasis.repr φ (Fin.natAdd 2 k)) := by
        simp only [Finset.sum_mul_sum]
        rw [sum_swap_ijk]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_congr rfl (fun i _ => hterm i j k)]
    _ = ∑ j, starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
          * chiralBasis.repr φ (Fin.natAdd 2 j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hfac : ∀ k : Fin 2,
            (∑ i, (starRingEnd ℂ (S.1 i j) * (S.1⁻¹).conjTranspose i k)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
                  * chiralBasis.repr φ (Fin.natAdd 2 k)))
            = (if k = j then 1 else 0)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
                  * chiralBasis.repr φ (Fin.natAdd 2 k)) := by
          intro k
          rw [← Finset.sum_mul, sl_conj_sum_left]
        rw [Finset.sum_congr rfl (fun k _ => hfac k)]
        have hite : ∀ k : Fin 2, (if k = j then (1 : ℂ) else 0)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
                  * chiralBasis.repr φ (Fin.natAdd 2 k))
            = if k = j then starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 j))
                * chiralBasis.repr φ (Fin.natAdd 2 k) else 0 := by
          intro k
          by_cases hkj : k = j <;> simp [hkj]
        rw [Finset.sum_congr rfl (fun k _ => hite k), Finset.sum_ite_eq']
        simp
    _ = ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr ψ (Fin.castAdd 2 i))
          * chiralBasis.repr φ (Fin.natAdd 2 i) := by
        rfl

/-- The right block of the Dirac adjoint bilinear is invariant. -/
theorem diracAdjoint_rep_invariant_natAdd (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ φ : Dirac) :
    ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.natAdd 2 i))
        * chiralBasis.repr (gamma (Sum.inl 0) (Fermion.Dirac.rep S φ)) (Fin.natAdd 2 i)
      = ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 i))
          * chiralBasis.repr φ (Fin.castAdd 2 i) := by
  have hterm : ∀ i j k : Fin 2,
      (starRingEnd ℂ ((S.1⁻¹).conjTranspose i j)
          * starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j)))
        * (S.1 i k * chiralBasis.repr φ (Fin.castAdd 2 k))
      = (starRingEnd ℂ ((S.1⁻¹).conjTranspose i j) * S.1 i k)
        * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
            * chiralBasis.repr φ (Fin.castAdd 2 k)) := by
    intro i j k
    ring
  calc ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr (Fermion.Dirac.rep S ψ) (Fin.natAdd 2 i))
          * chiralBasis.repr (gamma (Sum.inl 0) (Fermion.Dirac.rep S φ)) (Fin.natAdd 2 i)
      = ∑ i : Fin 2, (∑ j, starRingEnd ℂ ((S.1⁻¹).conjTranspose i j)
            * starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j)))
          * (∑ k, S.1 i k * chiralBasis.repr φ (Fin.castAdd 2 k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [chiralBasis_repr_rep_natAdd, chiralBasis_repr_gamma0_natAdd,
          chiralBasis_repr_rep_castAdd, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul]
    _ = ∑ j, ∑ k, ∑ i, (starRingEnd ℂ ((S.1⁻¹).conjTranspose i j) * S.1 i k)
          * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
              * chiralBasis.repr φ (Fin.castAdd 2 k)) := by
        simp only [Finset.sum_mul_sum]
        rw [sum_swap_ijk]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_congr rfl (fun i _ => hterm i j k)]
    _ = ∑ j, starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
          * chiralBasis.repr φ (Fin.castAdd 2 j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hfac : ∀ k : Fin 2,
            (∑ i, (starRingEnd ℂ ((S.1⁻¹).conjTranspose i j) * S.1 i k)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
                  * chiralBasis.repr φ (Fin.castAdd 2 k)))
            = (if j = k then 1 else 0)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
                  * chiralBasis.repr φ (Fin.castAdd 2 k)) := by
          intro k
          rw [← Finset.sum_mul, sl_conj_sum_right]
        rw [Finset.sum_congr rfl (fun k _ => hfac k)]
        have hite : ∀ k : Fin 2, (if j = k then (1 : ℂ) else 0)
              * (starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
                  * chiralBasis.repr φ (Fin.castAdd 2 k))
            = if j = k then starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 j))
                * chiralBasis.repr φ (Fin.castAdd 2 k) else 0 := by
          intro k
          by_cases hkj : j = k <;> simp [hkj]
        rw [Finset.sum_congr rfl (fun k _ => hite k), Finset.sum_ite_eq]
        simp
    _ = ∑ i : Fin 2, starRingEnd ℂ (chiralBasis.repr ψ (Fin.natAdd 2 i))
          * chiralBasis.repr φ (Fin.castAdd 2 i) := by
        rfl

/-- The Dirac adjoint bilinear is invariant under the spinor Lorentz action. -/
theorem diracAdjoint_rep_invariant (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ φ : Dirac) :
    diracAdjoint (Fermion.Dirac.rep S ψ) (Fermion.Dirac.rep S φ) = diracAdjoint ψ φ := by
  simp only [diracAdjoint_apply, diracInner]
  rw [fin4_sum_split, fin4_sum_split, diracAdjoint_rep_invariant_castAdd,
    diracAdjoint_rep_invariant_natAdd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [chiralBasis_repr_gamma0_castAdd]
  · apply Finset.sum_congr rfl
    intro i _
    rw [chiralBasis_repr_gamma0_natAdd]

/-- The spinor representation as a matrix in the chiral basis is block-diagonal. -/
theorem rep_toMatrix_dirac (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    LinearMap.toMatrix chiralBasis chiralBasis (Fermion.Dirac.rep S)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks S.1 0 0 (S.1⁻¹).conjTranspose) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;>
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j <;>
    simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, chiralBasis_cast_add, chiralBasis_nat_add,
      Fermion.Dirac.rep_apply_mk, LeftHandedWeyl.rep_apply_basis,
      DualRightHandedWeyl.rep_apply_basis, chiralBasis_repr_castAdd,
      chiralBasis_repr_natAdd, leftHandedWeyl_basis_repr,
      dualRightHandedWeyl_basis_repr, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, map_zero] <;> simp


/-- The barred Pauli matrices are the Pauli matrices scaled by the metric sign. -/
theorem pauliSelfAdjoint'_eq (μ : STIdx) :
    (PauliMatrix.pauliSelfAdjoint' μ).1
      = (minkowskiMatrix μ μ : ℂ) • PauliMatrix.pauliMatrix μ := by
  fin_cases μ <;>
    simp [PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix, minkowskiMatrix,
      LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq]

/-- The coordinate of a Pauli basis element is the Pauli matrix. -/
theorem pauliBasis_val (i : STIdx) :
    (PauliMatrix.pauliBasis i).1 = PauliMatrix.pauliMatrix i := by
  fin_cases i <;>
    simp [PauliMatrix.pauliBasis, PauliMatrix.pauliSelfAdjoint, PauliMatrix.pauliMatrix]

/-- The coordinate of a barred Pauli basis element is the barred Pauli matrix. -/
theorem pauliBasis'_val (i : STIdx) :
    (PauliMatrix.pauliBasis' i).1 = (PauliMatrix.pauliSelfAdjoint' i).1 := by
  fin_cases i <;>
    simp [PauliMatrix.pauliBasis', PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix]

/-- The square of a Minkowski diagonal entry is 1. -/
theorem minkowskiMatrix_sq (i : STIdx) :
    minkowskiMatrix i i * minkowskiMatrix i i = 1 := by
  fin_cases i <;>
    simp [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.diagonal_apply_eq]

/-- The gamma matrix in the chiral basis, in block form. -/
theorem gamma_toMatrix_blocks (μ : STIdx) :
    LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks 0 (PauliMatrix.pauliMatrix μ)
            (PauliMatrix.pauliSelfAdjoint' μ).1 0) := by
  have hsmul : ∀ (c : ℂ) (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ),
      (c • M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
        = c • M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro c M
    ext i j
    simp [Matrix.submatrix]
  have hsum1 : (∑ ν, (minkowskiMatrix ν ν * Lorentz.Vector.basis μ ν)
        • PauliMatrix.pauliMatrix ν)
      = (minkowskiMatrix μ μ : ℂ) • PauliMatrix.pauliMatrix μ := by
    rw [Finset.sum_eq_single μ]
    · simp [Lorentz.Vector.basis_apply]
    · intro ν _ hν
      simp [Lorentz.Vector.basis_apply, show μ ≠ ν from Ne.symm hν]
    · simp
  have hsum2 : (∑ ν, Lorentz.Vector.basis μ ν • PauliMatrix.pauliMatrix ν)
      = PauliMatrix.pauliMatrix μ := by
    rw [Finset.sum_eq_single μ]
    · simp [Lorentz.Vector.basis_apply]
    · intro ν _ hν
      simp [Lorentz.Vector.basis_apply, show μ ≠ ν from Ne.symm hν]
    · simp
  show LinearMap.toMatrix chiralBasis chiralBasis
      (minkowskiMatrix μ μ • gammaMatrix (Lorentz.Vector.basis μ)) = _
  have hη : ((minkowskiMatrix μ μ : ℂ) * (minkowskiMatrix μ μ : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, minkowskiMatrix_sq, Complex.ofReal_one]
  rw [← Complex.coe_smul (minkowskiMatrix μ μ) (gammaMatrix (Lorentz.Vector.basis μ)),
    map_smul, Fermion.Dirac.gammaMatrix_toMatrix, hsum1, hsum2, ← hsmul,
    Matrix.fromBlocks_smul, smul_smul, hη, one_smul, smul_zero,
    ← pauliSelfAdjoint'_eq, Matrix.reindex_apply]

/-- The inverse Lorentz matrix entry, via the dual. -/
theorem lorentz_inv_entry (Λ : LorentzGroup 3) (μ ν : STIdx) :
    (Λ⁻¹ : LorentzGroup 3).1 μ ν
      = minkowskiMatrix μ μ * Λ.1 ν μ * minkowskiMatrix ν ν := by
  rw [LorentzGroup.inv_eq_dual]
  show minkowskiMatrix.dual Λ.1 μ ν = _
  rw [minkowskiMatrix.dual_apply]

/-- The coercion of a sum of self-adjoint matrices is the sum of the coercions. -/
theorem selfAdjoint_coe_sum (f : STIdx → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
    ((∑ i, f i : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
      = ∑ i, ((f i : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  exact map_sum (AddSubgroup.subtype (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))) f Finset.univ

/-- The top-right gamma block transforms by the Lorentz group. -/
theorem gamma_topRight (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : STIdx) :
    S.1 * PauliMatrix.pauliMatrix μ * S.1ᴴ
      = ∑ ν, ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ ν : ℂ)
          • PauliMatrix.pauliMatrix ν := by
  have h := Lorentz.SL2C.toSelfAdjointMap_pauliBasis (M := S) (i := μ)
  have hLHS : S.1 * PauliMatrix.pauliMatrix μ * S.1ᴴ
      = ((Lorentz.SL2C.toSelfAdjointMap S) (PauliMatrix.pauliBasis μ)).1 := by
    rw [Lorentz.SL2C.toSelfAdjointMap_apply]
    show S.1 * PauliMatrix.pauliMatrix μ * S.1ᴴ
      = S.1 * (PauliMatrix.pauliBasis μ).1 * S.1ᴴ
    rw [pauliBasis_val]
  rw [hLHS]
  have h3 := congrArg (fun X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) => X.1) h
  rw [selfAdjoint_coe_sum] at h3
  simp only [selfAdjoint.val_smul, pauliBasis_val] at h3
  rw [h3]
  apply Finset.sum_congr rfl
  intro ν _
  rw [Complex.coe_smul]

/-- The Pauli coefficient of a self-adjoint matrix is half the real trace. -/
theorem pauliCoeff_eq (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (j : STIdx) :
    PauliMatrix.pauliCoeff X j
      = 1 / 2 * (Matrix.trace (PauliMatrix.pauliMatrix j * X.1)).re := by
  fin_cases j <;> rfl

/-- The bottom-left block matrix is self-adjoint. -/
theorem bottomLeft_selfAdjoint (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : STIdx) :
    (S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹
      ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hbar : ((PauliMatrix.pauliSelfAdjoint' μ).1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      = (PauliMatrix.pauliSelfAdjoint' μ).1 := (PauliMatrix.pauliSelfAdjoint' μ).2
  rw [selfAdjoint.mem_iff, star_mul, star_mul, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, hbar]
  rw [mul_assoc]

/-- The inverse-conjugated Pauli matrix expands in the Pauli basis. -/
theorem inv_pauli_conj (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (j : STIdx) :
    S.1⁻¹ * PauliMatrix.pauliMatrix j * (S.1⁻¹).conjTranspose
      = ∑ k, ((Lorentz.SL2C.toLorentzGroup S).1 j k : ℂ) • PauliMatrix.pauliMatrix k := by
  have h := gamma_topRight S⁻¹ j
  rw [(sl_inv_coe S).symm, inv_inv] at h
  exact h

/-- The trace of a Pauli matrix times a barred Pauli matrix. -/
theorem trace_pauli_pauliBar (k μ : STIdx) :
    Matrix.trace (PauliMatrix.pauliMatrix k * (PauliMatrix.pauliSelfAdjoint' μ).1)
      = (minkowskiMatrix μ μ : ℂ)
          * ((2 * KroneckerDelta.kroneckerDelta k μ : ℕ) : ℂ) := by
  rw [pauliSelfAdjoint'_eq, Matrix.mul_smul, Matrix.trace_smul,
    PauliMatrix.trace_pauliMatrix_mul_pauliMatrix, smul_eq_mul]

/-- The trace of a Pauli matrix times the bottom-left block. -/
theorem trace_pauli_bottomLeft (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (μ j : STIdx) :
    Matrix.trace (PauliMatrix.pauliMatrix j
        * ((S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹))
      = 2 * ((Lorentz.SL2C.toLorentzGroup S).1 j μ : ℂ)
          * (minkowskiMatrix μ μ : ℂ) := by
  have hcycle : Matrix.trace (PauliMatrix.pauliMatrix j
        * ((S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹))
      = Matrix.trace ((S.1⁻¹ * PauliMatrix.pauliMatrix j * (S.1⁻¹).conjTranspose)
          * (PauliMatrix.pauliSelfAdjoint' μ).1) := by
    rw [show PauliMatrix.pauliMatrix j
          * ((S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹)
        = (PauliMatrix.pauliMatrix j * (S.1⁻¹).conjTranspose)
          * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹ by simp only [mul_assoc],
      Matrix.trace_mul_cycle]
    congr 1
    simp only [mul_assoc]
  rw [hcycle, inv_pauli_conj, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun k _ => smul_mul_assoc _ _ _)]
  rw [Matrix.trace_sum]
  have hterm : ∀ k : STIdx, Matrix.trace
        (((Lorentz.SL2C.toLorentzGroup S).1 j k : ℂ)
          • (PauliMatrix.pauliMatrix k * (PauliMatrix.pauliSelfAdjoint' μ).1))
      = ((Lorentz.SL2C.toLorentzGroup S).1 j k : ℂ)
          * ((minkowskiMatrix μ μ : ℂ)
              * ((2 * KroneckerDelta.kroneckerDelta k μ : ℕ) : ℂ)) := by
    intro k
    rw [Matrix.trace_smul, trace_pauli_pauliBar, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Finset.sum_eq_single μ]
  · simp [KroneckerDelta.kroneckerDelta]
    ring
  · intro k _ hk
    simp [KroneckerDelta.kroneckerDelta, hk]
  · simp

/-- The bottom-left gamma block transforms by the Lorentz group. -/
theorem gamma_bottomLeft (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : STIdx) :
    (S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹
      = ∑ ν, ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ ν : ℂ)
          • (PauliMatrix.pauliSelfAdjoint' ν).1 := by
  set Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)
      := ⟨(S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹,
          bottomLeft_selfAdjoint S μ⟩ with hY
  have hYval : (Y : Matrix (Fin 2) (Fin 2) ℂ)
      = (S.1⁻¹).conjTranspose * (PauliMatrix.pauliSelfAdjoint' μ).1 * S.1⁻¹ := rfl
  have hcoeff : ∀ j : STIdx, PauliMatrix.pauliCoeff Y j
      = (Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ := by
    intro j
    rw [pauliCoeff_eq, hYval, trace_pauli_bottomLeft]
    have hre : (2 * ((Lorentz.SL2C.toLorentzGroup S).1 j μ : ℂ)
          * (minkowskiMatrix μ μ : ℂ)).re
        = 2 * (Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ := by
      rw [show (2 * ((Lorentz.SL2C.toLorentzGroup S).1 j μ : ℂ)
            * (minkowskiMatrix μ μ : ℂ))
          = ((2 * (Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ : ℝ) : ℂ) by
        push_cast
        ring]
      rw [Complex.ofReal_re]
    rw [hre]
    ring
  have hexpand : (Y : Matrix (Fin 2) (Fin 2) ℂ)
      = ∑ j, ((Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ : ℝ)
          • PauliMatrix.pauliMatrix j := by
    have h := PauliMatrix.sum_pauliCoeff Y
    have h2 := congrArg (fun X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) => X.1) h
    rw [selfAdjoint_coe_sum] at h2
    simp only [selfAdjoint.val_smul] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoeff]
    rfl
  rw [← hYval, hexpand]
  apply Finset.sum_congr rfl
  intro j _
  have hσ : PauliMatrix.pauliMatrix j
      = (minkowskiMatrix j j : ℂ) • (PauliMatrix.pauliSelfAdjoint' j).1 := by
    rw [pauliSelfAdjoint'_eq, smul_smul]
    rw [show ((minkowskiMatrix j j : ℂ) * (minkowskiMatrix j j : ℂ)) = 1 by
      rw [← Complex.ofReal_mul, minkowskiMatrix_sq, Complex.ofReal_one], one_smul]
  have hcoef : ((Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ : ℝ)
        * (minkowskiMatrix j j : ℂ)
      = ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ j : ℂ) := by
    have hinv : (Lorentz.SL2C.toLorentzGroup S⁻¹).1
        = ((Lorentz.SL2C.toLorentzGroup S)⁻¹ : LorentzGroup 3).1 := by
      rw [map_inv]
    rw [hinv, lorentz_inv_entry]
    push_cast
    ring
  rw [← Complex.coe_smul
    ((Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ)
    (PauliMatrix.pauliMatrix j), hσ, smul_smul]
  rw [show (((Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ : ℝ) : ℂ)
        * (minkowskiMatrix j j : ℂ)
      = ((Lorentz.SL2C.toLorentzGroup S).1 j μ * minkowskiMatrix μ μ : ℝ)
        * (minkowskiMatrix j j : ℂ) by
      push_cast
      ring]
  rw [hcoef]

/-- Reindexing commutes with matrix multiplication. -/
theorem reindex_mul (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (A * B)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv A
          * Matrix.reindex finSumFinEquiv finSumFinEquiv B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp finSumFinEquiv.symm _).symm

/-- A sum of scaled block matrices is the block matrix of the sums. -/
theorem fromBlocks_sum_smul (c : STIdx → ℂ) :
    (∑ ν, c ν • Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (PauliMatrix.pauliMatrix ν) (PauliMatrix.pauliSelfAdjoint' ν).1 0)
      = Matrix.fromBlocks 0 (∑ ν, c ν • PauliMatrix.pauliMatrix ν)
          (∑ ν, c ν • (PauliMatrix.pauliSelfAdjoint' ν).1) 0 := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sum_apply,
      Matrix.zero_apply, smul_zero, Finset.sum_const_zero, Matrix.smul_apply,
      Pi.smul_apply, Matrix.add_apply]

/-- The gamma intertwining at the matrix level. -/
theorem gamma_intertwining_matrix (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : STIdx) :
    LinearMap.toMatrix chiralBasis chiralBasis (Fermion.Dirac.rep S)
      * LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)
      * LinearMap.toMatrix chiralBasis chiralBasis (Fermion.Dirac.rep S⁻¹)
      = ∑ ν, ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ ν : ℂ)
          • LinearMap.toMatrix chiralBasis chiralBasis (gamma ν) := by
  have hinv2 : LinearMap.toMatrix chiralBasis chiralBasis (Fermion.Dirac.rep S⁻¹)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks S.1⁻¹ 0 0 S.1ᴴ) := by
    rw [rep_toMatrix_dirac, (sl_inv_coe S).symm]
    congr 2
    rw [Matrix.inv_eq_right_inv (sl_inv_mul_self S)]
  have hblocks : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S.1 0 0 (S.1⁻¹).conjTranspose)
      * Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 (PauliMatrix.pauliMatrix μ)
          (PauliMatrix.pauliSelfAdjoint' μ).1 0)
      * Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S.1⁻¹ 0 0 S.1ᴴ)
      = ∑ ν, ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ ν : ℂ)
          • Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks 0 (PauliMatrix.pauliMatrix ν)
                (PauliMatrix.pauliSelfAdjoint' ν).1 0) := by
    rw [← reindex_mul, ← reindex_mul, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [gamma_topRight, gamma_bottomLeft, ← fromBlocks_sum_smul,
      ← Matrix.coe_reindexLinearEquiv (R := ℂ), map_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [map_smul]
  rw [rep_toMatrix_dirac, gamma_toMatrix_blocks, hinv2, hblocks]
  simp only [gamma_toMatrix_blocks]

/-- The gamma intertwining: `S γ^μ S⁻¹ = ∑_ν (Λ⁻¹)^μ_ν γ^ν`. -/
theorem gamma_intertwining (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : STIdx) :
    Fermion.Dirac.rep S * gamma μ * Fermion.Dirac.rep S⁻¹
      = ∑ ν, ((Lorentz.SL2C.toLorentzGroup S⁻¹).1 μ ν : ℂ) • gamma ν := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_sum]
  simp only [map_smul]
  exact gamma_intertwining_matrix S μ

/-- The Dirac adjoint pulls the spinor action to the inverse on the second argument. -/
theorem diracAdjoint_rep_left (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (ψ φ : Dirac) :
    diracAdjoint (Fermion.Dirac.rep S ψ) φ
      = diracAdjoint ψ (Fermion.Dirac.rep S⁻¹ φ) := by
  have h : Fermion.Dirac.rep S (Fermion.Dirac.rep S⁻¹ φ) = φ := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  calc diracAdjoint (Fermion.Dirac.rep S ψ) φ
      = diracAdjoint (Fermion.Dirac.rep S ψ)
          (Fermion.Dirac.rep S (Fermion.Dirac.rep S⁻¹ φ)) := by rw [h]
    _ = diracAdjoint ψ (Fermion.Dirac.rep S⁻¹ φ) :=
        diracAdjoint_rep_invariant S ψ _

/-- The bilinear `ψ̄ γ^μ φ` transforms as a vector under the spinor action. -/
theorem diracAdjoint_gamma_rep (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (ψ φ : Dirac)
    (μ : STIdx) :
    diracAdjoint (Fermion.Dirac.rep S ψ) (gamma μ (Fermion.Dirac.rep S φ))
      = ∑ ρ, ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ)
          • diracAdjoint ψ (gamma ρ φ) := by
  rw [diracAdjoint_rep_left]
  have hinter : Fermion.Dirac.rep S⁻¹ (gamma μ (Fermion.Dirac.rep S φ))
      = ∑ ρ, ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ) • gamma ρ φ := by
    have h := gamma_intertwining S⁻¹ μ
    rw [inv_inv] at h
    have happ := congrFun (congrArg DFunLike.coe h) φ
    simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] using happ
  rw [hinter, map_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [map_smul]

/-- The fermion kinetic term is Lorentz invariant. -/
theorem fermionKineticTerm_lorentz_invariant {m n : ℕ} (f : StructureConstants m)
    (rep : Representation n f) (g : ℝ) (gcfg : GaugeConfig m) (fcfg : FermionConfig n)
    (Λ : LorentzGroup 3) (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1) :
    fermionKineticTerm f rep g (lorentzTransform Λ gcfg) (fermionConfigLorentz S Λ fcfg)
      = fermionKineticTerm f rep g gcfg fcfg := by
  have hterm : ∀ (i : Fin n) (μ : STIdx),
      diracAdjoint ((fermionConfigLorentz S Λ fcfg).ψ i)
          (gamma μ (covDeriv f rep g (lorentzTransform Λ gcfg)
            (fermionConfigLorentz S Λ fcfg) i μ))
        = ∑ ν, ∑ ρ, ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
            • diracAdjoint (fcfg.ψ i) (gamma ρ (covDeriv f rep g gcfg fcfg i ν)) := by
    intro i μ
    show diracAdjoint (Fermion.Dirac.rep S (fcfg.ψ i))
        (gamma μ (covDeriv f rep g (lorentzTransform Λ gcfg)
          (fermionConfigLorentz S Λ fcfg) i μ)) = _
    rw [covDeriv_lorentz, map_sum]
    simp only [map_smul, map_sum, diracAdjoint_gamma_rep, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro ρ _
    rw [smul_smul]
  show Complex.I * ∑ i, ∑ μ, diracAdjoint ((fermionConfigLorentz S Λ fcfg).ψ i)
        (gamma μ (covDeriv f rep g (lorentzTransform Λ gcfg)
          (fermionConfigLorentz S Λ fcfg) i μ))
      = Complex.I * ∑ i, ∑ μ, diracAdjoint (fcfg.ψ i)
          (gamma μ (covDeriv f rep g gcfg fcfg i μ))
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => hterm i μ))]
  -- collapse the μ sum using the contraction
  have hcollapse : ∀ (i : Fin n) (ν ρ : STIdx),
      (∑ μ, ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
        • diracAdjoint (fcfg.ψ i) (gamma ρ (covDeriv f rep g gcfg fcfg i ν)))
      = (if ν = ρ then (1 : ℂ) else 0)
        • diracAdjoint (fcfg.ψ i) (gamma ρ (covDeriv f rep g gcfg fcfg i ν)) := by
    intro i ν ρ
    rw [← Finset.sum_smul, lorentz_contraction Λ S h]
  -- swap the sums to bring μ innermost, then collapse
  rw [show (∑ i, ∑ μ, ∑ ν, ∑ ρ, ((Λ.1 μ ν : ℂ)
          * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (fcfg.ψ i) (gamma ρ (covDeriv f rep g gcfg fcfg i ν)))
      = ∑ i, ∑ ν, ∑ ρ, ∑ μ, ((Λ.1 μ ν : ℂ)
          * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (fcfg.ψ i) (gamma ρ (covDeriv f rep g gcfg fcfg i ν)) by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    rw [Finset.sum_comm]]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun ν _ => Finset.sum_congr rfl (fun ρ _ => hcollapse i ν ρ)))]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The multi-factor fermion Lorentz transform

The spinor Lorentz action extends to the multi-factor fermion sectors:
each Dirac spinor in the field configuration transforms by `rep S`,
each derivative as a covector, and the three gauge configurations as
covectors by `Λ`. The internal (colour/weak) indices are untouched by
the spinor action, so the multi-factor covariant derivative transforms
as a covector, and the multi-factor kinetic term is invariant. -/

/-- The Lorentz transform of a multi-factor fermion field configuration:
    each spinor transforms by the SL(2,ℂ) action and each derivative as
    a covector. -/
noncomputable def fullFermionFieldConfigLorentz {c w : ℕ}
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Λ : Matrix STIdx STIdx ℝ)
    (fcfg : FermionFieldConfig (Fin c × Fin w)) : FermionFieldConfig (Fin c × Fin w) where
  ψ ij := Fermion.Dirac.rep S (fcfg.ψ ij)
  dψ ij μ := ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fcfg.dψ ij ν)

/-- The Lorentz transform of a full fermion sector: the gauge
    configurations transform as covectors by `Λ`, the field
    configuration by the spinor action `S`; representations, couplings,
    hypercharge and Yukawa coupling are unchanged. -/
noncomputable def fullFermionSectorLorentz
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Λ : Matrix STIdx STIdx ℝ)
    (s : FullFermionSector) : FullFermionSector where
  field := s.field
  generation := s.generation
  f3 := s.f3
  rep3 := s.rep3
  g3 := s.g3
  Gcfg := lorentzTransform Λ s.Gcfg
  f2 := s.f2
  rep2 := s.rep2
  g2 := s.g2
  Wcfg := lorentzTransform Λ s.Wcfg
  hypercharge := s.hypercharge
  g1 := s.g1
  Bcfg := lorentzTransform Λ s.Bcfg
  fcfg := fullFermionFieldConfigLorentz S Λ s.fcfg
  yukawa := s.yukawa

/-- The multi-factor covariant derivative transforms as a covector. -/
theorem fullSectorCovDeriv_lorentz (s : FullFermionSector)
    (Λ : Matrix STIdx STIdx ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ij : Fin (colorDim s.field) × Fin (weakDim s.field)) (μ : STIdx) :
    fullSectorCovDeriv (fullFermionSectorLorentz S Λ s) ij μ
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fullSectorCovDeriv s ij ν) := by
  have hgauge3 : ∀ a : Fin 8, ∀ i' : Fin (colorDim s.field),
      (Complex.I * (s.g3 : ℂ) * ((lorentzTransform Λ s.Gcfg).A a μ : ℂ)
          * s.rep3.T a ij.1 i')
          • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ) * s.rep3.T a ij.1 i')
                • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩)) := by
    intro a i'
    show (Complex.I * (s.g3 : ℂ) * ((∑ ν, Λ μ ν * s.Gcfg.A a ν : ℝ) : ℂ)
          * s.rep3.T a ij.1 i')
          • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ) * s.rep3.T a ij.1 i')
                • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩))
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [show Complex.I * (s.g3 : ℂ) * ((Λ μ ν : ℂ) * (s.Gcfg.A a ν : ℂ))
          * s.rep3.T a ij.1 i'
        = (Λ μ ν : ℂ) * (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ)
          * s.rep3.T a ij.1 i') by ring,
      mul_smul]
  have hS3 : ∀ ν : STIdx, Fermion.Dirac.rep S
        (∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ)
          * s.rep3.T a ij.1 i') • s.fcfg.ψ ⟨i', ij.2⟩)
      = ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ)
          * s.rep3.T a ij.1 i') • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩) := by
    intro ν
    simp only [map_sum, map_smul]
  have hgaugesum3 : (∑ a, ∑ i', (Complex.I * (s.g3 : ℂ)
        * ((lorentzTransform Λ s.Gcfg).A a μ : ℂ) * s.rep3.T a ij.1 i')
        • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩))
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S
          (∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a ν : ℂ)
            * s.rep3.T a ij.1 i') • s.fcfg.ψ ⟨i', ij.2⟩) := by
    simp only [hgauge3]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    simp only [← Finset.smul_sum]
    simp only [hS3]
  have hgauge2 : ∀ a : Fin 3, ∀ j' : Fin (weakDim s.field),
      (Complex.I * (s.g2 : ℂ) * ((lorentzTransform Λ s.Wcfg).A a μ : ℂ)
          * s.rep2.T a ij.2 j')
          • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ) * s.rep2.T a ij.2 j')
                • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩)) := by
    intro a j'
    show (Complex.I * (s.g2 : ℂ) * ((∑ ν, Λ μ ν * s.Wcfg.A a ν : ℝ) : ℂ)
          * s.rep2.T a ij.2 j')
          • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ) * s.rep2.T a ij.2 j')
                • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩))
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [show Complex.I * (s.g2 : ℂ) * ((Λ μ ν : ℂ) * (s.Wcfg.A a ν : ℂ))
          * s.rep2.T a ij.2 j'
        = (Λ μ ν : ℂ) * (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ)
          * s.rep2.T a ij.2 j') by ring,
      mul_smul]
  have hS2 : ∀ ν : STIdx, Fermion.Dirac.rep S
        (∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ)
          * s.rep2.T a ij.2 j') • s.fcfg.ψ ⟨ij.1, j'⟩)
      = ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ)
          * s.rep2.T a ij.2 j') • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩) := by
    intro ν
    simp only [map_sum, map_smul]
  have hgaugesum2 : (∑ a, ∑ j', (Complex.I * (s.g2 : ℂ)
        * ((lorentzTransform Λ s.Wcfg).A a μ : ℂ) * s.rep2.T a ij.2 j')
        • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩))
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S
          (∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a ν : ℂ)
            * s.rep2.T a ij.2 j') • s.fcfg.ψ ⟨ij.1, j'⟩) := by
    simp only [hgauge2]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    simp only [← Finset.smul_sum]
    simp only [hS2]
  have hgauge1 :
      (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * ((lorentzTransform Λ s.Bcfg).A 0 μ : ℂ))
          • Fermion.Dirac.rep S (s.fcfg.ψ ij)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 ν : ℂ))
                • Fermion.Dirac.rep S (s.fcfg.ψ ij)) := by
    show (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * ((∑ ν, Λ μ ν * s.Bcfg.A 0 ν : ℝ) : ℂ))
          • Fermion.Dirac.rep S (s.fcfg.ψ ij)
        = ∑ ν, (Λ μ ν : ℂ)
            • ((Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 ν : ℂ))
                • Fermion.Dirac.rep S (s.fcfg.ψ ij))
    push_cast
    rw [Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ν _
    rw [show Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * ((Λ μ ν : ℂ) * (s.Bcfg.A 0 ν : ℂ))
        = (Λ μ ν : ℂ) * (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * (s.Bcfg.A 0 ν : ℂ)) by ring,
      mul_smul]
  have hS1 : ∀ ν : STIdx, Fermion.Dirac.rep S
        ((Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 ν : ℂ))
          • s.fcfg.ψ ij)
      = (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 ν : ℂ))
          • Fermion.Dirac.rep S (s.fcfg.ψ ij) := by
    intro ν
    exact map_smul _ _ _
  have hgaugesum1 : (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
        * ((lorentzTransform Λ s.Bcfg).A 0 μ : ℂ))
        • Fermion.Dirac.rep S (s.fcfg.ψ ij)
      = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S
          ((Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 ν : ℂ))
            • s.fcfg.ψ ij) := by
    rw [hgauge1]
    apply Finset.sum_congr rfl
    intro ν _
    rw [hS1]
  show (fullFermionSectorLorentz S Λ s).fcfg.dψ ij μ
      - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * ((lorentzTransform Λ s.Gcfg).A a μ : ℂ)
          * s.rep3.T a ij.1 i') • (fullFermionSectorLorentz S Λ s).fcfg.ψ ⟨i', ij.2⟩
      - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * ((lorentzTransform Λ s.Wcfg).A a μ : ℂ)
          * s.rep2.T a ij.2 j') • (fullFermionSectorLorentz S Λ s).fcfg.ψ ⟨ij.1, j'⟩
      - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * ((lorentzTransform Λ s.Bcfg).A 0 μ : ℂ))
          • (fullFermionSectorLorentz S Λ s).fcfg.ψ ij
    = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fullSectorCovDeriv s ij ν)
  show (∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (s.fcfg.dψ ij ν))
      - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * ((lorentzTransform Λ s.Gcfg).A a μ : ℂ)
          * s.rep3.T a ij.1 i') • Fermion.Dirac.rep S (s.fcfg.ψ ⟨i', ij.2⟩)
      - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * ((lorentzTransform Λ s.Wcfg).A a μ : ℂ)
          * s.rep2.T a ij.2 j') • Fermion.Dirac.rep S (s.fcfg.ψ ⟨ij.1, j'⟩)
      - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ)
          * ((lorentzTransform Λ s.Bcfg).A 0 μ : ℂ))
          • Fermion.Dirac.rep S (s.fcfg.ψ ij)
    = ∑ ν, (Λ μ ν : ℂ) • Fermion.Dirac.rep S (fullSectorCovDeriv s ij ν)
  rw [hgaugesum3, hgaugesum2, hgaugesum1, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  rw [← smul_sub, ← smul_sub, ← smul_sub, ← map_sub, ← map_sub, ← map_sub]
  rfl

/-- The multi-factor fermion kinetic term is Lorentz invariant. -/
theorem fullFermionKineticTerm_lorentz_invariant (s : FullFermionSector)
    (Λ : LorentzGroup 3) (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1) :
    fullFermionKineticTerm (fullFermionSectorLorentz S Λ s) = fullFermionKineticTerm s := by
  have hterm : ∀ (ij : Fin (colorDim s.field) × Fin (weakDim s.field)) (μ : STIdx),
      diracAdjoint ((fullFermionSectorLorentz S Λ s).fcfg.ψ ij)
          (gamma μ (fullSectorCovDeriv (fullFermionSectorLorentz S Λ s) ij μ))
        = ∑ ν, ∑ ρ, ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
            • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)) := by
    intro ij μ
    show diracAdjoint (Fermion.Dirac.rep S (s.fcfg.ψ ij))
        (gamma μ (fullSectorCovDeriv (fullFermionSectorLorentz S Λ s) ij μ)) = _
    rw [fullSectorCovDeriv_lorentz, map_sum]
    simp only [map_smul, map_sum, diracAdjoint_gamma_rep, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro ρ _
    rw [smul_smul]
  show Complex.I * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        diracAdjoint ((fullFermionSectorLorentz S Λ s).fcfg.ψ ij)
          (gamma μ (fullSectorCovDeriv (fullFermionSectorLorentz S Λ s) ij μ))
      = Complex.I * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
          diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
  have hcollapse : ∀ (ij : Fin (colorDim s.field) × Fin (weakDim s.field)) (ν ρ : STIdx),
      (∑ μ, ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
        • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)))
      = (if ν = ρ then (1 : ℂ) else 0)
        • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)) := by
    intro ij ν ρ
    rw [← Finset.sum_smul, lorentz_contraction Λ S h]
  have hrewrite : (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        diracAdjoint ((fullFermionSectorLorentz S Λ s).fcfg.ψ ij)
          (gamma μ (fullSectorCovDeriv (fullFermionSectorLorentz S Λ s) ij μ)))
      = ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ, ∑ ν, ∑ ρ,
          ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)) := by
    apply Finset.sum_congr rfl
    intro ij _
    apply Finset.sum_congr rfl
    intro μ _
    exact hterm ij μ
  have hswap : (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ, ∑ ν, ∑ ρ,
          ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)))
      = ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ ν, ∑ ρ, ∑ μ,
          ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)) := by
    apply Finset.sum_congr rfl
    intro ij _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    rw [Finset.sum_comm]
  have hcollapse' : (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ ν, ∑ ρ, ∑ μ,
          ((Λ.1 μ ν : ℂ) * ((Lorentz.SL2C.toLorentzGroup S).1 μ ρ : ℂ))
          • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)))
      = ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ ν, ∑ ρ,
          (if ν = ρ then (1 : ℂ) else 0)
          • diracAdjoint (s.fcfg.ψ ij) (gamma ρ (fullSectorCovDeriv s ij ν)) := by
    apply Finset.sum_congr rfl
    intro ij _
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro ρ _
    exact hcollapse ij ν ρ
  rw [hrewrite, hswap, hcollapse']
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The multi-factor fermion mass term is Lorentz invariant: the Dirac
    adjoint bilinear is invariant under the spinor action, and the
    Yukawa mass coefficient is unchanged. No contraction condition is
    needed. -/
theorem fullFermionMassTerm_lorentz_invariant (s : FullFermionSector) (v : ℝ)
    (Λ : Matrix STIdx STIdx ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    fullFermionMassTerm (fullFermionSectorLorentz S Λ s) v = fullFermionMassTerm s v := by
  show -((yukawaMass s.yukawa v : ℝ) : ℂ)
        * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
          diracAdjoint (Fermion.Dirac.rep S (s.fcfg.ψ ij))
            (Fermion.Dirac.rep S (s.fcfg.ψ ij))
      = -((yukawaMass s.yukawa v : ℝ) : ℂ)
        * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
          diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij)
  congr 1
  apply Finset.sum_congr rfl
  intro ij _
  exact diracAdjoint_rep_invariant S _ _

/-- The Lorentz transform of a multi-factor fermion field configuration
    preserves the zero configuration. -/
theorem fullFermionFieldConfigLorentz_zero {c w : ℕ}
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Λ : Matrix STIdx STIdx ℝ) :
    fullFermionFieldConfigLorentz S Λ (FermionFieldConfig.zero (Fin c × Fin w))
      = FermionFieldConfig.zero (Fin c × Fin w) := by
  unfold fullFermionFieldConfigLorentz FermionFieldConfig.zero
  rw [FermionFieldConfig.mk.injEq]
  constructor
  · funext ij
    exact map_zero _
  · funext ij μ
    simp

#print axioms covDeriv_lorentz
#print axioms diracAdjoint_rep_invariant
#print axioms rep_toMatrix_dirac
#print axioms lorentz_contraction
#print axioms gamma_intertwining
#print axioms fermionKineticTerm_lorentz_invariant
#print axioms fullSectorCovDeriv_lorentz
#print axioms fullFermionKineticTerm_lorentz_invariant
#print axioms fullFermionMassTerm_lorentz_invariant
#print axioms fullFermionFieldConfigLorentz_zero

end SMLib
