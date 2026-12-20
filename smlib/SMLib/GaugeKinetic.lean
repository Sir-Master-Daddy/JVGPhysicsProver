import Physlib.Relativity.LorentzGroup.Basic
import Physlib.Relativity.MinkowskiMatrix
import SMLib.Gauge
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace SMLib

open Matrix
open minkowskiMatrix
open LorentzGroup

/-! ### Spacetime indices -/

/-- Spacetime indices in 3+1 dimensions, matching PhysLib's convention
    (`Fin 1` for time, `Fin 3` for space). -/
abbrev STIdx := Fin 1 ⊕ Fin 3

/-! ### Structure constants -/

/-- Structure constants of a Lie algebra: a totally antisymmetric
    3-tensor satisfying the Jacobi identity. The index `m` is the
    dimension of the algebra (8 for `𝔰𝔲(3)`, 3 for `𝔰𝔲(2)`, 1 for
    `𝔲(1)`). -/
structure StructureConstants (m : ℕ) where
  f : Fin m → Fin m → Fin m → ℝ
  antisymm12 : ∀ a b c, f a b c = -f b a c
  antisymm23 : ∀ a b c, f a b c = -f a c b
  jacobi : ∀ a b c d, ∑ e, (f a d e * f b c e + f b d e * f c a e
    + f c d e * f a b e) = 0

/-- The Levi-Civita symbol on `Fin 3`, as integers:
    `ε(i,j,k) = (i-j)(j-k)(k-i)/2`, with values in `{−1, 0, 1}`. -/
def eps3 (i j k : Fin 3) : ℤ :=
  ((i.val - j.val : ℤ) * (j.val - k.val : ℤ) * (k.val - i.val : ℤ)) / 2

/-- `ε` is antisymmetric in its first two indices. -/
theorem eps3_antisymm12 : ∀ i j k : Fin 3, eps3 i j k = -eps3 j i k := by decide

/-- `ε` is antisymmetric in its last two indices. -/
theorem eps3_antisymm23 : ∀ i j k : Fin 3, eps3 i j k = -eps3 i k j := by decide

/-- `ε` satisfies the Jacobi identity. -/
theorem eps3_jacobi : ∀ a b c d : Fin 3,
    ∑ e : Fin 3, (eps3 a d e * eps3 b c e + eps3 b d e * eps3 c a e
      + eps3 c d e * eps3 a b e) = 0 := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [eps3, Fin.sum_univ_three]

/-- The SU(2) structure constants `f^abc = ε^abc`. -/
noncomputable def su2StructureConstants : StructureConstants 3 where
  f a b c := (eps3 a b c : ℝ)
  antisymm12 a b c := by
    have h := eps3_antisymm12 a b c
    exact_mod_cast h
  antisymm23 a b c := by
    have h := eps3_antisymm23 a b c
    exact_mod_cast h
  jacobi a b c d := by
    have h := eps3_jacobi a b c d
    have h' : ∑ e : Fin 3, (((eps3 a d e : ℤ) : ℝ) * ((eps3 b c e : ℤ) : ℝ)
        + ((eps3 b d e : ℤ) : ℝ) * ((eps3 c a e : ℤ) : ℝ)
        + ((eps3 c d e : ℤ) : ℝ) * ((eps3 a b e : ℤ) : ℝ)) = 0 := by
      exact_mod_cast h
    exact h'

/-- The abelian structure constants (all zero): the U(1) case. -/
def zeroStructureConstants (m : ℕ) : StructureConstants m where
  f _ _ _ := 0
  antisymm12 _ _ _ := by simp
  antisymm23 _ _ _ := by simp
  jacobi _ _ _ _ := by simp

/-! ### Gauge field configurations -/

/-- A gauge field configuration at a point: the potential components
    `A^a_μ` and their derivatives `∂_μ A^a_ν`. The index `m` is the
    number of generators (8 for SU(3), 3 for SU(2), 1 for U(1)). -/
structure GaugeConfig (m : ℕ) where
  A : Fin m → STIdx → ℝ
  dA : Fin m → STIdx → STIdx → ℝ

/-- The zero configuration. -/
def GaugeConfig.zero (m : ℕ) : GaugeConfig m where
  A _ _ := 0
  dA _ _ _ := 0

/-! ### The field strength -/

/-- The field strength `F^a_μν = ∂_μ A^a_ν − ∂_ν A^a_μ
    + g f^abc A^b_μ A^c_ν`, as a matrix in the spacetime indices. -/
noncomputable def fieldStrength (g : ℝ) {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) : Fin m → Matrix STIdx STIdx ℝ :=
  fun a => Matrix.of fun μ ν =>
    cfg.dA a μ ν - cfg.dA a ν μ
      + g * ∑ b, ∑ c, f.f a b c * cfg.A b μ * cfg.A c ν

/-! ### Basic properties of the field strength -/

/-- The commutator part of the field strength is antisymmetric in the
    spacetime indices (it changes sign when `μ` and `ν` are swapped). -/
theorem fieldStrength_commutator_antisymm {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) (a : Fin m) (μ ν : STIdx) :
    (∑ b, ∑ c, f.f a b c * cfg.A b μ * cfg.A c ν)
      = -(∑ b, ∑ c, f.f a b c * cfg.A b ν * cfg.A c μ) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [f.antisymm23 a x y]
  ring

/-- The field strength is antisymmetric in its spacetime indices:
    `F^a_μν = −F^a_νμ`. -/
theorem fieldStrength_antisymm {g : ℝ} {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) (a : Fin m) (μ ν : STIdx) :
    fieldStrength g f cfg a μ ν = -fieldStrength g f cfg a ν μ := by
  show cfg.dA a μ ν - cfg.dA a ν μ
      + g * ∑ b, ∑ c, f.f a b c * cfg.A b μ * cfg.A c ν
    = -(cfg.dA a ν μ - cfg.dA a μ ν
      + g * ∑ b, ∑ c, f.f a b c * cfg.A b ν * cfg.A c μ)
  rw [fieldStrength_commutator_antisymm f cfg a μ ν]
  ring

/-- The diagonal components of the field strength vanish. -/
theorem fieldStrength_diag {g : ℝ} {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) (a : Fin m) (μ : STIdx) :
    fieldStrength g f cfg a μ μ = 0 := by
  have h : fieldStrength g f cfg a μ μ = -fieldStrength g f cfg a μ μ :=
    fieldStrength_antisymm f cfg a μ μ
  linarith

/-- In the abelian case (`f = 0`), the field strength reduces to the
    curl of the potential: `F_μν = ∂_μ A_ν − ∂_ν A_μ`. -/
theorem fieldStrength_abelian {g : ℝ} {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) (a : Fin m) (μ ν : STIdx)
    (hf : ∀ a b c, f.f a b c = 0) :
    fieldStrength g f cfg a μ ν = cfg.dA a μ ν - cfg.dA a ν μ := by
  show cfg.dA a μ ν - cfg.dA a ν μ
      + g * ∑ b, ∑ c, f.f a b c * cfg.A b μ * cfg.A c ν
    = cfg.dA a μ ν - cfg.dA a ν μ
  simp [hf]

/-- At zero coupling the field strength is the curl of the potential. -/
theorem fieldStrength_zero_coupling {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) (a : Fin m) (μ ν : STIdx) :
    fieldStrength 0 f cfg a μ ν = cfg.dA a μ ν - cfg.dA a ν μ := by
  show cfg.dA a μ ν - cfg.dA a ν μ
      + (0 : ℝ) * ∑ b, ∑ c, f.f a b c * cfg.A b μ * cfg.A c ν
    = cfg.dA a μ ν - cfg.dA a ν μ
  simp

/-- The field strength of the zero configuration vanishes. -/
theorem fieldStrength_zero {g : ℝ} {m : ℕ} (f : StructureConstants m) :
    fieldStrength g f (GaugeConfig.zero m) = 0 := by
  funext a μ ν
  show (0 : ℝ) - 0 + g * ∑ b, ∑ c, f.f a b c * (0 : ℝ) * (0 : ℝ) = 0
  simp

/-! ### Matrix helpers -/

/-- `(Λ * M * Λᵀ) μ ν` expanded into a double sum. -/
theorem mul_transpose_apply (Λ M : Matrix STIdx STIdx ℝ) (μ ν : STIdx) :
    (Λ * M * Λᵀ) μ ν = ∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * M ρ σ := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Reordering a 4-fold sum: `(b,c,σ,ρ)` to `(ρ,σ,b,c)`, where the
    first two indices range over `ι` and the last two over `κ`. -/
lemma sum4_rotate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → ι → κ → κ → ℝ) :
    (∑ b, ∑ c, ∑ σ, ∑ ρ, T b c σ ρ) = ∑ ρ, ∑ σ, ∑ b, ∑ c, T b c σ ρ := by
  have s1 : (∑ b, ∑ c, ∑ σ, ∑ ρ, T b c σ ρ) = ∑ b, ∑ c, ∑ ρ, ∑ σ, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    exact Finset.sum_comm
  have s2 : (∑ b, ∑ c, ∑ ρ, ∑ σ, T b c σ ρ) = ∑ b, ∑ ρ, ∑ c, ∑ σ, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro b _
    exact Finset.sum_comm
  have s3 : (∑ b, ∑ ρ, ∑ c, ∑ σ, T b c σ ρ) = ∑ ρ, ∑ b, ∑ c, ∑ σ, T b c σ ρ :=
    Finset.sum_comm
  have s4 : (∑ ρ, ∑ b, ∑ c, ∑ σ, T b c σ ρ) = ∑ ρ, ∑ c, ∑ b, ∑ σ, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro ρ _
    exact Finset.sum_comm
  have s5 : (∑ ρ, ∑ c, ∑ b, ∑ σ, T b c σ ρ) = ∑ ρ, ∑ c, ∑ σ, ∑ b, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro c _
    exact Finset.sum_comm
  have s6 : (∑ ρ, ∑ c, ∑ σ, ∑ b, T b c σ ρ) = ∑ ρ, ∑ σ, ∑ c, ∑ b, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro ρ _
    exact Finset.sum_comm
  have s7 : (∑ ρ, ∑ σ, ∑ c, ∑ b, T b c σ ρ) = ∑ ρ, ∑ σ, ∑ b, ∑ c, T b c σ ρ := by
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    exact Finset.sum_comm
  rw [s1, s2, s3, s4, s5, s6, s7]

/-! ### Lorentz transformations -/

/-- The Lorentz transform of a gauge configuration: `A` transforms as a
    vector and `dA` as a `(0,2)` tensor. -/
noncomputable def lorentzTransform (Λ : Matrix STIdx STIdx ℝ) {m : ℕ}
    (cfg : GaugeConfig m) : GaugeConfig m where
  A a μ := ∑ ν, Λ μ ν * cfg.A a ν
  dA a μ ν := ∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * cfg.dA a ρ σ

/-- The field strength transforms as a `(0,2)` tensor under Lorentz
    transformations: `F' = Λ F Λᵀ`. -/
theorem fieldStrength_lorentzTransform (Λ : Matrix STIdx STIdx ℝ) (g : ℝ) {m : ℕ}
    (f : StructureConstants m) (cfg : GaugeConfig m) (a : Fin m) :
    fieldStrength g f (lorentzTransform Λ cfg) a
      = Λ * fieldStrength g f cfg a * Λᵀ := by
  ext μ ν
  show (∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * cfg.dA a ρ σ)
      - (∑ ρ, ∑ σ, Λ ν ρ * Λ μ σ * cfg.dA a ρ σ)
      + g * ∑ b, ∑ c, f.f a b c * (∑ ρ, Λ μ ρ * cfg.A b ρ)
          * (∑ σ, Λ ν σ * cfg.A c σ)
    = (Λ * fieldStrength g f cfg a * Λᵀ) μ ν
  have hR : (Λ * fieldStrength g f cfg a * Λᵀ) μ ν
      = ∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * (cfg.dA a ρ σ - cfg.dA a σ ρ
          + g * ∑ b, ∑ c, f.f a b c * cfg.A b ρ * cfg.A c σ) := by
    rw [mul_transpose_apply]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    rfl
  rw [hR]
  have h2 : (∑ ρ, ∑ σ, Λ ν ρ * Λ μ σ * cfg.dA a ρ σ)
      = ∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * cfg.dA a σ ρ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    ring
  rw [h2]
  have h3 : g * ∑ b, ∑ c, f.f a b c * (∑ ρ, Λ μ ρ * cfg.A b ρ)
        * (∑ σ, Λ ν σ * cfg.A c σ)
      = ∑ ρ, ∑ σ, Λ μ ρ * Λ ν σ * (g * ∑ b, ∑ c, f.f a b c * cfg.A b ρ * cfg.A c σ) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum4_rotate]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [h3]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ρ _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _
  ring

/-! ### The kinetic term -/

/-- The gauge kinetic term `−¼ Σ_a Tr(F^a η F^{aT} η)`, i.e.
    `−¼ F^a_μν F^{aμν}` summed over the gauge factors. -/
noncomputable def gaugeKineticTerm (g : ℝ) {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) : ℝ :=
  -1/4 * ∑ a, (fieldStrength g f cfg a * η * (fieldStrength g f cfg a)ᵀ * η).trace

/-- The trace form equals the component-sum form:
    `Tr(F η Fᵀ η) = Σ_{μ,ν} F_μν (η F η)_μν`. (The metric is written
    as `minkowskiMatrix (d := 3)` where it is applied to indices:
    the bare notation `η` needs its dimension inferred from a
    neighbouring factor.) -/
theorem trace_F_eta_FT_eta (F : Matrix STIdx STIdx ℝ) :
    (F * η * Fᵀ * η).trace
      = ∑ μ, ∑ ν, F μ ν * ((minkowskiMatrix (d := 3)) * F
          * (minkowskiMatrix (d := 3))) μ ν := by
  have h1 : (F * η * Fᵀ * η).trace
      = (Fᵀ * ((minkowskiMatrix (d := 3)) * F * (minkowskiMatrix (d := 3)))).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace]
  simp only [Matrix.diag]
  have hexpand : ∀ μ : STIdx,
      (Fᵀ * ((minkowskiMatrix (d := 3)) * F * (minkowskiMatrix (d := 3)))) μ μ
        = ∑ ν, F ν μ * ((minkowskiMatrix (d := 3)) * F
            * (minkowskiMatrix (d := 3))) ν μ := by
    intro μ
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  rw [Finset.sum_congr rfl (fun μ _ => hexpand μ)]
  rw [Finset.sum_comm]

/-- The kinetic term in component form: `−¼ Σ_{a,μ,ν} F^a_μν F^{aμν}`. -/
theorem gaugeKineticTerm_eq_sum {g : ℝ} {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) :
    gaugeKineticTerm g f cfg
      = -1/4 * ∑ a, ∑ μ, ∑ ν,
        fieldStrength g f cfg a μ ν
          * ((minkowskiMatrix (d := 3)) * fieldStrength g f cfg a
              * (minkowskiMatrix (d := 3))) μ ν := by
  unfold gaugeKineticTerm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact trace_F_eta_FT_eta _

/-- The kinetic term of the zero configuration vanishes. -/
theorem gaugeKineticTerm_zero {g : ℝ} {m : ℕ} (f : StructureConstants m) :
    gaugeKineticTerm g f (GaugeConfig.zero m) = 0 := by
  unfold gaugeKineticTerm
  rw [fieldStrength_zero]
  simp

/-- The contraction `Tr(F η Fᵀ η)` is invariant under `F ↦ Λ F Λᵀ`
    for `Λ` in the Lorentz group. -/
theorem trace_lorentz_invariant {Λ : Matrix STIdx STIdx ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) (F : Matrix STIdx STIdx ℝ) :
    ((Λ * F * Λᵀ) * η * (Λ * F * Λᵀ)ᵀ * η).trace
      = (F * η * Fᵀ * η).trace := by
  have hη : Λᵀ * η * Λ = η :=
    (LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ).mp hΛ
  have hT : (Λ * F * Λᵀ)ᵀ = Λ * Fᵀ * Λᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hhelp : ∀ X : Matrix STIdx STIdx ℝ,
      Λᵀ * (η * (Λ * X)) = η * X := by
    intro X
    have e : Λᵀ * (η * (Λ * X)) = (Λᵀ * η * Λ) * X := by
      simp only [Matrix.mul_assoc]
    rw [e, hη]
  have h1 : Λ * F * Λᵀ * η * (Λ * Fᵀ * Λᵀ) * η
      = Λ * (F * η * Fᵀ) * (Λᵀ * η) := by
    have e1 : Λ * F * Λᵀ * η * (Λ * Fᵀ * Λᵀ) * η
        = Λ * (F * (Λᵀ * (η * (Λ * (Fᵀ * (Λᵀ * η)))))) := by
      simp only [Matrix.mul_assoc]
    have e2 : Λ * (F * η * Fᵀ) * (Λᵀ * η)
        = Λ * (F * (η * (Fᵀ * (Λᵀ * η)))) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hhelp]
  rw [hT]
  calc (Λ * F * Λᵀ * η * (Λ * Fᵀ * Λᵀ) * η).trace
      = (Λ * (F * η * Fᵀ) * (Λᵀ * η)).trace := by rw [h1]
    _ = ((Λᵀ * η) * Λ * (F * η * Fᵀ)).trace := Matrix.trace_mul_cycle _ _ _
    _ = (η * (F * η * Fᵀ)).trace := by rw [hη]
    _ = ((F * η * Fᵀ) * η).trace := Matrix.trace_mul_comm _ _
    _ = (F * η * Fᵀ * η).trace := rfl

/-- The gauge kinetic term is Lorentz invariant: transforming the
    configuration by a Lorentz transformation leaves it unchanged. -/
theorem gaugeKineticTerm_lorentz_invariant {g : ℝ} {m : ℕ} (f : StructureConstants m)
    (cfg : GaugeConfig m) {Λ : Matrix STIdx STIdx ℝ} (hΛ : Λ ∈ LorentzGroup 3) :
    gaugeKineticTerm g f (lorentzTransform Λ cfg) = gaugeKineticTerm g f cfg := by
  unfold gaugeKineticTerm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [fieldStrength_lorentzTransform Λ g f cfg a]
  exact trace_lorentz_invariant hΛ _

/-! ### Axiom audit -/

#print axioms eps3_antisymm12
#print axioms eps3_antisymm23
#print axioms eps3_jacobi
#print axioms fieldStrength_commutator_antisymm
#print axioms fieldStrength_antisymm
#print axioms fieldStrength_diag
#print axioms fieldStrength_abelian
#print axioms fieldStrength_zero_coupling
#print axioms fieldStrength_zero
#print axioms fieldStrength_lorentzTransform
#print axioms trace_F_eta_FT_eta
#print axioms gaugeKineticTerm_eq_sum
#print axioms gaugeKineticTerm_zero
#print axioms trace_lorentz_invariant
#print axioms gaugeKineticTerm_lorentz_invariant

end SMLib
