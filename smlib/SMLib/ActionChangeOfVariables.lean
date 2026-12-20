import SMLib.Noether
import SMLib.Lagrangian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Invariance of the spacetime action under a Lorentz change of variables

The spacetime-level consequence of the Lorentz invariance of the assembled
Lagrangian `lagrangianSM` that `SMLib/Noether.lean` leaves open: the
*action* `smAction` — the Bochner integral of `lagrangianSM` over a region
— is invariant when the region and the field are both transformed by a
Lorentz transformation. This closes the explicit gap stated in
`SMLib/Noether.lean` ("the Jacobian-1 change of variables for the Lorentz
action on spacetime is measure theory not in the library").

## Scope and conventions

Spacetime points are `STIdx → ℝ` (`STIdx = Fin 1 ⊕ Fin 3`), with Lebesgue
measure `volume`. The Lorentz action on a point is matrix-vector
multiplication by the Lorentz matrix `Λ.1`. The field transforms as
`F' x = smConfigLorentz Λ S (F (Λ⁻¹ • x))`: the transformed field at `x`
is the Lorentz-transformed configuration of the original field at the
preimage point. The theorem is

  `smAction (Λ • R) F' = smAction R F`,

proved in the usual stages: (A) the action on points, (B) the Jacobian-1
fact `|det Λ| = 1`, (C) the action preserves Lebesgue measure, (D) the
change of variables for the set integral, using the pointwise invariance
of the integrand (`lagrangianSM_integrand_invariant`).

No numerical result is claimed as a Lean theorem. RGEs are out of scope.
-/

namespace SMLib

open MeasureTheory
open Matrix

/-! ## A. The Lorentz action on spacetime points -/

/-- The Lorentz action on a spacetime point: matrix-vector multiplication
    by the Lorentz matrix. -/
noncomputable def lorentzAct (Λ : LorentzGroup 3) : (STIdx → ℝ) → (STIdx → ℝ) :=
  Matrix.toLin' Λ.1

/-- The action is matrix-vector multiplication. -/
lemma lorentzAct_apply (Λ : LorentzGroup 3) (x : STIdx → ℝ) :
    lorentzAct Λ x = Λ.1 *ᵥ x :=
  Matrix.toLin'_apply Λ.1 x

/-- The identity acts trivially. -/
lemma lorentzAct_one (x : STIdx → ℝ) : lorentzAct 1 x = x := by
  rw [lorentzAct_apply]
  show (1 : Matrix STIdx STIdx ℝ) *ᵥ x = x
  exact Matrix.one_mulVec x

/-- The action is a group action: acting by `Λ * Λ'` is acting by `Λ'`
    then by `Λ`. -/
lemma lorentzAct_mul (Λ Λ' : LorentzGroup 3) (x : STIdx → ℝ) :
    lorentzAct (Λ * Λ') x = lorentzAct Λ (lorentzAct Λ' x) := by
  have hmul : (Λ * Λ' : LorentzGroup 3).1 = Λ.1 * Λ'.1 := rfl
  rw [lorentzAct_apply, lorentzAct_apply, lorentzAct_apply, Matrix.mulVec_mulVec, hmul]

/-- Acting by `Λ` and then by its inverse returns the point. -/
lemma lorentzAct_inv_act (Λ : LorentzGroup 3) (x : STIdx → ℝ) :
    lorentzAct Λ⁻¹ (lorentzAct Λ x) = x := by
  have hinv : (Λ⁻¹ : LorentzGroup 3).1 = minkowskiMatrix.dual Λ.1 := rfl
  rw [lorentzAct_apply, lorentzAct_apply, Matrix.mulVec_mulVec, hinv,
    LorentzGroup.mem_iff_dual_mul_self.mp Λ.2, Matrix.one_mulVec]

/-- Acting by the inverse and then by `Λ` returns the point. -/
lemma lorentzAct_act_inv (Λ : LorentzGroup 3) (x : STIdx → ℝ) :
    lorentzAct Λ (lorentzAct Λ⁻¹ x) = x := by
  have hinv : (Λ⁻¹ : LorentzGroup 3).1 = minkowskiMatrix.dual Λ.1 := rfl
  rw [lorentzAct_apply, lorentzAct_apply, Matrix.mulVec_mulVec, hinv,
    LorentzGroup.mem_iff_self_mul_dual.mp Λ.2, Matrix.one_mulVec]

/-! ## B. The Jacobian-1 fact -/

/-- Every Lorentz matrix has determinant `1` or `-1`. -/
lemma lorentz_det_eq_one_or_neg_one (Λ : LorentzGroup 3) :
    Λ.1.det = 1 ∨ Λ.1.det = -1 :=
  LorentzGroup.det_eq_one_or_neg_one Λ

/-- A proper Lorentz transformation has determinant `1`. -/
lemma lorentz_det_eq_one_of_proper (Λ : LorentzGroup 3)
    (h : LorentzGroup.IsProper Λ) : Λ.1.det = 1 :=
  h

/-- The Jacobian of the Lorentz action is `1` in absolute value: this is
    the fact that makes the change of variables Jacobian-free. -/
lemma lorentz_abs_det (Λ : LorentzGroup 3) : |Λ.1.det| = 1 := by
  rcases lorentz_det_eq_one_or_neg_one Λ with h | h <;> rw [h] <;> norm_num

/-- The determinant of the linear map of the action is nonzero, so the
    action is invertible. -/
lemma lorentz_det_ne_zero (Λ : LorentzGroup 3) :
    LinearMap.det (Matrix.toLin' Λ.1) ≠ 0 := by
  rw [LinearMap.det_toLin']
  rcases lorentz_det_eq_one_or_neg_one Λ with h | h <;> rw [h] <;> norm_num

/-! ## C. The action preserves Lebesgue measure -/

/-- The Lorentz action as a linear equivalence, with inverse the action
    of the inverse Lorentz transformation. -/
noncomputable def lorentzLinEquiv (Λ : LorentzGroup 3) :
    (STIdx → ℝ) ≃ₗ[ℝ] STIdx → ℝ where
  toFun := Matrix.toLin' Λ.1
  invFun := Matrix.toLin' (Λ⁻¹).1
  left_inv x := by
    have hinv : (Λ⁻¹ : LorentzGroup 3).1 = minkowskiMatrix.dual Λ.1 := rfl
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hinv,
      LorentzGroup.mem_iff_dual_mul_self.mp Λ.2, Matrix.one_mulVec]
  right_inv x := by
    have hinv : (Λ⁻¹ : LorentzGroup 3).1 = minkowskiMatrix.dual Λ.1 := rfl
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hinv,
      LorentzGroup.mem_iff_self_mul_dual.mp Λ.2, Matrix.one_mulVec]
  map_add' := (Matrix.toLin' Λ.1).map_add
  map_smul' := (Matrix.toLin' Λ.1).map_smul

/-- The Lorentz action as a continuous linear equivalence. -/
noncomputable def lorentzCLE (Λ : LorentzGroup 3) : (STIdx → ℝ) ≃L[ℝ] STIdx → ℝ :=
  (lorentzLinEquiv Λ).toContinuousLinearEquiv

/-- The continuous linear equivalence acts by matrix-vector multiplication. -/
lemma lorentzCLE_apply (Λ : LorentzGroup 3) (x : STIdx → ℝ) :
    lorentzCLE Λ x = Λ.1 *ᵥ x := by
  rw [lorentzCLE, LinearEquiv.coe_toContinuousLinearEquiv']
  exact Matrix.toLin'_apply Λ.1 x

/-- The Lorentz action is a measurable embedding of spacetime into itself. -/
lemma lorentz_measurableEmbedding (Λ : LorentzGroup 3) :
    MeasurableEmbedding (lorentzAct Λ) := by
  have h : (lorentzCLE Λ : (STIdx → ℝ) → (STIdx → ℝ)) = lorentzAct Λ := by
    funext x
    rw [lorentzCLE_apply, lorentzAct_apply]
  rw [← h]
  exact (lorentzCLE Λ).toHomeomorph.measurableEmbedding

/-- The Lorentz action preserves Lebesgue measure on spacetime: the
    pushforward of `volume` under the action is `volume` again. This is
    the measure-theoretic content of the Jacobian-1 fact. -/
theorem lorentz_measurePreserving (Λ : LorentzGroup 3) :
    MeasurePreserving (lorentzAct Λ) (volume : Measure (STIdx → ℝ)) volume := by
  refine ⟨?_, ?_⟩
  · exact (lorentzCLE Λ).continuous.measurable
  · show Measure.map (⇑(Matrix.toLin' Λ.1)) (volume : Measure (STIdx → ℝ)) = volume
    rw [MeasureTheory.Measure.map_linearMap_addHaar_pi_eq_smul_addHaar
      (lorentz_det_ne_zero Λ) (μ := volume)]
    have habs : |(LinearMap.det (Matrix.toLin' Λ.1))⁻¹| = 1 := by
      rw [LinearMap.det_toLin']
      rcases lorentz_det_eq_one_or_neg_one Λ with h | h <;> rw [h] <;> norm_num
    rw [habs, ENNReal.ofReal_one, one_smul]

/-! ## D. The change of variables and invariance of the action -/

/-- The Lorentz-transformed field: at `x`, the Lorentz-transformed
    configuration of the original field at the preimage point `Λ⁻¹ • x`. -/
noncomputable def lorentzField (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (F : SMField) : SMField :=
  fun x => smConfigLorentz Λ S (F (lorentzAct Λ⁻¹ x))

/-- The action is invariant under a Lorentz change of variables:
    integrating the transformed field over the transformed region gives
    the original action. -/
theorem smAction_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1)
    (F : SMField) (R : Set (STIdx → ℝ)) (hR : MeasurableSet R) :
    smAction ((lorentzAct Λ) '' R) (lorentzField Λ S F) = smAction R F := by
  unfold smAction lorentzField
  rw [MeasurePreserving.setIntegral_image_emb (lorentz_measurePreserving Λ)
    (lorentz_measurableEmbedding Λ) _ R]
  apply MeasureTheory.setIntegral_congr_fun hR
  intro y _
  show lagrangianSM (smConfigLorentz Λ S (F (lorentzAct Λ⁻¹ (lorentzAct Λ y))))
      = lagrangianSM (F y)
  rw [lorentzAct_inv_act]
  exact lagrangianSM_integrand_invariant Λ S h F y

/-! ### Axiom audit -/

#print axioms lorentzAct_one
#print axioms lorentzAct_mul
#print axioms lorentzAct_inv_act
#print axioms lorentzAct_act_inv
#print axioms lorentz_det_eq_one_or_neg_one
#print axioms lorentz_abs_det
#print axioms lorentz_det_ne_zero
#print axioms lorentzCLE_apply
#print axioms lorentz_measurableEmbedding
#print axioms lorentz_measurePreserving
#print axioms smAction_lorentz_invariant

end SMLib
