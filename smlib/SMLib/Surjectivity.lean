import SMLib.SpinorLift
import Physlib.Relativity.LorentzGroup.Boosts.Generalized
import Physlib.Relativity.LorentzGroup.Rotations
import Physlib.Relativity.LorentzGroup.Restricted.FromBoostRotation

open Complex Matrix PauliMatrix

namespace SMLib

/-! # Surjectivity of the restricted spinor covering map

The homomorphism `Lorentz.SL2C.toRestrictedLorentzGroup : SL(2, ℂ) →* ↥(LorentzGroup.restricted 3)`
is surjective: every restricted Lorentz transformation has a spinor preimage.

The proof follows the Cartan decomposition (`LorentzGroup.exists_boost_mul_rotation`):
every restricted `Λ` is a generalized boost times a rotation. A general boost is handled
by an explicit trace-formula computation (`sl2cBoost_toLorentzGroup`), and a general
rotation by Euler angles (`euler_factorization`), whose `z`- and `x`-factors lift by
`sl2cRotationZ` / `sl2cRotationX`. This completes the programme in `SMLib.SpinorLift`,
where the restricted lifting statement was reduced to this surjectivity
(`spinorLift_exists_of_surjective`).

Nothing here is published, pushed, or shared; this is a private library module.
-/

lemma velocity_spatial_sq_sum (v : Lorentz.Velocity 3) :
    (v.1 (Sum.inr 0))^2 + (v.1 (Sum.inr 1))^2 + (v.1 (Sum.inr 2))^2
      = (v.1 (Sum.inl 0))^2 - 1 := by
  have h := Lorentz.Velocity.norm_spatialPart_sq_eq v
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h
  rw [Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith [h]

noncomputable def sl2cBoostInner (v : Lorentz.Velocity 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((v.1 (Sum.inl 0) + 1 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      - ((v.1 (Sum.inr 0) : ℝ) : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 0)
      - ((v.1 (Sum.inr 1) : ℝ) : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 1)
      - ((v.1 (Sum.inr 2) : ℝ) : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 2)

lemma sl2cBoostInner_eq (v : Lorentz.Velocity 3) :
    sl2cBoostInner v = !![(((v.1 (Sum.inl 0) + 1 : ℝ)) : ℂ) - ((v.1 (Sum.inr 2) : ℝ) : ℂ),
        -((v.1 (Sum.inr 0) : ℝ) : ℂ) + Complex.I * ((v.1 (Sum.inr 1) : ℝ) : ℂ);
        -((v.1 (Sum.inr 0) : ℝ) : ℂ) - Complex.I * ((v.1 (Sum.inr 1) : ℝ) : ℂ),
        (((v.1 (Sum.inl 0) + 1 : ℝ)) : ℂ) + ((v.1 (Sum.inr 2) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cBoostInner, PauliMatrix.pauliMatrix] <;> ring

noncomputable def sl2cBoostMatrix (v : Lorentz.Velocity 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt (2 * (v.1 (Sum.inl 0) + 1)) : ℝ) : ℂ))⁻¹ • sl2cBoostInner v

lemma sl2cBoostMatrix_det (v : Lorentz.Velocity 3) : (sl2cBoostMatrix v).det = 1 := by
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hwC : (((v.1 (Sum.inr 0) : ℝ) : ℂ))^2 + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2
        + (((v.1 (Sum.inr 2) : ℝ) : ℂ))^2
      = (((v.1 (Sum.inl 0) : ℝ) : ℂ))^2 - 1 := by
    exact_mod_cast velocity_spatial_sq_sum v
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc : ((((Real.sqrt (2 * (v.1 (Sum.inl 0) + 1)) : ℝ) : ℂ))⁻¹) ^ 2
      = (((2 * (v.1 (Sum.inl 0) + 1) : ℝ) : ℂ))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [hγ])]
  have h2 : (2 * (v.1 (Sum.inl 0) + 1) : ℝ) ≠ 0 := by linarith [hγ]
  have h2C : (((2 * (v.1 (Sum.inl 0) + 1) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast h2
  rw [sl2cBoostMatrix, Matrix.det_smul, Fintype.card_fin, sl2cBoostInner_eq,
    Matrix.det_fin_two, hc]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  push_cast
  linear_combination -hwC + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2 * hI

noncomputable def sl2cBoost (v : Lorentz.Velocity 3) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨sl2cBoostMatrix v, sl2cBoostMatrix_det v⟩

lemma zero_velocity_apply (μ : Fin 1 ⊕ Fin 3) :
    (0 : Lorentz.Velocity 3).1 μ = if μ = Sum.inl 0 then 1 else 0 := by
  show (Lorentz.Vector.basis (Sum.inl 0)) μ = _
  rw [Lorentz.Vector.basis_apply]
  by_cases h : μ = Sum.inl 0 <;> simp [h, eq_comm]

lemma zero_velocity_minkowskiProduct (v : Lorentz.Velocity 3) :
    Lorentz.Vector.minkowskiProduct (0 : Lorentz.Velocity 3).1 v.1 = v.1 (Sum.inl 0) := by
  show Lorentz.Vector.minkowskiProduct (Lorentz.Vector.basis (Sum.inl 0)) v.1 = _
  rw [Lorentz.Vector.minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul]

lemma generalizedBoost_zero_inl_inl (v : Lorentz.Velocity 3) :
    (LorentzGroup.generalizedBoost 0 v).1 (Sum.inl 0) (Sum.inl 0) = v.1 (Sum.inl 0) := by
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
  rw [LorentzGroup.generalizedBoost_apply_eq_toCoord]
  simp [zero_velocity_apply, zero_velocity_minkowskiProduct]
  field_simp
  ring

lemma generalizedBoost_zero_inl_inr (v : Lorentz.Velocity 3) (j : Fin 3) :
    (LorentzGroup.generalizedBoost 0 v).1 (Sum.inl 0) (Sum.inr j) = v.1 (Sum.inr j) := by
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
  rw [LorentzGroup.generalizedBoost_apply_eq_toCoord]
  simp [zero_velocity_apply, zero_velocity_minkowskiProduct]
  field_simp
  ring

lemma generalizedBoost_zero_inr_inl (v : Lorentz.Velocity 3) (i : Fin 3) :
    (LorentzGroup.generalizedBoost 0 v).1 (Sum.inr i) (Sum.inl 0) = v.1 (Sum.inr i) := by
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
  rw [LorentzGroup.generalizedBoost_apply_eq_toCoord]
  simp [zero_velocity_apply, zero_velocity_minkowskiProduct]
  field_simp
  ring

lemma generalizedBoost_zero_inr_inr (v : Lorentz.Velocity 3) (i j : Fin 3) :
    (LorentzGroup.generalizedBoost 0 v).1 (Sum.inr i) (Sum.inr j)
      = (if i = j then 1 else 0) + v.1 (Sum.inr i) * v.1 (Sum.inr j) / (v.1 (Sum.inl 0) + 1) := by
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
  rw [LorentzGroup.generalizedBoost_apply_eq_toCoord]
  simp [zero_velocity_apply, zero_velocity_minkowskiProduct, Matrix.one_apply]
  field_simp
  ring

lemma sl2cBoost_entry_inl_inl (v : Lorentz.Velocity 3) :
    (Lorentz.SL2C.toLorentzGroup (sl2cBoost v)).1 (Sum.inl 0) (Sum.inl 0)
      = v.1 (Sum.inl 0) := by
  apply Complex.ofReal_injective
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hmR : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ ^ 2
        * (2 * (1 + v.1 (Sum.inl 0))) = 1 := by
    have h1 : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 = (1 + v.1 (Sum.inl 0))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + v.1 (Sum.inl 0) by linarith)]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2:ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [h1, h2]
    have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
    field_simp
  have hm : (((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2
        * (2 * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))) = 1 := by
    exact_mod_cast hmR
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hwC : (((v.1 (Sum.inr 0) : ℝ) : ℂ))^2 + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2
        + (((v.1 (Sum.inr 2) : ℝ) : ℂ))^2
      = (((v.1 (Sum.inl 0) : ℝ) : ℂ))^2 - 1 := by
    exact_mod_cast velocity_spatial_sq_sum v
  rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
    PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
  simp [sl2cBoost, sl2cBoostMatrix, sl2cBoostInner, PauliMatrix.pauliSelfAdjoint',
    PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  linear_combination (((v.1 (Sum.inl 0) : ℝ) : ℂ)) * hm
    + ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2) * hwC
    - ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 * (((v.1 (Sum.inr 1) : ℝ) : ℂ)) ^ 2) * hI


lemma sl2cBoost_entry_inl_inr (v : Lorentz.Velocity 3) (j : Fin 3) :
    (Lorentz.SL2C.toLorentzGroup (sl2cBoost v)).1 (Sum.inl 0) (Sum.inr j)
      = v.1 (Sum.inr j) := by
  apply Complex.ofReal_injective
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hmR : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ ^ 2
        * (2 * (1 + v.1 (Sum.inl 0))) = 1 := by
    have h1 : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 = (1 + v.1 (Sum.inl 0))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + v.1 (Sum.inl 0) by linarith)]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2:ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [h1, h2]
    have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
    field_simp
  have hm : (((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2
        * (2 * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))) = 1 := by
    exact_mod_cast hmR
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hwC : (((v.1 (Sum.inr 0) : ℝ) : ℂ))^2 + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2
        + (((v.1 (Sum.inr 2) : ℝ) : ℂ))^2
      = (((v.1 (Sum.inl 0) : ℝ) : ℂ))^2 - 1 := by
    exact_mod_cast velocity_spatial_sq_sum v
  fin_cases j <;>
    rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
      PauliMatrix.trace_pauliSelfAdjoint'_mul_apply] <;>
    simp [sl2cBoost, sl2cBoostMatrix, sl2cBoostInner, PauliMatrix.pauliSelfAdjoint',
      PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  · linear_combination (((v.1 (Sum.inr 0) : ℝ) : ℂ)) * hm
  · linear_combination (-(((v.1 (Sum.inr 1) : ℝ) : ℂ)) * Complex.I ^ 2) * hm
      - (((v.1 (Sum.inr 1) : ℝ) : ℂ)) * hI
  · linear_combination (((v.1 (Sum.inr 2) : ℝ) : ℂ)) * hm


lemma sl2cBoost_entry_inr_inl (v : Lorentz.Velocity 3) (i : Fin 3) :
    (Lorentz.SL2C.toLorentzGroup (sl2cBoost v)).1 (Sum.inr i) (Sum.inl 0)
      = v.1 (Sum.inr i) := by
  apply Complex.ofReal_injective
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hmR : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ ^ 2
        * (2 * (1 + v.1 (Sum.inl 0))) = 1 := by
    have h1 : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 = (1 + v.1 (Sum.inl 0))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + v.1 (Sum.inl 0) by linarith)]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2:ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [h1, h2]
    have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
    field_simp
  have hm : (((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2
        * (2 * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))) = 1 := by
    exact_mod_cast hmR
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hwC : (((v.1 (Sum.inr 0) : ℝ) : ℂ))^2 + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2
        + (((v.1 (Sum.inr 2) : ℝ) : ℂ))^2
      = (((v.1 (Sum.inl 0) : ℝ) : ℂ))^2 - 1 := by
    exact_mod_cast velocity_spatial_sq_sum v
  fin_cases i <;>
    rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
      PauliMatrix.trace_pauliSelfAdjoint'_mul_apply] <;>
    simp [sl2cBoost, sl2cBoostMatrix, sl2cBoostInner, PauliMatrix.pauliSelfAdjoint',
      PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  · linear_combination (((v.1 (Sum.inr 0) : ℝ) : ℂ)) * hm
  · linear_combination (-(((v.1 (Sum.inr 1) : ℝ) : ℂ)) * Complex.I ^ 2) * hm
      - (((v.1 (Sum.inr 1) : ℝ) : ℂ)) * hI
  · linear_combination (((v.1 (Sum.inr 2) : ℝ) : ℂ)) * hm


lemma sl2cBoost_entry_inr_inr (v : Lorentz.Velocity 3) (i j : Fin 3) :
    (Lorentz.SL2C.toLorentzGroup (sl2cBoost v)).1 (Sum.inr i) (Sum.inr j)
      = (if i = j then 1 else 0) + v.1 (Sum.inr i) * v.1 (Sum.inr j) / (v.1 (Sum.inl 0) + 1) := by
  apply Complex.ofReal_injective
  have hγ : (0:ℝ) < v.1 (Sum.inl 0) := Lorentz.Velocity.timeComponent_pos v
  have hmR : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ ^ 2
        * (2 * (1 + v.1 (Sum.inl 0))) = 1 := by
    have h1 : (Real.sqrt (1 + v.1 (Sum.inl 0)))⁻¹ ^ 2 = (1 + v.1 (Sum.inl 0))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + v.1 (Sum.inl 0) by linarith)]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2:ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [h1, h2]
    have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
    field_simp
  have hm : (((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2
        * (2 * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))) = 1 := by
    exact_mod_cast hmR
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hwC : (((v.1 (Sum.inr 0) : ℝ) : ℂ))^2 + (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2
        + (((v.1 (Sum.inr 2) : ℝ) : ℂ))^2
      = (((v.1 (Sum.inl 0) : ℝ) : ℂ))^2 - 1 := by
    exact_mod_cast velocity_spatial_sq_sum v
  have hγ1 : (1 + v.1 (Sum.inl 0) : ℝ) ≠ 0 := by linarith [hγ]
  have hγ1C : ((1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))) ≠ 0 := by
    have : ((1 + v.1 (Sum.inl 0) : ℝ)) ≠ 0 := by linarith [hγ]
    exact_mod_cast this
  have hm2 : (2:ℂ) * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
        * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
      = (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ))⁻¹ := by
    have hmul : ((2:ℂ) * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2))
        * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ)) = 1 := by
      linear_combination hm
    exact eq_inv_of_mul_eq_one_left hmul
  fin_cases i <;> fin_cases j <;>
    rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
      PauliMatrix.trace_pauliSelfAdjoint'_mul_apply] <;>
    simp [sl2cBoost, sl2cBoostMatrix, sl2cBoostInner, PauliMatrix.pauliSelfAdjoint',
      PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    rw [← hm2]
  · linear_combination hm
      - ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2) * hwC
      + (((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2) * hI
  · linear_combination (-2 * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * ((v.1 (Sum.inr 0) : ℝ) : ℂ) * ((v.1 (Sum.inr 1) : ℝ) : ℂ)) * hI
  · ring
  · linear_combination (-2 * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * ((v.1 (Sum.inr 1) : ℝ) : ℂ) * ((v.1 (Sum.inr 0) : ℝ) : ℂ)) * hI
  · linear_combination hm
      + (((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2) * Complex.I^2) * hwC
      + (((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * ((((v.1 (Sum.inr 1) : ℝ) : ℂ))^2 * (Complex.I^2 - 2)
          - 2 * (1 + ((v.1 (Sum.inl 0) : ℝ) : ℂ)))) * hI
  · linear_combination (-2 * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * ((v.1 (Sum.inr 2) : ℝ) : ℂ) * ((v.1 (Sum.inr 1) : ℝ) : ℂ)) * hI
  · ring
  · linear_combination (-2 * ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * ((v.1 (Sum.inr 2) : ℝ) : ℂ) * ((v.1 (Sum.inr 1) : ℝ) : ℂ)) * hI
  · linear_combination hm
      - ((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2) * hwC
      + (((((Real.sqrt (1 + v.1 (Sum.inl 0)) : ℝ) : ℂ))⁻¹ ^ 2
          * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2)
        * (((v.1 (Sum.inr 1) : ℝ) : ℂ))^2) * hI



lemma sl2cBoost_toLorentzGroup (v : Lorentz.Velocity 3) :
    (Lorentz.SL2C.toLorentzGroup (sl2cBoost v)).1
      = (LorentzGroup.generalizedBoost 0 v).1 := by
  ext a b
  cases a with
  | inl a =>
    have ha : a = 0 := by omega
    subst ha
    cases b with
    | inl b =>
      have hb : b = 0 := by omega
      subst hb
      rw [generalizedBoost_zero_inl_inl]
      exact sl2cBoost_entry_inl_inl v
    | inr j =>
      rw [generalizedBoost_zero_inl_inr]
      exact sl2cBoost_entry_inl_inr v j
  | inr i =>
    cases b with
    | inl b =>
      have hb : b = 0 := by omega
      subst hb
      rw [generalizedBoost_zero_inr_inl]
      exact sl2cBoost_entry_inr_inl v i
    | inr j =>
      rw [generalizedBoost_zero_inr_inr]
      exact sl2cBoost_entry_inr_inr v i j

/-- Rotation about the `z`-axis (spatial block), matching `sl2cRotationZ`'s image. -/
noncomputable def rotZ3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Rotation about the `x`-axis (spatial block). -/
noncomputable def rotX3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ]

/-- Rotation about the `y`-axis (spatial block). -/
noncomputable def rotY3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ]

lemma toLorentzGroup_rotationZToAxis_zero :
    (Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0)).1
      = Matrix.fromBlocks 1 0 0 (rotY3 (Real.pi / 2)) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext a b
  refine Complex.ofReal_injective ?_
  rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
    PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Lorentz.SL2C.rotationZToAxis, rotY3, PauliMatrix.pauliSelfAdjoint',
      PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.fromBlocks, Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
    ring_nf
  all_goals
    simp only [Complex.I_sq, h2]
    norm_num

noncomputable def sl2cRotationX (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Lorentz.SL2C.rotationZToAxis 0 * sl2cRotationZ θ * (Lorentz.SL2C.rotationZToAxis 0)⁻¹

lemma toLorentzGroup_sl2cRotationX (θ : ℝ) :
    (Lorentz.SL2C.toLorentzGroup (sl2cRotationX θ)).1
      = Matrix.fromBlocks 1 0 0 (rotX3 θ) := by
  have hY : (Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0)).1
      = Matrix.fromBlocks 1 0 0 (rotY3 (Real.pi / 2)) :=
    toLorentzGroup_rotationZToAxis_zero
  have hYorth : rotY3 (Real.pi / 2) * (rotY3 (Real.pi / 2))ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hYinv : ((Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0))⁻¹).1
      = Matrix.fromBlocks 1 0 0 (rotY3 (Real.pi / 2))ᵀ := by
    rw [LorentzGroup.coe_inv, hY]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.fromBlocks_multiply]
    simp [hYorth]
  have hZ : (Lorentz.SL2C.toLorentzGroup (sl2cRotationZ θ)).1
      = Matrix.fromBlocks 1 0 0 (rotZ3 θ) := toLorentzGroup_sl2cRotationZ θ
  show (Lorentz.SL2C.toLorentzGroup
      (Lorentz.SL2C.rotationZToAxis 0 * sl2cRotationZ θ
        * (Lorentz.SL2C.rotationZToAxis 0)⁻¹)).1 = _
  rw [map_mul, map_mul, map_inv]
  have hcoe : ((Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0)
        * Lorentz.SL2C.toLorentzGroup (sl2cRotationZ θ)
        * (Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0))⁻¹)).1
      = (Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0)).1
        * (Lorentz.SL2C.toLorentzGroup (sl2cRotationZ θ)).1
        * ((Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.rotationZToAxis 0))⁻¹).1 := rfl
  rw [hcoe, hY, hZ, hYinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY3, rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two]


/-- `rotZ3 θ` is orthogonal: `(rotZ3 θ)ᵀ * rotZ3 θ = 1`. -/
lemma rotZ3_transpose_mul (θ : ℝ) : (rotZ3 θ)ᵀ * rotZ3 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    ring_nf <;>
    linear_combination Real.cos_sq_add_sin_sq θ

/-- `rotX3 θ` is orthogonal: `(rotX3 θ)ᵀ * rotX3 θ = 1`. -/
lemma rotX3_transpose_mul (θ : ℝ) : (rotX3 θ)ᵀ * rotX3 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    ring_nf <;>
    linear_combination Real.cos_sq_add_sin_sq θ

/-- `rotY3 θ` is orthogonal: `(rotY3 θ)ᵀ * rotY3 θ = 1`. -/
lemma rotY3_transpose_mul (θ : ℝ) : (rotY3 θ)ᵀ * rotY3 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    ring_nf <;>
    linear_combination Real.cos_sq_add_sin_sq θ

/-- `rotZ3 θ` has determinant `1`. -/
lemma rotZ3_det (θ : ℝ) : (rotZ3 θ).det = 1 := by
  rw [rotZ3, Matrix.det_fin_three]
  simp
  linear_combination Real.cos_sq_add_sin_sq θ

/-- `rotX3 θ` has determinant `1`. -/
lemma rotX3_det (θ : ℝ) : (rotX3 θ).det = 1 := by
  rw [rotX3, Matrix.det_fin_three]
  simp
  linear_combination Real.cos_sq_add_sin_sq θ

/-- `rotZ3 θ` as an element of `SO(3)`. -/
noncomputable def rotZ3SO (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZ3 θ, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact ⟨rotZ3_transpose_mul θ, rotZ3_det θ⟩⟩

/-- `rotX3 θ` as an element of `SO(3)`. -/
noncomputable def rotX3SO (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotX3 θ, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact ⟨rotX3_transpose_mul θ, rotX3_det θ⟩⟩

noncomputable def angleOf (x y : ℝ) : ℝ :=
  if y ≥ 0 then Real.arccos x else -Real.arccos x

/-- If `x² + y² = 1` then `|x| ≤ 1`. -/
lemma abs_le_one_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : |x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg y]

lemma cos_angleOf {x y : ℝ} (hx : |x| ≤ 1) :
    Real.cos (angleOf x y) = x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  unfold angleOf
  by_cases h : y ≥ 0 <;> simp [h, Real.cos_arccos hx1 hx2, Real.cos_neg]

lemma sin_angleOf {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Real.sin (angleOf x y) = y := by
  unfold angleOf
  by_cases hy : y ≥ 0
  · simp only [hy, ite_true]
    rw [Real.sin_arccos]
    have h1 : (1:ℝ) - x ^ 2 = y ^ 2 := by linarith [h]
    rw [h1, Real.sqrt_sq (by linarith : (0:ℝ) ≤ y)]
  · simp only [hy, ite_false]
    rw [Real.sin_neg, Real.sin_arccos]
    have h1 : (1:ℝ) - x ^ 2 = y ^ 2 := by linarith [h]
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith : y ≤ 0)]
    ring

/-- Column dot products from `Pᵀ * P = 1`. -/
lemma col_dot {P : Matrix (Fin 3) (Fin 3) ℝ} (h : Pᵀ * P = 1) (i j : Fin 3) :
    P 0 i * P 0 j + P 1 i * P 1 j + P 2 i * P 2 j = if i = j then 1 else 0 := by
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.one_apply] at h1
  exact h1

/-- Row dot products from `P * Pᵀ = 1`. -/
lemma row_dot {P : Matrix (Fin 3) (Fin 3) ℝ} (h : P * Pᵀ = 1) (i j : Fin 3) :
    P i 0 * P j 0 + P i 1 * P j 1 + P i 2 * P j 2 = if i = j then 1 else 0 := by
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.one_apply] at h1
  exact h1

/-- The 2D lemma: a rotation whose third row and column are `e₂` is a `z`-rotation. -/
lemma rotZ3_of_third_row_col (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hc0 : P 0 2 = 0) (hc1 : P 1 2 = 0) (hc2 : P 2 2 = 1)
    (hr0 : P 2 0 = 0) (hr1 : P 2 1 = 0) :
    ∃ φ : ℝ, P = rotZ3 φ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hP
  obtain ⟨hT, hdet⟩ := hP
  -- column 0 has norm 1
  have hcol0 : P 0 0 ^ 2 + P 1 0 ^ 2 = 1 := by
    have h := col_dot hT 0 0
    rw [hr0] at h
    simp only [ite_true, ← pow_two] at h
    linear_combination h
  -- columns 0 and 1 are orthogonal
  have horth01 : P 0 0 * P 0 1 + P 1 0 * P 1 1 = 0 := by
    have h := col_dot hT 0 1
    rw [hr0, hr1] at h
    simp only [mul_zero, add_zero] at h
    exact h
  -- determinant of the 2x2 block is 1
  have hdet2 : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    have h := hdet
    rw [Matrix.det_fin_three] at h
    rw [hc0, hc1, hc2, hr0, hr1] at h
    simp only [mul_one, mul_zero, add_zero, sub_zero] at h
    linarith [h]
  -- hence the second column is determined
  have hx : P 0 1 = -P 1 0 := by
    have key : (P 0 0 ^ 2 + P 1 0 ^ 2) * P 0 1 = -P 1 0 := by
      linear_combination (P 0 0) * horth01 - (P 1 0) * hdet2
    rw [hcol0] at key
    simpa using key
  have hy : P 1 1 = P 0 0 := by
    have key : (P 0 0 ^ 2 + P 1 0 ^ 2) * P 1 1 = P 0 0 := by
      linear_combination (P 1 0) * horth01 + (P 0 0) * hdet2
    rw [hcol0] at key
    simpa using key
  refine ⟨-angleOf (P 0 0) (P 1 0), ?_⟩
  have hcos : Real.cos (-angleOf (P 0 0) (P 1 0)) = P 0 0 := by
    rw [Real.cos_neg]
    exact cos_angleOf (abs_le_one_of_sq_add_sq_eq_one hcol0)
  have hsin : Real.sin (-angleOf (P 0 0) (P 1 0)) = -P 1 0 := by
    rw [Real.sin_neg, sin_angleOf hcol0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ3, hcos, hsin, hx, hy, hc0, hc1, hc2, hr0, hr1]


/-- `rotZ3` multiplies by adding angles. -/
lemma rotZ3_mul_rotZ3 (θ₁ θ₂ : ℝ) : rotZ3 θ₁ * rotZ3 θ₂ = rotZ3 (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ3, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- `rotX3 0` is the identity. -/
lemma rotX3_zero : rotX3 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX3]

/-- `rotZ3 0` is the identity. -/
lemma rotZ3_zero : rotZ3 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ3]

/-- `rotX3 π` is its own inverse (it is diagonal with entries `1, -1, -1`). -/
lemma rotX3_pi_mul_self : rotX3 Real.pi * rotX3 Real.pi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX3, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]

/-- Euler angle factorization: every `SO(3)` matrix is a product of a `z`-rotation,
    an `x`-rotation, and a `z`-rotation. -/
lemma euler_factorization (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α β γ : ℝ, A = rotZ3 α * rotX3 β * rotZ3 γ := by
  have hAmem := hA
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
  obtain ⟨hT, hdet⟩ := hA
  have hT' : A * Aᵀ = 1 := mul_eq_one_comm.mp hT
  -- third column and row have norm 1
  have hcol2 : A 0 2 ^ 2 + A 1 2 ^ 2 + A 2 2 ^ 2 = 1 := by
    have h := col_dot hT 2 2
    simp only [ite_true] at h
    simp only [← pow_two] at h
    exact h
  have hrow2 : A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 = 1 := by
    have h := row_dot hT' 2 2
    simp only [ite_true] at h
    simp only [← pow_two] at h
    exact h
  -- hence `|A 2 2| ≤ 1`
  have hc_abs : |A 2 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (A 0 2), sq_nonneg (A 1 2), hcol2]
  have hc1 : -1 ≤ A 2 2 := by linarith [abs_le.mp hc_abs]
  have hc2 : A 2 2 ≤ 1 := by linarith [abs_le.mp hc_abs]
  set β := Real.arccos (A 2 2) with hβ
  have hcosβ : Real.cos β = A 2 2 := Real.cos_arccos hc1 hc2
  have hsinβ : Real.sin β = Real.sqrt (1 - (A 2 2) ^ 2) := Real.sin_arccos _
  have hsinβ2 : (Real.sin β) ^ 2 = 1 - (A 2 2) ^ 2 := by
    rw [hsinβ, Real.sq_sqrt (by nlinarith [sq_nonneg (A 2 2), hcol2])]
  by_cases hsin : Real.sin β = 0
  · -- degenerate case: `A 2 2 = ±1`
    have hc : A 2 2 = 1 ∨ A 2 2 = -1 := by
      have h1 : (1:ℝ) - (A 2 2) ^ 2 = 0 := by
        rw [← hsinβ2, hsin]; simp
      have h2 : (A 2 2) ^ 2 = 1 := by linarith [h1]
      have := sq_eq_one_iff.mp h2
      exact this
    have h02 : A 0 2 = 0 := by
      nlinarith [hcol2, sq_nonneg (A 0 2), sq_nonneg (A 1 2), hc]
    have h12 : A 1 2 = 0 := by
      nlinarith [hcol2, sq_nonneg (A 0 2), sq_nonneg (A 1 2), hc]
    have h20 : A 2 0 = 0 := by
      nlinarith [hrow2, sq_nonneg (A 2 0), sq_nonneg (A 2 1), hc]
    have h21 : A 2 1 = 0 := by
      nlinarith [hrow2, sq_nonneg (A 2 0), sq_nonneg (A 2 1), hc]
    rcases hc with hc | hc
    · -- `A 2 2 = 1`: `A` itself is a `z`-rotation
      obtain ⟨φ, hφ⟩ := rotZ3_of_third_row_col A hAmem h02 h12 hc h20 h21
      exact ⟨φ, 0, 0, by rw [hφ, rotX3_zero, rotZ3_zero, mul_one, mul_one]⟩
    · -- `A 2 2 = -1`: `A * rotX3 π` is a `z`-rotation
      have hmem : A * rotX3 Real.pi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
        mul_mem hAmem (rotX3SO Real.pi).2
      -- third row/column of `A * rotX3 π` are `e₂`
      have e02 : (A * rotX3 Real.pi) 0 2 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, rotX3, Real.cos_pi, Real.sin_pi, h02]
      have e12 : (A * rotX3 Real.pi) 1 2 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, rotX3, Real.cos_pi, Real.sin_pi, h12]
      have e22 : (A * rotX3 Real.pi) 2 2 = 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, rotX3, Real.cos_pi, Real.sin_pi, hc]
      have e20 : (A * rotX3 Real.pi) 2 0 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, rotX3, Real.cos_pi, Real.sin_pi, h20]
      have e21 : (A * rotX3 Real.pi) 2 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, rotX3, Real.cos_pi, Real.sin_pi, h21]
      obtain ⟨φ, hφ⟩ := rotZ3_of_third_row_col (A * rotX3 Real.pi) hmem e02 e12 e22 e20 e21
      refine ⟨φ, Real.pi, 0, ?_⟩
      rw [rotZ3_zero, mul_one]
      calc A = (A * rotX3 Real.pi) * rotX3 Real.pi := by
              rw [mul_assoc, rotX3_pi_mul_self, mul_one]
        _ = rotZ3 φ * rotX3 Real.pi := by rw [hφ]
  · -- generic case: `sin β ≠ 0`
    have hsin2 : (Real.sin β) ^ 2 = (A 0 2) ^ 2 + (A 1 2) ^ 2 := by
      rw [hsinβ2]; linarith [hcol2]
    have hsin2' : (Real.sin β) ^ 2 = (A 2 0) ^ 2 + (A 2 1) ^ 2 := by
      rw [hsinβ2]; linarith [hrow2]
    -- the extracted angles
    set α := angleOf (A 1 2 / Real.sin β) (A 0 2 / Real.sin β) with hα
    set γ := angleOf (-A 2 1 / Real.sin β) (A 2 0 / Real.sin β) with hγ
    have hαsq : (A 1 2 / Real.sin β) ^ 2 + (A 0 2 / Real.sin β) ^ 2 = 1 := by
      field_simp
      linarith [hsin2]
    have hγsq : (-A 2 1 / Real.sin β) ^ 2 + (A 2 0 / Real.sin β) ^ 2 = 1 := by
      field_simp
      linarith [hsin2']
    have hcosα : Real.cos α = A 1 2 / Real.sin β :=
      cos_angleOf (abs_le_one_of_sq_add_sq_eq_one hαsq)
    have hsinα : Real.sin α = A 0 2 / Real.sin β := sin_angleOf hαsq
    have hcosγ : Real.cos γ = -A 2 1 / Real.sin β :=
      cos_angleOf (abs_le_one_of_sq_add_sq_eq_one hγsq)
    have hsinγ : Real.sin γ = A 2 0 / Real.sin β := sin_angleOf hγsq
    -- the candidate product has the same third row and column as `A`
    have hR02 : (rotZ3 α * rotX3 β * rotZ3 γ) 0 2 = A 0 2 := by
      simp [rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hsinα]
      field_simp
    have hR12 : (rotZ3 α * rotX3 β * rotZ3 γ) 1 2 = A 1 2 := by
      simp [rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hcosα]
      field_simp
    have hR22 : (rotZ3 α * rotX3 β * rotZ3 γ) 2 2 = A 2 2 := by
      simp [rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three]
      exact hcosβ
    have hR20 : (rotZ3 α * rotX3 β * rotZ3 γ) 2 0 = A 2 0 := by
      simp [rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hsinγ]
      field_simp
    have hR21 : (rotZ3 α * rotX3 β * rotZ3 γ) 2 1 = A 2 1 := by
      simp [rotZ3, rotX3, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hcosγ]
      field_simp
    -- hence `Rᵀ * A` is a `z`-rotation, and the product is `A`
    set R := rotZ3 α * rotX3 β * rotZ3 γ with hR
    have hRmem : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [hR]
      apply mul_mem
      apply mul_mem
      · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
        exact ⟨rotZ3_transpose_mul α, rotZ3_det α⟩
      · exact (rotX3SO β).2
      · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
        exact ⟨rotZ3_transpose_mul γ, rotZ3_det γ⟩
    have hRorth : Rᵀ * R = 1 := by
      have h2 := hRmem
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at h2
      exact h2.1
    have hRR : R * Rᵀ = 1 := mul_eq_one_comm.mp hRorth
    have hRdet : R.det = 1 := by
      have h2 := hRmem
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at h2
      exact h2.2
    have hRA : Rᵀ * A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hassoc : Aᵀ * R * (Rᵀ * A) = Aᵀ * (R * Rᵀ) * A := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hRR, Matrix.mul_one]
        exact hT
      · rw [Matrix.det_mul, Matrix.det_transpose, hRdet, hdet, mul_one]
    -- third column of `Rᵀ * A` is `e₂` (it agrees with `Rᵀ * R = 1`)
    have hcol : ∀ i : Fin 3, (Rᵀ * A) i 2 = (Rᵀ * R) i 2 := by
      intro i
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
      rw [hR02, hR12, hR22]
    have f02 : (Rᵀ * A) 0 2 = 0 := by rw [hcol 0, hRorth]; rfl
    have f12 : (Rᵀ * A) 1 2 = 0 := by rw [hcol 1, hRorth]; rfl
    have f22 : (Rᵀ * A) 2 2 = 1 := by rw [hcol 2, hRorth]; rfl
    -- third row of `Rᵀ * A` is `e₂` (column 2 of `R` is column 2 of `A`, columns of `A` are orthonormal)
    have f20 : (Rᵀ * A) 2 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
      rw [hR02, hR12, hR22]
      have h := col_dot hT 2 0
      rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0)] at h
      exact h
    have f21 : (Rᵀ * A) 2 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
      rw [hR02, hR12, hR22]
      have h := col_dot hT 2 1
      rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 1)] at h
      exact h
    obtain ⟨φ, hφ⟩ := rotZ3_of_third_row_col (Rᵀ * A) hRA f02 f12 f22 f20 f21
    -- `A = R * rotZ3 φ`
    have hAeq : A = R * rotZ3 φ := by
      calc A = (R * Rᵀ) * A := by rw [hRR, Matrix.one_mul]
        _ = R * (Rᵀ * A) := by rw [Matrix.mul_assoc]
        _ = R * rotZ3 φ := by rw [hφ]
    refine ⟨α, β, γ + φ, ?_⟩
    rw [hAeq, hR]
    calc (rotZ3 α * rotX3 β * rotZ3 γ) * rotZ3 φ
        = rotZ3 α * rotX3 β * (rotZ3 γ * rotZ3 φ) := by rw [Matrix.mul_assoc]
      _ = rotZ3 α * rotX3 β * rotZ3 (γ + φ) := by rw [rotZ3_mul_rotZ3]


/-! ## Assembly: rotation preimages and surjectivity -/

/-- `fromBlocks` with a `1` time block multiplies by multiplying the spatial blocks. -/
lemma fromBlocks_one_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 M
        * Matrix.fromBlocks 1 0 0 N
      = Matrix.fromBlocks 1 0 0 (M * N) := by
  rw [Matrix.fromBlocks_multiply]
  simp

/-- A `z`-rotation (spatial block `rotZ3 θ`) has a spinor preimage. -/
lemma rotZ3_has_preimage (θ : ℝ) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1 = Matrix.fromBlocks 1 0 0 (rotZ3 θ) :=
  ⟨sl2cRotationZ θ, toLorentzGroup_sl2cRotationZ θ⟩

/-- An `x`-rotation (spatial block `rotX3 θ`) has a spinor preimage. -/
lemma rotX3_has_preimage (θ : ℝ) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1 = Matrix.fromBlocks 1 0 0 (rotX3 θ) :=
  ⟨sl2cRotationX θ, toLorentzGroup_sl2cRotationX θ⟩

/-- Every rotation in `SO(3)` has a spinor preimage. -/
lemma rotation_has_preimage (R : ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.fromBlocks 1 0 0 (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨α, β, γ, h⟩ := euler_factorization (R : Matrix (Fin 3) (Fin 3) ℝ) R.2
  obtain ⟨S1, h1⟩ := rotZ3_has_preimage α
  obtain ⟨S2, h2⟩ := rotX3_has_preimage β
  obtain ⟨S3, h3⟩ := rotZ3_has_preimage γ
  refine ⟨S1 * S2 * S3, ?_⟩
  rw [map_mul, map_mul]
  have hcoe : ((Lorentz.SL2C.toLorentzGroup S1 * Lorentz.SL2C.toLorentzGroup S2
        * Lorentz.SL2C.toLorentzGroup S3 : LorentzGroup 3)).1
      = (Lorentz.SL2C.toLorentzGroup S1).1 * (Lorentz.SL2C.toLorentzGroup S2).1
        * (Lorentz.SL2C.toLorentzGroup S3).1 := rfl
  rw [hcoe, h1, h2, h3, h, fromBlocks_one_mul, fromBlocks_one_mul]

/-- A rotation's Lorentz matrix is `fromBlocks 1 0 0` of its `SO(3)` matrix. -/
lemma rotation_lorentz_matrix (R : ↥(LorentzGroup.Rotations 3)) :
    ((R : LorentzGroup 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
      = Matrix.fromBlocks 1 0 0
        ((LorentzGroup.ofSpecialOrthogonal.symm R : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have h := MulEquiv.apply_symm_apply LorentzGroup.ofSpecialOrthogonal R
  have h2 := congrArg
    (fun X : ↥(LorentzGroup.Rotations 3) =>
      ((X : LorentzGroup 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)) h
  rw [show ((LorentzGroup.ofSpecialOrthogonal (LorentzGroup.ofSpecialOrthogonal.symm R)
        : LorentzGroup 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
      = Matrix.fromBlocks 1 0 0
        ((LorentzGroup.ofSpecialOrthogonal.symm R : Matrix (Fin 3) (Fin 3) ℝ)) from rfl] at h2
  exact h2.symm

/-- **Surjectivity of the restricted spinor covering map.** Every restricted Lorentz
    transformation has a spinor preimage. -/
theorem sl2c_toRestrictedLorentzGroup_surjective :
    Function.Surjective Lorentz.SL2C.toRestrictedLorentzGroup := by
  intro Λ
  obtain ⟨v, R, hΛ⟩ := LorentzGroup.exists_boost_mul_rotation Λ
  obtain ⟨Sr, hSr⟩ := rotation_has_preimage (LorentzGroup.ofSpecialOrthogonal.symm R)
  -- The boost preimage, as a `LorentzGroup` equality.
  have hboost : Lorentz.SL2C.toLorentzGroup (sl2cBoost v)
      = LorentzGroup.generalizedBoost 0 v := by
    apply Subtype.ext
    exact sl2cBoost_toLorentzGroup v
  -- The rotation preimage, as a `LorentzGroup` equality.
  have hrot : Lorentz.SL2C.toLorentzGroup Sr = (R : LorentzGroup 3) := by
    apply Subtype.ext
    rw [hSr]
    exact (rotation_lorentz_matrix R).symm
  refine ⟨sl2cBoost v * Sr, ?_⟩
  apply Subtype.ext
  -- It suffices to show the underlying `LorentzGroup` elements agree.
  show (Lorentz.SL2C.toRestrictedLorentzGroup (sl2cBoost v * Sr) : LorentzGroup 3)
      = (Λ : LorentzGroup 3)
  rw [show (Lorentz.SL2C.toRestrictedLorentzGroup (sl2cBoost v * Sr) : LorentzGroup 3)
      = Lorentz.SL2C.toLorentzGroup (sl2cBoost v * Sr) from rfl]
  rw [map_mul, hboost, hrot]
  exact hΛ.symm

/-! ### Axiom audit -/

#print axioms sl2c_toRestrictedLorentzGroup_surjective
#print axioms rotation_has_preimage
#print axioms sl2cBoost_toLorentzGroup
#print axioms euler_factorization
#print axioms rotZ3_of_third_row_col

end SMLib
