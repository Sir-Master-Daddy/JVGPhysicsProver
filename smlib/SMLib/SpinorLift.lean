import SMLib.LorentzInvariance
import Physlib.Relativity.LorentzGroup.Boosts.Axis

/-! # Spinor-vector lifting

The Lorentz invariance of the assembled Lagrangian
(`SMLib.lagrangianSM_lorentz_invariant`) is proved for a *linked pair*
`(Λ, S)`: a Lorentz transformation `Λ : LorentzGroup 3` and a spinor
transformation `S : SL(2, ℂ)` satisfying the linked-pair condition

  `(Lorentz.SL2C.toLorentzGroup S).1 = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1`.

This module studies whether such an `S` exists for a given `Λ` — the
spinor-vector correspondence as an existence statement.

The answer is *no* for a general `Λ`, and *conditionally yes* for a
restricted `Λ`:

* **A.** The literal statement is false: parity (the Minkowski metric
  itself, viewed as a Lorentz transformation) has determinant `-1`,
  while every element in the image of `toLorentzGroup` has determinant
  `1`. Hence no `S` can lift parity.
* **B.** The inverse-transpose operation preserves the restricted
  Lorentz group: for `Λ` restricted, `(Λ⁻¹)ᵀ` is again the matrix of a
  restricted element. So the linked-pair target always lies in the
  restricted group.
* **C.** Axis boosts lift by definition (`Lorentz.SL2C.boostAxis`), and
  the identity lifts to the identity.
* **D.** Rotations about the `z`-axis lift: the diagonal spinor
  `diag(e^{iθ/2}, e^{-iθ/2})` maps to the `z`-rotation matrix (by
  `-θ` in the usual right-handed convention). This is a genuine
  computation through the trace formula, not a definition.
* **E.** The restricted existence statement therefore reduces exactly to
  the surjectivity of `Lorentz.SL2C.toRestrictedLorentzGroup`, which is
  the one remaining gap: PhysLib proves the decomposition of a
  restricted transformation into a boost and a rotation
  (`exists_boost_mul_rotation`) and provides preimages for axis boosts
  (`boostAxis`) and fixed axis rotations (`rotationZToAxis`), but no
  surjectivity lemma and no general rotation/boost preimages. The two
  missing pieces are a preimage for a general rotation (Euler angles,
  or a quaternion formula) and a preimage for a general boost
  (conjugating an axis boost by a rotation, which needs the rotation
  preimage). The `z`-rotation preimage in section D is the first
  concrete step toward the rotation piece.

Nothing in this file is published, pushed, or shared; it is developed
in scratch and integrated into the library separately.
-/

namespace SMLib

open Complex
open minkowskiMatrix

/-! ## A. The obstruction: parity has no spinor preimage -/

/-- The parity element of the Lorentz group: the Minkowski metric `η`
    itself, viewed as a Lorentz transformation. It flips the sign of
    all three spatial coordinates and has determinant `-1`. -/
noncomputable def parityLorentz : LorentzGroup 3 :=
  ⟨minkowskiMatrix, by
    rw [LorentzGroup.mem_iff_self_mul_dual, minkowskiMatrix.dual_eta,
      minkowskiMatrix.sq]⟩

/-- The Minkowski metric in `3 + 1` dimensions has determinant `-1`. -/
lemma minkowskiMatrix_det_three : (minkowskiMatrix (d := 3)).det = -1 := by
  rw [minkowskiMatrix.det_eq_neg_one_pow_d]
  norm_num

/-- Parity has determinant `-1`. -/
lemma parityLorentz_det : (parityLorentz).1.det = -1 := by
  show minkowskiMatrix.det = -1
  exact minkowskiMatrix_det_three

/-- The inverse-transpose of parity is parity itself: parity is its own
    Minkowski dual and is symmetric. -/
lemma parityLorentz_inv_transpose :
    Matrix.transpose (parityLorentz⁻¹ : LorentzGroup 3).1 = minkowskiMatrix := by
  have h1 : (parityLorentz⁻¹ : LorentzGroup 3).1 = minkowskiMatrix := by
    show minkowskiMatrix.dual minkowskiMatrix = minkowskiMatrix
    exact minkowskiMatrix.dual_eta
  rw [h1, minkowskiMatrix.eq_transpose]

/-- The literal spinor-lifting statement is false: there is no `S` in
    `SL(2, ℂ)` whose image is the inverse-transpose of *every* Lorentz
    transformation. Parity is the counterexample: its inverse-transpose
    has determinant `-1`, while `toLorentzGroup S` always has
    determinant `1`. -/
theorem no_spinor_lift_for_all :
    ¬ ∀ Λ : LorentzGroup 3, ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1 := by
  intro h
  obtain ⟨S, hS⟩ := h parityLorentz
  have hdet := congrArg Matrix.det hS
  rw [Lorentz.SL2C.toLorentzGroup_det_one, parityLorentz_inv_transpose,
    minkowskiMatrix_det_three] at hdet
  norm_num at hdet

/-! ## B. The inverse-transpose preserves the restricted Lorentz group -/

/-- The inverse-transpose of a restricted Lorentz transformation is
    again restricted: its matrix is the matrix of a restricted element.
    Properness follows because transposition and inversion both preserve
    the determinant; orthochronicity follows because both preserve the
    `00` entry's sign. -/
lemma restricted_inv_transpose (Λ : LorentzGroup.restricted 3) :
    ∃ M : LorentzGroup.restricted 3,
      (M : LorentzGroup 3).1
        = Matrix.transpose ((Λ : LorentzGroup 3)⁻¹).1 := by
  obtain ⟨hP, hO⟩ := Λ.2
  refine ⟨⟨LorentzGroup.transpose ((Λ : LorentzGroup 3)⁻¹), ?_⟩, rfl⟩
  show LorentzGroup.IsProper (LorentzGroup.transpose ((Λ : LorentzGroup 3)⁻¹))
    ∧ LorentzGroup.IsOrthochronous (LorentzGroup.transpose ((Λ : LorentzGroup 3)⁻¹))
  constructor
  · show (LorentzGroup.transpose ((Λ : LorentzGroup 3)⁻¹)).1.det = 1
    rw [LorentzGroup.transpose_val, Matrix.det_transpose]
    show (minkowskiMatrix.dual (Λ : LorentzGroup 3).1).det = 1
    rw [minkowskiMatrix.det_dual]
    exact hP
  · rw [← LorentzGroup.isOrthochronous_iff_transpose,
      LorentzGroup.isOrthochronous_inv_iff]
    exact hO

/-! ## C. Axis boosts lift by definition -/

/-- Every coordinate-axis boost in the Lorentz group has a spinor
    preimage: `Lorentz.SL2C.boostAxis i t ht`. Its entries are given by
    `LorentzGroup.boostAxis_apply`. -/
lemma axisBoost_has_preimage (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1 = (LorentzGroup.boostAxis i t ht).1 :=
  ⟨Lorentz.SL2C.boostAxis i t ht, rfl⟩

/-- The identity Lorentz transformation lifts to the identity spinor. -/
lemma one_has_preimage :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1 = (1 : LorentzGroup 3).1 :=
  ⟨1, by simp⟩

/-! ## D. Rotations about the `z`-axis lift -/

/-- The `SL(2, ℂ)` element implementing a rotation about the `z`-axis:
    the diagonal matrix `diag(e^{iθ/2}, e^{-iθ/2})`. -/
noncomputable def sl2cRotationZ (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp (Complex.I * θ / 2), 0; 0, Complex.exp (-Complex.I * θ / 2)], by
    have hsum : Complex.I * (θ : ℂ) / 2 + -Complex.I * (θ : ℂ) / 2 = 0 := by ring
    rw [Matrix.det_fin_two_of, ← Complex.exp_add, hsum]
    simp⟩

/-- The image of `sl2cRotationZ θ` is the `z`-rotation matrix: a
    rotation by `-θ` in the usual right-handed convention (the
    `(x, y)`-entry is `sin θ`). Proved entry by entry through the
    trace formula `L(S)_{ij} = ½ tr (σ'_i S σ'_j S†)`. -/
lemma toLorentzGroup_sl2cRotationZ (θ : ℝ) :
    (Lorentz.SL2C.toLorentzGroup (sl2cRotationZ θ)).1
      = Matrix.fromBlocks 1 0 0
          !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1] := by
  have e1 : Complex.exp (Complex.I * (θ : ℂ) / 2)
      = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have e2 : Complex.exp (-(Complex.I * (θ : ℂ)) / 2)
      = (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -(Complex.I * (θ : ℂ)) / 2 = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos : Complex.cos (θ : ℂ)
      = (Complex.cos ((θ / 2 : ℝ) : ℂ)) ^ 2 - (Complex.sin ((θ / 2 : ℝ) : ℂ)) ^ 2 := by
    have hc : Real.cos θ = (Real.cos (θ / 2)) ^ 2 - (Real.sin (θ / 2)) ^ 2 := by
      have h2 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul]
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, hc]
    push_cast; ring
  have hsin : Complex.sin (θ : ℂ)
      = 2 * Complex.sin ((θ / 2 : ℝ) : ℂ) * Complex.cos ((θ / 2 : ℝ) : ℂ) := by
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h2, Real.sin_two_mul]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    push_cast; ring
  have hstar_cos : (starRingEnd ℂ) (Complex.cos ((θ : ℂ) / 2))
      = Complex.cos ((θ : ℂ) / 2) := by
    rw [starRingEnd_apply]
    have h : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]; simp
    rw [h, ← Complex.ofReal_cos]
    exact Complex.conj_ofReal _
  have hstar_sin : (starRingEnd ℂ) (Complex.sin ((θ : ℂ) / 2))
      = Complex.sin ((θ : ℂ) / 2) := by
    rw [starRingEnd_apply]
    have h : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]; simp
    rw [h, ← Complex.ofReal_sin]
    exact Complex.conj_ofReal _
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by simp
  ext a b
  refine Complex.ofReal_injective ?_
  rw [Lorentz.SL2C.toLorentzGroup_eq_trace,
    PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [sl2cRotationZ, e1, e2, PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.fromBlocks] <;>
    simp only [hstar_cos, hstar_sin]
  all_goals
    try simp only [hcos, hsin]
    try push_cast
    ring_nf
    try simp only [Complex.I_sq, hI4]
    try ring_nf
    try simp only [Complex.cos_sq_add_sin_sq]

/-- Every `z`-rotation matrix has a spinor preimage, namely
    `sl2cRotationZ θ`. -/
lemma rotationZ_has_preimage (θ : ℝ) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.fromBlocks 1 0 0
            !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1] :=
  ⟨sl2cRotationZ θ, toLorentzGroup_sl2cRotationZ θ⟩

/-! ## E. Reduction to surjectivity of the restricted covering map -/

/-- The restricted spinor-lifting statement follows from the
    surjectivity of the restricted covering map
    `Lorentz.SL2C.toRestrictedLorentzGroup`: given `Λ` restricted, its
    inverse-transpose is restricted (section B), so a preimage `S` of
    that restricted element satisfies the linked-pair condition for
    `Λ`. The surjectivity hypothesis is the remaining gap; see the
    module header. -/
theorem spinorLift_exists_of_surjective
    (hsurj : Function.Surjective Lorentz.SL2C.toRestrictedLorentzGroup)
    (Λ : LorentzGroup.restricted 3) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose ((Λ : LorentzGroup 3)⁻¹).1 := by
  obtain ⟨M, hM⟩ := restricted_inv_transpose Λ
  obtain ⟨S, hS⟩ := hsurj M
  refine ⟨S, ?_⟩
  have h1 : (Lorentz.SL2C.toLorentzGroup S).1 = (M : LorentzGroup 3).1 :=
    congrArg (fun X : LorentzGroup.restricted 3 => ((X : LorentzGroup 3)).1) hS
  rw [h1, hM]

/-! ### Axiom audit -/

#print axioms minkowskiMatrix_det_three
#print axioms parityLorentz_det
#print axioms parityLorentz_inv_transpose
#print axioms no_spinor_lift_for_all
#print axioms restricted_inv_transpose
#print axioms axisBoost_has_preimage
#print axioms one_has_preimage
#print axioms toLorentzGroup_sl2cRotationZ
#print axioms rotationZ_has_preimage
#print axioms spinorLift_exists_of_surjective

end SMLib
