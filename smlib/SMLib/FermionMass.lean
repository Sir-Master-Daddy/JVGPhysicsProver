import SMLib.Yukawa
import Mathlib.Tactic

namespace SMLib

open Matrix

/-! ### Fermion masses as eigenvalues of the mass matrix

In the flavour basis where the Yukawa matrix `Y` is diagonal with entries
`d 0, d 1, d 2`, the mass matrix `M = (v/√2) • Y` is diagonal, and the
three fermion masses are its eigenvalues `m_i = y_i * v / √2`.
-/

/-- The diagonal mass matrix has the Yukawa masses on the diagonal. -/
theorem yukawaMassMatrix_diagonal_apply (d : Fin 3 → ℝ) (v : ℝ) (i j : Fin 3) :
    yukawaMassMatrix (Matrix.diagonal d) v i j
      = if i = j then yukawaMass (d i) v else 0 := by
  simp [yukawaMassMatrix, yukawaMass, Matrix.diagonal]
  by_cases h : i = j <;> simp [h] <;> ring

/-- The standard basis vectors are eigenvectors of the diagonal mass
    matrix, with eigenvalues the Yukawa masses: the masses are the
    eigenvalues of the mass matrix. -/
theorem yukawaMassMatrix_diagonal_eigenvector (d : Fin 3 → ℝ) (v : ℝ) (i : Fin 3) :
    yukawaMassMatrix (Matrix.diagonal d) v *ᵥ (Pi.single i (1 : ℝ))
      = yukawaMass (d i) v • Pi.single i (1 : ℝ) := by
  ext j
  simp [yukawaMassMatrix, yukawaMass, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.diagonal, Pi.single_apply]
  by_cases h : j = i <;> simp [h] <;> ring

/-- The trace of the diagonal mass matrix is the sum of the three masses. -/
theorem yukawaMassMatrix_diagonal_trace (d : Fin 3 → ℝ) (v : ℝ) :
    Matrix.trace (yukawaMassMatrix (Matrix.diagonal d) v)
      = yukawaMass (d 0) v + yukawaMass (d 1) v + yukawaMass (d 2) v := by
  simp [yukawaMassMatrix, yukawaMass, Matrix.trace, Fin.sum_univ_three,
    Matrix.diagonal]
  ring

/-! ### Axiom audit -/

#print axioms yukawaMassMatrix_diagonal_apply
#print axioms yukawaMassMatrix_diagonal_eigenvector
#print axioms yukawaMassMatrix_diagonal_trace

end SMLib
