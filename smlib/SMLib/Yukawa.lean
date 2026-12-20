/-
  Yukawa sector — fermion masses after electroweak symmetry breaking.

  In the flavour basis where the Yukawa matrix is diagonal, each fermion
  gets its mass from the Higgs vacuum value `v` by

  `m_f = y_f * v / √2`,

  where `y_f` is the Yukawa coupling and `v = higgsVev μsq lam`
  (`v = √(μ²/λ)`, proved in `SMLib/Higgs.lean`). Hence
  `m_f² = y_f² * μ² / (2λ)`.

  What is NOT claimed here: CKM/PMNS mixing (that needs the
  off-diagonal Yukawa matrices and their diagonalisation — future work),
  any numerical value of a Yukawa coupling or fermion mass, and the
  gauge-boson masses (they need the kinetic modules).
-/

import SMLib.Higgs
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SMLib

/-- The fermion mass from a Yukawa coupling `y` at vacuum value `v`:
    `m = y * v / √2`. -/
noncomputable def yukawaMass (y v : ℝ) : ℝ := y * v / Real.sqrt 2

/-- The Yukawa mass matrix for one generation triplet, at vacuum value `v`:
    `(v / √2) • Y`. -/
noncomputable def yukawaMassMatrix (Y : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (v / Real.sqrt 2) • Y

/-! ### 1. Basic properties of a single Yukawa mass -/

/-- A Yukawa mass is non-negative for non-negative coupling and vev. -/
theorem yukawaMass_nonneg {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    0 ≤ yukawaMass y v := by
  unfold yukawaMass
  exact div_nonneg (mul_nonneg hy hv) (Real.sqrt_nonneg 2)

/-- A Yukawa mass is positive for positive coupling and vev. -/
theorem yukawaMass_pos {y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    0 < yukawaMass y v := by
  unfold yukawaMass
  exact div_pos (mul_pos hy hv) (Real.sqrt_pos.mpr (by norm_num))

/-- At non-zero vev, the mass vanishes exactly when the coupling does. -/
theorem yukawaMass_eq_zero_iff {y v : ℝ} (hv : 0 < v) :
    yukawaMass y v = 0 ↔ y = 0 := by
  unfold yukawaMass
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact h1
      · exact absurd h1 (ne_of_gt hv)
    · exact absurd h (by positivity : Real.sqrt 2 ≠ 0)
  · intro h
    left
    rw [h]
    simp

/-- Yukawa masses scale linearly in the coupling. -/
theorem yukawaMass_smul {c y v : ℝ} :
    yukawaMass (c * y) v = c * yukawaMass y v := by
  unfold yukawaMass
  ring

/-! ### 2. Mass in terms of the Higgs potential parameters -/

/-- `m² = y² * μ² / (2λ)` at the Higgs vacuum. -/
theorem yukawaMass_sq {y μsq lam : ℝ} (hμ : 0 ≤ μsq) (hlam : 0 < lam) :
    (yukawaMass y (higgsVev μsq lam)) ^ 2 = y ^ 2 * μsq / (2 * lam) := by
  have hv2 := higgsVev_sq hμ hlam
  unfold yukawaMass
  rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), mul_pow, hv2]
  field_simp

/-- The mass ratio of two fermions at the same vev is the ratio of
    their Yukawa couplings. -/
theorem yukawaMass_ratio {y₁ y₂ v : ℝ} (hv : 0 < v) (hy₂ : y₂ ≠ 0) :
    yukawaMass y₁ v / yukawaMass y₂ v = y₁ / y₂ := by
  unfold yukawaMass
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-! ### 3. Three-generation mass matrix -/

/-- Entrywise: the mass matrix entry is the Yukawa mass of that coupling. -/
theorem yukawaMassMatrix_apply {Y : Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ}
    (i j : Fin 3) :
    yukawaMassMatrix Y v i j = yukawaMass (Y i j) v := by
  unfold yukawaMassMatrix yukawaMass
  rw [Matrix.smul_apply]
  simp [smul_eq_mul]
  ring

/-- The determinant scales as `(v / √2)³` times the Yukawa determinant. -/
theorem yukawaMassMatrix_det {Y : Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ} :
    (yukawaMassMatrix Y v).det = (v / Real.sqrt 2) ^ 3 * Y.det := by
  unfold yukawaMassMatrix
  rw [Matrix.det_smul]
  simp

/-- For a diagonal Yukawa matrix with entries `d₀, d₁, d₂`, the
    determinant of the mass matrix is the product of the three
    Yukawa masses. -/
theorem yukawaMassMatrix_diagonal_det {d : Fin 3 → ℝ} {v : ℝ} :
    (yukawaMassMatrix (Matrix.diagonal d) v).det =
      yukawaMass (d 0) v * yukawaMass (d 1) v * yukawaMass (d 2) v := by
  rw [yukawaMassMatrix_det, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, yukawaMass]
  ring

/-! ### Axiom audit -/

#print axioms yukawaMass_nonneg
#print axioms yukawaMass_pos
#print axioms yukawaMass_eq_zero_iff
#print axioms yukawaMass_smul
#print axioms yukawaMass_sq
#print axioms yukawaMass_ratio
#print axioms yukawaMassMatrix_apply
#print axioms yukawaMassMatrix_det
#print axioms yukawaMassMatrix_diagonal_det

end SMLib
