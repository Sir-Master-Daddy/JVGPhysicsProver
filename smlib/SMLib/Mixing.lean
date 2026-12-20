import Physlib.Particles.FlavorPhysics.CKMMatrix.Basic
import Physlib.Particles.FlavorPhysics.CKMMatrix.Relations
import Physlib.Particles.NeutrinoPhysics.Basic
import Mathlib.Tactic

namespace SMLib

open Matrix Complex
open scoped CKMMatrix

/-! ### The CKM matrix from the Yukawa diagonalisation

The up-type and down-type Yukawa matrices are diagonalised by unitary
matrices `U_u` and `U_d`. The charged-current interaction then couples
the mass eigenstates through the CKM matrix `V = U_u† U_d`.
-/

/-- The CKM matrix built from the unitaries diagonalising the up-type and
    down-type Yukawa matrices. (`CKMMatrix` is defined as
    `unitaryGroup (Fin 3) ℂ`, so this is a CKM matrix.) -/
noncomputable def ckmFromDiagonalizing (Uu Ud : unitaryGroup (Fin 3) ℂ) :
    unitaryGroup (Fin 3) ℂ := Uu⁻¹ * Ud

/-- As a matrix, `V = U_u† U_d`. -/
theorem ckmFromDiagonalizing_apply (Uu Ud : unitaryGroup (Fin 3) ℂ) :
    (ckmFromDiagonalizing Uu Ud : Matrix (Fin 3) (Fin 3) ℂ)
      = (Uu : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (Ud : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [ckmFromDiagonalizing]
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val,
    star_eq_conjTranspose]

/-- The first row of the CKM matrix is normalized:
    `|V_ud|² + |V_us|² + |V_ub|² = 1`. -/
theorem ckm_fst_row_normalized (V : CKMMatrix) :
    norm [V]ud ^ 2 + norm [V]us ^ 2 + norm [V]ub ^ 2 = 1 :=
  CKMMatrix.fst_row_normalized_abs V

/-- The second row of the CKM matrix is normalized:
    `|V_cd|² + |V_cs|² + |V_cb|² = 1`. -/
theorem ckm_snd_row_normalized (V : CKMMatrix) :
    norm [V]cd ^ 2 + norm [V]cs ^ 2 + norm [V]cb ^ 2 = 1 :=
  CKMMatrix.snd_row_normalized_abs V

/-- The third row of the CKM matrix is normalized:
    `|V_td|² + |V_ts|² + |V_tb|² = 1`. -/
theorem ckm_thd_row_normalized (V : CKMMatrix) :
    norm [V]td ^ 2 + norm [V]ts ^ 2 + norm [V]tb ^ 2 = 1 :=
  CKMMatrix.thd_row_normalized_abs V

/-- The first column of the CKM matrix is normalized:
    `|V_ud|² + |V_cd|² + |V_td|² = 1`. -/
theorem ckm_fst_col_normalized (V : CKMMatrix) :
    norm [V]ud ^ 2 + norm [V]cd ^ 2 + norm [V]td ^ 2 = 1 :=
  CKMMatrix.VAbs_sum_sq_col_eq_one ⟦V⟧ 0

/-- The second column of the CKM matrix is normalized:
    `|V_us|² + |V_cs|² + |V_ts|² = 1`. -/
theorem ckm_snd_col_normalized (V : CKMMatrix) :
    norm [V]us ^ 2 + norm [V]cs ^ 2 + norm [V]ts ^ 2 = 1 :=
  CKMMatrix.VAbs_sum_sq_col_eq_one ⟦V⟧ 1

/-- The third column of the CKM matrix is normalized:
    `|V_ub|² + |V_cb|² + |V_tb|² = 1`. -/
theorem ckm_thd_col_normalized (V : CKMMatrix) :
    norm [V]ub ^ 2 + norm [V]cb ^ 2 + norm [V]tb ^ 2 = 1 :=
  CKMMatrix.thd_col_normalized_abs V

/-! ### The PMNS matrix from the lepton diagonalisation

The charged-lepton and neutrino sectors are diagonalised by unitary
matrices `U_l` and `U_ν`. The lepton charged-current interaction couples
through the PMNS matrix `U = U_l† U_ν`.
-/

/-- The PMNS matrix built from the unitaries diagonalising the
    charged-lepton and neutrino sectors. -/
noncomputable def pmnsFromDiagonalizing (Ul Unu : unitaryGroup (Fin 3) ℂ) :
    unitaryGroup (Fin 3) ℂ := Ul⁻¹ * Unu

/-- As a matrix, `U = U_l† U_ν`. -/
theorem pmnsFromDiagonalizing_apply (Ul Unu : unitaryGroup (Fin 3) ℂ) :
    (pmnsFromDiagonalizing Ul Unu : Matrix (Fin 3) (Fin 3) ℂ)
      = (Ul : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (Unu : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [pmnsFromDiagonalizing]
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val,
    star_eq_conjTranspose]

/-! ### Axiom audit -/

#print axioms ckmFromDiagonalizing_apply
#print axioms ckm_fst_row_normalized
#print axioms ckm_snd_row_normalized
#print axioms ckm_thd_row_normalized
#print axioms ckm_fst_col_normalized
#print axioms ckm_snd_col_normalized
#print axioms ckm_thd_col_normalized
#print axioms pmnsFromDiagonalizing_apply

end SMLib
