/-
  Gauge structure of the Standard Model.

  The gauge group is `SU(3) × SU(2) × U(1)`, with `SU(n)` defined as the
  subgroup of the unitary group cut out by `det = 1` (Mathlib has no
  `SpecialUnitaryGroup`). The fermion content of one generation is organized
  by representation: each left-handed Weyl field carries a colour dimension,
  a weak dimension, and a hypercharge. Right-handed fields appear as their
  left-handed conjugates, so their hypercharges are negated.

  This file states definitions and basic representation data only. The
  anomaly-cancellation identities built on this data live in `SMLib/Anomaly.lean`.
-/

import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

namespace SMLib

/-- The special unitary group `SU(n)`: unitary matrices of determinant 1. -/
def SpecialUnitaryGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℂ).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, Matrix.UnitaryGroup.mul_val] at *
    rw [Matrix.det_mul, hA, hB, mul_one]
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq, Matrix.UnitaryGroup.inv_val] at *
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hA]
    simp

/-- The Standard Model gauge group `SU(3) × SU(2) × U(1)`. -/
abbrev GaugeGroup : Type := SpecialUnitaryGroup 3 × SpecialUnitaryGroup 2 × Circle

noncomputable example : Group GaugeGroup := inferInstance

/-- The left-handed Weyl fermion fields of one Standard Model generation.
    Right-handed fields appear as their left-handed conjugates. -/
inductive Fermion : Type
  | quarkDoublet : Fermion    -- Q_L
  | upSinglet : Fermion       -- u_Rᶜ
  | downSinglet : Fermion     -- d_Rᶜ
  | leptonDoublet : Fermion   -- L_L
  | electronSinglet : Fermion -- e_Rᶜ
  deriving DecidableEq

/-- Manual `Fintype` instance with an explicit element list, so that finite
    sums over the field content reduce cleanly. -/
instance : Fintype Fermion where
  elems := {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet}
  complete := by
    intro f
    cases f <;> simp

/-- Hypercharge `Y` of each left-handed Weyl field (with `Q = T₃ + Y`). -/
def hypercharge : Fermion → ℚ
  | .quarkDoublet => 1 / 6
  | .upSinglet => -2 / 3
  | .downSinglet => 1 / 3
  | .leptonDoublet => -1 / 2
  | .electronSinglet => 1

/-- Dimension of the colour representation: 3 for quarks, 1 for leptons. -/
def colorDim : Fermion → ℕ
  | .quarkDoublet => 3
  | .upSinglet => 3
  | .downSinglet => 3
  | .leptonDoublet => 1
  | .electronSinglet => 1

/-- Dimension of the weak representation: 2 for doublets, 1 for singlets. -/
def weakDim : Fermion → ℕ
  | .quarkDoublet => 2
  | .upSinglet => 1
  | .downSinglet => 1
  | .leptonDoublet => 2
  | .electronSinglet => 1

/-- Total complex dimension of the gauge representation. -/
def repDim (f : Fermion) : ℕ := colorDim f * weakDim f

theorem repDim_quarkDoublet : repDim .quarkDoublet = 6 := rfl
theorem repDim_upSinglet : repDim .upSinglet = 3 := rfl
theorem repDim_downSinglet : repDim .downSinglet = 3 := rfl
theorem repDim_leptonDoublet : repDim .leptonDoublet = 2 := rfl
theorem repDim_electronSinglet : repDim .electronSinglet = 1 := rfl

/-- One generation has 15 left-handed Weyl fields, counting multiplicities. -/
theorem total_fermion_dim : ∑ f : Fermion, repDim f = 15 := by decide

/-! ### Axiom audit -/

#print axioms repDim_quarkDoublet
#print axioms repDim_upSinglet
#print axioms repDim_downSinglet
#print axioms repDim_leptonDoublet
#print axioms repDim_electronSinglet
#print axioms total_fermion_dim

end SMLib
