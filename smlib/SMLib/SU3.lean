import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.Basic
import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases
import SMLib.GaugeKinetic
import SMLib.FermionKinetic
import SMLib.FermionContent
import Mathlib.Tactic

namespace SMLib

open SULieAlgebra
open GellMannIndex

/-- The SU(3) Gell-Mann `f`-symbols, as a function on `Fin 8` indices,
    transported from PhysLib's `gellMannStructureConst` along
    `GellMannIndex 3 ≃ Fin 8`. -/
noncomputable def su3F (a b c : Fin 8) : ℝ :=
  gellMannStructureConst (equivThree.symm a) (equivThree.symm b)
    (equivThree.symm c)

/-- `su3F` is antisymmetric in its first two indices. -/
theorem su3F_antisymm12 (a b c : Fin 8) : su3F a b c = -su3F b a c := by
  set_option maxHeartbeats 800000 in
  show gellMannStructureConst (equivThree.symm a) (equivThree.symm b)
      (equivThree.symm c)
    = -gellMannStructureConst (equivThree.symm b) (equivThree.symm a)
        (equivThree.symm c)
  exact gellMannStructureConst_swap _ _ _

/-- `su3F` is antisymmetric in its last two indices. -/
theorem su3F_antisymm23 (a b c : Fin 8) : su3F a b c = -su3F a c b := by
  set_option maxHeartbeats 800000 in
  show gellMannStructureConst (equivThree.symm a) (equivThree.symm b)
      (equivThree.symm c)
    = -gellMannStructureConst (equivThree.symm a) (equivThree.symm c)
        (equivThree.symm b)
  have h1 := gellMannStructureConst_cycle (equivThree.symm a) (equivThree.symm b)
    (equivThree.symm c)
  have h2 := gellMannStructureConst_swap (equivThree.symm b) (equivThree.symm c)
    (equivThree.symm a)
  have h3 := gellMannStructureConst_cycle (equivThree.symm c) (equivThree.symm b)
    (equivThree.symm a)
  have h4 := gellMannStructureConst_cycle (equivThree.symm b) (equivThree.symm a)
    (equivThree.symm c)
  linarith

/-- The nested bracket `⁅λ_a, ⁅λ_b, λ_c⁆⁆` expanded in the Gell-Mann basis. -/
theorem nested_bracket_gellMann (a b c : GellMannIndex 3) :
    ⁅gellMannMatrices a, ⁅gellMannMatrices b, gellMannMatrices c⁆⁆
      = ∑ d, (4 * ∑ e, gellMannStructureConst b c e
          * gellMannStructureConst a e d) • gellMannMatrices d := by
  rw [lie_gellMannMatrices b c, lie_sum Finset.univ _ (gellMannMatrices a)]
  rw [Finset.sum_congr rfl (fun e _ => LieAlgebra.lie_smul _ _ _)]
  rw [Finset.sum_congr rfl (fun e _ => congrArg (fun X => (-2 * gellMannStructureConst b c e) • X)
    (lie_gellMannMatrices a e))]
  rw [Finset.sum_congr rfl (fun e _ => Finset.smul_sum)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_congr rfl (fun e _ => smul_smul _ _ _), ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Extracting the `d`-th Gell-Mann coordinate of a basis expansion. -/
theorem gellMannBasis_repr_sum (d : GellMannIndex 3) (c : GellMannIndex 3 → ℝ) :
    gellMannBasis.repr (∑ e, c e • gellMannMatrices e) d = c d := by
  rw [map_sum]
  simp only [← gellMannBasis_apply, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The Jacobi identity for the Gell-Mann structure constants, in the
    coefficient form obtained from the Lie-bracket Jacobi identity. -/
theorem gellMannStructureConst_jacobi (a b c d : GellMannIndex 3) :
    ∑ e, (gellMannStructureConst b c e * gellMannStructureConst a e d
      + gellMannStructureConst c a e * gellMannStructureConst b e d
      + gellMannStructureConst a b e * gellMannStructureConst c e d) = 0 := by
  have hjac : ⁅gellMannMatrices a, ⁅gellMannMatrices b, gellMannMatrices c⁆⁆
      + ⁅gellMannMatrices b, ⁅gellMannMatrices c, gellMannMatrices a⁆⁆
      + ⁅gellMannMatrices c, ⁅gellMannMatrices a, gellMannMatrices b⁆⁆ = 0 :=
    lie_jacobi _ _ _
  have h := congrArg (fun X => gellMannBasis.repr X d) hjac
  rw [map_add, map_add, map_zero] at h
  rw [nested_bracket_gellMann a b c, nested_bracket_gellMann b c a,
    nested_bracket_gellMann c a b] at h
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at h
  rw [gellMannBasis_repr_sum, gellMannBasis_repr_sum, gellMannBasis_repr_sum] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- The Gell-Mann structure constants are antisymmetric in their last
    two indices (from cyclic invariance and the first-two swap). -/
theorem gellMannStructureConst_antisymm23 (a b c : GellMannIndex 3) :
    gellMannStructureConst a b c = -gellMannStructureConst a c b := by
  have h1 := gellMannStructureConst_cycle a b c
  have h2 := gellMannStructureConst_swap b c a
  have h3 := gellMannStructureConst_cycle c b a
  have h4 := gellMannStructureConst_cycle b a c
  linarith

/-- The Jacobi identity for `su3F`. -/
theorem su3F_jacobi (a b c d : Fin 8) :
    ∑ e, (su3F a d e * su3F b c e + su3F b d e * su3F c a e
      + su3F c d e * su3F a b e) = 0 := by
  set_option maxHeartbeats 800000 in
  have key := gellMannStructureConst_jacobi (equivThree.symm a) (equivThree.symm b)
    (equivThree.symm c) (equivThree.symm d)
  rw [← Equiv.sum_comp equivThree]
  simp only [su3F, Equiv.symm_apply_apply]
  have hsum : ∑ e : GellMannIndex 3,
        (gellMannStructureConst (equivThree.symm a) (equivThree.symm d) e
          * gellMannStructureConst (equivThree.symm b) (equivThree.symm c) e
        + gellMannStructureConst (equivThree.symm b) (equivThree.symm d) e
          * gellMannStructureConst (equivThree.symm c) (equivThree.symm a) e
        + gellMannStructureConst (equivThree.symm c) (equivThree.symm d) e
          * gellMannStructureConst (equivThree.symm a) (equivThree.symm b) e)
      = -∑ e : GellMannIndex 3,
        (gellMannStructureConst (equivThree.symm b) (equivThree.symm c) e
          * gellMannStructureConst (equivThree.symm a) e (equivThree.symm d)
        + gellMannStructureConst (equivThree.symm c) (equivThree.symm a) e
          * gellMannStructureConst (equivThree.symm b) e (equivThree.symm d)
        + gellMannStructureConst (equivThree.symm a) (equivThree.symm b) e
          * gellMannStructureConst (equivThree.symm c) e (equivThree.symm d)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [gellMannStructureConst_antisymm23 (equivThree.symm a) (equivThree.symm d) e,
      gellMannStructureConst_antisymm23 (equivThree.symm b) (equivThree.symm d) e,
      gellMannStructureConst_antisymm23 (equivThree.symm c) (equivThree.symm d) e]
    ring
  rw [hsum, key]
  simp

/-- The SU(3) structure constants as a `StructureConstants 8` object:
    the Gell-Mann `f`-symbols, totally antisymmetric and satisfying the
    Jacobi identity. -/
noncomputable def su3StructureConstants : StructureConstants 8 where
  f := su3F
  antisymm12 := su3F_antisymm12
  antisymm23 := su3F_antisymm23
  jacobi := su3F_jacobi

/-- The fundamental representation of SU(3): `T^a = λ^a / 2`. -/
noncomputable def su3FundRep : Representation 3 su3StructureConstants where
  T a := (1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm a)).1
  lie a b := by
    set_option maxHeartbeats 800000 in
    -- The matrix commutator, via the Lie bracket
    have hcomm : (gellMannMatrices (equivThree.symm a)).1
        * (gellMannMatrices (equivThree.symm b)).1
        - (gellMannMatrices (equivThree.symm b)).1
        * (gellMannMatrices (equivThree.symm a)).1
        = (-Complex.I) • (⁅gellMannMatrices (equivThree.symm a),
            gellMannMatrices (equivThree.symm b)⁆.1) := by
      rw [SULieAlgebra.val_bracket]
      rw [smul_smul]
      simp
    have hlie := lie_gellMannMatrices (equivThree.symm a) (equivThree.symm b)
    have hcoe : (⁅gellMannMatrices (equivThree.symm a),
          gellMannMatrices (equivThree.symm b)⁆ : SULieAlgebra 3 ℂ).1
        = ∑ c, (-2 * gellMannStructureConst (equivThree.symm a)
            (equivThree.symm b) c : ℝ) • (gellMannMatrices c).1 := by
      rw [hlie]
      simp [Submodule.coe_sum, Submodule.coe_smul]
    show (1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm a)).1
        * ((1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm b)).1)
      - (1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm b)).1
        * ((1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm a)).1)
      = Complex.I • ∑ c, (su3StructureConstants.f a b c : ℂ)
          • ((1 / 2 : ℂ) • (gellMannMatrices (equivThree.symm c)).1)
    rw [smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, Matrix.mul_smul,
      ← smul_sub, ← smul_sub, hcomm, hcoe]
    rw [← Equiv.sum_comp equivThree]
    simp only [Equiv.symm_apply_apply, su3StructureConstants, su3F]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring

#print axioms su3FundRep

/-- The standard fermion content with the SU(3) colour sector fixed to
    the Gell-Mann structure constants and the fundamental representation:
    all 15 sectors (5 fields × 3 generations) with the physical colour
    and weak representations. -/
noncomputable def standardFermionContentSU3
    (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) : List FullFermionSector :=
  standardFermionContent su3StructureConstants su3FundRep gStrong gWeak gHyper
    Gcfg Wcfg Bcfg fieldCfg yukawa

/-- The standard fermion content (with the physical SU(3) sector) has
    15 sectors. -/
theorem standardFermionContentSU3_length (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) :
    (standardFermionContentSU3 gStrong gWeak gHyper Gcfg Wcfg Bcfg fieldCfg
      yukawa).length = 15 :=
  standardFermionContent_length su3StructureConstants su3FundRep gStrong gWeak
    gHyper Gcfg Wcfg Bcfg fieldCfg yukawa

/-- The standard fermion content (with the physical SU(3) sector) has
    total internal dimension 45. -/
theorem standardFermionContentSU3_dim (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) :
    ((standardFermionContentSU3 gStrong gWeak gHyper Gcfg Wcfg Bcfg fieldCfg
      yukawa).map (fun s => repDim s.field)).sum = 45 :=
  standardFermionContent_dim su3StructureConstants su3FundRep gStrong gWeak
    gHyper Gcfg Wcfg Bcfg fieldCfg yukawa

theorem gellMannMatrix_0 : (gellMannMatrices (equivThree.symm 0)).1
    = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  have h := congrFun gellMannMatrices_three 0; simpa using h

theorem gellMannMatrix_1 : (gellMannMatrices (equivThree.symm 1)).1
    = !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by
  have h := congrFun gellMannMatrices_three 1; simpa using h

theorem gellMannMatrix_2 : (gellMannMatrices (equivThree.symm 2)).1
    = !![1, 0, 0; 0, -1, 0; 0, 0, 0] := by
  have h := congrFun gellMannMatrices_three 2; simpa using h

theorem gellMannMatrix_3 : (gellMannMatrices (equivThree.symm 3)).1
    = !![0, 0, 1; 0, 0, 0; 1, 0, 0] := by
  have h := congrFun gellMannMatrices_three 3; simpa using h

theorem gellMannMatrix_4 : (gellMannMatrices (equivThree.symm 4)).1
    = !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0] := by
  have h := congrFun gellMannMatrices_three 4; simpa using h

theorem gellMannMatrix_5 : (gellMannMatrices (equivThree.symm 5)).1
    = !![0, 0, 0; 0, 0, 1; 0, 1, 0] := by
  have h := congrFun gellMannMatrices_three 5; simpa using h

theorem gellMannMatrix_6 : (gellMannMatrices (equivThree.symm 6)).1
    = !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] := by
  have h := congrFun gellMannMatrices_three 6; simpa using h

theorem gellMannMatrix_7 : (gellMannMatrices (equivThree.symm 7)).1
    = (1 / Real.sqrt 3 : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, -2] := by
  have h := congrFun gellMannMatrices_three 7; simpa using h

/-- The standard non-zero Gell-Mann `f`-symbols (physics 1-based indices):
    `f¹²³ = 1`. -/
theorem su3F_123 : su3F 0 1 2 = 1 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_0, gellMannMatrix_1, gellMannMatrix_2]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f¹⁴⁷ = 1/2`. -/
theorem su3F_147 : su3F 0 3 6 = 1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_0, gellMannMatrix_3, gellMannMatrix_6]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f²⁴⁶ = 1/2`. -/
theorem su3F_246 : su3F 1 3 5 = 1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_1, gellMannMatrix_3, gellMannMatrix_5]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f²⁵⁷ = 1/2`. -/
theorem su3F_257 : su3F 1 4 6 = 1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_1, gellMannMatrix_4, gellMannMatrix_6]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f³⁴⁵ = 1/2`. -/
theorem su3F_345 : su3F 2 3 4 = 1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_2, gellMannMatrix_3, gellMannMatrix_4]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f¹⁵⁶ = -1/2`. -/
theorem su3F_156 : su3F 0 4 5 = -1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_0, gellMannMatrix_4, gellMannMatrix_5]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f³⁶⁷ = -1/2`. -/
theorem su3F_367 : su3F 2 5 6 = -1 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_2, gellMannMatrix_5, gellMannMatrix_6]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  norm_num [Complex.ext_iff]

/-- `f⁴⁵⁸ = √3/2`. -/
theorem su3F_458 : su3F 3 4 7 = Real.sqrt 3 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_3, gellMannMatrix_4, gellMannMatrix_7]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  ring

/-- `f⁶⁷⁸ = √3/2`. -/
theorem su3F_678 : su3F 5 6 7 = Real.sqrt 3 / 2 := by
  set_option maxHeartbeats 800000 in
  unfold su3F
  rw [gellMannStructureConst, adjointContr_tmul, SULieAlgebra.val_bracket,
    gellMannMatrix_5, gellMannMatrix_6, gellMannMatrix_7]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  ring

end SMLib
