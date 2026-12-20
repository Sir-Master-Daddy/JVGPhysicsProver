import Physlib.Relativity.PauliMatrices.Basic
import SMLib.Gauge
import SMLib.GaugeKinetic
import SMLib.FermionKinetic
import SMLib.Yukawa
import Mathlib.Tactic

namespace SMLib

open _root_.Fermion
open Fermion.Dirac
open Complex
open Matrix
open PauliMatrix

/-! ### Field configurations over a product index type

A Standard Model fermion field carries two internal indices: a colour
index and a weak index. Its configuration is one Dirac spinor (and its
spacetime derivatives) per pair of indices.
-/

/-- A fermion field configuration over a finite internal index type:
    one Dirac spinor (and its derivatives) per internal index. -/
structure FermionFieldConfig (ι : Type*) [Fintype ι] where
  ψ : ι → Dirac
  dψ : ι → STIdx → Dirac

/-- The zero field configuration. -/
def FermionFieldConfig.zero (ι : Type*) [Fintype ι] : FermionFieldConfig ι where
  ψ _ := 0
  dψ _ _ := 0

/-! ### The multi-factor covariant derivative

The covariant derivative of a Standard Model fermion field sums the
gauge terms of its three factors: colour (SU(3)), weak (SU(2)) and
hypercharge (U(1), a scalar multiple of the identity):
`D_μ ψ = ∂_μ ψ − i g_s G^a_μ T^a ψ − i g W^a_μ T^a ψ − i g' Y B_μ ψ`.
The colour and weak terms act on their own index; the hypercharge term
is a scalar multiple of the field.
-/

/-- The multi-factor covariant derivative of a fermion field with
    colour dimension `c` and weak dimension `w`. -/
noncomputable def fullCovDeriv {c w : ℕ}
    (f3 : StructureConstants 8) (rep3 : Representation c f3)
    (g3 : ℝ) (Gcfg : GaugeConfig 8)
    (f2 : StructureConstants 3) (rep2 : Representation w f2)
    (g2 : ℝ) (Wcfg : GaugeConfig 3)
    (Y : ℚ) (g1 : ℝ) (Bcfg : GaugeConfig 1)
    (fcfg : FermionFieldConfig (Fin c × Fin w)) :
    Fin c × Fin w → STIdx → Dirac :=
  fun ij μ => fcfg.dψ ij μ
    - ∑ a, ∑ i', (Complex.I * (g3 : ℂ) * (Gcfg.A a μ : ℂ) * rep3.T a ij.1 i') • fcfg.ψ ⟨i', ij.2⟩
    - ∑ a, ∑ j', (Complex.I * (g2 : ℂ) * (Wcfg.A a μ : ℂ) * rep2.T a ij.2 j') • fcfg.ψ ⟨ij.1, j'⟩
    - (Complex.I * (g1 : ℂ) * (Y : ℂ) * (Bcfg.A 0 μ : ℂ)) • fcfg.ψ ij

/-! ### The full fermion sector -/

/-- A fermion field with all its gauge data: the field and generation,
    the colour and weak representations and gauge configurations, the
    hypercharge, and the field configuration. The colour representation
    acts on `Fin (colorDim field)`, the weak representation on
    `Fin (weakDim field)`; singlets use the trivial representation. -/
structure FullFermionSector where
  field : Fermion
  generation : Fin 3
  f3 : StructureConstants 8
  rep3 : Representation (colorDim field) f3
  g3 : ℝ
  Gcfg : GaugeConfig 8
  f2 : StructureConstants 3
  rep2 : Representation (weakDim field) f2
  g2 : ℝ
  Wcfg : GaugeConfig 3
  hypercharge : ℚ
  g1 : ℝ
  Bcfg : GaugeConfig 1
  fcfg : FermionFieldConfig (Fin (colorDim field) × Fin (weakDim field))
  yukawa : ℝ

/-- The covariant derivative of a full fermion sector. -/
noncomputable def fullSectorCovDeriv (s : FullFermionSector) :
    Fin (colorDim s.field) × Fin (weakDim s.field) → STIdx → Dirac :=
  fullCovDeriv s.f3 s.rep3 s.g3 s.Gcfg s.f2 s.rep2 s.g2 s.Wcfg
    s.hypercharge s.g1 s.Bcfg s.fcfg

/-! ### The kinetic term and its split -/

/-- The fermion kinetic term `i Σ ψ̄ γ^μ (D_μ ψ)` of a full sector,
    with the multi-factor covariant derivative. -/
noncomputable def fullFermionKineticTerm (s : FullFermionSector) : ℂ :=
  Complex.I * ∑ ij, ∑ μ, diracAdjoint (s.fcfg.ψ ij)
    (gamma μ (fullSectorCovDeriv s ij μ))

/-- The free kinetic term `i Σ ψ̄ γ^μ ∂_μ ψ` (no gauge fields). -/
noncomputable def fullFreeKineticTerm {c w : ℕ}
    (fcfg : FermionFieldConfig (Fin c × Fin w)) : ℂ :=
  Complex.I * ∑ ij, ∑ μ, diracAdjoint (fcfg.ψ ij) (gamma μ (fcfg.dψ ij μ))

/-- The colour interaction term `g_s Σ ψ̄ γ^μ G^a_μ T^a ψ`. -/
noncomputable def colorInteractionTerm (s : FullFermionSector) : ℂ :=
  (s.g3 : ℂ) * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ, ∑ a,
    ∑ i', (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i'
      * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))

/-- The weak interaction term `g Σ ψ̄ γ^μ W^a_μ T^a ψ`. -/
noncomputable def weakInteractionTerm (s : FullFermionSector) : ℂ :=
  (s.g2 : ℂ) * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ, ∑ a,
    ∑ j', (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j'
      * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))

/-- The hypercharge interaction term `g' Y Σ ψ̄ γ^μ B_μ ψ`. -/
noncomputable def hyperchargeInteractionTerm (s : FullFermionSector) : ℂ :=
  ((s.g1 : ℂ) * (s.hypercharge : ℂ))
    * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
      (s.Bcfg.A 0 μ : ℂ) * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))

/-- The Dirac mass term `−m ψ̄ψ` for a full sector, with the mass
    `m = y v / √2` from the Yukawa coupling `y` and the Higgs vev `v`. -/
noncomputable def fullFermionMassTerm (s : FullFermionSector) (v : ℝ) : ℂ :=
  -((yukawaMass s.yukawa v : ℝ) : ℂ)
    * ∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field),
      diracAdjoint (s.fcfg.ψ ij) (s.fcfg.ψ ij)

/-- The kinetic term splits into the free part and the three gauge
    interaction terms (colour, weak, hypercharge). -/
theorem fullFermionKineticTerm_split (s : FullFermionSector) :
    fullFermionKineticTerm s
      = fullFreeKineticTerm s.fcfg + colorInteractionTerm s
        + weakInteractionTerm s + hyperchargeInteractionTerm s := by
  have hsummand : ∀ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∀ μ : STIdx,
      diracAdjoint (s.fcfg.ψ ij) (gamma μ (fullSectorCovDeriv s ij μ))
        = diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ))
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)) := by
    intro ij μ
    show diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            • s.fcfg.ψ ⟨i', ij.2⟩
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            • s.fcfg.ψ ⟨ij.1, j'⟩
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            • s.fcfg.ψ ij))
      = diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ))
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hB3 : Complex.I * (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
      = -(colorInteractionTerm s) := by
    unfold colorInteractionTerm
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro ij _
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro i' _
    simp only [← mul_assoc, Complex.I_mul_I]
    ring
  have hB2 : Complex.I * (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
      = -(weakInteractionTerm s) := by
    unfold weakInteractionTerm
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro ij _
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro j' _
    simp only [← mul_assoc, Complex.I_mul_I]
    ring
  have hB1 : Complex.I * (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
          * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij)))
      = -(hyperchargeInteractionTerm s) := by
    unfold hyperchargeInteractionTerm
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro ij _
    apply Finset.sum_congr rfl; intro μ _
    simp only [← mul_assoc, Complex.I_mul_I]
    ring
  have hsplit : (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
        (diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ))
        - ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩))
        - ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩))
        - (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))))
      = (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
          diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.dψ ij μ)))
      - (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
          ∑ a, ∑ i', (Complex.I * (s.g3 : ℂ) * (s.Gcfg.A a μ : ℂ) * s.rep3.T a ij.1 i')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨i', ij.2⟩)))
      - (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
          ∑ a, ∑ j', (Complex.I * (s.g2 : ℂ) * (s.Wcfg.A a μ : ℂ) * s.rep2.T a ij.2 j')
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ⟨ij.1, j'⟩)))
      - (∑ ij : Fin (colorDim s.field) × Fin (weakDim s.field), ∑ μ,
          (Complex.I * (s.g1 : ℂ) * (s.hypercharge : ℂ) * (s.Bcfg.A 0 μ : ℂ))
            * diracAdjoint (s.fcfg.ψ ij) (gamma μ (s.fcfg.ψ ij))) := by
    simp only [Finset.sum_sub_distrib]
  unfold fullFermionKineticTerm fullFreeKineticTerm
  rw [Finset.sum_congr rfl (fun ij _ => Finset.sum_congr rfl (fun μ _ => hsummand ij μ))]
  rw [hsplit, mul_sub, mul_sub, mul_sub, hB3, hB2, hB1,
    sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add]

/-! ### Representations: trivial, fundamental, antifundamental -/

/-- The trivial representation of any Lie algebra: every generator acts
    as zero. Used for singlets. -/
def trivialRepOf {m : ℕ} (f : StructureConstants m) (n : ℕ) : Representation n f where
  T _ := 0
  lie _ _ := by simp

/-- The SU(2) fundamental representation: the generators are the Pauli
    matrices halved, `T^a = σ^a / 2`, with the Levi-Civita structure
    constants. -/
noncomputable def su2FundRep : Representation 2 su2StructureConstants where
  T a := (1 / 2 : ℂ) • pauliMatrix (Sum.inr a)
  lie a b := by
    fin_cases a <;> fin_cases b <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [su2StructureConstants, Fin.sum_univ_three, eps3, pauliMatrix,
        Matrix.smul_apply, Matrix.sub_apply] <;>
      ring_nf <;>
      try simp only [Complex.I_sq] <;>
      ring

/-- The antifundamental (conjugate) representation: the generators are
    the negative transposes, `T̄^a = −(T^a)ᵀ`. Used for the
    anti-quark fields `uᶜ` and `dᶜ`, which transform in the `3̄` of
    colour. -/
noncomputable def antifundRep {m n : ℕ} {f : StructureConstants m}
    (rep : Representation n f) : Representation n f where
  T a := -(rep.T a)ᵀ
  lie a b := by
    have h := rep.lie a b
    change (-(rep.T a)ᵀ) * (-(rep.T b)ᵀ) - (-(rep.T b)ᵀ) * (-(rep.T a)ᵀ)
      = Complex.I • ∑ c, (f.f a b c : ℂ) • (-(rep.T c)ᵀ)
    rw [neg_mul_neg, neg_mul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_sub,
      show rep.T b * rep.T a - rep.T a * rep.T b
        = -(Complex.I • ∑ c, (f.f a b c : ℂ) • rep.T c) from by rw [← h, neg_sub],
      Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sum]
    simp only [Matrix.transpose_smul, smul_neg, Finset.sum_neg_distrib]

/-- The zero full fermion sector for a field and generation: trivial
    representations, zero couplings, zero configurations. -/
noncomputable def FullFermionSector.zero (fld : Fermion) (gen : Fin 3) :
    FullFermionSector where
  field := fld
  generation := gen
  f3 := zeroStructureConstants 8
  rep3 := trivialRepOf (zeroStructureConstants 8) (colorDim fld)
  g3 := 0
  Gcfg := GaugeConfig.zero 8
  f2 := zeroStructureConstants 3
  rep2 := trivialRepOf (zeroStructureConstants 3) (weakDim fld)
  g2 := 0
  Wcfg := GaugeConfig.zero 3
  hypercharge := _root_.SMLib.hypercharge fld
  g1 := 0
  Bcfg := GaugeConfig.zero 1
  fcfg := FermionFieldConfig.zero _
  yukawa := 0

/-- The kinetic term of the zero sector vanishes. -/
theorem fullFermionKineticTerm_zero (fld : Fermion) (gen : Fin 3) :
    fullFermionKineticTerm (FullFermionSector.zero fld gen) = 0 := by
  simp [fullFermionKineticTerm, fullSectorCovDeriv, fullCovDeriv,
    FullFermionSector.zero, FermionFieldConfig.zero]

/-- The mass term of the zero sector vanishes. -/
theorem fullFermionMassTerm_zero (fld : Fermion) (gen : Fin 3) (v : ℝ) :
    fullFermionMassTerm (FullFermionSector.zero fld gen) v = 0 := by
  simp [fullFermionMassTerm, FullFermionSector.zero, FermionFieldConfig.zero]

/-! ### The Standard Model fermion content -/

/-- The colour representation of a field: the fundamental `3` for the
    quark doublet, the antifundamental `3̄` for the anti-quark
    singlets, and the trivial representation for leptons. The SU(3)
    fundamental representation is a parameter, supplied by the
    Gell-Mann formalization. -/
noncomputable def fieldColorRep (su3f : StructureConstants 8)
    (su3Fund : Representation 3 su3f) (fld : Fermion) :
    Representation (colorDim fld) su3f :=
  match fld with
  | .quarkDoublet => su3Fund
  | .upSinglet => antifundRep su3Fund
  | .downSinglet => antifundRep su3Fund
  | .leptonDoublet => trivialRepOf su3f 1
  | .electronSinglet => trivialRepOf su3f 1

/-- The weak representation of a field: the fundamental `2` for the
    doublets, and the trivial representation for the singlets. -/
noncomputable def fieldWeakRep (fld : Fermion) :
    Representation (weakDim fld) su2StructureConstants :=
  match fld with
  | .quarkDoublet => su2FundRep
  | .upSinglet => trivialRepOf su2StructureConstants 1
  | .downSinglet => trivialRepOf su2StructureConstants 1
  | .leptonDoublet => su2FundRep
  | .electronSinglet => trivialRepOf su2StructureConstants 1

/-- The Standard Model fermion content: the five Weyl fields in three
    generations, each with its colour, weak and hypercharge data. The
    SU(3) fundamental representation is a parameter, supplied by the
    Gell-Mann formalization. -/
noncomputable def standardFermionContent
    (su3f : StructureConstants 8) (su3Fund : Representation 3 su3f)
    (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) : List FullFermionSector :=
  ((Finset.univ : Finset Fermion).toList.product
    (Finset.univ : Finset (Fin 3)).toList).map (fun ⟨fld, gen⟩ =>
    { field := fld
      generation := gen
      f3 := su3f
      rep3 := fieldColorRep su3f su3Fund fld
      g3 := gStrong
      Gcfg := Gcfg
      f2 := su2StructureConstants
      rep2 := fieldWeakRep fld
      g2 := gWeak
      Wcfg := Wcfg
      hypercharge := _root_.SMLib.hypercharge fld
      g1 := gHyper
      Bcfg := Bcfg
      fcfg := fieldCfg fld gen
      yukawa := yukawa fld gen })

/-- There are five Weyl fields in one generation. -/
theorem fermion_card : Fintype.card Fermion = 5 := by decide

/-- The Standard Model fermion content has fifteen sectors: five fields
    in three generations. -/
theorem standardFermionContent_length
    (su3f : StructureConstants 8) (su3Fund : Representation 3 su3f)
    (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) :
    (standardFermionContent su3f su3Fund gStrong gWeak gHyper Gcfg Wcfg Bcfg
      fieldCfg yukawa).length = 15 := by
  unfold standardFermionContent
  rw [List.length_map]
  change ((Finset.univ : Finset Fermion).toList ×ˢ (Finset.univ : Finset (Fin 3)).toList).length
    = 15
  simp [List.length_product, Finset.length_toList, fermion_card]

/-- Summing a function of the first component over a product list:
    each element of `l₁` contributes once per element of `l₂`. -/
theorem list_sum_product_map_fst {α β γ : Type*} [AddCommMonoid γ] (l₁ : List α) (l₂ : List β)
    (f : α → γ) :
    ((l₁ ×ˢ l₂).map (fun p => f p.1)).sum = l₂.length • (l₁.map f).sum := by
  induction l₁ with
  | nil => simp [List.nil_product]
  | cons a t ih =>
    rw [List.product_cons, List.map_append, List.sum_append, List.map_map, ih,
      List.map_cons, List.sum_cons, smul_add]
    congr 1
    change (l₂.map (fun _ => f a)).sum = l₂.length • f a
    simp [List.sum_replicate]

/-- The total internal dimension of the Standard Model fermion content
    is 45: three generations of 15 left-handed Weyl fields. -/
theorem standardFermionContent_dim
    (su3f : StructureConstants 8) (su3Fund : Representation 3 su3f)
    (gStrong gWeak gHyper : ℝ)
    (Gcfg : GaugeConfig 8) (Wcfg : GaugeConfig 3) (Bcfg : GaugeConfig 1)
    (fieldCfg : (fld : Fermion) → Fin 3 →
      FermionFieldConfig (Fin (colorDim fld) × Fin (weakDim fld)))
    (yukawa : Fermion → Fin 3 → ℝ) :
    ((standardFermionContent su3f su3Fund gStrong gWeak gHyper Gcfg Wcfg Bcfg
      fieldCfg yukawa).map (fun s => repDim s.field)).sum = 45 := by
  unfold standardFermionContent
  rw [List.map_map]
  change (((Finset.univ : Finset Fermion).toList ×ˢ (Finset.univ : Finset (Fin 3)).toList).map
      (fun (p : Fermion × Fin 3) => repDim p.1)).sum = 45
  rw [list_sum_product_map_fst, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  have h : ((Finset.univ : Finset Fermion).toList.map repDim).sum = 15 := by
    simp [total_fermion_dim]
  rw [h]
  decide

/-! ### Axiom audit -/

#print axioms su2FundRep
#print axioms antifundRep
#print axioms list_sum_product_map_fst
#print axioms fullFermionKineticTerm_split
#print axioms fullFermionKineticTerm_zero
#print axioms fullFermionMassTerm_zero
#print axioms standardFermionContent_length
#print axioms standardFermionContent_dim

end SMLib
