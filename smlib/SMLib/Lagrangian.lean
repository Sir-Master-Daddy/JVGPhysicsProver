import SMLib.GaugeKinetic
import SMLib.FermionKinetic
import SMLib.FermionContent
import SMLib.Higgs
import SMLib.HiggsKinetic
import SMLib.LorentzInvariance
import SMLib.SU3
import SMLib.Yukawa
import Mathlib.Tactic

namespace SMLib

open Complex
open minkowskiMatrix

/-! ### Gauge sectors -/

/-- A gauge sector: one gauge factor with its coupling, structure
    constants, and field configuration. -/
structure GaugeSector where
  m : ℕ
  f : StructureConstants m
  g : ℝ
  cfg : GaugeConfig m

/-- The gauge kinetic term of a sector. -/
noncomputable def gaugeSectorKinetic (s : GaugeSector) : ℝ :=
  gaugeKineticTerm s.g s.f s.cfg

/-- The Lorentz transform of a gauge sector. -/
noncomputable def gaugeSectorLorentz (Λ : Matrix STIdx STIdx ℝ) (s : GaugeSector) :
    GaugeSector where
  m := s.m
  f := s.f
  g := s.g
  cfg := lorentzTransform Λ s.cfg

/-- The kinetic term of a gauge sector is Lorentz invariant. -/
theorem gaugeSectorKinetic_lorentz_invariant {Λ : Matrix STIdx STIdx ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) (s : GaugeSector) :
    gaugeSectorKinetic (gaugeSectorLorentz Λ s) = gaugeSectorKinetic s :=
  gaugeKineticTerm_lorentz_invariant s.f s.cfg hΛ

/-! ### The Standard Model configuration and Lagrangian -/

/-- The field configuration of the Standard Model at a point: the gauge
    sectors, the full fermion content (all fifteen sectors, each with
    its colour, weak and hypercharge data), the Higgs sector (field
    value and potential parameters), and the Higgs kinetic sector (the
    doublet configuration, the SU(2) and U(1) gauge fields it couples
    to, and their couplings). The fields `higgsW` and `higgsB` are the
    SU(2) and U(1) gauge fields — the same fields that appear as the
    `m = 3` and `m = 1` entries of the standard gauge sectors. -/
structure SMConfig where
  gauge : List GaugeSector
  fullFermions : List FullFermionSector
  higgs : ℝ
  higgsMuSq : ℝ
  higgsLam : ℝ
  higgsDoublet : HiggsDoubletConfig
  higgsG : ℝ
  higgsG' : ℝ
  higgsW : Fin 3 → STIdx → ℝ
  higgsB : STIdx → ℝ

/-- The zero configuration: no gauge fields, no fermions, Higgs at zero. -/
def SMConfig.zero : SMConfig where
  gauge := []
  fullFermions := []
  higgs := 0
  higgsMuSq := 0
  higgsLam := 0
  higgsDoublet := HiggsDoubletConfig.zero
  higgsG := 0
  higgsG' := 0
  higgsW := fun _ _ => 0
  higgsB := fun _ => 0

/-- The Higgs kinetic term of a configuration, `(D_μ H)† (D^μ H)`. -/
noncomputable def higgsSectorKinetic (cfg : SMConfig) : ℂ :=
  higgsKineticTerm cfg.higgsG cfg.higgsG' cfg.higgsW cfg.higgsB cfg.higgsDoublet

/-- The Higgs kinetic term of the zero configuration vanishes. -/
theorem higgsSectorKinetic_zero : higgsSectorKinetic SMConfig.zero = 0 :=
  higgsKineticTerm_zero 0 0 (fun _ _ => 0) (fun _ => 0)

/-- The full fermion kinetic term of a configuration: the sum of the
    multi-factor kinetic terms of its fermion sectors. -/
noncomputable def fullFermionKinetic (cfg : SMConfig) : ℂ :=
  ((cfg.fullFermions.map fullFermionKineticTerm).sum)

/-- The full fermion kinetic term of the zero configuration vanishes. -/
theorem fullFermionKinetic_zero : fullFermionKinetic SMConfig.zero = 0 := by
  simp [fullFermionKinetic, SMConfig.zero]

/-- The full fermion mass term of a configuration: the sum of the Yukawa
    mass terms of its fermion sectors, with the Higgs vev. -/
noncomputable def fullFermionMass (cfg : SMConfig) : ℂ :=
  ((cfg.fullFermions.map (fun s =>
    fullFermionMassTerm s (higgsVev cfg.higgsMuSq cfg.higgsLam))).sum)

/-- The full fermion mass term of the zero configuration vanishes. -/
theorem fullFermionMass_zero : fullFermionMass SMConfig.zero = 0 := by
  simp [fullFermionMass, SMConfig.zero]

/-- The full fermion kinetic term splits into the free part and the
    colour, weak and hypercharge interaction parts, summed over the
    sectors. -/
theorem fullFermionKinetic_split (cfg : SMConfig) :
    fullFermionKinetic cfg
      = ((cfg.fullFermions.map (fun s => fullFreeKineticTerm s.fcfg)).sum)
      + ((cfg.fullFermions.map colorInteractionTerm).sum)
      + ((cfg.fullFermions.map weakInteractionTerm).sum)
      + ((cfg.fullFermions.map hyperchargeInteractionTerm).sum) := by
  unfold fullFermionKinetic
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  congr 1
  rw [List.map_eq_map_iff]
  intro s _
  exact fullFermionKineticTerm_split s

/-- The Standard Model Lagrangian density at a point, assembled from its
    sectors: gauge kinetic terms, the full fermion kinetic terms, the
    Higgs kinetic term, the Higgs potential (entering with a minus sign),
    and the full fermion Yukawa mass terms (with the mass from the
    Yukawa coupling and the Higgs vev). -/
noncomputable def lagrangianSM (cfg : SMConfig) : ℂ :=
  ((cfg.gauge.map (fun s => (gaugeSectorKinetic s : ℂ))).sum)
  + fullFermionKinetic cfg
  + higgsSectorKinetic cfg
  - ((higgsPotential cfg.higgsMuSq cfg.higgsLam cfg.higgs : ℝ) : ℂ)
  + fullFermionMass cfg

/-- The Lagrangian reduces to the sum of its sector terms. -/
theorem lagrangianSM_eq (cfg : SMConfig) :
    lagrangianSM cfg
      = ((cfg.gauge.map (fun s => (gaugeSectorKinetic s : ℂ))).sum)
      + fullFermionKinetic cfg
      + higgsSectorKinetic cfg
      - ((higgsPotential cfg.higgsMuSq cfg.higgsLam cfg.higgs : ℝ) : ℂ)
      + fullFermionMass cfg := rfl

/-- The Lagrangian of the zero configuration vanishes. -/
theorem lagrangianSM_zero : lagrangianSM SMConfig.zero = 0 := by
  unfold lagrangianSM SMConfig.zero
  simp [higgsPotential, higgsSectorKinetic, higgsKineticTerm_zero,
    fullFermionKinetic, fullFermionMass]

/-- The Lorentz transform of a configuration: every gauge sector is
    transformed as a covector by `Λ`, the Higgs doublet and its gauge
    fields transform as a scalar and covectors, and every full fermion
    sector transforms by the spinor action `S` (with its gauge
    configurations as covectors by `Λ`). The scalar parameters
    (Higgs potential parameters, gauge couplings) are unchanged. -/
noncomputable def smConfigLorentz (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (cfg : SMConfig) :
    SMConfig where
  gauge := cfg.gauge.map (gaugeSectorLorentz Λ.1)
  fullFermions := cfg.fullFermions.map (fullFermionSectorLorentz S Λ.1)
  higgs := cfg.higgs
  higgsMuSq := cfg.higgsMuSq
  higgsLam := cfg.higgsLam
  higgsDoublet := higgsDoubletLorentz Λ.1 cfg.higgsDoublet
  higgsG := cfg.higgsG
  higgsG' := cfg.higgsG'
  higgsW := higgsWLorentz Λ.1 cfg.higgsW
  higgsB := higgsBLorentz Λ.1 cfg.higgsB

/-- The gauge-kinetic part of the Lagrangian is Lorentz invariant: it is
    unchanged when every gauge sector is Lorentz-transformed. -/
theorem lagrangianSM_gauge_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (cfg : SMConfig) :
    ((smConfigLorentz Λ S cfg).gauge.map (fun s => (gaugeSectorKinetic s : ℂ))).sum
      = ((cfg.gauge.map (fun s => (gaugeSectorKinetic s : ℂ))).sum) := by
  unfold smConfigLorentz
  rw [List.map_map]
  congr 1
  rw [List.map_eq_map_iff]
  intro s _
  show (gaugeSectorKinetic (gaugeSectorLorentz Λ.1 s) : ℂ) = (gaugeSectorKinetic s : ℂ)
  rw [gaugeSectorKinetic_lorentz_invariant Λ.2 s]

/-- The Higgs kinetic part of the Lagrangian is Lorentz invariant. -/
theorem lagrangianSM_higgs_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (cfg : SMConfig) :
    higgsSectorKinetic (smConfigLorentz Λ S cfg) = higgsSectorKinetic cfg := by
  show higgsKineticTerm cfg.higgsG cfg.higgsG' (higgsWLorentz Λ.1 cfg.higgsW)
      (higgsBLorentz Λ.1 cfg.higgsB) (higgsDoubletLorentz Λ.1 cfg.higgsDoublet)
    = higgsKineticTerm cfg.higgsG cfg.higgsG' cfg.higgsW cfg.higgsB cfg.higgsDoublet
  exact higgsKineticTerm_lorentz_invariant Λ.1 cfg.higgsG cfg.higgsG' cfg.higgsW
    cfg.higgsB cfg.higgsDoublet Λ.2

/-- The full fermion kinetic part of the Lagrangian is Lorentz invariant:
    each sector's multi-factor kinetic term is invariant under the
    spinor action. -/
theorem lagrangianSM_fermionKinetic_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1) (cfg : SMConfig) :
    fullFermionKinetic (smConfigLorentz Λ S cfg) = fullFermionKinetic cfg := by
  unfold fullFermionKinetic smConfigLorentz
  rw [List.map_map]
  congr 1
  rw [List.map_eq_map_iff]
  intro s _
  exact fullFermionKineticTerm_lorentz_invariant s Λ S h

/-- The full fermion mass part of the Lagrangian is Lorentz invariant:
    the Yukawa mass coefficient depends only on the Higgs vev, which is
    unchanged, and each sector's mass term is invariant under the
    spinor action. -/
theorem lagrangianSM_fermionMass_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ) (cfg : SMConfig) :
    fullFermionMass (smConfigLorentz Λ S cfg) = fullFermionMass cfg := by
  unfold fullFermionMass smConfigLorentz
  rw [List.map_map]
  congr 1
  rw [List.map_eq_map_iff]
  intro s _
  show fullFermionMassTerm (fullFermionSectorLorentz S Λ.1 s)
        (higgsVev cfg.higgsMuSq cfg.higgsLam)
      = fullFermionMassTerm s (higgsVev cfg.higgsMuSq cfg.higgsLam)
  exact fullFermionMassTerm_lorentz_invariant s (higgsVev cfg.higgsMuSq cfg.higgsLam) Λ.1 S

/-- The assembled Lagrangian is invariant under the Lorentz transform of
    a configuration: the gauge, Higgs and fermion sectors all transform
    (the fermion sectors by the spinor action `S`), and no sector is
    merely carried along. The Higgs potential term is unchanged because
    the scalar parameters and the Higgs field value are unchanged. -/
theorem lagrangianSM_lorentz_invariant (Λ : LorentzGroup 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : (Lorentz.SL2C.toLorentzGroup S).1
        = Matrix.transpose (Λ⁻¹ : LorentzGroup 3).1) (cfg : SMConfig) :
    lagrangianSM (smConfigLorentz Λ S cfg) = lagrangianSM cfg := by
  unfold lagrangianSM
  rw [lagrangianSM_gauge_lorentz_invariant Λ S cfg,
    lagrangianSM_higgs_lorentz_invariant Λ S cfg,
    lagrangianSM_fermionKinetic_lorentz_invariant Λ S h cfg,
    lagrangianSM_fermionMass_lorentz_invariant Λ S cfg]
  rfl

/-! ### The standard gauge sectors -/

/-- The three gauge sectors of the Standard Model: SU(3) (with the given
    structure constants — use `su3StructureConstants` for the physical
    Gell-Mann `f`-symbols), SU(2) (Levi-Civita constants), and U(1)
    (abelian). -/
noncomputable def standardGaugeSectors (structSU3 : StructureConstants 8)
    (gStrong gWeak gHyper : ℝ) (cfg3 : GaugeConfig 8) (cfg2 : GaugeConfig 3)
    (cfg1 : GaugeConfig 1) : List GaugeSector :=
  [{ m := 8, f := structSU3, g := gStrong, cfg := cfg3 },
   { m := 3, f := su2StructureConstants, g := gWeak, cfg := cfg2 },
   { m := 1, f := zeroStructureConstants 1, g := gHyper, cfg := cfg1 }]

/-- The three standard gauge sectors with the physical SU(3) structure
    constants (the Gell-Mann `f`-symbols). -/
noncomputable def standardGaugeSectorsSU3
    (gStrong gWeak gHyper : ℝ) (cfg3 : GaugeConfig 8) (cfg2 : GaugeConfig 3)
    (cfg1 : GaugeConfig 1) : List GaugeSector :=
  standardGaugeSectors su3StructureConstants gStrong gWeak gHyper cfg3 cfg2 cfg1

/-- The gauge kinetic term of the three standard sectors is the sum of
    the three factor kinetic terms. -/
theorem standardGaugeSectors_kinetic (structSU3 : StructureConstants 8)
    (gStrong gWeak gHyper : ℝ) (cfg3 : GaugeConfig 8) (cfg2 : GaugeConfig 3)
    (cfg1 : GaugeConfig 1) :
    ((standardGaugeSectors structSU3 gStrong gWeak gHyper cfg3 cfg2 cfg1).map
        (fun s => (gaugeSectorKinetic s : ℂ))).sum
      = (gaugeKineticTerm gStrong structSU3 cfg3 : ℂ)
      + (gaugeKineticTerm gWeak su2StructureConstants cfg2 : ℂ)
      + (gaugeKineticTerm gHyper (zeroStructureConstants 1) cfg1 : ℂ) := by
  simp only [standardGaugeSectors, gaugeSectorKinetic, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [add_assoc]

/-! ### The Higgs kinetic term at the vacuum expectation value -/

/-- At the vacuum expectation value, the Higgs kinetic term of a
    configuration is the W/Z mass-term form: the charged fields and the
    neutral combination `g W³ − g' B` acquire mass terms. -/
theorem higgsSectorKinetic_vev (cfg : SMConfig)
    (hvev : cfg.higgsDoublet = vevConfig (higgsVev cfg.higgsMuSq cfg.higgsLam)) :
    higgsSectorKinetic cfg
      = ((higgsVev cfg.higgsMuSq cfg.higgsLam : ℂ)^2 / 8) * ∑ μ, (minkowskiMatrix μ μ : ℂ)
        * ((cfg.higgsG : ℂ)^2 * ((cfg.higgsW 0 μ : ℂ)^2 + (cfg.higgsW 1 μ : ℂ)^2)
          + ((cfg.higgsG : ℂ) * (cfg.higgsW 2 μ : ℂ)
            - (cfg.higgsG' : ℂ) * (cfg.higgsB μ : ℂ))^2) := by
  unfold higgsSectorKinetic
  rw [hvev]
  exact higgsKineticTerm_vev cfg.higgsG cfg.higgsG' cfg.higgsW cfg.higgsB
    (higgsVev cfg.higgsMuSq cfg.higgsLam)

/-! ### Axiom audit -/

#print axioms gaugeSectorKinetic_lorentz_invariant
#print axioms higgsSectorKinetic_zero
#print axioms fullFermionKinetic_zero
#print axioms fullFermionMass_zero
#print axioms fullFermionKinetic_split
#print axioms higgsSectorKinetic_vev
#print axioms lagrangianSM_eq
#print axioms lagrangianSM_zero
#print axioms lagrangianSM_gauge_lorentz_invariant
#print axioms lagrangianSM_higgs_lorentz_invariant
#print axioms lagrangianSM_fermionKinetic_lorentz_invariant
#print axioms lagrangianSM_fermionMass_lorentz_invariant
#print axioms lagrangianSM_lorentz_invariant
#print axioms standardGaugeSectors_kinetic

end SMLib
