import JVGPhysicsProver.Theories.Puzzles

/-!
# Prediction III: gas versus stars in dwarf galaxies (Nov 23, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Isolated dwarfs are unscreened (`Puzzles.dwarf_1e9`, `Puzzles.dwarf_1e10`);
the same dwarf as a Milky Way satellite sits in the host's partly screened
field and shows far less. That environmental contrast is the signature of a
screened force, and it gives observers a control sample.

Below the benchmark coupling scale (M ≲ 4×10⁻⁴ M_Pl) the field is so weak at
the Sun and in MaNGA's galaxies that Cassini and MaNGA both allow β > 1: no
current test bounds the model there. Dwarfs stay unscreened, so a dwarf
gas–star null at ΔG/G < 0.1 caps β below 0.26–0.36 at every such point and
leaves an outer-halo signal under 1.5%. Over the whole 13 × 11 grid of
Fig. 4 the largest outer-halo signal surviving that null is 1.99%
(dwarf_window_map.csv).

Inputs: solvers/dwarf_window.py --benchmark (satellites: uniform host
background ρ_MW(d) and ψ = ψ_MW(d) at the edge, an estimate).
-/

namespace JVGPhysicsProver.Theories.DwarfWindow
open JVGPhysicsProver JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Theories.CassiniWindow
open JVGPhysicsProver.Theories.Puzzles
noncomputable section

/-! ## Satellites versus isolated dwarfs at the benchmark (β = 0.464) -/

/-- [COMPUTED] F(2 kpc) of a 1e9 M☉ dwarf as a Milky Way satellite. -/
def F_sat50_1e9  : Input := ⟨0.0937081, .computed, "dwarf_window.py: 1e9 halo at d = 50 kpc"⟩
def F_sat100_1e9 : Input := ⟨0.577003,  .computed, "dwarf_window.py: 1e9 halo at d = 100 kpc"⟩
def F_sat50_1e10 : Input := ⟨0.0511833, .computed, "dwarf_window.py: 1e10 halo at d = 50 kpc"⟩

/-- A 1e9 M☉ satellite at 50 kpc: gas–star offset below 2% (isolated: 34–35%). -/
theorem satellite_50_1e9 : gasStar 0.464 F_sat50_1e9.value < 0.02 := by
  unfold gasStar F_sat50_1e9 Q_star_w; norm_num

/-- …at 100 kpc: 11.9–12.0%. -/
theorem satellite_100_1e9 :
    0.119 < gasStar 0.464 F_sat100_1e9.value ∧ gasStar 0.464 F_sat100_1e9.value < 0.12 := by
  unfold gasStar F_sat100_1e9 Q_star_w; norm_num

/-- A 1e10 M☉ satellite at 50 kpc: below 1.1% (isolated: 17–18%). -/
theorem satellite_50_1e10 : gasStar 0.464 F_sat50_1e10.value < 0.011 := by
  unfold gasStar F_sat50_1e10 Q_star_w; norm_num

/-- The environmental contrast: at 50 kpc a satellite shows under 6% of the
    isolated offset, for either dwarf mass. -/
theorem satellite_contrast :
    F_sat50_1e9.value < 0.06 * F_1e9_2kpc.value ∧ F_sat50_1e10.value < 0.06 * F_1e10_2kpc.value := by
  unfold F_sat50_1e9 F_1e9_2kpc F_sat50_1e10 F_1e10_2kpc; norm_num

/-! ## The open region: Cassini and MaNGA allow β = 1, a dwarf null does not -/

/-- Gas–star offset with a model-dependent stellar charge Q*. -/
def dwarfOffset (β F Qs : ℝ) : ℝ := β ^ 2 * F * (1 - Qs)

/-- One open-region point: the inputs `cassini_window.point` and
    `dwarf_window.F_isolated` produce at ρ_c = 300 ρ_crit. -/
structure OpenPoint where
  psi_sun : ℝ
  Q_sun : ℝ
  Q_earth : ℝ
  F_manga5 : ℝ
  Q_star : ℝ
  F150 : ℝ
  F_1e9 : ℝ

/-- [COMPUTED] dwarf_window.py --benchmark, open-region rows. -/
def P4 : OpenPoint := ⟨0.0106396, 0.0204161, 0.989684, 0.0102005, 0.0258956, 0.209393, 1.5211⟩
def P3 : OpenPoint := ⟨0.00193239, 0.0123142, 0.981808, 0.00115114, 0.0156192, 0.134214, 1.26804⟩
def P2 : OpenPoint := ⟨6.66983e-5, 0.00595481, 0.959988, 1.62039e-5, 0.00755301, 0.0675523, 0.81467⟩

/-- At M = 4, 3 and 2 × 10⁻⁴ M_Pl, β = 1 passes Cassini… -/
theorem open_passes_cassini :
    gammaShift 1 P4.psi_sun P4.Q_sun P4.Q_earth ≤ cassini_gamma_max.value ∧
    gammaShift 1 P3.psi_sun P3.Q_sun P3.Q_earth ≤ cassini_gamma_max.value ∧
    gammaShift 1 P2.psi_sun P2.Q_sun P2.Q_earth ≤ cassini_gamma_max.value := by
  unfold gammaShift twoBodyRatio cassini_gamma_max P4 P3 P2; norm_num

/-- …and MaNGA (ΔG/G ≤ 0.1 in the 2e11 M☉ host at 5 kpc). -/
theorem open_passes_manga :
    dwarfOffset 1 P4.F_manga5 P4.Q_star ≤ 0.1 ∧ dwarfOffset 1 P3.F_manga5 P3.Q_star ≤ 0.1 ∧
    dwarfOffset 1 P2.F_manga5 P2.Q_star ≤ 0.1 := by
  unfold dwarfOffset P4 P3 P2; norm_num

/-- A dwarf null (ΔG/G ≤ 0.1 in a 1e9 M☉ isolated dwarf) at M = 4×10⁻⁴:
    β < 0.261 and the outer-halo signal is below 1.5%. -/
theorem open_dwarf_cap_4 (β : ℝ) (hb : 0 ≤ β) (h : dwarfOffset β P4.F_1e9 P4.Q_star ≤ 0.1) :
    β < 0.261 ∧ tracerExcess β P4.F150 1 < 0.015 := by
  unfold dwarfOffset P4 at h
  have hb' : β < 0.261 := by nlinarith
  refine ⟨hb', ?_⟩
  have : β ^ 2 < 0.261 ^ 2 := by nlinarith
  unfold tracerExcess P4; nlinarith

/-- …at M = 3×10⁻⁴: β < 0.284, signal below 1.1%. -/
theorem open_dwarf_cap_3 (β : ℝ) (hb : 0 ≤ β) (h : dwarfOffset β P3.F_1e9 P3.Q_star ≤ 0.1) :
    β < 0.284 ∧ tracerExcess β P3.F150 1 < 0.011 := by
  unfold dwarfOffset P3 at h
  have hb' : β < 0.284 := by nlinarith
  refine ⟨hb', ?_⟩
  have : β ^ 2 < 0.284 ^ 2 := by nlinarith
  unfold tracerExcess P3; nlinarith

/-- …at M = 2×10⁻⁴: β < 0.352, signal below 0.85%. -/
theorem open_dwarf_cap_2 (β : ℝ) (hb : 0 ≤ β) (h : dwarfOffset β P2.F_1e9 P2.Q_star ≤ 0.1) :
    β < 0.352 ∧ tracerExcess β P2.F150 1 < 0.0085 := by
  unfold dwarfOffset P2 at h
  have hb' : β < 0.352 := by nlinarith
  refine ⟨hb', ?_⟩
  have : β ^ 2 < 0.352 ^ 2 := by nlinarith
  unfold tracerExcess P2; nlinarith

end
end JVGPhysicsProver.Theories.DwarfWindow
