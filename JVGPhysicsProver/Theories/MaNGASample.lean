import JVGPhysicsProver.Theories.Prediction2026

/-!
# MaNGA sample floor: the β bound at a halo actually inside the sample (Nov 20, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Landim, Desmond, Koyama & Penny 2024 (MNRAS 534, 349; arXiv:2407.08825) select 2220 blue
galaxies with M* > 5e9 M☉. A 1e10 M☉ halo hosts M* ~ 5e6 M☉ and a 1e11 M☉
halo hosts M* ~ 1e9 M☉ (Moster+ 2013 z = 0 stellar–halo relation), so
NEITHER is inside the sample: `beta_bound_dwarf_value` (0.271) and
`manga_1e11_beta` (0.421) are extrapolations below it. The sample floor
corresponds to a halo of ~2e11 M☉. This module records the bound there.

Inputs: manga_translation.py re-run Nov 20, 2026 (same solver, reproduces
F_1e11_2kpc = 0.6435), 2e11 M☉ NFW halo, c = 13.5, Hernquist bulge 2e9 M☉,
a = 0.55 kpc. Concentration and bulge are interpolated between the 1e11 and
1e12 runs [model choice]. The bound depends on the radius at which the
gas–star differential is read: 2 kpc gives the weakest bound, 10 kpc the
tightest of the radii computed. Which radius matches MaNGA's measurement
is NOT settled here.
-/

namespace JVGPhysicsProver.Theories.MaNGASample
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.ScreenedScalar
open JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Theories.Benchmark6FM JVGPhysicsProver.Theories.Prediction2026
noncomputable section

/-- [GRAY] MaNGA gas–star sample stellar-mass floor. -/
def MaNGA_Mstar_min : Input := ⟨5e9, .gray, "Landim+ 2024, MNRAS 534, 349, arXiv:2407.08825 §6: 2220 blue galaxies, M* > 5e9 Msun, 0.007 < z < 0.15"⟩

/-- [COMPUTED] F(2 kpc), 2e11 M☉ halo. -/
def F_2e11_2kpc : Input := ⟨0.3595, .computed, "manga_translation.py (Nov 20 2026): 2e11 Msun halo, c=13.5, bulge 2e9/0.55 kpc, r = 2 kpc"⟩
/-- [COMPUTED] F(5 kpc), 2e11 M☉ halo. Recommended reading radius: MaNGA
    bins V_gas/V_star in ΔR/R_eff = 0.1 across the disc (no fixed radius);
    5 kpc ≈ 1.5 R_eff for an M* ≈ 5e9 disc (R_eff ≈ 3 kpc assumed, not from
    the paper), the outer edge of MaNGA's primary coverage [model choice]. -/
def F_2e11_5kpc : Input := ⟨0.4767, .computed, "manga_translation.py (Nov 20 2026): 2e11 Msun halo, c=13.5, bulge 2e9/0.55 kpc, r = 5 kpc"⟩
/-- [COMPUTED] F(10 kpc), 2e11 M☉ halo. -/
def F_2e11_10kpc : Input := ⟨0.6164, .computed, "manga_translation.py (Nov 20 2026): 2e11 Msun halo, c=13.5, bulge 2e9/0.55 kpc, r = 10 kpc"⟩

/-- MaNGA cap at the sample floor, read at 2 kpc: β < 0.563 (exact 0.5622). -/
theorem manga_2e11_beta_2kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    β < 0.563 := by
  rw [gasStarDiff_eq] at h
  unfold F_2e11_2kpc Q_star dG_over_G_gas_star_max at h; nlinarith

/-- MaNGA cap at the sample floor, read at 10 kpc: β < 0.430 (exact 0.4294). -/
theorem manga_2e11_beta_10kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_10kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    β < 0.430 := by
  rw [gasStarDiff_eq] at h
  unfold F_2e11_10kpc Q_star dG_over_G_gas_star_max at h; nlinarith

/-- MaNGA cap at the sample floor, read at 5 kpc (recommended): β < 0.489 (exact 0.4883). -/
theorem manga_2e11_beta_5kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_5kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    β < 0.489 := by
  rw [gasStarDiff_eq] at h
  unfold F_2e11_5kpc Q_star dG_over_G_gas_star_max at h; nlinarith

/-- Outer-halo gas envelope at the recommended 5 kpc cap: below 16.5% at 150 kpc. -/
theorem gas_envelope_2e11_5kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_5kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    tracerExcess β F150.value 1 < 0.165 := by
  have hβ := manga_2e11_beta_5kpc β hb h
  have h2 : β ^ 2 < 0.489 ^ 2 := by nlinarith
  unfold tracerExcess F150; nlinarith

/-- Outer-halo gas envelope at the 10 kpc sample-floor cap: below 12.8% at 150 kpc. -/
theorem gas_envelope_2e11_10kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_10kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    tracerExcess β F150.value 1 < 0.128 := by
  have hβ := manga_2e11_beta_10kpc β hb h
  have h2 : β ^ 2 < 0.430 ^ 2 := by nlinarith
  unfold tracerExcess F150; nlinarith

/-- Outer-halo gas envelope at the 2 kpc sample-floor cap: below 21.8% at 150 kpc. -/
theorem gas_envelope_2e11_2kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    tracerExcess β F150.value 1 < 0.218 := by
  have hβ := manga_2e11_beta_2kpc β hb h
  have h2 : β ^ 2 < 0.563 ^ 2 := by nlinarith
  unfold tracerExcess F150; nlinarith

/-- The 1e11 cap the paper uses (0.421) is tighter than the 10 kpc
    sample-floor cap (0.430): the paper's amplitude envelope is NOT
    conservative with respect to the sample it cites. -/
theorem paper_cap_below_floor_cap : (0.421 : ℝ) < 0.430 := by norm_num

/-! ## Paper v3 bound: β < 0.489 (sample floor, 5 kpc reading)

The v3 paper takes `manga_2e11_beta_5kpc` as its bound (Nov 20 2026
decision). Its 5 kpc reading rests on R_eff ≈ 3 kpc at the sample floor,
checked against MaNGA DRPall v3_1_1 (5e9 < M* < 1e10, 0.007 < z < 0.15):
median R_eff = 2.97 kpc, N = 1300 (solvers/manga_reff_check.py). The
β = 0.421 theorems in Prediction2026 stay as the 1e11 reference point. -/

/-- Gas (Q = 1) excess at the floor cap β = 0.489, in %:
    1.20 (4 kpc), 2.04 (8), 4.58 (20), 10.32 (50), 14.14 (80), 15.61 (100), 16.44 (150). -/
theorem gas_at_floor_cap :
    |100 * tracerExcess 0.489 F4.value 1 - 1.20| < 0.005 ∧
    |100 * tracerExcess 0.489 F8.value 1 - 2.04| < 0.005 ∧
    |100 * tracerExcess 0.489 F20.value 1 - 4.58| < 0.005 ∧
    |100 * tracerExcess 0.489 F50.value 1 - 10.32| < 0.005 ∧
    |100 * tracerExcess 0.489 F80.value 1 - 14.14| < 0.005 ∧
    |100 * tracerExcess 0.489 F100.value 1 - 15.61| < 0.005 ∧
    |100 * tracerExcess 0.489 F150.value 1 - 16.44| < 0.005 := by
  unfold tracerExcess F4 F8 F20 F50 F80 F100 F150; norm_num [abs_lt]

/-- Star (Q = 0.12) excess at the floor cap, in %: 0.14 (4 kpc) … 1.97 (150 kpc). -/
theorem stars_at_floor_cap :
    |100 * tracerExcess 0.489 F4.value Q_star.value - 0.14| < 0.005 ∧
    |100 * tracerExcess 0.489 F8.value Q_star.value - 0.24| < 0.005 ∧
    |100 * tracerExcess 0.489 F20.value Q_star.value - 0.55| < 0.005 ∧
    |100 * tracerExcess 0.489 F50.value Q_star.value - 1.24| < 0.005 ∧
    |100 * tracerExcess 0.489 F80.value Q_star.value - 1.70| < 0.005 ∧
    |100 * tracerExcess 0.489 F100.value Q_star.value - 1.87| < 0.005 ∧
    |100 * tracerExcess 0.489 F150.value Q_star.value - 1.97| < 0.005 := by
  unfold tracerExcess F4 F8 F20 F50 F80 F100 F150 Q_star; norm_num [abs_lt]

/-- Envelope at 100 kpc for the 5 kpc floor cap: below 15.7%. -/
theorem gas_envelope_2e11_5kpc_100kpc (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_2e11_5kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    tracerExcess β F100.value 1 < 0.157 := by
  have hβ := manga_2e11_beta_5kpc β hb h
  have h2 : β ^ 2 < 0.489 ^ 2 := by nlinarith
  unfold tracerExcess F100; nlinarith

/-- Wide binaries still cannot see it: at the floor cap the two-body ratio for
    two screened stars at the Sun is < 0.04%, over 125× under the 5% test. -/
theorem wide_binaries_blind_at_floor_cap :
    twoBodyRatio 0.489 psi_sun.value Q_star.value Q_star.value < 4e-4 := by
  unfold twoBodyRatio psi_sun Q_star; norm_num

end
end JVGPhysicsProver.Theories.MaNGASample
