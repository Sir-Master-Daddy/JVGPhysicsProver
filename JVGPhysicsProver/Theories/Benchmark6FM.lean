import JVGPhysicsProver.Core.Lemmas

/-!
# Test case: the 6FM / screened-dark-sector benchmark run through JVGPhysicsProver

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Template for any new theory: declare its parameters, import the numerical
outputs it needs as `computed` inputs (with script provenance), then apply
the general lemmas. Each theorem is pass/fail against a constraint.
-/

namespace JVGPhysicsProver.Theories.Benchmark6FM
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas
noncomputable section

/-! ## Theory parameters [RED] -/
def rho_c_over_crit : Input := ⟨300, .red, "6FM benchmark: ρ_c = 300 ρ_crit,0"⟩
def Q_star : Input := ⟨0.12, .computed, "stellar_screening.py: main-sequence charge 0.095–0.146"⟩
def F_dwarf_2kpc : Input := ⟨1.5518, .computed, "manga_translation.py: 1e10 Msun halo, r = 2 kpc"⟩
def psi_sun : Input := ⟨0.2361, .computed, "halo_profile_check.py: φ/φ₀ at 8 kpc"⟩

/-- FAIL for an early-structure signal: the scalar is off at z = 10. -/
theorem off_at_z10 : symmetricPhase Omega_m.value rho_c_over_crit.value 10 := by
  unfold symmetricPhase Omega_m rho_c_over_crit; norm_num

/-- …and at every z ≥ 10 (general monotonicity lemma). -/
theorem off_above_z10 (z : ℝ) (hz : 10 ≤ z) :
    symmetricPhase Omega_m.value rho_c_over_crit.value z :=
  symmetric_mono _ _ 10 z (by unfold Omega_m; norm_num) (by norm_num) hz off_at_z10

/-- MaNGA gas–star bound applied to a dwarf halo: β ≤ √(0.1 / (F(1−Q))). -/
theorem beta_bound_dwarf (β : ℝ) (hβ : 0 ≤ β)
    (hcap : β ^ 2 * (F_dwarf_2kpc.value * (1 - Q_star.value)) ≤ dG_over_G_gas_star_max.value) :
    β ≤ Real.sqrt (dG_over_G_gas_star_max.value / (F_dwarf_2kpc.value * (1 - Q_star.value))) :=
  coupling_bound hβ (by unfold F_dwarf_2kpc Q_star; norm_num) hcap

/-- The bound is below 0.271. -/
theorem beta_bound_dwarf_value :
    Real.sqrt (dG_over_G_gas_star_max.value / (F_dwarf_2kpc.value * (1 - Q_star.value))) < 0.271 := by
  unfold dG_over_G_gas_star_max F_dwarf_2kpc Q_star
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Wide binaries (both stars charge Q) cannot bound β at order one:
    at β = 4 the two-body force is still under the 5% cap. -/
theorem wide_binaries_toothless :
    twoBodyRatio 4 psi_sun.value Q_star.value Q_star.value < wide_binary_cap.value := by
  unfold twoBodyRatio psi_sun Q_star wide_binary_cap; norm_num

/-- B−L must include a charge-(−1) right-handed neutrino. -/
theorem bl_needs_RHN : anomLinear 1 = 0 ∧ anomCubic 1 = 0 := (anomaly_free_iff 1).mpr rfl

/-- 3σ CEνNS rate detection at δ = 3.8% needs 6,233 events (statistics only). -/
theorem cevns_3sigma : (3:ℝ) ≤ 0.038 * Real.sqrt 6233 :=
  stat_detection 0.038 3 6233 (by norm_num) (by norm_num) (by norm_num)

/-- Neutrinos supply under 1.1% of the dark matter. -/
theorem neutrinos_not_DM :
    sum_mnu_max_eV.value / Omega_nu_coeff_eV.value < 0.011 * Omega_c_h2.value := by
  unfold sum_mnu_max_eV Omega_nu_coeff_eV Omega_c_h2; norm_num

/-! ## §IV re-run at β = 0.27–0.42 (Nov 9, 2026; Record 7, action 2)

The paper's §IV table is the constant-G approximation at z = 10. Its
β ≲ 0.35 bound fell on Oct 28: the proper symmetron is off before
z_SSB = 8.84, so the z = 10 boost is 1.000 at every β. These [computed]
inputs are the proper-symmetron re-run (section4_rerun.py) at the
couplings that now matter: β = 0.27 (MaNGA bound) and β = 0.42 (1e11
halo cap), for 1e10 M☉ halos. r = D/D_LCDM is the growth ratio;
B is the Sheth–Tormen abundance boost. -/

/-- [COMPUTED] Proper-SSB boost, β = 0.27, z = 10: exactly 1 (force off). -/
def boost027_z10 : Input := ⟨1.000000, .computed, "section4_rerun.py: proper-SSB boost, β=0.27, z=10"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.42, z = 10: exactly 1 (force off). -/
def boost042_z10 : Input := ⟨1.000000, .computed, "section4_rerun.py: proper-SSB boost, β=0.42, z=10"⟩
/-- [COMPUTED] Constant-G boost, β = 0.27, z = 10 (paper's approximation). -/
def const027_z10 : Input := ⟨9.556398, .computed, "section4_rerun.py: constant-G boost, β=0.27, z=10"⟩
/-- [COMPUTED] Constant-G boost, β = 0.42, z = 10 (paper's approximation). -/
def const042_z10 : Input := ⟨30.704157, .computed, "section4_rerun.py: constant-G boost, β=0.42, z=10"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.27, z = 5. -/
def boost027_z5 : Input := ⟨1.013984, .computed, "section4_rerun.py: proper-SSB boost, β=0.27, z=5"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.42, z = 5. -/
def boost042_z5 : Input := ⟨1.033697, .computed, "section4_rerun.py: proper-SSB boost, β=0.42, z=5"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.27, z = 7. -/
def boost027_z7 : Input := ⟨1.003189, .computed, "section4_rerun.py: proper-SSB boost, β=0.27, z=7"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.42, z = 7. -/
def boost042_z7 : Input := ⟨1.007722, .computed, "section4_rerun.py: proper-SSB boost, β=0.42, z=7"⟩
/-- [COMPUTED] Proper-SSB growth ratio, β = 0.27, z = 0. -/
def growth027_z0 : Input := ⟨1.059281, .computed, "section4_rerun.py: proper-SSB D ratio, β=0.27, z=0"⟩
/-- [COMPUTED] Proper-SSB growth ratio, β = 0.42, z = 0. -/
def growth042_z0 : Input := ⟨1.147115, .computed, "section4_rerun.py: proper-SSB D ratio, β=0.42, z=0"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.27, z = 0 (below 1: fewer halos). -/
def boost027_z0 : Input := ⟨0.972553, .computed, "section4_rerun.py: proper-SSB boost, β=0.27, z=0"⟩
/-- [COMPUTED] Proper-SSB boost, β = 0.42, z = 0 (below 1: fewer halos). -/
def boost042_z0 : Input := ⟨0.935035, .computed, "section4_rerun.py: proper-SSB boost, β=0.42, z=0"⟩

/-- At z = 10 the proper boost is 1.000 at both couplings: no signal there. -/
theorem boost_z10_is_one :
    boost027_z10.value = 1.000000 ∧ boost042_z10.value = 1.000000 := by
  unfold boost027_z10 boost042_z10; norm_num

/-- The constant-G approximation overstates the z = 10 boost by 9.6×
    (β = 0.27) and 30.7× (β = 0.42). -/
theorem proper_below_const_z10 :
    boost027_z10.value < const027_z10.value ∧
    boost042_z10.value < const042_z10.value := by
  unfold boost027_z10 boost042_z10 const027_z10 const042_z10; norm_num

/-- At the allowed couplings the z = 5 boost is under 1.4% (β = 0.27)
    and under 3.4% (β = 0.42). -/
theorem boost_small_z5 :
    boost027_z5.value < 1.014 ∧ boost042_z5.value < 1.034 := by
  unfold boost027_z5 boost042_z5; norm_num

/-- At z = 7 the boost is under 0.4% (β = 0.27) and under 0.8% (β = 0.42). -/
theorem boost_small_z7 :
    boost027_z7.value < 1.004 ∧ boost042_z7.value < 1.008 := by
  unfold boost027_z7 boost042_z7; norm_num

/-- Late-time growth ratios: 1.059 (β = 0.27) and 1.147 (β = 0.42). -/
theorem growth_ratio_z0 :
    1.05 < growth027_z0.value ∧ growth027_z0.value < 1.06 ∧
    1.14 < growth042_z0.value ∧ growth042_z0.value < 1.15 := by
  unfold growth027_z0 growth042_z0; norm_num

/-- At z = 0 the model predicts FEWER 1e10 M☉ halos than ΛCDM
    (they merged into bigger halos): the boost is below 1. -/
theorem boost_below_one_z0 :
    boost027_z0.value < 1 ∧ boost042_z0.value < 1 := by
  unfold boost027_z0 boost042_z0; norm_num

end
end JVGPhysicsProver.Theories.Benchmark6FM
