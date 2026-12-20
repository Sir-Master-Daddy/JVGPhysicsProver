import JVGPhysicsProver.Theories.LegacyPort

/-!
# Prediction I, rebuilt on the screening results (paper v3, Oct 29 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Replaces the dead v2 Prediction I (β ≲ 0.76 solar wide-binary cap,
11–40% amplitudes). Stars are screened (Q ≈ 0.1: `wide_binaries_toothless`),
so the coupling bound comes from the MaNGA gas–star test instead:
β < 0.421 for a 1e11 M☉ halo (`manga_1e11_beta`, conservative: MaNGA's
low-mass end), β < 0.271 if dwarf (1e10 M☉) halos are admitted
(`beta_bound_dwarf_value`).

Every number below is β² · F(r) · Q with F(r) the [COMPUTED] β = 1 profile
from halo_profile_check.py (run Oct 29 2026, solve_bvp converged).
-/

namespace JVGPhysicsProver.Theories.Prediction2026
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.ScreenedScalar
open JVGPhysicsProver.Theories.Benchmark6FM JVGPhysicsProver.Theories.LegacyPort
open JVGPhysicsProver.Core.Lemmas
noncomputable section

/-! ## [COMPUTED] Milky Way profile F(r) = a_φ/a_N at β = 1 -/
def F4   : Input := ⟨0.0503, .computed, "halo_profile_check.py: r = 4 kpc"⟩
def F8   : Input := ⟨0.0853, .computed, "halo_profile_check.py: r = 8 kpc (Sun)"⟩
def F20  : Input := ⟨0.1915, .computed, "halo_profile_check.py: r = 20 kpc"⟩
def F50  : Input := ⟨0.4316, .computed, "halo_profile_check.py: r = 50 kpc"⟩
def F80  : Input := ⟨0.5914, .computed, "halo_profile_check.py: r = 80 kpc"⟩
def F100 : Input := ⟨0.6526, .computed, "halo_profile_check.py: r = 100 kpc"⟩
def F150 : Input := ⟨0.6874, .computed, "halo_profile_check.py: r = 150 kpc"⟩

/-- β-independent growth factor R(r) = F(r)/F(8 kpc), 3 s.f. -/
theorem R_values :
    |F4.value / F8.value - 0.590| < 0.0005 ∧ |F20.value / F8.value - 2.245| < 0.0005 ∧
    |F50.value / F8.value - 5.06| < 0.005 ∧ |F80.value / F8.value - 6.93| < 0.005 ∧
    |F100.value / F8.value - 7.65| < 0.005 ∧ |F150.value / F8.value - 8.06| < 0.005 := by
  unfold F4 F8 F20 F50 F80 F100 F150; norm_num [abs_lt]

/-- R(r) is β-independent: the ratio of excesses at two radii does not
    depend on the coupling (any β ≠ 0, any charge Q ≠ 0). -/
theorem R_beta_free (β Q Fa Fb : ℝ) (hβ : β ≠ 0) (hQ : Q ≠ 0) (hb : Fb ≠ 0) :
    tracerExcess β Fa Q / tracerExcess β Fb Q = Fa / Fb := by
  unfold tracerExcess; field_simp

/-- Gas (Q = 1) excess at the MaNGA cap β = 0.421, in %:
    1.51 (8 kpc), 3.39 (20), 7.65 (50), 10.48 (80), 11.57 (100), 12.18 (150). -/
theorem gas_at_cap :
    |100 * tracerExcess 0.421 F4.value 1 - 0.89| < 0.005 ∧
    |100 * tracerExcess 0.421 F8.value 1 - 1.51| < 0.005 ∧
    |100 * tracerExcess 0.421 F20.value 1 - 3.39| < 0.005 ∧
    |100 * tracerExcess 0.421 F50.value 1 - 7.65| < 0.005 ∧
    |100 * tracerExcess 0.421 F80.value 1 - 10.48| < 0.005 ∧
    |100 * tracerExcess 0.421 F100.value 1 - 11.57| < 0.005 ∧
    |100 * tracerExcess 0.421 F150.value 1 - 12.18| < 0.005 := by
  unfold tracerExcess F4 F8 F20 F50 F80 F100 F150; norm_num [abs_lt]

/-- Star (Q = 0.12) excess at the same cap, in %: 0.11 (4 kpc) … 1.46 (150 kpc). -/
theorem stars_at_cap :
    |100 * tracerExcess 0.421 F4.value Q_star.value - 0.11| < 0.005 ∧
    |100 * tracerExcess 0.421 F8.value Q_star.value - 0.18| < 0.005 ∧
    |100 * tracerExcess 0.421 F20.value Q_star.value - 0.41| < 0.005 ∧
    |100 * tracerExcess 0.421 F50.value Q_star.value - 0.92| < 0.005 ∧
    |100 * tracerExcess 0.421 F80.value Q_star.value - 1.26| < 0.005 ∧
    |100 * tracerExcess 0.421 F100.value Q_star.value - 1.39| < 0.005 ∧
    |100 * tracerExcess 0.421 F150.value Q_star.value - 1.46| < 0.005 := by
  unfold tracerExcess F4 F8 F20 F50 F80 F100 F150 Q_star; norm_num [abs_lt]

/-- THE BOUND-RELATIVE PREDICTION (implication, not a number): any coupling
    allowed by the MaNGA 1e11 M☉ test gives a gas excess below 12.2% at
    150 kpc and below 11.6% at 100 kpc. -/
theorem gas_excess_envelope (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_1e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    tracerExcess β F150.value 1 < 0.122 ∧ tracerExcess β F100.value 1 < 0.116 := by
  have hβ := manga_1e11_beta β hb h
  have h2 : β ^ 2 < 0.421 ^ 2 := by nlinarith
  unfold tracerExcess F150 F100
  constructor <;> nlinarith

/-- Same envelope if dwarf halos are admitted (β < 0.271): below 5.1% at 150 kpc. -/
theorem gas_excess_envelope_dwarf (β : ℝ) (hb : 0 ≤ β) (h : β < 0.271) :
    tracerExcess β F150.value 1 < 0.051 := by
  have h2 : β ^ 2 < 0.271 ^ 2 := by nlinarith
  unfold tracerExcess F150; nlinarith

/-- β-free discriminant: gas/star excess ratio = 1/Q = 8.33 at Q = 0.12
    (6.8–10.6 across main-sequence Q, `SymmetronPort.gas_star_ratio`). -/
theorem gas_star_ratio_at_Q012 (β F : ℝ) (hβ : β ≠ 0) (hF : F ≠ 0) :
    |tracerExcess β F 1 / tracerExcess β F Q_star.value - 8.33| < 0.005 := by
  unfold tracerExcess Q_star
  have : β ^ 2 * F * 1 / (β ^ 2 * F * 0.12) = 1 / 0.12 := by field_simp
  rw [this]; norm_num [abs_lt]

/-- Wide binaries cannot see it: at the MaNGA cap the two-body ratio for two
    screened stars at the Sun is < 0.03% — over 160× under the 5% test. -/
theorem wide_binaries_blind_at_cap :
    twoBodyRatio 0.421 psi_sun.value Q_star.value Q_star.value < 3e-4 := by
  unfold twoBodyRatio psi_sun Q_star; norm_num

end
end JVGPhysicsProver.Theories.Prediction2026
