import JVGPhysicsProver.Theories.MaNGASample
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Solar System (Cassini) test of the symmetron, and the window that survives (Nov 22, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The two-body formula `twoBodyRatio β ψ Q₁ Q₂ = 2β²ψ²Q₁Q₂` that kills the
wide-binary bound also applies to the Sun and a planet. The field at the Sun
is ψ⊙ (`psi_sun`), the Sun is partly screened (Q⊙), a planet is not (Q⊕ ≈ 1).
Planets feel the extra pull and light does not, so the Shapiro delay reads
|γ − 1| ≈ 2ε with ε = twoBodyRatio β ψ⊙ Q⊙ Q⊕. Cassini: |γ − 1| ≤ 2.3e-5.

Part 1: the paper-v3 benchmark (M = 1e-3 M_Pl, ρ_c = 300 ρ_crit) fails by
more than 200× at the MaNGA cap β = 0.489, and Cassini caps β below 0.034.

Part 2: halving the coupling mass (M = 5e-4 M_Pl, same ρ_c, so the same
z_SSB = 8.84 and `off_at_z10` still hold) shortens the range to 74 kpc. The
field then follows the halo and is nearly off at the Sun (ψ⊙ = 0.030), stars
screen more strongly (Q⊙ = 0.030), Cassini becomes the binding cap
(β < 0.465), MaNGA is satisfied with 12× room, and the outer-halo gas excess
at that cap is 6.2% at 150 kpc.

Inputs: solvers/cassini_window.py (Nov 22 2026; halo + bulge, no disk; the
spherically averaged disk run raises every ψ-limited cap, so the no-disk
numbers are the conservative ones). The benchmark row reproduces
halo_profile_check.py (ψ⊙ = 0.2361), stellar_screening.py (Q⊙ = 0.0946) and
MaNGASample.F_2e11_5kpc (0.4767).
-/

namespace JVGPhysicsProver.Theories.CassiniWindow
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Theories.Benchmark6FM
noncomputable section

/-- [GRAY] Cassini Shapiro-delay bound on |γ − 1|. -/
def cassini_gamma_max : Input :=
  ⟨2.3e-5, .gray, "Bertotti, Iess & Tortora 2003, Nature 425, 374: gamma - 1 = (2.1 +- 2.3)e-5"⟩

/-- PPN shift seen by light when only massive bodies feel the scalar: |γ − 1| ≈ 2ε. -/
def gammaShift (β ψ Qs Qp : ℝ) : ℝ := 2 * twoBodyRatio β ψ Qs Qp

/-! ## Part 1: the v3 benchmark, M = 1e-3 M_Pl -/

/-- [COMPUTED] Solar scalar charge at M = 1e-3 (n = 3 polytrope). -/
def Q_sun : Input := ⟨0.0946, .computed, "stellar_screening.py / cassini_window.py: Sun, n=3, kappa^2 = 12.72"⟩
/-- [COMPUTED] Earth's charge at M = 1e-3 (uniform sphere, κ² = 0.0042). -/
def Q_earth : Input := ⟨0.9983, .computed, "cassini_window.py: Earth, uniform sphere, Phi = 6.95e-10"⟩

/-- At the paper's MaNGA cap β = 0.489 the benchmark overshoots Cassini by more than 200×. -/
theorem benchmark_fails_cassini :
    200 * cassini_gamma_max.value < gammaShift 0.489 psi_sun.value Q_sun.value Q_earth.value := by
  unfold gammaShift twoBodyRatio cassini_gamma_max psi_sun Q_sun Q_earth; norm_num

/-- Cassini caps the benchmark coupling below 0.034 (exact 0.0330). -/
theorem benchmark_cassini_cap (β : ℝ) (hb : 0 ≤ β)
    (h : gammaShift β psi_sun.value Q_sun.value Q_earth.value ≤ cassini_gamma_max.value) :
    β < 0.034 := by
  unfold gammaShift twoBodyRatio cassini_gamma_max psi_sun Q_sun Q_earth at h; nlinarith

/-- At that cap the outer-halo gas excess (F(150 kpc) = 0.688) is under 0.08%. -/
theorem benchmark_signal_after_cassini (β : ℝ) (hb : 0 ≤ β) (hβ : β < 0.034) :
    100 * tracerExcess β 0.688 1 < 0.08 := by
  unfold tracerExcess; nlinarith

/-! ## Part 2: the Cassini-safe benchmark, M = 5e-4 M_Pl, ρ_c = 300 ρ_crit -/

/-- [RED] New coupling mass, in units of the reduced Planck mass. -/
def M_window : Input := ⟨5e-4, .red, "Cassini-safe benchmark: M = 5e-4 M_Pl (v3 had 1e-3)"⟩
/-- [COMPUTED] ψ at 8 kpc, M = 5e-4. -/
def psi_sun_w : Input := ⟨0.029886, .computed, "cassini_window.py (Nov 22 2026): M=5e-4, rho_c=300, MW halo+bulge, r = 8 kpc"⟩
/-- [COMPUTED] Solar charge, M = 5e-4 (κ² = 50.9). -/
def Q_sun_w : Input := ⟨0.030016, .computed, "cassini_window.py: Sun, n=3 polytrope, M=5e-4"⟩
/-- [COMPUTED] Earth's charge, M = 5e-4. -/
def Q_earth_w : Input := ⟨0.99337, .computed, "cassini_window.py: Earth, uniform sphere, M=5e-4"⟩
/-- [COMPUTED] Main-sequence charge for the MaNGA cap, 0.12 × Q⊙(5e-4)/Q⊙(1e-3). -/
def Q_star_w : Input := ⟨0.03808, .computed, "cassini_window.py: Q* = 0.12 scaled with M like Q_sun"⟩
/-- [COMPUTED] F(5 kpc) in the 2e11 M☉ MaNGA sample-floor halo, M = 5e-4. -/
def F_manga5_w : Input := ⟨0.038076, .computed, "cassini_window.py: 2e11 Msun, c=13.5, bulge 2e9/0.55 kpc, r = 5 kpc, M=5e-4"⟩
/-- [COMPUTED] Unit-coupling force ratio at 150 kpc, M = 5e-4. -/
def F150_w : Input := ⟨0.289054, .computed, "cassini_window.py: MW halo+bulge, r = 150 kpc, M=5e-4"⟩
/-- [COMPUTED] Unit-coupling force ratio at 50 kpc, M = 5e-4. -/
def F50_w : Input := ⟨0.084681, .computed, "cassini_window.py: MW halo+bulge, r = 50 kpc, M=5e-4"⟩

/-- Cassini caps the new benchmark at β < 0.465 (exact 0.4647). -/
theorem window_cassini_cap (β : ℝ) (hb : 0 ≤ β)
    (h : gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value) :
    β < 0.465 := by
  unfold gammaShift twoBodyRatio cassini_gamma_max psi_sun_w Q_sun_w Q_earth_w at h; nlinarith

/-- β = 0.464 passes Cassini. -/
theorem window_passes_cassini :
    gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value := by
  unfold gammaShift twoBodyRatio cassini_gamma_max psi_sun_w Q_sun_w Q_earth_w; norm_num

/-- …and passes MaNGA with more than 10× room: Cassini is the binding test. -/
theorem window_manga_slack :
    10 * gasStarDiff 0.465 F_manga5_w.value Q_star_w.value < dG_over_G_gas_star_max.value := by
  rw [gasStarDiff_eq]; unfold F_manga5_w Q_star_w dG_over_G_gas_star_max; norm_num

/-- Prediction I at the new benchmark: at β = 0.464 the gas excess at 150 kpc is above 6.2%. -/
theorem window_signal_150 : 6.2 < 100 * tracerExcess 0.464 F150_w.value 1 := by
  unfold tracerExcess F150_w; norm_num

/-- …and no allowed β gives more than 6.3%. -/
theorem window_signal_max (β : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465) :
    100 * tracerExcess β F150_w.value 1 < 6.3 := by
  unfold tracerExcess F150_w; nlinarith

/-- Stars feel 1/33 of what gas feels (v3: 1/10.6 for the Sun). -/
theorem window_gas_star_ratio : 33 < 1 / Q_sun_w.value := by
  unfold Q_sun_w; norm_num

/-- The force turns on sharply: F(50 kpc) is under 30% of F(150 kpc) (v3: 63%). -/
theorem window_sharp_turn_on : F50_w.value < 0.3 * F150_w.value := by
  unfold F50_w F150_w; norm_num

/-- Same ρ_c, so the scalar is still off at z = 10 (early-structure section unchanged). -/
theorem window_off_at_z10 : symmetricPhase Omega_m.value rho_c_over_crit.value 10 := off_at_z10

/-! ## Part 3: every paper number at the new benchmark

Model constants, Table I, the MaNGA readings, and wide binaries, all at
M = 5e-4 M_Pl, ρ_c = 300 ρ_crit (solvers/cassini_window.py --benchmark). -/

theorem M_value_w : M_window.value * MPl_red_GeV.value = 1.2175e15 := by
  unfold M_window MPl_red_GeV; norm_num

/-- μ = √ρ_c / M = 8.61×10⁻²⁹ eV (twice the v3 value). -/
theorem mu_value_w :
    8.61e-29 < Real.sqrt 1.10e-8 / (5e-4 * 2.435e27) ∧ Real.sqrt 1.10e-8 / (5e-4 * 2.435e27) < 8.62e-29 := by
  have h1 : (1.0488e-4 : ℝ) < Real.sqrt 1.10e-8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 1.10e-8 < (1.0489e-4 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Compton length 1/μ ≈ 74 kpc. -/
theorem compton_74kpc :
    74 < hbarc_eVm.value / 8.614e-29 / kpc_m.value ∧ hbarc_eVm.value / 8.614e-29 / kpc_m.value < 75 := by
  unfold hbarc_eVm kpc_m; norm_num

def Vmin_abs_w : ℝ := (1:ℝ) ^ 2 * 1.10e-8 * (5e-4) ^ 2 / 4

/-- |V_min| at β = 1 is the paper formula −β²μ²M⁴/(4M_Pl²) with M/M_Pl = 5e-4. -/
theorem Vmin_abs_w_is_formula (μ M MPl : ℝ) (hP : MPl ≠ 0)
    (hρ : rhoC μ M = 1.10e-8) (hM : M / MPl = 5e-4) :
    (1:ℝ) ^ 2 * μ ^ 2 * M ^ 4 / (4 * MPl ^ 2) = Vmin_abs_w := by
  rw [Vmin_via_rhoC 1 μ M MPl hP, hρ, hM]; unfold Vmin_abs_w; ring

theorem Vmin_value_w : 6.8e-16 < Vmin_abs_w ∧ Vmin_abs_w < 6.9e-16 := by
  unfold Vmin_abs_w; norm_num

/-- |V_min| is ≈ 2.7×10⁻⁵ of the dark-energy density. -/
theorem Vmin_vs_darkEnergy_w :
    2.5e-5 < Vmin_abs_w / (Omega_L.value * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2 * 1e9 * hbarc_eVcm.value ^ 3)) ∧
    Vmin_abs_w / (Omega_L.value * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2 * 1e9 * hbarc_eVcm.value ^ 3)) < 3e-5 := by
  unfold Vmin_abs_w Omega_L rhoCrit_GeVcm3_per_h2 h hbarc_eVcm; norm_num

/-- Field energy μ²φ₀² = 7.5×10⁻⁵ ρ_crit at β = 1. -/
theorem field_fraction_w (μ M MPl : ℝ) (hP : MPl ≠ 0) (hM : M / MPl = 5e-4) (ρcrit : ℝ)
    (hρ : rhoC μ M = 300 * ρcrit) :
    μ ^ 2 * phi0 1 M MPl ^ 2 = 7.5e-5 * ρcrit := by
  rw [field_energy 1 μ M MPl hP, hρ, hM]; ring

/-- [COMPUTED] Table I profile at the new benchmark (β = 1, unscreened tracer). -/
def F4_w   : Input := ⟨0.000215019, .computed, "cassini_window.py --benchmark: r = 4 kpc"⟩
def F8_w   : Input := ⟨0.000957063, .computed, "cassini_window.py --benchmark: r = 8 kpc (Sun)"⟩
def F20_w  : Input := ⟨0.00921638, .computed, "cassini_window.py --benchmark: r = 20 kpc"⟩
def F80_w  : Input := ⟨0.196654, .computed, "cassini_window.py --benchmark: r = 80 kpc"⟩
def F100_w : Input := ⟨0.25433, .computed, "cassini_window.py --benchmark: r = 100 kpc"⟩
/-- [COMPUTED] M-dwarf (0.2 M☉, n = 1.5) charge at M = 5e-4. -/
def Q_Mdwarf_w : Input := ⟨0.04514, .computed, "cassini_window.py --benchmark: M dwarf 0.2 Msun, n=1.5"⟩
/-- [COMPUTED] F(2 kpc), F(10 kpc) in the 2e11 M☉ MaNGA halo at M = 5e-4. -/
def F_manga2_w  : Input := ⟨0.014975, .computed, "cassini_window.py --benchmark: 2e11 halo, r = 2 kpc"⟩
def F_manga10_w : Input := ⟨0.08735, .computed, "cassini_window.py --benchmark: 2e11 halo, r = 10 kpc"⟩

/-- Radial shape R(r) = F(r)/F(150 kpc), β-independent by `Prediction2026.R_beta_free`. -/
theorem R_values_w :
    |F4_w.value / F150_w.value - 0.000744| < 5e-6 ∧
    |F8_w.value / F150_w.value - 0.00331| < 5e-6 ∧
    |F20_w.value / F150_w.value - 0.0319| < 5e-4 ∧
    |F50_w.value / F150_w.value - 0.293| < 5e-4 ∧
    |F80_w.value / F150_w.value - 0.680| < 5e-4 ∧
    |F100_w.value / F150_w.value - 0.880| < 5e-4 := by
  unfold F4_w F8_w F20_w F50_w F80_w F100_w F150_w; norm_num [abs_lt]

/-- Gas (Q = 1) excess at β = 0.464, in %. -/
theorem gas_at_cap_w :
    |100 * tracerExcess 0.464 F4_w.value 1 - 0.005| < 0.005 ∧
    |100 * tracerExcess 0.464 F8_w.value 1 - 0.02| < 0.005 ∧
    |100 * tracerExcess 0.464 F20_w.value 1 - 0.20| < 0.005 ∧
    |100 * tracerExcess 0.464 F50_w.value 1 - 1.82| < 0.005 ∧
    |100 * tracerExcess 0.464 F80_w.value 1 - 4.23| < 0.005 ∧
    |100 * tracerExcess 0.464 F100_w.value 1 - 5.48| < 0.005 ∧
    |100 * tracerExcess 0.464 F150_w.value 1 - 6.22| < 0.005 := by
  unfold tracerExcess F4_w F8_w F20_w F50_w F80_w F100_w F150_w; norm_num [abs_lt]

/-- Star (Q* = 0.038) excess at β = 0.464, in %. -/
theorem stars_at_cap_w :
    |100 * tracerExcess 0.464 F4_w.value Q_star_w.value - 0.0002| < 5e-4 ∧
    |100 * tracerExcess 0.464 F8_w.value Q_star_w.value - 0.0008| < 5e-4 ∧
    |100 * tracerExcess 0.464 F20_w.value Q_star_w.value - 0.008| < 5e-4 ∧
    |100 * tracerExcess 0.464 F50_w.value Q_star_w.value - 0.069| < 5e-4 ∧
    |100 * tracerExcess 0.464 F80_w.value Q_star_w.value - 0.161| < 5e-4 ∧
    |100 * tracerExcess 0.464 F100_w.value Q_star_w.value - 0.209| < 5e-4 ∧
    |100 * tracerExcess 0.464 F150_w.value Q_star_w.value - 0.237| < 5e-4 := by
  unfold tracerExcess F4_w F8_w F20_w F50_w F80_w F100_w F150_w Q_star_w; norm_num [abs_lt]

/-- Envelope: any coupling allowed by Cassini gives a gas excess under 5.5% at
    100 kpc and under 6.3% at 150 kpc. -/
theorem gas_envelope_w (β : ℝ) (hb : 0 ≤ β)
    (h : gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value) :
    100 * tracerExcess β F100_w.value 1 < 5.5 ∧ 100 * tracerExcess β F150_w.value 1 < 6.3 := by
  have hβ := window_cassini_cap β hb h
  have h2 : β ^ 2 < 0.465 ^ 2 := by nlinarith
  unfold tracerExcess F100_w F150_w; constructor <;> nlinarith

/-- Gas-to-star ratio 1/Q spans 22.1–33.4 across main-sequence stars (v3: 6.8–10.6). -/
theorem gas_star_ratio_w : 22.1 < 1 / Q_Mdwarf_w.value ∧ 1 / Q_sun_w.value < 33.4 := by
  unfold Q_Mdwarf_w Q_sun_w; norm_num

/-- MaNGA readings at the new benchmark: β < 2.635 (2 kpc), 1.653 (5 kpc), 1.091 (10 kpc). -/
theorem manga_beta_2kpc_w (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_manga2_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value) : β < 2.635 := by
  rw [gasStarDiff_eq] at h; unfold F_manga2_w Q_star_w dG_over_G_gas_star_max at h; nlinarith

theorem manga_beta_5kpc_w (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_manga5_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value) : β < 1.653 := by
  rw [gasStarDiff_eq] at h; unfold F_manga5_w Q_star_w dG_over_G_gas_star_max at h; nlinarith

theorem manga_beta_10kpc_w (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_manga10_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value) : β < 1.091 := by
  rw [gasStarDiff_eq] at h; unfold F_manga10_w Q_star_w dG_over_G_gas_star_max at h; nlinarith

/-- Even the tightest MaNGA reading (10 kpc) passes at the Cassini cap β = 0.465. -/
theorem manga_10kpc_passes_w :
    gasStarDiff 0.465 F_manga10_w.value Q_star_w.value < dG_over_G_gas_star_max.value := by
  rw [gasStarDiff_eq]; unfold F_manga10_w Q_star_w dG_over_G_gas_star_max; norm_num

/-- Wide binaries stay blind: two Sun-like stars at β = 4 feel under 5e-5 (cap 5%),
    and at the Cassini cap under 1e-6. -/
theorem wide_binaries_w :
    twoBodyRatio 4 psi_sun_w.value Q_star_w.value Q_star_w.value < 5e-5 ∧
    twoBodyRatio 0.465 psi_sun_w.value Q_star_w.value Q_star_w.value < 1e-6 := by
  unfold twoBodyRatio psi_sun_w Q_star_w; norm_num

/-- Gas-to-star excess ratio at the representative charge Q* = 0.038: 26.3, for any β. -/
theorem gas_star_ratio_at_Qw (β F : ℝ) (hβ : β ≠ 0) (hF : F ≠ 0) :
    tracerExcess β F 1 / tracerExcess β F Q_star_w.value = 1 / Q_star_w.value ∧
    26.2 < 1 / Q_star_w.value ∧ 1 / Q_star_w.value < 26.3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold tracerExcess Q_star_w; field_simp
  · unfold Q_star_w; norm_num
  · unfold Q_star_w; norm_num

/-- NEW β-free link between the Galaxy and the Solar System: the outer-halo gas
    excess at 150 kpc is 2,700× the Shapiro-delay shift |γ − 1|, for any β ≠ 0. -/
theorem halo_gamma_link (β : ℝ) (hβ : β ≠ 0) :
    tracerExcess β F150_w.value 1 / gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value =
      F150_w.value / (4 * psi_sun_w.value ^ 2 * Q_sun_w.value * Q_earth_w.value) ∧
    2700 < F150_w.value / (4 * psi_sun_w.value ^ 2 * Q_sun_w.value * Q_earth_w.value) ∧
    F150_w.value / (4 * psi_sun_w.value ^ 2 * Q_sun_w.value * Q_earth_w.value) < 2720 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold tracerExcess gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w F150_w
    field_simp; ring
  · unfold F150_w psi_sun_w Q_sun_w Q_earth_w; norm_num
  · unfold F150_w psi_sun_w Q_sun_w Q_earth_w; norm_num

/-- At β = 0.464 the benchmark predicts |γ − 1| = 2.29×10⁻⁵, at the Cassini sensitivity. -/
theorem gamma_at_benchmark :
    2.28e-5 < gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value ∧
    gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value < 2.30e-5 := by
  unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w; norm_num

/-! ## Part 4: referee-proofing (Nov 22 2026)

2D disk, the sign of Cassini's central value, the BepiColombo forecast, domain
walls, and naturalness. -/

/-- [COMPUTED] ψ at the Sun with a resolved double-exponential disk
    (5e10 M☉, R_d = 2.6 kpc, z_d = 0.3 kpc), axisymmetric Newton solve;
    disk off reproduces the 1D 0.029886 to 0.02%, grid-converged to 0.1%. -/
def psi_sun_disk2d : Input := ⟨0.020287, .computed, "disk2d.py (Nov 22 2026): M=5e-4, rho_c=300, R=8 kpc, z=0"⟩

/-- The resolved disk lowers ψ⊙, so the 1D bound β < 0.465 is the conservative one. -/
theorem disk_lowers_psi_sun : psi_sun_disk2d.value < psi_sun_w.value := by
  unfold psi_sun_disk2d psi_sun_w; norm_num

/-- With the resolved disk, β = 0.6 already passes Cassini. -/
theorem disk2d_passes_cassini_06 :
    gammaShift 0.6 psi_sun_disk2d.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value := by
  unfold gammaShift twoBodyRatio psi_sun_disk2d Q_sun_w Q_earth_w cassini_gamma_max; norm_num

/-- [GRAY] Cassini central value of γ − 1. -/
def cassini_gamma_central : Input :=
  ⟨2.1e-5, .gray, "Bertotti, Iess & Tortora 2003, Nature 425, 374: gamma - 1 = (2.1 +- 2.3)e-5"⟩

/-- The model predicts γ < 1. At β = 0.464 it sits 1.91σ below Cassini's central value. -/
theorem benchmark_sigma_from_central :
    (cassini_gamma_central.value + gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value)
      / cassini_gamma_max.value < 1.92 := by
  unfold cassini_gamma_central gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w cassini_gamma_max; norm_num

/-- The 2σ reading of the measurement, predicted γ − 1 = −shift ≥ 2.1e-5 − 2·2.3e-5, gives β < 0.485: the
    |γ − 1| ≤ 2.3e-5 reading used in the paper is the stricter one. -/
theorem cassini_two_sigma_cap (β : ℝ) (hb : 0 ≤ β)
    (h : -gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value
          ≥ cassini_gamma_central.value - 2 * cassini_gamma_max.value) :
    β < 0.485 := by
  unfold cassini_gamma_central gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w cassini_gamma_max at h
  norm_num at h
  nlinarith

/-- [GRAY] BepiColombo MORE projected γ precision from cruise-phase solar conjunctions. -/
def bepi_sigma_best : Input := ⟨6e-6, .gray, "di Stefano, Cappuccio & Iess 2021, CQG 38, 055002: sigma_gamma 6e-6 (quiet Sun)"⟩
def bepi_sigma_worst : Input := ⟨1.3e-5, .gray, "di Stefano, Cappuccio & Iess 2021, CQG 38, 055002: sigma_gamma 1.3e-5 (active Sun)"⟩

/-- At β = 0.464 BepiColombo would see γ − 1 at 3.8σ (quiet Sun) or 1.7σ (active Sun). -/
theorem bepi_sees_benchmark :
    3.8 < gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value / bepi_sigma_best.value ∧
    1.7 < gammaShift 0.464 psi_sun_w.value Q_sun_w.value Q_earth_w.value / bepi_sigma_worst.value := by
  unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w bepi_sigma_best bepi_sigma_worst; norm_num

/-- A BepiColombo null (|γ − 1| ≤ σ) caps the 150 kpc gas excess below 1.64% (quiet Sun). -/
theorem bepi_null_caps_halo_best (β : ℝ)
    (h : gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ bepi_sigma_best.value) :
    100 * tracerExcess β F150_w.value 1 < 1.64 := by
  unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w bepi_sigma_best at h
  unfold tracerExcess F150_w; nlinarith [sq_nonneg β]

/-- …and below 3.54% (active Sun). -/
theorem bepi_null_caps_halo_worst (β : ℝ)
    (h : gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ bepi_sigma_worst.value) :
    100 * tracerExcess β F150_w.value 1 < 3.54 := by
  unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w bepi_sigma_worst at h
  unfold tracerExcess F150_w; nlinarith [sq_nonneg β]

/-- The fifth force a ∝ ψ ∂ψ is even under ψ → −ψ: both vacua give the same F(r),
    so only a wall itself (where ψ passes through 0), not the choice of vacuum, matters. -/
theorem force_Z2_even (p dp : ℝ) : (-p) * (-dp) = p * dp := by ring

/-- Domain-wall energy fraction for a φ⁴ kink of tension σ = (2√2/3) μ φ₀²,
    walls a distance d apart: (σ/d)/ρ_crit = (2√2/3) (μ²φ₀²/ρ_crit) (1/μ)/d.
    With μ²φ₀² = 7.5e-5 β² ρ_crit (`field_fraction_w`) and lengths in kpc. -/
def wallFraction (β Lmu d : ℝ) : ℝ := 2 * Real.sqrt 2 / 3 * (7.5e-5 * β ^ 2) * (Lmu / d)

/-- Even with walls only 1 Mpc apart, they carry under 2×10⁻⁶ of the critical density
    at any coupling allowed by Cassini: no cosmological domain-wall problem. -/
theorem walls_negligible (β d : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465) (hd : 1000 ≤ d) :
    wallFraction β 74.24 d < 2e-6 := by
  unfold wallFraction
  have hs : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hd0 : 0 < d := by linarith
  have hfrac : 74.24 / d ≤ 0.07424 := by rw [div_le_iff₀ hd0]; nlinarith
  have hb2 : β ^ 2 < 0.216225 := by nlinarith
  have hf0 : 0 ≤ 74.24 / d := by positivity
  calc 2 * Real.sqrt 2 / 3 * (7.5e-5 * β ^ 2) * (74.24 / d)
      ≤ 2 * 1.415 / 3 * (7.5e-5 * 0.216225) * 0.07424 := by
        apply mul_le_mul _ hfrac hf0 (by positivity)
        apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
    _ < 2e-6 := by norm_num

/-- Wall thickness √2/μ is 104–106 kpc: walls are galaxy-sized, not sharp. -/
theorem wall_thickness : 104 < Real.sqrt 2 * 74.24 ∧ Real.sqrt 2 * 74.24 < 106 := by
  have h1 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Naturalness: an electron loop through the φ²mψ̄ψ/2M² coupling shifts μ² by
    ~ m_e⁴/(16π²M²); at the benchmark that exceeds μ² by more than 10²⁸ (eV units).
    The scalar mass is tuned, as for every light symmetron. -/
theorem mu_tuned :
    1e28 * (8.62e-29 : ℝ) ^ 2 < (0.511e6 : ℝ) ^ 4 / (16 * Real.pi ^ 2 * (1.2175e24 : ℝ) ^ 2) := by
  have hp : Real.pi < 3.15 := Real.pi_lt_d2
  have hp0 : 0 < Real.pi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg Real.pi]

end
end JVGPhysicsProver.Theories.CassiniWindow
