import JVGPhysicsProver.Core.Constraints
import JVGPhysicsProver.Theories.CEvNSPort
import JVGPhysicsProver.Theories.Benchmark6FM

/-!
# Port: still-valid results from the legacy files

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Sources: PaperChecks.lean, Bridges.lean, V4.lean, Brainstorm.lean (Oct 26–27,
2026). Each theorem below was re-derived from the shared Constants and
general lemmas. Numbers were re-computed by script before porting.

NOT ported (dead or model-specific to a ruled-out rule):
- PaperChecks: eta_sequence/eta_rounding (unscreened η used only by the dead
  JWST and amplitude claims), solar_cap_beta/solar_cap_tight (dead 0.76 cap),
  mass_excess_sequence (dead 11–40% amplitudes), jwst_* (dead β ≲ 0.35),
  plus exact duplicates of results already in JVGPhysicsProver.
- Bridges/V4: the v3/v4 gate and kick rules themselves (frontier "not
  supported"); only their mechanism-independent consequences are kept.
-/

namespace JVGPhysicsProver.Theories.LegacyPort
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas JVGPhysicsProver.Core.Constraints
open JVGPhysicsProver.Models.VectorPortal JVGPhysicsProver.Models.ScreenedScalar
open JVGPhysicsProver.Theories.CEvNSPort JVGPhysicsProver.Theories.Benchmark6FM
noncomputable section

/-! ## A. Paper arithmetic (from PaperChecks.lean) -/

/-- 3σ statistics-only budget N = 9/δ²: 6,233 events at 3.8%, 6,136 at 3.83%. -/
theorem three_sigma_budget :
    6232 < 9 / (0.038 : ℝ) ^ 2 ∧ 9 / (0.038 : ℝ) ^ 2 < 6233 ∧
    6135 < 9 / (0.0383 : ℝ) ^ 2 ∧ 9 / (0.0383 : ℝ) ^ 2 < 6136 := by
  norm_num

/-- M = 10⁻³ M_Pl = 2.435×10¹⁵ GeV (Table III). -/
theorem M_value : 1e-3 * MPl_red_GeV.value = 2.435e15 := by
  unfold MPl_red_GeV; norm_num

/-- ρ_c = 300 ρ_crit,0 ≈ 1.436×10⁻³ GeV/cm³. -/
theorem rho_c_GeVcm3 :
    1.43e-3 < 300 * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2) ∧
    300 * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2) < 1.44e-3 := by
  unfold rhoCrit_GeVcm3_per_h2 h; norm_num

/-- Table I: every β = 0.2 entry equals β² · F with F the β = 1 entry. -/
theorem tableI_full_beta02 :
    |tracerExcess 0.2 0.0517 1 - 0.00207| < 5e-6 ∧ |tracerExcess 0.2 0.0859 1 - 0.00344| < 5e-6 ∧
    |tracerExcess 0.2 0.192 1 - 0.00768| < 5e-6 ∧ |tracerExcess 0.2 0.433 1 - 0.0173| < 5e-5 ∧
    |tracerExcess 0.2 0.590 1 - 0.0236| < 5e-5 ∧ |tracerExcess 0.2 0.652 1 - 0.0261| < 5e-5 ∧
    |tracerExcess 0.2 0.688 1 - 0.0275| < 5e-5 := by
  unfold tracerExcess; norm_num [abs_lt]

/-- Table I caption: R(r) × solar value 0.0859 reproduces each β = 1 entry. -/
theorem tableI_R_reproduces :
    |0.602 * (0.0859:ℝ) - 0.0517| < 0.00005 ∧ |2.23 * (0.0859:ℝ) - 0.192| < 0.0005 ∧
    |5.04 * (0.0859:ℝ) - 0.433| < 0.0005 ∧ |6.87 * (0.0859:ℝ) - 0.590| < 0.0005 ∧
    |7.59 * (0.0859:ℝ) - 0.652| < 0.0005 ∧ |8.01 * (0.0859:ℝ) - 0.688| < 0.0005 := by
  norm_num [abs_lt]

/-- |V_min| = β²ρ_c(M/M_Pl)²/4 at β = 1: 2.75×10⁻¹⁵ eV⁴. -/
def Vmin_abs : ℝ := (1:ℝ) ^ 2 * 1.10e-8 * (1e-3) ^ 2 / 4

/-- The number is the paper's FORMULA −β²μ²M⁴/(4M_Pl²), not a free number:
    for any μ, M, M_Pl with ρ_c = μ²M² = 1.10e-8 eV⁴ and M/M_Pl = 1e-3,
    the formula at β = 1 equals `Vmin_abs`. -/
theorem Vmin_abs_is_formula (μ M MPl : ℝ) (hP : MPl ≠ 0)
    (hρ : rhoC μ M = 1.10e-8) (hM : M / MPl = 1e-3) :
    (1:ℝ) ^ 2 * μ ^ 2 * M ^ 4 / (4 * MPl ^ 2) = Vmin_abs := by
  rw [Vmin_via_rhoC 1 μ M MPl hP, hρ, hM]; unfold Vmin_abs; ring

theorem Vmin_value : 2.7e-15 < Vmin_abs ∧ Vmin_abs < 2.8e-15 := by
  unfold Vmin_abs; norm_num

/-- |V_min| is ≈ 1.09×10⁻⁴ of the dark-energy density (four orders below). -/
theorem Vmin_vs_darkEnergy :
    1e-4 < Vmin_abs / (Omega_L.value * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2 * 1e9 * hbarc_eVcm.value ^ 3)) ∧
    Vmin_abs / (Omega_L.value * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2 * 1e9 * hbarc_eVcm.value ^ 3)) < 1.2e-4 := by
  unfold Vmin_abs Omega_L rhoCrit_GeVcm3_per_h2 h hbarc_eVcm; norm_num

/-- NA64 broken/unbroken limit ratio √(0.75/0.60) ≈ 1.118. -/
theorem na64_broken_factor :
    1.11 < Real.sqrt (brInv 1 (1/3) / brInv (1/2) (1/3)) ∧
    Real.sqrt (brInv 1 (1/3) / brInv (1/2) (1/3)) < 1.12 := by
  have e : brInv 1 (1/3) / brInv (1/2) (1/3) = 1.25 := by unfold brInv; norm_num
  rw [e]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

/-- [RED] Lower end of the digitized unbroken NA64 limit at 100 MeV. -/
def NA64_unbroken_lo : Input := ⟨5e-5, .red, "digitized from NA64 Fig. 6, reading 5–7e-5, UNVERIFIED"⟩

/-- IF the unbroken NA64 limit is ≥ 5e-5, the heavy-Majorana limit sits more
    than 1.65× above the island coupling. Conditional on the digitized input. -/
theorem na64_margin (Lu : ℝ) (hLu : NA64_unbroken_lo.value ≤ Lu) :
    1.65 < Real.sqrt (brInv 1 (1/3) / brInv (1/2) (1/3)) * Lu / gB.value := by
  unfold NA64_unbroken_lo at hLu
  have h1 := na64_broken_factor.1
  have hL : (0:ℝ) < Lu := by linarith
  have hm := mul_lt_mul_of_pos_right h1 hL
  unfold gB; rw [lt_div_iff₀ (by norm_num)]; nlinarith

/-- "~40% tilt": (4.7 − 2.8)/4.7 = 40.4%. -/
theorem tilt_40pct : 0.40 < ((4.7:ℝ) - 2.8) / 4.7 ∧ ((4.7:ℝ) - 2.8) / 4.7 < 0.41 := by norm_num

/-- Ge-Mini "~14% total": √(0.10² + 0.10²) = 0.1414. -/
theorem gemini_total_14pct :
    0.141 < Real.sqrt (0.10^2 + 0.10^2) ∧ Real.sqrt (0.10^2 + 0.10^2) < 0.142 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

/-- 5σ separation of the 4.7% and 2.8% bins needs ≈ 1.385×10⁵ events per bin. -/
theorem tilt_bin_budget_5sigma :
    1.38e5 < 2 * 25 / ((0.047:ℝ) - 0.028) ^ 2 ∧ 2 * 25 / ((0.047:ℝ) - 0.028) ^ 2 < 1.39e5 := by
  norm_num

/-- Symmetry breaking happens between z = 8.83 and z = 8.85 (z_SSB ≈ 8.84). -/
theorem zSSB_upper : symmetricPhase Omega_m.value rho_c_over_crit.value 8.85 := by
  unfold symmetricPhase Omega_m rho_c_over_crit; norm_num
theorem zSSB_lower : ¬ symmetricPhase Omega_m.value rho_c_over_crit.value 8.83 := by
  unfold symmetricPhase Omega_m rho_c_over_crit; norm_num

/-- The fifth force is off at EVERY z ≥ 8.85 (tightens off_above_z10). -/
theorem off_above_zSSB (z : ℝ) (hz : 8.85 ≤ z) :
    symmetricPhase Omega_m.value rho_c_over_crit.value z :=
  symmetric_mono _ _ 8.85 z (by unfold Omega_m; norm_num) (by norm_num) hz zSSB_upper

/-- Unscreened stars (Q = 1) under the 5% wide-binary cap: β < 0.67 (exact 0.6697).
    Physically moot — real stars are screened (see wide_binaries_toothless). -/
theorem wb_cap_unscreened (β : ℝ) (hb : 0 ≤ β)
    (h : twoBodyRatio β psi_sun.value 1 1 ≤ wide_binary_cap.value) : β < 0.67 := by
  unfold twoBodyRatio psi_sun wide_binary_cap at h; nlinarith

/-- [COMPUTED] F(2 kpc) for a 1e11 M☉ halo. -/
def F_1e11_2kpc : Input := ⟨0.6435, .computed, "manga_translation.py: 1e11 Msun halo, r = 2 kpc"⟩

/-- MaNGA gas–star cap on a 1e11 M☉ halo: β < 0.421 (exact 0.4202). -/
theorem manga_1e11_beta (β : ℝ) (hb : 0 ≤ β)
    (h : gasStarDiff β F_1e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value) :
    β < 0.421 := by
  rw [gasStarDiff_eq] at h
  unfold F_1e11_2kpc Q_star dG_over_G_gas_star_max at h; nlinarith

/-- At β = 0.3 the Milky Way gas excess at 100 kpc is 5.87%. -/
theorem mw_gas_excess_beta03 : |tracerExcess 0.3 0.6526 1 - 0.0587| < 0.0001 := by
  unfold tracerExcess; norm_num [abs_lt]

/-! ## B. Live B−L model consequences (from Bridges.lean) -/

/-- Majorana RHN mass M_N = y·v_BL with perturbative y (y² ≤ 12.6): M_N < 6 TeV. -/
theorem MN_below_6TeV (y : ℝ) (hy0 : 0 ≤ y) (hy : y ^ 2 ≤ perturbative_y2_max.value) :
    y * vev gB.value mB.value < 6000 := by
  unfold perturbative_y2_max at hy
  obtain ⟨hv1, hv2⟩ := vev_value
  have hM0 : 0 ≤ y * vev gB.value mB.value := mul_nonneg hy0 (by linarith)
  have hsq : (y * vev gB.value mB.value) ^ 2 < 6000 ^ 2 := by
    have : (y * vev gB.value mB.value) ^ 2 = y ^ 2 * vev gB.value mB.value ^ 2 := by ring
    rw [this]
    have hv2' : vev gB.value mB.value ^ 2 < 1520 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (vev gB.value mB.value)]
  nlinarith

/-- "M_N ≳ few GeV" is reachable with a small Yukawa: y ≥ 2e-3 gives M_N > 3 GeV. -/
theorem MN_few_GeV (y : ℝ) (hy : 2e-3 ≤ y) : 3 < y * vev gB.value mB.value := by
  obtain ⟨hv1, _⟩ := vev_value
  nlinarith

/-- High-scale (non-resonant) thermal leptogenesis is incompatible with the
    island: M_N < 6 TeV ≪ 1e9 GeV. Baryogenesis must be resonant or other. -/
theorem no_high_scale_leptogenesis (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y ^ 2 ≤ perturbative_y2_max.value) :
    y * vev gB.value mB.value < leptogenesis_DI_min_GeV.value := by
  have := MN_below_6TeV y hy0 hy
  unfold leptogenesis_DI_min_GeV; linarith

/-! ## C. Kinematic no-gos (from Bridges.lean) -/

/-- Any kick with K/m ≥ 1e-5 exceeds the Milky Way escape speed. -/
theorem kick_exceeds_escape (K m : ℝ) (hx : 1e-5 ≤ K / m) :
    vesc_MW_c.value ^ 2 < beta2 K m := by
  unfold vesc_MW_c beta2
  have hx0 : 0 ≤ K / m := le_trans (by norm_num) hx
  have hpos : 0 < (1 + K / m) ^ 2 := by positivity
  have key : 1 < (1 - (1.84e-3 : ℝ) ^ 2) * (1 + K / m) ^ 2 := by nlinarith
  have : 1 / (1 + K / m) ^ 2 < 1 - (1.84e-3 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hpos]; linarith
  linarith

/-- A 100 MeV kick on a neutrino (m ≤ 1 eV) makes it radiation-like:
    w > 0.3333, not the w = 0 needed to pool as dark matter. -/
theorem kicked_neutrino_is_radiation (m : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) :
    (0.3333 : ℝ) < beta2 1e8 m / 3 := by
  unfold beta2
  have hx : (1e8 : ℝ) ≤ 1e8 / m := by
    rw [le_div_iff₀ hm]; nlinarith
  have hsq : (1e16 : ℝ) ≤ (1 + 1e8 / m) ^ 2 := by nlinarith
  have hinv : 1 / (1 + 1e8 / m) ^ 2 ≤ 1 / 1e16 := by
    apply one_div_le_one_div_of_le (by norm_num) hsq
  have : (1 : ℝ) / 1e16 < 1e-4 := by norm_num
  linarith

/-- [COMPUTED] χ charge floor for the observed abundance. -/
def q_chi_min : Input := ⟨0.017, .computed, "frontier-dm-candidate-check relic scan: |q| ≈ 0.017–0.2"⟩

/-- A χ (m ≤ 50 MeV) given a |q| × 100 MeV kick escapes the halo. Combined
    with `pair_sign_splits`, a symmetric relic loses one species at every
    sign-dependent boundary: the candidate needs an asymmetry. -/
theorem chi_kick_escapes (q mχ : ℝ) (hq : q_chi_min.value ≤ |q|) (hm0 : 0 < mχ) (hm : mχ ≤ 50) :
    vesc_MW_c.value ^ 2 < beta2 (|q| * (1000 * mB.value)) mχ := by
  apply kick_exceeds_escape
  unfold q_chi_min at hq
  rw [le_div_iff₀ hm0]; unfold mB; nlinarith [abs_nonneg q]

/-! ## D. Mechanism-independent amount limits (from V4.lean) -/

/-- CHAIN-REACTION THEOREM: any number-conserving process pools a fraction
    f ≤ 1 of the neutrinos; the pooled density is ≥ 90× below the DM. -/
theorem nu_pooling_cannot_reach_DM (sumM f : ℝ) (hm : 0 ≤ sumM)
    (hmax : sumM ≤ sum_mnu_max_eV.value) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    90 * (f * (sumM / Omega_nu_coeff_eV.value)) < Omega_c_h2.value := by
  unfold sum_mnu_max_eV at hmax
  unfold Omega_nu_coeff_eV Omega_c_h2
  have h1 : sumM / 93.14 ≤ 0.12 / 93.14 := div_le_div_of_nonneg_right hmax (by norm_num)
  have h0 : 0 ≤ sumM / 93.14 := by positivity
  have : f * (sumM / 93.14) ≤ 0.12 / 93.14 := by nlinarith
  nlinarith

/-- PAULI THEOREM: for m_ν ≤ 1 eV a halo holds > 5,000× less neutrino mass
    than the local dark matter density. -/
theorem pauli_cap_short (piv m : ℝ) (hpi : 3 < piv) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    5e3 * rhoPauli piv m vesc_MW_c.value hbarc_eVcm.value < rho_DM_local_eVcm3.value := by
  unfold rhoPauli vesc_MW_c hbarc_eVcm rho_DM_local_eVcm3
  have hm4 : m ^ 4 ≤ 1 := by
    have : m ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (le_of_lt hm0) hm1 4
    simpa using this
  have hp2 : 9 < piv ^ 2 := by nlinarith
  have hden : 0 < 3 * piv ^ 2 * (1.973269804e-5 : ℝ) ^ 3 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hden]
  have hm4' : 0 ≤ m ^ 4 := by positivity
  norm_num
  nlinarith

/-- At the KATRIN bound (m ≤ 0.45 eV) the shortfall exceeds 10⁵×. -/
theorem pauli_cap_short_katrin (piv m : ℝ) (hpi : 3 < piv) (hm0 : 0 < m)
    (hm1 : m ≤ mnu_KATRIN_eV.value) :
    1e5 * rhoPauli piv m vesc_MW_c.value hbarc_eVcm.value < rho_DM_local_eVcm3.value := by
  unfold mnu_KATRIN_eV at hm1
  unfold rhoPauli vesc_MW_c hbarc_eVcm rho_DM_local_eVcm3
  have hm4 : m ^ 4 ≤ 0.45 ^ 4 := pow_le_pow_left₀ (le_of_lt hm0) hm1 4
  have hp2 : 9 < piv ^ 2 := by nlinarith
  have hden : 0 < 3 * piv ^ 2 * (1.973269804e-5 : ℝ) ^ 3 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hden]
  have hm4' : 0 ≤ m ^ 4 := by positivity
  norm_num at hm4 ⊢
  nlinarith

/-- Higgs-exchange pairing parameter α·m_ν/m_H, α = y²/4π, y = √2 m_ν/v_EW. -/
def higgsBinding (piv mnu : ℝ) : ℝ :=
  ((2 : ℝ) * mnu ^ 2 / v_EW_eV.value ^ 2) / (4 * piv) * (mnu / m_H_eV.value)

/-- PAIRING THEOREM: for m_ν ≤ 1 eV the pairing parameter is < 1e-30 (a bound
    state needs order 1). No bosonic escape from the Pauli cap. -/
theorem higgs_cannot_pair (piv mnu : ℝ) (hpi : 3 < piv) (hm0 : 0 < mnu) (hm1 : mnu ≤ 1) :
    higgsBinding piv mnu < 1e-30 := by
  unfold higgsBinding v_EW_eV m_H_eV
  have h2 : mnu ^ 2 ≤ 1 := by nlinarith
  have h3 : mnu ^ 3 ≤ 1 := by nlinarith
  have hpos : 0 < 4 * piv := by linarith
  have e : (2 * mnu ^ 2 / (246e9 : ℝ) ^ 2) / (4 * piv) * (mnu / 125e9)
      = mnu ^ 3 * (2 / ((246e9 : ℝ) ^ 2 * 125e9)) / (4 * piv) := by
    field_simp
  rw [e, div_lt_iff₀ hpos]
  have hm3 : 0 ≤ mnu ^ 3 := by positivity
  nlinarith

/-! ## E. Budget checks (from Brainstorm.lean) -/

/-- Dark matter outweighs baryons 5.3–5.4×. -/
theorem dm_to_baryon_ratio :
    5.3 < Omega_c_h2.value / Omega_b_h2.value ∧ Omega_c_h2.value / Omega_b_h2.value < 5.4 := by
  unfold Omega_c_h2 Omega_b_h2; norm_num

/-- Everything all black holes could ever pass across is < 1e-4 of the DM. -/
theorem bh_bridge_under_1e4 :
    BH_leak_factor.value * rho_BH_max_Msun_Mpc3.value <
      1e-4 * (Omega_c_h2.value * rhoCrit_Msun_Mpc3_per_h2.value) := by
  unfold BH_leak_factor rho_BH_max_Msun_Mpc3 Omega_c_h2 rhoCrit_Msun_Mpc3_per_h2; norm_num

/-- [COMPUTED] Resonant χ window as fractions of m_B (relic scan). -/
def chi_lo : Input := ⟨0.41, .computed, "frontier-dm-candidate-check relic scan: m_χ > 0.41 m_B"⟩
def chi_hi : Input := ⟨0.5, .computed, "resonance: m_χ < m_B / 2"⟩

/-- χχ̄ annihilation band: each photon < 50 MeV, total 82–100 MeV (COSI band). -/
theorem chi_gamma_band (mχ : ℝ) (h1 : chi_lo.value * mB.value < mχ) (h2 : mχ < chi_hi.value * mB.value) :
    mχ < 0.050 ∧ 0.082 < 2 * mχ ∧ 2 * mχ < 0.100 := by
  simp only [chi_lo, chi_hi, mB] at h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## F. Frontier zone thresholds vs Λ (from Bridges.lean, bridge 5) -/

/-- [RED] Frontier v3 Zone 3 threshold on the Ricci scalar (eV²). -/
def R_void : Input := ⟨1.73e-65, .red, "Cosmology.lean v3: Zone 3 threshold"⟩

/-- Λ floor on the Ricci scalar, R ≥ 4Λ, converted to eV² with (ħc)². -/
def R_floor : ℝ := 4 * Lambda_SI_m2.value * hbarc_eVm.value ^ 2

/-- The Zone 3 threshold sits < 2% above the Λ floor (≈ 0.97%): Zone 3 is
    defined by Λ itself, not by any new physics. -/
theorem void_threshold_hugs_floor :
    0 < R_void.value - R_floor ∧ R_void.value - R_floor < 0.02 * R_void.value := by
  unfold R_void R_floor Lambda_SI_m2 hbarc_eVm; norm_num

/-- If Λ were 2% larger, NO region could be in Zone 3. -/
theorem zone3_empty_if_Lambda_2pct_higher (R : ℝ)
    (hfloor : 4 * (1.02 * Lambda_SI_m2.value) * hbarc_eVm.value ^ 2 ≤ R) : ¬ (R ≤ R_void.value) := by
  unfold Lambda_SI_m2 hbarc_eVm at hfloor
  unfold R_void
  intro h; norm_num at hfloor h; linarith

end
end JVGPhysicsProver.Theories.LegacyPort
