import JVGPhysicsProver.Theories.CuspCore
import JVGPhysicsProver.Theories.ParamScan

/-!
# Structural patterns, made into theorems (Nov 24, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

PATTERNS.md tracks structural patterns of the formalization; this file
proves the three that can be stated as theorems, so a change that breaks
one breaks the build. Patterns 1–5 and 8 are already theorems elsewhere
or are checked by scripts/check_patterns.py.

* Pattern 6: two CEνNS targets differ only by their nuclear factor; the
  coupling, mass and momentum transfer cancel in the ratio.
* Pattern 7: freeze-in is the tighter vector gate at the benchmark point.
* Pattern 9: every scalar observable scales as β², so ratios between them are
  β-free. `halo_gamma_link` (CassiniWindow) is the Solar-System instance;
  `dwarf_halo_link` below is the dwarf instance.
-/

namespace JVGPhysicsProver.Theories.Patterns
open JVGPhysicsProver JVGPhysicsProver.Core.Constants
open JVGPhysicsProver.Models.VectorPortal JVGPhysicsProver.Models.ScreenedScalar
open JVGPhysicsProver.Theories.CassiniWindow JVGPhysicsProver.Theories.Puzzles
open JVGPhysicsProver.Theories.ParamScan JVGPhysicsProver.Theories.CEvNSPort
noncomputable section

/-! ## Pattern 6: one coupling, every target -/

/-- Nuclear factor (N+Z)/(N − (1 − 4 s_W²) Z): B−L charge over weak charge. -/
def nuclearFactor (s2w N Z : ℝ) : ℝ := (N + Z) / (N - (1 - 4 * s2w) * Z)

/-- The ratio of the CEνNS shifts in two targets is the ratio of their nuclear
    factors, whatever g, m and q are. -/
theorem cevns_target_ratio (g m q GF s2w N₁ Z₁ N₂ Z₂ : ℝ) (hg : g ≠ 0) (hGF : GF ≠ 0)
    (hmq : m ^ 2 + q ^ 2 ≠ 0) (hA₂ : N₂ + Z₂ ≠ 0)
    (hW₂ : N₂ - (1 - 4 * s2w) * Z₂ ≠ 0) :
    cevnsShift g m q GF s2w N₁ Z₁ / cevnsShift g m q GF s2w N₂ Z₂ =
      nuclearFactor s2w N₁ Z₁ / nuclearFactor s2w N₂ Z₂ := by
  unfold cevnsShift nuclearFactor
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Argon's shift is 7.5–7.7% above cesium's (at the benchmark g_B, m_B). -/
theorem argon_over_cesium :
    1.075 < cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 22 18 /
            cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 ∧
    cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 22 18 /
            cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 < 1.077 := by
  have ha := CEvNSPort.argon
  have hc := CEvNSPort.cesium
  rw [abs_lt] at ha hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hc1, hc2⟩ := hc
  have hpos : 0 < cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ## Pattern 7: freeze-in binds before NA64 -/

/-- With R_max scaling exactly as g_B⁴ from its value 1.341 at g_B = 1e-4
    (m_B = 100 MeV, M_N = 50 MeV), staying under ΔN_eff < 0.17 needs
    g_B < 4.6e-5, below NA64's 7.54e-5. -/
theorem freezeIn_tighter_than_na64 (g : ℝ)
    (h : 3 * (scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value) :
    g < 4.6e-5 ∧ g < scanNA64gLim100.value := by
  unfold scanR_100_50_g1em4 dNeff_max at h
  have hg' : g < 4.6e-5 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : (0.46 : ℝ) ≤ g / 1e-4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : (0.46 : ℝ) ^ 4 ≤ (g / 1e-4) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    norm_num at h h2; nlinarith
  exact ⟨hg', by unfold scanNA64gLim100; linarith⟩

/-- The benchmark g_B = 3.3e-5 passes both. -/
theorem benchmark_passes_both :
    3 * (scanR_100_50_g1em4.value * ((3.3e-5 : ℝ) / 1e-4) ^ 4) < dNeff_max.value ∧
    (3.3e-5 : ℝ) < scanNA64gLim100.value := by
  unfold scanR_100_50_g1em4 dNeff_max scanNA64gLim100; norm_num

/-! ## Pattern 9: β-free ratios between scalar observables -/

/-- The isolated-dwarf gas–star offset (1e9 M☉, 2 kpc) is 5.5× the Milky Way
    outer-halo signal (150 kpc), for any β ≠ 0. -/
theorem dwarf_halo_link (β : ℝ) (hβ : β ≠ 0) :
    gasStar β F_1e9_2kpc.value / tracerExcess β F150_w.value 1 =
      F_1e9_2kpc.value * (1 - Q_star_w.value) / F150_w.value ∧
    5.5 < F_1e9_2kpc.value * (1 - Q_star_w.value) / F150_w.value ∧
    F_1e9_2kpc.value * (1 - Q_star_w.value) / F150_w.value < 5.6 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gasStar tracerExcess F_1e9_2kpc F150_w Q_star_w
    field_simp
  · unfold F_1e9_2kpc F150_w Q_star_w; norm_num
  · unfold F_1e9_2kpc F150_w Q_star_w; norm_num

/-! ## Forward predictions (Nov 24, 2026)

Patterns 6, 7 and 9 run forward. Inputs for the halo-mass sweep:
solvers/dwarf_sweep.py → dwarf_sweep_output.csv (3,432 solves; checked by
scripts/check_patterns.py for monotonicity, the 2β² ceiling and the knee law). -/

/-- F1. Two dwarfs: the ratio of their gas–star offsets is β-free and Q*-free.
    Measured, it pins the coupling scale M (Fig. table in PATTERNS.md). -/
theorem dwarf_ratio_beta_free (β F₁ F₂ : ℝ) (hβ : β ≠ 0) (hF₂ : F₂ ≠ 0) :
    gasStar β F₁ / gasStar β F₂ = F₁ / F₂ := by
  unfold gasStar
  have hQ : (1 : ℝ) - Q_star_w.value ≠ 0 := by unfold Q_star_w; norm_num
  field_simp

/-- …at the benchmark a 1e9 M☉ dwarf shows 1.92–1.93× the offset of a 1e10 one. -/
theorem dwarf_ratio_benchmark :
    1.92 < F_1e9_2kpc.value / F_1e10_2kpc.value ∧ F_1e9_2kpc.value / F_1e10_2kpc.value < 1.93 := by
  unfold F_1e9_2kpc F_1e10_2kpc; norm_num

/-- F2. A coupling-free lab–cosmology link: CEνNS scales as g² and freeze-in
    ΔN_eff as g⁴, so ΔN_eff = 3A/B² · δ², whatever g is. -/
theorem neff_cevns_link (A B g : ℝ) (hB : B ≠ 0) :
    3 * (A * g ^ 4) = 3 * A / B ^ 2 * (B * g ^ 2) ^ 2 := by
  field_simp

/-- …so ΔN_eff < 0.17 caps the cesium CEνNS excess below 7.2% at
    (m_B, M_N) = (100, 50) MeV, for every coupling g. -/
theorem cesium_excess_ceiling (g : ℝ)
    (h : 3 * (scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value) :
    cevnsShift g mB.value qSNS.value G_F.value s2w.value 78 55 < 0.072 := by
  have hc := cesium
  rw [abs_lt] at hc
  obtain ⟨_, hc2⟩ := hc
  have hs : cevnsShift g mB.value qSNS.value G_F.value s2w.value 78 55 =
      (g / gB.value) ^ 2 * cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 := by
    rw [← shift_scales_g2]; congr 1; unfold gB; field_simp
  rw [hs]
  unfold scanR_100_50_g1em4 dNeff_max at h
  have hx : ((g / 1e-4) ^ 2) ^ 2 < 0.17 / (3 * 1.341) := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  have hx' : (g / 1e-4) ^ 2 < 0.2056 := by
    by_contra hc
    rw [not_lt] at hc
    have : (0.2056 : ℝ) ^ 2 ≤ ((g / 1e-4) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num at hx this; linarith
  have hr : (g / gB.value) ^ 2 = (g / 1e-4) ^ 2 / 0.1089 := by unfold gB; field_simp; ring
  have hpos : 0 ≤ cevnsShift gB.value mB.value qSNS.value G_F.value s2w.value 78 55 := by
    have := cesium; rw [abs_lt] at this; linarith [this.1]
  rw [hr]
  have h1 : (g / 1e-4) ^ 2 / 0.1089 < 1.888 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have h0 : 0 ≤ (g / 1e-4) ^ 2 / 0.1089 := by positivity
  nlinarith

/-! ### First confrontation with data: WLM

WLM is an isolated Local Group dwarf (985 kpc; NFW halo 8.9e9 M☉), about
the 1e10 M☉ case. Leaman et al. 2012 (arXiv:1202.4474, Sec. V.1) compare the
mass from asymmetric-drift-corrected stellar rotation with the mass from the
HI rotation at the same radii. Their HI uncertainties are not quoted, and the
correction is systematics-dominated, so this is a pointer, not a verdict. -/

/-- [LIT] Leaman+2012 Sec. V.1: enclosed mass from stars / from HI. -/
def wlm_star_half : Input := ⟨4.3e8, .gray, "Leaman+2012 V.1: stellar-rotation mass at r_h = 1.66 kpc"⟩
def wlm_gas_half  : Input := ⟨3e8,   .gray, "Leaman+2012 V.1: HI mass at r_h"⟩
def wlm_star_last : Input := ⟨8.5e8, .gray, "Leaman+2012 V.1: stellar-rotation mass at 2.87 kpc"⟩
def wlm_gas_last  : Input := ⟨7e8,   .gray, "Leaman+2012 V.1: HI mass at 2.87 kpc"⟩

/-- Benchmark prediction for a 1e10 M☉ isolated dwarf at 2 kpc: the mass
    read from the gas exceeds the mass read from the stars by more than 17%. -/
theorem wlm_predicted_gas_heavier :
    1.17 < (1 + 0.464 ^ 2 * F_1e10_2kpc.value) / (1 + 0.464 ^ 2 * F_1e10_2kpc.value * Q_star_w.value) := by
  unfold F_1e10_2kpc Q_star_w; norm_num

/-- WLM as published shows the opposite sign: the gas-derived mass is the
    smaller one at both radii (0.70 and 0.82 of the stellar value). -/
theorem wlm_observed_gas_lighter :
    wlm_gas_half.value / wlm_star_half.value < 0.71 ∧ wlm_gas_last.value / wlm_star_last.value < 0.83 := by
  unfold wlm_gas_half wlm_star_half wlm_gas_last wlm_star_last; norm_num

/-! ### Lab check of the cosmology ceiling: COHERENT CsI and Ge (Nov 24, 2026)

`cesium_excess_ceiling` says freeze-in (ΔN_eff < 0.17) allows at most a 7.2%
cesium excess at (m_B, M_N) = (100, 50) MeV. These theorems compare that
ceiling with the published measurements. The theory is evaluated at the fixed
q = 50 MeV; the data are flux-averaged (the recoil tilt is a few-tenths-of-a-
percent effect on the ratio). -/

/-- [LIT] COHERENT 2022 (arXiv:2110.07730): flux-averaged CsI cross section, 1e-40 cm². -/
def csi_meas    : Input := ⟨165, .gray, "COHERENT 2022, arXiv:2110.07730: measured CsI cross section (1e-40 cm^2)"⟩
def csi_meas_up : Input := ⟨30,  .gray, "COHERENT 2022: upper error on the measured cross section"⟩
def csi_sm      : Input := ⟨189, .gray, "COHERENT 2022: Standard-Model prediction (1e-40 cm^2), error 6"⟩

/-- Every coupling that freeze-in allows is also allowed by COHERENT CsI: the
    largest allowed excess stays below the data's one-sided 95% upper edge
    (measured + 1.645 σ_up, ignoring the SM error, which would only widen it).
    So at this mass the cosmology bound is the tighter one, and COHERENT CsI
    cannot yet test anything the cosmology permits. -/
theorem csi_allows_every_freezeIn_coupling (g : ℝ)
    (h : 3 * (scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value) :
    (1 + cevnsShift g mB.value qSNS.value G_F.value s2w.value 78 55) * csi_sm.value <
      csi_meas.value + 1.645 * csi_meas_up.value := by
  have hc := cesium_excess_ceiling g h
  unfold csi_sm csi_meas csi_meas_up
  nlinarith

/-- The benchmark (+3.8%) sits 1.04σ above the CsI measurement; the Standard
    Model sits 0.80σ above it. The current data cannot tell them apart. -/
theorem csi_benchmark_vs_sm :
    ((1 + 0.03805) * csi_sm.value - csi_meas.value) / csi_meas_up.value < 1.05 ∧
    (csi_sm.value - csi_meas.value) / csi_meas_up.value = 0.8 := by
  unfold csi_sm csi_meas csi_meas_up; norm_num

/-- Pattern 6 run forward to germanium (natural Ge: Z = 32, N = 40.63): the
    freeze-in ceiling there is 7.6%, set by the nuclear-factor ratio 1.055. -/
theorem ge_excess_ceiling (g : ℝ)
    (h : 3 * (scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value) :
    cevnsShift g mB.value qSNS.value G_F.value s2w.value 40.63 32 < 0.0762 := by
  have hc := cesium_excess_ceiling g h
  have hr : cevnsShift g mB.value qSNS.value G_F.value s2w.value 40.63 32 =
      cevnsShift g mB.value qSNS.value G_F.value s2w.value 78 55 *
        ((72.63 / (40.63 - (1 - 4 * 0.2312) * 32)) / (133 / (78 - (1 - 4 * 0.2312) * 55))) := by
    unfold cevnsShift s2w; field_simp; ring
  have h0 : 0 ≤ cevnsShift g mB.value qSNS.value G_F.value s2w.value 78 55 := by
    unfold cevnsShift mB qSNS G_F s2w; positivity
  rw [hr]
  have hk : (72.63 / (40.63 - (1 - 4 * 0.2312) * 32)) / (133 / (78 - (1 - 4 * 0.2312) * 55)) < (1.0555 : ℝ) := by
    norm_num
  have hk0 : (0 : ℝ) ≤ (72.63 / (40.63 - (1 - 4 * 0.2312) * 32)) / (133 / (78 - (1 - 4 * 0.2312) * 55)) := by
    norm_num
  nlinarith

/-- [LIT] COHERENT germanium, PRL 137, 171801 (2026) (arXiv:2603.17951): ratio to SM 0.98 ± 0.10 ± 0.10
    (the preprint gave 1.00; updated Nov 27, 2026). -/
def ge_ratio     : Input := ⟨0.98, .gray, "COHERENT Ge, PRL 137, 171801 (2026): measured / SM"⟩
def ge_ratio_err : Input := ⟨0.1415, .gray, "COHERENT Ge 2026: stat and syst (0.10 each) in quadrature"⟩

/-- The germanium measurement allows every freeze-in coupling as well. -/
theorem ge_allows_every_freezeIn_coupling (g : ℝ)
    (h : 3 * (scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value) :
    1 + cevnsShift g mB.value qSNS.value G_F.value s2w.value 40.63 32 <
      ge_ratio.value + 1.645 * ge_ratio_err.value := by
  have := ge_excess_ceiling g h
  unfold ge_ratio ge_ratio_err; linarith

/-! ### Pre-registered test 2: Cepheid versus TRGB distances (Nov 24, 2026)

Scored by scripts/score_cepheid_trgb.py on NED-D 17.1.2 (12 isolated dwarfs,
5 screened controls); prediction from solvers/cepheid_trgb.py. -/

/-- [DATA] Test minus control, fractional Cepheid−TRGB distance difference. -/
def ceph_delta     : Input := ⟨0.0110, .gray, "score_cepheid_trgb.py: test minus control Delta d/d"⟩
def ceph_delta_err : Input := ⟨0.0316, .gray, "score_cepheid_trgb.py: 1 sigma on the difference"⟩
/-- [COMPUTED] Benchmark prediction for the same galaxies (n = 3 / n = 4 mean). -/
def ceph_pred      : Input := ⟨-0.0055, .computed, "cepheid_trgb.py at M = 5e-4, beta = 0.464, weighted as the test group"⟩

/-- The benchmark lies within 1σ of the measurement: test 2 does not exclude it. -/
theorem ceph_trgb_benchmark_within_1sigma :
    |ceph_delta.value - ceph_pred.value| < ceph_delta_err.value := by
  unfold ceph_delta ceph_pred ceph_delta_err; norm_num [abs_lt]

/-- …and the measurement is within 1σ of zero: it does not detect anything either. -/
theorem ceph_trgb_no_detection : |ceph_delta.value| < ceph_delta_err.value := by
  unfold ceph_delta ceph_delta_err; norm_num [abs_lt]

end
end JVGPhysicsProver.Theories.Patterns
