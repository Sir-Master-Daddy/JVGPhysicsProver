import JVGPhysicsProver.Theories.Prediction2026
import JVGPhysicsProver.Theories.FrontierPort
import JVGPhysicsProver.Theories.NA64Condition
import JVGPhysicsProver.Theories.MaNGASample
import JVGPhysicsProver.Theories.CassiniWindow
import JVGPhysicsProver.Theories.Puzzles
import JVGPhysicsProver.Theories.DwarfWindow
import JVGPhysicsProver.Theories.CuspCore
import JVGPhysicsProver.Theories.Patterns
import JVGPhysicsProver.Theories.PhotonHelicity
import JVGPhysicsProver.Theories.SMLibBridge
import JVGPhysicsProver.Theories.MatterCoupling
import JVGPhysicsProver.Theories.TraceCoupling
import JVGPhysicsProver.Theories.NucleonCoupling
import JVGPhysicsProver.Theories.ForceLaw
import JVGPhysicsProver.Theories.Screening
import JVGPhysicsProver.Theories.ScreeningProfile
import JVGPhysicsProver.Theories.SolarSystemTests
import JVGPhysicsProver.Theories.LargeCoupling
import JVGPhysicsProver.Theories.MapPoints.Cosmo00
import JVGPhysicsProver.Theories.MapPoints.Cosmo33
import JVGPhysicsProver.Theories.CEvNSRateBins

/-!
# Non-vacuity witnesses (guard against misformalization type 3)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

A conditional theorem `h₁ → h₂ → C` is trivially true if its hypotheses
can never all hold. For every conditional theorem the paper relies on, this
file proves that its hypotheses ARE simultaneously satisfiable at a
physically meaningful point. scripts/check_paper.py fails if a conditional
theorem cited in the paper has no witness here (tag: `witness_<name>`).
-/

namespace JVGPhysicsProver.Theories.NonVacuity
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Models.VectorPortal
open JVGPhysicsProver.Theories.Benchmark6FM JVGPhysicsProver.Theories.LegacyPort
open JVGPhysicsProver.Theories.CEvNSPort JVGPhysicsProver.Theories.Prediction2026
open JVGPhysicsProver.Theories.MaNGASample JVGPhysicsProver.Theories.CassiniWindow
noncomputable section

/-- `na64_margin`: an unbroken limit at the digitized lower end exists. -/
theorem witness_na64_margin : ∃ Lu : ℝ, NA64_unbroken_lo.value ≤ Lu :=
  ⟨5e-5, by unfold NA64_unbroken_lo; norm_num⟩

/-- `manga_1e11_beta` / `gas_excess_envelope`: β = 0.4 satisfies the MaNGA cap. -/
theorem witness_manga_1e11_beta :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_1e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.4, by norm_num, by rw [gasStarDiff_eq]; unfold F_1e11_2kpc Q_star dG_over_G_gas_star_max; norm_num⟩

/-- `beta_bound_dwarf`: β = 0.2 satisfies the dwarf cap. -/
theorem witness_beta_bound_dwarf :
    ∃ β : ℝ, 0 ≤ β ∧
      β ^ 2 * (F_dwarf_2kpc.value * (1 - Q_star.value)) ≤ dG_over_G_gas_star_max.value :=
  ⟨0.2, by norm_num, by unfold F_dwarf_2kpc Q_star dG_over_G_gas_star_max; norm_num⟩

/-- `wb_cap_unscreened`: β = 0.5 satisfies the unscreened wide-binary cap. -/
theorem witness_wb_cap_unscreened :
    ∃ β : ℝ, 0 ≤ β ∧ twoBodyRatio β psi_sun.value 1 1 ≤ wide_binary_cap.value :=
  ⟨0.5, by norm_num, by unfold twoBodyRatio psi_sun wide_binary_cap; norm_num⟩

/-- `MN_below_6TeV`, `no_high_scale_leptogenesis`: y = 1 is perturbative. -/
theorem witness_MN_below_6TeV : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 ≤ perturbative_y2_max.value :=
  ⟨1, by norm_num, by unfold perturbative_y2_max; norm_num⟩

/-- `MN_few_GeV`: y = 2e-3 is allowed AND perturbative (no tension between
    the lower and upper RHN-mass theorems). -/
theorem witness_MN_window : ∃ y : ℝ, 2e-3 ≤ y ∧ 0 ≤ y ∧ y ^ 2 ≤ perturbative_y2_max.value :=
  ⟨2e-3, by norm_num, by norm_num, by unfold perturbative_y2_max; norm_num⟩

/-- `gas_excess_envelope_dwarf`: β = 0.2 is below the dwarf bound. -/
theorem witness_gas_excess_envelope_dwarf : ∃ β : ℝ, 0 ≤ β ∧ β < 0.271 :=
  ⟨0.2, by norm_num, by norm_num⟩

/-- `beta_from_gas_star_cap`: the 1e11 M☉ MaNGA numbers satisfy every hypothesis. -/
theorem witness_beta_from_gas_star_cap :
    ∃ β F Qs B : ℝ, 0 ≤ β ∧ 0 < F * (1 - Qs) ∧ gasStarDiff β F Qs ≤ B :=
  ⟨0.4, 0.6435, 0.12, 0.1, by norm_num, by norm_num, by rw [gasStarDiff_eq]; norm_num⟩

/-- `Vmin_formula`: unit parameters satisfy μ² = λφ₀². -/
theorem witness_Vmin_formula :
    ∃ β μ M MPl lam : ℝ, MPl ≠ 0 ∧ μ ^ 2 = lam * phi0 β M MPl ^ 2 :=
  ⟨1, 1, 1, 1, 1, one_ne_zero, by unfold phi0; norm_num⟩

/-- `shift_pos`: the CsI benchmark (Cs nucleus) satisfies every hypothesis. -/
theorem witness_shift_pos :
    ∃ g m GF s2w N Z : ℝ, g ≠ 0 ∧ 0 < m ∧ 0 < GF ∧ 0 < N + Z ∧ 0 < N - (1 - 4 * s2w) * Z :=
  ⟨3.3e-5, 0.1, 1.1663787e-5, 0.2312, 78, 55, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- `recoil_tilt_sign`: Cs at 1 keV and 30 keV recoil satisfies every hypothesis. -/
theorem witness_recoil_tilt_sign :
    ∃ m GF M T₁ T₂ s2w N Z : ℝ, 0 < m ∧ 0 < GF ∧ 0 ≤ M ∧ 0 ≤ T₁ ∧ T₁ ≤ T₂ ∧
      0 ≤ (N + Z) / (N - (1 - 4 * s2w) * Z) :=
  ⟨0.1, 1.1663787e-5, 123.9, 1e-6, 3e-5, 0.2312, 78, 55, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- `rhn_lifetime` / `heavy_RHN_pass` / `rhn_closes_B_decay`: π-range, mass and mixing all satisfiable;
    the BBN rule hypothesis is satisfiable too (dN ≡ 0). -/
theorem witness_rhn_lifetime :
    ∃ piv MN mnu : ℝ, 3 < piv ∧ piv ≤ 3.1416 ∧ 2 ≤ MN ∧ mnu_solar_eV.value * 1e-9 ≤ mnu :=
  ⟨3.1416, 2, 8.6e-12, by norm_num, le_refl _, le_refl _, by unfold mnu_solar_eV; norm_num⟩
theorem witness_heavy_RHN_pass :
    ∃ dN : ℝ → ℝ, ∀ τ, τ < tau_BBN_s.value → dN τ = 0 := ⟨fun _ => 0, fun _ _ => rfl⟩

/-- `Veff_perfect_square` / `Veff_min`: a broken-phase point exists (ρ = 0, v = 1). -/
theorem witness_Veff :
    ∃ ρ μ M lam v : ℝ, M ≠ 0 ∧ μ ≠ 0 ∧ 0 < lam ∧ v ^ 2 = μ ^ 2 * (1 - ρ / rhoC μ M) / lam :=
  ⟨0, 1, 1, 1, 1, one_ne_zero, one_ne_zero, one_pos, by unfold rhoC; norm_num⟩

/-- `Veff_screened_min`: a screened point exists (ρ = 2 > ρ_c = 1). -/
theorem witness_Veff_screened : ∃ ρ μ M lam : ℝ, M ≠ 0 ∧ 0 < lam ∧ rhoC μ M < ρ :=
  ⟨2, 1, 1, 1, one_ne_zero, one_pos, by unfold rhoC; norm_num⟩

/-- `Vmin_abs_is_formula` / `field_fraction`: parameters with M/M_Pl = 1e-3 and
    the benchmark ρ_c exist. -/
theorem witness_Vmin_abs_is_formula :
    ∃ μ M MPl : ℝ, MPl ≠ 0 ∧ rhoC μ M = 1.10e-8 ∧ M / MPl = 1e-3 := by
  refine ⟨Real.sqrt 1.10e-8, 1, 1000, by norm_num, ?_, by norm_num⟩
  unfold rhoC; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `off_above_zSSB`: z = 9 is above the switch-on bound. -/
theorem witness_off_above_zSSB : ∃ z : ℝ, (8.85 : ℝ) ≤ z := ⟨9, by norm_num⟩

/-- `kick_exceeds_escape`: K/m = 1 qualifies. -/
theorem witness_kick : ∃ K m : ℝ, 1e-5 ≤ K / m := ⟨1, 1, by norm_num⟩

/-- `chi_kick_escapes`: q = 0.017, m_χ = 40 MeV qualify. -/
theorem witness_chi_kick :
    ∃ q mχ : ℝ, q_chi_min.value ≤ |q| ∧ 0 < mχ ∧ mχ ≤ 50 :=
  ⟨0.017, 40, by unfold q_chi_min; norm_num [abs_of_pos], by norm_num, by norm_num⟩

/-- `chi_gamma_band`: m_χ = 45 MeV sits in the resonant window. -/
theorem witness_chi_gamma_band :
    ∃ mχ : ℝ, chi_lo.value * mB.value < mχ ∧ mχ < chi_hi.value * mB.value :=
  ⟨0.045, by unfold chi_lo mB; norm_num, by unfold chi_hi mB; norm_num⟩

/-- `nu_pooling_cannot_reach_DM`: Σm = 0.06 eV, f = 1 qualify. -/
theorem witness_nu_pooling :
    ∃ s f : ℝ, 0 ≤ s ∧ s ≤ sum_mnu_max_eV.value ∧ 0 ≤ f ∧ f ≤ 1 :=
  ⟨0.06, 1, by norm_num, by unfold sum_mnu_max_eV; norm_num, by norm_num, le_refl _⟩

/-- `pauli_cap_short_katrin`: m = 0.45 eV, π-range qualify. -/
theorem witness_pauli : ∃ piv m : ℝ, 3 < piv ∧ 0 < m ∧ m ≤ mnu_KATRIN_eV.value :=
  ⟨3.1416, 0.45, by norm_num, by norm_num, by unfold mnu_KATRIN_eV; norm_num⟩

/-- `manga_2e11_beta_5kpc` / `gas_envelope_2e11_5kpc` / `gas_envelope_2e11_5kpc_100kpc`:
    β = 0.48 satisfies the sample-floor MaNGA cap read at 5 kpc. -/
theorem witness_manga_2e11_beta_5kpc :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_2e11_5kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.48, by norm_num, by rw [gasStarDiff_eq]; unfold F_2e11_5kpc Q_star dG_over_G_gas_star_max; norm_num⟩

/-- `manga_2e11_beta_2kpc` / `gas_envelope_2e11_2kpc`: β = 0.42 satisfies the 2 kpc floor cap. -/
theorem witness_manga_2e11_beta_2kpc :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_2e11_2kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.42, by norm_num, by rw [gasStarDiff_eq]; unfold F_2e11_2kpc Q_star dG_over_G_gas_star_max; norm_num⟩

/-- `manga_2e11_beta_10kpc` / `gas_envelope_2e11_10kpc`: β = 0.42 satisfies the 10 kpc floor cap. -/
theorem witness_manga_2e11_beta_10kpc :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_2e11_10kpc.value Q_star.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.42, by norm_num, by rw [gasStarDiff_eq]; unfold F_2e11_10kpc Q_star dG_over_G_gas_star_max; norm_num⟩

/-! ## CassiniWindow (Nov 22 2026) -/

/-- `window_cassini_cap` / `gas_envelope_w`: β = 0.4 passes Cassini at the new benchmark. -/
theorem witness_window_cassini_cap :
    ∃ β : ℝ, 0 ≤ β ∧ gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value :=
  ⟨0.4, by norm_num, by unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w cassini_gamma_max; norm_num⟩

/-- `gas_envelope_w`: same witness. -/
theorem witness_gas_envelope_w :
    ∃ β : ℝ, 0 ≤ β ∧ gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ cassini_gamma_max.value :=
  witness_window_cassini_cap

/-- `benchmark_cassini_cap`: β = 0.03 passes Cassini at the v3 benchmark. -/
theorem witness_benchmark_cassini_cap :
    ∃ β : ℝ, 0 ≤ β ∧ gammaShift β psi_sun.value CassiniWindow.Q_sun.value Q_earth.value ≤ cassini_gamma_max.value :=
  ⟨0.03, by norm_num, by unfold gammaShift twoBodyRatio psi_sun CassiniWindow.Q_sun Q_earth cassini_gamma_max; norm_num⟩

/-- `benchmark_signal_after_cassini`: β = 0.03 is below 0.034. -/
theorem witness_benchmark_signal_after_cassini : ∃ β : ℝ, 0 ≤ β ∧ β < 0.034 := ⟨0.03, by norm_num, by norm_num⟩

/-- `window_signal_max`: β = 0.4 is below 0.465. -/
theorem witness_window_signal_max : ∃ β : ℝ, 0 ≤ β ∧ β < 0.465 := ⟨0.4, by norm_num, by norm_num⟩

/-- `manga_beta_2kpc_w`: β = 0.4 satisfies the 2 kpc MaNGA reading. -/
theorem witness_manga_beta_2kpc_w :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_manga2_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.4, by norm_num, by rw [gasStarDiff_eq]; unfold F_manga2_w Q_star_w dG_over_G_gas_star_max; norm_num⟩

/-- `manga_beta_5kpc_w`: β = 0.4 satisfies the 5 kpc MaNGA reading. -/
theorem witness_manga_beta_5kpc_w :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_manga5_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.4, by norm_num, by rw [gasStarDiff_eq]; unfold F_manga5_w Q_star_w dG_over_G_gas_star_max; norm_num⟩

/-- `manga_beta_10kpc_w`: β = 0.4 satisfies the 10 kpc MaNGA reading. -/
theorem witness_manga_beta_10kpc_w :
    ∃ β : ℝ, 0 ≤ β ∧ gasStarDiff β F_manga10_w.value Q_star_w.value ≤ dG_over_G_gas_star_max.value :=
  ⟨0.4, by norm_num, by rw [gasStarDiff_eq]; unfold F_manga10_w Q_star_w dG_over_G_gas_star_max; norm_num⟩

/-- `Vmin_abs_w_is_formula`: parameters with M/M_Pl = 5e-4 and the benchmark ρ_c exist. -/
theorem witness_Vmin_abs_w_is_formula :
    ∃ μ M MPl : ℝ, MPl ≠ 0 ∧ rhoC μ M = 1.10e-8 ∧ M / MPl = 5e-4 := by
  refine ⟨Real.sqrt 1.10e-8, 1, 2000, by norm_num, ?_, by norm_num⟩
  unfold rhoC; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `field_fraction_w`: M/M_Pl = 5e-4 with ρ_c = 300 ρ_crit for a positive ρ_crit. -/
theorem witness_field_fraction_w :
    ∃ μ M MPl ρcrit : ℝ, MPl ≠ 0 ∧ M / MPl = 5e-4 ∧ 0 < ρcrit ∧ rhoC μ M = 300 * ρcrit :=
  ⟨1, 1, 2000, 1 / 300, by norm_num, by norm_num, by norm_num, by unfold rhoC; norm_num⟩

/-- `cassini_two_sigma_cap`: β = 0.4 satisfies the 2σ reading. -/
theorem witness_cassini_two_sigma_cap :
    ∃ β : ℝ, 0 ≤ β ∧ -gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value
      ≥ cassini_gamma_central.value - 2 * cassini_gamma_max.value :=
  ⟨0.4, by norm_num, by
    unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w cassini_gamma_central cassini_gamma_max; norm_num⟩

/-- `bepi_null_caps_halo_best`: β = 0.2 is a BepiColombo null (quiet Sun). -/
theorem witness_bepi_null_caps_halo_best :
    ∃ β : ℝ, gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ bepi_sigma_best.value :=
  ⟨0.2, by unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w bepi_sigma_best; norm_num⟩

/-- `bepi_null_caps_halo_worst`: β = 0.3 is a BepiColombo null (active Sun). -/
theorem witness_bepi_null_caps_halo_worst :
    ∃ β : ℝ, gammaShift β psi_sun_w.value Q_sun_w.value Q_earth_w.value ≤ bepi_sigma_worst.value :=
  ⟨0.3, by unfold gammaShift twoBodyRatio psi_sun_w Q_sun_w Q_earth_w bepi_sigma_worst; norm_num⟩

/-- `walls_negligible`: β = 0.4, walls 1 Mpc apart. -/
theorem witness_walls_negligible : ∃ β d : ℝ, 0 ≤ β ∧ β < 0.465 ∧ 1000 ≤ d :=
  ⟨0.4, 1000, by norm_num, by norm_num, by norm_num⟩

/-! ## Puzzles (Nov 22 2026) -/

/-- `growth_enh_nonneg` / `s8_negligible`: s = 1 at a = 1 (today) is admissible. -/
theorem witness_s8_negligible : ∃ β s a2 : ℝ, 0 ≤ β ∧ β < 0.465 ∧ 0 ≤ s ∧ 1 / 98 ≤ a2 :=
  ⟨0.4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem witness_growth_enh_nonneg : ∃ s a2 K2 : ℝ, 0 ≤ s ∧ 0 ≤ a2 ∧ 0 < K2 :=
  ⟨1, 1, Puzzles.K2_S8, by norm_num, by norm_num, by unfold Puzzles.K2_S8; norm_num⟩

/-- `attractive`: the MW value F(150) with gas (Q = 1). -/
theorem witness_attractive : ∃ F Q : ℝ, 0 ≤ F ∧ 0 ≤ Q :=
  ⟨F150_w.value, 1, by unfold F150_w; norm_num, by norm_num⟩

/-- `mw_inner_negligible` / `benchmark_not_mond` / `cepheid_negligible`: β = 0.4, Q = Q*. -/
theorem witness_mw_inner_negligible : ∃ β : ℝ, 0 ≤ β ∧ β < 0.465 := ⟨0.4, by norm_num, by norm_num⟩
theorem witness_benchmark_not_mond : ∃ β : ℝ, 0 ≤ β ∧ β < 0.465 := ⟨0.4, by norm_num, by norm_num⟩
theorem witness_cepheid_negligible : ∃ β Q : ℝ, 0 ≤ β ∧ β < 0.465 ∧ Q ≤ 1 :=
  ⟨0.4, Q_star_w.value, by norm_num, by norm_num, by unfold Q_star_w; norm_num⟩

/-- `dwarf_cap_1e10` / `dwarf_cap_1e9`: β = 0.2 passes both dwarf tests. -/
theorem witness_dwarf_cap_1e10 :
    ∃ β : ℝ, 0 ≤ β ∧ Puzzles.gasStar β Puzzles.F_1e10_2kpc.value ≤ 0.1 :=
  ⟨0.2, by norm_num, by unfold Puzzles.gasStar Puzzles.F_1e10_2kpc Q_star_w; norm_num⟩
theorem witness_dwarf_cap_1e9 :
    ∃ β : ℝ, 0 ≤ β ∧ Puzzles.gasStar β Puzzles.F_1e9_2kpc.value ≤ 0.1 :=
  ⟨0.2, by norm_num, by unfold Puzzles.gasStar Puzzles.F_1e9_2kpc Q_star_w; norm_num⟩

/-! ## DwarfWindow (Nov 23 2026) -/

/-- `open_dwarf_cap_4` / `open_dwarf_cap_3` / `open_dwarf_cap_2`: β = 0.2 passes the dwarf null at each open-region point. -/
theorem witness_open_dwarf_cap_4 :
    ∃ β : ℝ, 0 ≤ β ∧ DwarfWindow.dwarfOffset β DwarfWindow.P4.F_1e9 DwarfWindow.P4.Q_star ≤ 0.1 :=
  ⟨0.2, by norm_num, by unfold DwarfWindow.dwarfOffset DwarfWindow.P4; norm_num⟩
theorem witness_open_dwarf_cap_3 :
    ∃ β : ℝ, 0 ≤ β ∧ DwarfWindow.dwarfOffset β DwarfWindow.P3.F_1e9 DwarfWindow.P3.Q_star ≤ 0.1 :=
  ⟨0.2, by norm_num, by unfold DwarfWindow.dwarfOffset DwarfWindow.P3; norm_num⟩
theorem witness_open_dwarf_cap_2 :
    ∃ β : ℝ, 0 ≤ β ∧ DwarfWindow.dwarfOffset β DwarfWindow.P2.F_1e9 DwarfWindow.P2.Q_star ≤ 0.1 :=
  ⟨0.2, by norm_num, by unfold DwarfWindow.dwarfOffset DwarfWindow.P2; norm_num⟩

/-! ## CuspCore (Nov 23 2026) -/

/-- `switch_on_contracts` / `switch_on_densifies`: G rising from 1 to 1.2 with L = M = 1. -/
theorem witness_switch_on_contracts : ∃ L G₁ G₂ M : ℝ, L ≠ 0 ∧ 0 < G₁ ∧ G₁ ≤ G₂ ∧ 0 < M :=
  ⟨1, 1, 1.2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Patterns (Nov 24 2026) -/

/-- `cevns_target_ratio`: the benchmark, with cesium in the denominator, meets every hypothesis. -/
theorem witness_cevns_target_ratio :
    ∃ g m q GF s2w N₂ Z₂ : ℝ, g ≠ 0 ∧ GF ≠ 0 ∧ m ^ 2 + q ^ 2 ≠ 0 ∧ N₂ + Z₂ ≠ 0 ∧
      N₂ - (1 - 4 * s2w) * Z₂ ≠ 0 :=
  ⟨3.3e-5, 0.1, 0, 1.1664e-5, 0.2312, 78, 55, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- `freezeIn_tighter_than_na64`: the benchmark g_B = 3.3e-5 meets the freeze-in condition. -/
theorem witness_freezeIn_tighter_than_na64 :
    ∃ g : ℝ, 3 * (ParamScan.scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value :=
  ⟨3.3e-5, (Patterns.benchmark_passes_both).1⟩

/-- `dwarf_halo_link`: any nonzero β, e.g. the benchmark 0.464. -/
theorem witness_dwarf_halo_link : ∃ β : ℝ, β ≠ 0 := ⟨0.464, by norm_num⟩

/-- `dwarf_ratio_beta_free`: the benchmark β with the 1e10 dwarf in the denominator. -/
theorem witness_dwarf_ratio_beta_free : ∃ β F₂ : ℝ, β ≠ 0 ∧ F₂ ≠ 0 :=
  ⟨0.464, 0.866881, by norm_num, by norm_num⟩

/-- `neff_cevns_link`: the benchmark cesium coefficient is nonzero. -/
theorem witness_neff_cevns_link : ∃ B : ℝ, B ≠ 0 := ⟨0.038040 / (3.3e-5) ^ 2, by norm_num⟩

/-- `cesium_excess_ceiling`: the benchmark g_B = 3.3e-5 meets the freeze-in condition. -/
theorem witness_cesium_excess_ceiling :
    ∃ g : ℝ, 3 * (ParamScan.scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value :=
  ⟨3.3e-5, (Patterns.benchmark_passes_both).1⟩

/-- `csi_allows_every_freezeIn_coupling`: the benchmark g_B = 3.3e-5 meets its freeze-in condition. -/
theorem witness_csi_allows_every_freezeIn_coupling :
    ∃ g : ℝ, 3 * (ParamScan.scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value :=
  ⟨3.3e-5, (Patterns.benchmark_passes_both).1⟩

/-- `ge_excess_ceiling`: the benchmark g_B = 3.3e-5 meets its freeze-in condition. -/
theorem witness_ge_excess_ceiling :
    ∃ g : ℝ, 3 * (ParamScan.scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value :=
  ⟨3.3e-5, (Patterns.benchmark_passes_both).1⟩

/-- `ge_allows_every_freezeIn_coupling`: the benchmark g_B = 3.3e-5 meets its freeze-in condition. -/
theorem witness_ge_allows_every_freezeIn_coupling :
    ∃ g : ℝ, 3 * (ParamScan.scanR_100_50_g1em4.value * (g / 1e-4) ^ 4) < dNeff_max.value :=
  ⟨3.3e-5, (Patterns.benchmark_passes_both).1⟩


/-- Witness for `maxwell_traceless_minkowski`: a pure electric field E_x = 1 in Minkowski
    signature has F_{ab}F^{ab} = −2 ≠ 0, yet its stress tensor is trace-free. The theorem is
    not true only because the field vanishes. -/
theorem witness_maxwell_traceless_minkowski :
    let F : Fin 4 → Fin 4 → ℝ := fun a b => if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
    PhotonHelicity.invariant (![-1, 1, 1, 1] : Fin 4 → ℝ) F = -2 ∧
      PhotonHelicity.maxwellTrace (![-1, 1, 1, 1] : Fin 4 → ℝ) F = 0 := by
  intro F
  refine ⟨?_, PhotonHelicity.maxwell_traceless_minkowski F⟩
  simp [F, PhotonHelicity.invariant, Fin.sum_univ_four]
  norm_num


/-- Witness for `bl_coupling_frozen` and `bl_no_pole_below_planck`: b = 12 (fermions plus a
    charge-2 scalar) and t = ln(1.23e19 GeV / m_B), the full range up to the Planck scale,
    satisfy every hypothesis. -/
theorem witness_bl_running :
    (0 : ℝ) ≤ ((12 : ℚ) : ℝ) ∧ ((12 : ℚ) : ℝ) ≤ 12 ∧ ((12 : ℚ) : ℝ) ≤ 1e8 ∧
      0 ≤ Real.log (1.23e19 / mB.value) ∧ Real.log (1.23e19 / mB.value) ≤ 47 := by
  obtain ⟨h0, h1⟩ := SMLibBridge.log_range_le 1.23e19 (by unfold mB; norm_num) le_rfl
  exact ⟨by norm_num, by norm_num, by norm_num, h0, h1⟩

/-- Witness for `ge_shift_any_s2w` and `island_allowed_any_s2w`: sin²θ_W = 0.2386, inside
    [0.2312, 0.25], is admissible (a low-energy value). -/
theorem witness_s2w_interval : (0.2312 : ℝ) ≤ 0.2386 ∧ (0.2386 : ℝ) ≤ 0.25 := by norm_num

/-- Witness for `diracTrace_onshell` and `dirac_massless_traceless`: the fermion at rest
    solves the Dirac equation for every mass, including m = 0, and for m = 1 its trace is
    nonzero, so the on-shell hypothesis holds at a point where the conclusion has content. -/
theorem witness_dirac_rest :
    _root_.SMLib.diracEquation 0 (MatterCoupling.restJet 0).toFermionConfig ∧
    _root_.SMLib.diracEquation 1 (MatterCoupling.restJet 1).toFermionConfig ∧
    MatterCoupling.diracTrace 1 (MatterCoupling.restJet 1) ≠ 0 :=
  ⟨MatterCoupling.restJet_dirac 0, MatterCoupling.restJet_dirac 1,
    MatterCoupling.restJet_trace_ne 1 one_ne_zero⟩

/-- Witness for `yangMills_traceless_4d`: the Minkowski signs satisfy g_i² = 1. -/
theorem witness_yangMills_signs : ∀ i : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) i ^ 2 = 1 :=
  PhotonHelicity.minkowski_signs

/-- Witness for `pinned_with_any_species`, `veff_from_trace` and `mass_coeff_ssb`: μ = M = 1
    (ρ_c = 1), cold matter at twice ρ_c plus one photon gas (ρ = 1, p = 1/3, the edge case
    3p = ρ). All hypotheses hold and the field is pinned. -/
theorem witness_trace_fluids :
    Models.ScreenedScalar.rhoC 1 1 ≤ 2 ∧ (0 : ℝ) ≤ 1 / 3 ∧ 3 * (1 / 3 : ℝ) ≤ 1 ∧ (1 : ℝ) ≠ 0 ∧
    0 ≤ TraceCoupling.rhoEff 2 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1 / 3) / 1 ^ 2 - 1 ^ 2 := by
  refine ⟨by unfold Models.ScreenedScalar.rhoC; norm_num, by norm_num, by norm_num, one_ne_zero, ?_⟩
  exact TraceCoupling.pinned_with_any_species 1 1 2 _ _ one_ne_zero
    (by unfold Models.ScreenedScalar.rhoC; norm_num) (fun _ => by norm_num) (fun _ => by norm_num)

/-- Witness for `bodyTrace_vonLaue` and `composition_independent`: two different bodies with
    nonzero internal stresses that cancel (E = 2, S = (1, −1/2, −1/2) and E = 1, S = (−1, 1, 0)),
    at densities 1 and 2, so both gases have mass density 2. -/
theorem witness_vonLaue_bodies :
    NucleonCoupling.vonLaue ⟨2, ![1, -1/2, -1/2]⟩ ∧ NucleonCoupling.vonLaue ⟨1, ![-1, 1, 0]⟩ ∧
    (1 : ℝ) * 2 = 2 * 1 ∧
    NucleonCoupling.bodyTrace ⟨2, ![1, -1/2, -1/2]⟩ = -2 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · simp [NucleonCoupling.vonLaue, Fin.sum_univ_three]; norm_num
  · simp [NucleonCoupling.vonLaue, Fin.sum_univ_three]
  · simp [NucleonCoupling.bodyTrace, Fin.sum_univ_three]; norm_num

/-- Witness for `yukawa_solves`, `yukawa_ratio` and `matches_paper`: reduced Planck mass
    2.435e18 GeV, M = 1e-3 of it, φ₀ = 1e-9 of it, a solar-mass-like source, r = 1: every
    nonzero hypothesis holds, and β = 1e-3 is a physical size. -/
theorem witness_force_law :
    (2.435e18 : ℝ) ≠ 0 ∧ (2.435e15 : ℝ) ≠ 0 ∧ (1.1e57 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
    ForceLaw.beta 2.435e18 2.435e9 2.435e15 = 1e-3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, one_ne_zero, ?_⟩
  unfold ForceLaw.beta; norm_num

/-- Witness for `charge_from_matching`: A = 1, κ = 1, ψ_bg = cosh 1, C = cosh 1 − sinh 1
    satisfy both matching conditions. Also covers `Q_pos`, `Q_lt_one`, `Q_strictAnti` and
    `interior_solves` (κ = 1 > 0, u = 1 ≠ 0). -/
theorem witness_matching :
    Screening.psiIn 1 1 1 = Real.cosh 1 - (Real.cosh 1 - Real.sinh 1) ∧
    Screening.dpsiIn 1 1 1 = Real.cosh 1 - Real.sinh 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, ?_, one_pos, one_ne_zero⟩
  · unfold Screening.psiIn; ring_nf
  · unfold Screening.dpsiIn; ring_nf

/-- Witness for `llr_sign_uniform`: β = ψ = 1, Q_⊙ = 1/2, κ_☾ = 1 < κ_⊕ = 2; the signal is
    then strictly negative. -/
theorem witness_llr_sign :
    2 * (1 : ℝ) ^ 2 * 1 ^ 2 * (1 / 2) * (Screening.screenCharge 2 - Screening.screenCharge 1) < 0 :=
  Screening.llr_sign_uniform 1 1 (1 / 2) 2 1 one_ne_zero one_ne_zero (by norm_num) one_pos
    (by norm_num)

/-- Witness for `profile_Q_pos`, `profile_Q_le_one` and `llr_sign_paper_models`: a
    non-uniform body, densest at the centre like a star. ψ = 1 + u² solves the field equation
    with m² = 6/(1 + u²); then g = 2u³ and I = 6(u − arctan u). Its charge is
    2/(4 · 6(1 − π/4)) ≈ 0.39. -/
theorem witness_profile_body :
    ScreeningProfile.Body (fun u => 6 / (1 + u ^ 2)) (fun u => 1 + u ^ 2) (fun u => 2 * u)
      (fun u => 2 * u ^ 3) (fun u => 6 * (u - Real.arctan u)) where
  hψ u _ := ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by push_cast; ring)
  hg u _ := ((hasDerivAt_pow 3 u).const_mul 2).congr_deriv (by
    have : (0 : ℝ) < 1 + u ^ 2 := by positivity
    push_cast; field_simp; ring)
  hgdef u := by ring
  hI u _ := (((hasDerivAt_id' (x := u)).sub (Real.hasDerivAt_arctan u)).const_mul 6).congr_deriv (by
    have : (0 : ℝ) < 1 + u ^ 2 := by positivity
    field_simp; ring)
  hI0 := by simp
  hm u _ := by positivity
  hmpos u _ := by positivity
  hψ0 := by norm_num

/-- `perihelion_passes`: k = 1, b = 4e-5 meet its hypotheses (0 < k, 0 ≤ b, k b ≤ 4.2e-5), and the
    conclusion then holds, so the lemma is not vacuous. -/
theorem witness_perihelion_passes :
    ∃ k b : ℝ, 0 < k ∧ 0 ≤ b ∧ k * b ≤ 4.2e-5 ∧
      ProfileLimit.dchi2 (ProfileLimit.one k SolarSystemTests.betaPPN) b ≤ ProfileLimit.T95.value :=
  ⟨1, 4e-5, by norm_num, by norm_num, by norm_num,
    SolarSystemTests.perihelion_passes (by norm_num) (by norm_num) (by norm_num)⟩


/-- `radial_lambda_free`: λ = μ = φ₀ = 1 meet λφ₀² = μ², and the identity then holds. -/
theorem witness_radial_lambda_free :
    ∃ lam mu phi0 : ℝ, lam * phi0 ^ 2 = mu ^ 2 ∧
      LargeCoupling.resPhi 0 mu lam 1 (phi0 * 1) (phi0 * 0) (phi0 * 0) = phi0 * LargeCoupling.resPsi 0 mu 1 1 0 0 :=
  ⟨1, 1, 1, by norm_num, LargeCoupling.radial_lambda_free 0 1 1 1 1 1 0 0 (by norm_num)⟩

/-- `solves_iff`: λ = μ = φ₀ = 1 meet λφ₀² = μ² and φ₀ ≠ 0, and the equivalence then holds. -/
theorem witness_solves_iff :
    ∃ lam mu phi0 : ℝ, lam * phi0 ^ 2 = mu ^ 2 ∧ phi0 ≠ 0 ∧
      (LargeCoupling.resPhi 0 mu lam 1 (phi0 * 1) (phi0 * 0) (phi0 * 0) = 0 ↔ LargeCoupling.resPsi 0 mu 1 1 0 0 = 0) :=
  ⟨1, 1, 1, by norm_num, one_ne_zero, LargeCoupling.solves_iff 0 1 1 1 1 1 0 0 (by norm_num) one_ne_zero⟩

/-- `vacuum_ratio`: μ = M = λ = φ₀ = 1 meet every hypothesis, and the ratio is then 1/4. -/
theorem witness_vacuum_ratio :
    ∃ mu lam phi0 M : ℝ, mu ≠ 0 ∧ M ≠ 0 ∧ lam ≠ 0 ∧ lam * phi0 ^ 2 = mu ^ 2 ∧
      mu ^ 4 / (4 * lam) / (mu ^ 2 * M ^ 2) = phi0 ^ 2 / (4 * M ^ 2) :=
  ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num,
    LargeCoupling.vacuum_ratio 1 1 1 1 one_ne_zero one_ne_zero one_ne_zero (by norm_num)⟩


/-- `wall_tension_eq`: at m = 10⁻³ and ρ_c = 300 the solver's μ is positive, so the identity applies. -/
theorem witness_wall_tension_eq :
    ∃ m rc : ℝ, 0 < m ∧ 0 < CosmoChecks.muGeV m rc ∧
      2 * (1 * m ^ 2 * CosmoChecks.M_PL) ^ 2 / (3 * (1 / (Real.sqrt 2 * CosmoChecks.muGeV m rc)))
        = CosmoChecks.wallTension (1 ^ 2) m rc := by
  have hmu : 0 < CosmoChecks.muGeV 1e-3 300 := by
    simp only [CosmoChecks.muGeV, CosmoChecks.invKpc]; norm_num
  exact ⟨1e-3, 300, by norm_num, hmu, CosmoChecks.wall_tension_eq 1 1e-3 300 (by norm_num) hmu⟩

/-- `p000_lam`: the proved allowed coupling L of p000 meets L ≤ b and `allowed`, so the bound applies. -/
theorem witness_p000_lam :
    ∃ b : ℝ, 2062537e2 ≤ b ∧ ProfileLimit.allowed MapPoints.p000 b ∧
      1.0e-103 < CosmoChecks.quartic b 5.0000e-5 3.162000000000e-1 ∧ CosmoChecks.quartic b 5.0000e-5 3.162000000000e-1 < 1.1e-90 :=
  ⟨2062537e2, le_rfl, MapPoints.p000_lower, MapPoints.p000_lam _ le_rfl MapPoints.p000_lower⟩

/-- `p840_lam`: the same at p840. -/
theorem witness_p840_lam :
    ∃ b : ℝ, 2471900e-13 ≤ b ∧ ProfileLimit.allowed MapPoints.p840 b ∧
      1.0e-103 < CosmoChecks.quartic b 4.0000e-4 1.000000000000e3 ∧ CosmoChecks.quartic b 4.0000e-4 1.000000000000e3 < 1.1e-90 :=
  ⟨2471900e-13, le_rfl, MapPoints.p840_lower, MapPoints.p840_lam _ le_rfl MapPoints.p840_lower⟩

/-- `csi_rate_3keV`: a step-function SM spectrum with the declared bin weights exists
(`CEvNSRate.spectrum_exists_2312`), and the rate window then holds for it. -/
theorem witness_csi_rate_3keV :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 wCs wI c ∧
      0.0395 ≤ CEvNSRate.rateAbove 0.2312 wCs wI 3e-6 ∧ CEvNSRate.rateAbove 0.2312 wCs wI 3e-6 < 0.0405 := by
  obtain ⟨wCs, wI, c, h⟩ := CEvNSRate.spectrum_exists_2312
  exact ⟨wCs, wI, c, h, CEvNSRate.csi_rate_3keV h⟩

/-- `csi_rate_3keV_s2w`: spectra at both weak angles exist, and the difference window holds. -/
theorem witness_csi_rate_3keV_s2w :
    ∃ w₁ w₂ v₁ v₂ : ℝ → ℝ, ∃ c c' : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 w₁ w₂ c ∧
      CEvNSRate.smSpectrum CEvNSRate.cs2386 CEvNSRate.i2386 0.2386 v₁ v₂ c' ∧
      0.0005 ≤ CEvNSRate.rateAbove 0.2312 w₁ w₂ 3e-6 - CEvNSRate.rateAbove 0.2386 v₁ v₂ 3e-6 := by
  obtain ⟨w₁, w₂, c, h⟩ := CEvNSRate.spectrum_exists_2312
  obtain ⟨v₁, v₂, c', h'⟩ := CEvNSRate.spectrum_exists_2386
  exact ⟨w₁, w₂, v₁, v₂, c, c', h, h', (CEvNSRate.csi_rate_3keV_s2w h h').1⟩

/-- `csi_rate_5keV`: a step-function SM spectrum with the declared bin weights exists
(`CEvNSRate.spectrum_exists_2312`), and the rate window then holds for it. -/
theorem witness_csi_rate_5keV :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 wCs wI c ∧
      0.0385 ≤ CEvNSRate.rateAbove 0.2312 wCs wI 5e-6 ∧ CEvNSRate.rateAbove 0.2312 wCs wI 5e-6 < 0.0395 := by
  obtain ⟨wCs, wI, c, h⟩ := CEvNSRate.spectrum_exists_2312
  exact ⟨wCs, wI, c, h, CEvNSRate.csi_rate_5keV h⟩

/-- `csi_rate_5keV_s2w`: spectra at both weak angles exist, and the difference window holds. -/
theorem witness_csi_rate_5keV_s2w :
    ∃ w₁ w₂ v₁ v₂ : ℝ → ℝ, ∃ c c' : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 w₁ w₂ c ∧
      CEvNSRate.smSpectrum CEvNSRate.cs2386 CEvNSRate.i2386 0.2386 v₁ v₂ c' ∧
      0.0005 ≤ CEvNSRate.rateAbove 0.2312 w₁ w₂ 5e-6 - CEvNSRate.rateAbove 0.2386 v₁ v₂ 5e-6 := by
  obtain ⟨w₁, w₂, c, h⟩ := CEvNSRate.spectrum_exists_2312
  obtain ⟨v₁, v₂, c', h'⟩ := CEvNSRate.spectrum_exists_2386
  exact ⟨w₁, w₂, v₁, v₂, c, c', h, h', (CEvNSRate.csi_rate_5keV_s2w h h').1⟩

/-- `csi_rate_8keV`: a step-function SM spectrum with the declared bin weights exists
(`CEvNSRate.spectrum_exists_2312`), and the rate window then holds for it. -/
theorem witness_csi_rate_8keV :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 wCs wI c ∧
      0.0365 ≤ CEvNSRate.rateAbove 0.2312 wCs wI 8e-6 ∧ CEvNSRate.rateAbove 0.2312 wCs wI 8e-6 < 0.0375 := by
  obtain ⟨wCs, wI, c, h⟩ := CEvNSRate.spectrum_exists_2312
  exact ⟨wCs, wI, c, h, CEvNSRate.csi_rate_8keV h⟩

/-- `csi_rate_8keV_s2w`: spectra at both weak angles exist, and the difference window holds. -/
theorem witness_csi_rate_8keV_s2w :
    ∃ w₁ w₂ v₁ v₂ : ℝ → ℝ, ∃ c c' : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 w₁ w₂ c ∧
      CEvNSRate.smSpectrum CEvNSRate.cs2386 CEvNSRate.i2386 0.2386 v₁ v₂ c' ∧
      0.0005 ≤ CEvNSRate.rateAbove 0.2312 w₁ w₂ 8e-6 - CEvNSRate.rateAbove 0.2386 v₁ v₂ 8e-6 := by
  obtain ⟨w₁, w₂, c, h⟩ := CEvNSRate.spectrum_exists_2312
  obtain ⟨v₁, v₂, c', h'⟩ := CEvNSRate.spectrum_exists_2386
  exact ⟨w₁, w₂, v₁, v₂, c, c', h, h', (CEvNSRate.csi_rate_8keV_s2w h h').1⟩

/-- `csi_rate_12keV`: a step-function SM spectrum with the declared bin weights exists
(`CEvNSRate.spectrum_exists_2312`), and the rate window then holds for it. -/
theorem witness_csi_rate_12keV :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 wCs wI c ∧
      0.0335 ≤ CEvNSRate.rateAbove 0.2312 wCs wI 12e-6 ∧ CEvNSRate.rateAbove 0.2312 wCs wI 12e-6 < 0.0345 := by
  obtain ⟨wCs, wI, c, h⟩ := CEvNSRate.spectrum_exists_2312
  exact ⟨wCs, wI, c, h, CEvNSRate.csi_rate_12keV h⟩

/-- `csi_rate_12keV_s2w`: spectra at both weak angles exist, and the difference window holds. -/
theorem witness_csi_rate_12keV_s2w :
    ∃ w₁ w₂ v₁ v₂ : ℝ → ℝ, ∃ c c' : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 w₁ w₂ c ∧
      CEvNSRate.smSpectrum CEvNSRate.cs2386 CEvNSRate.i2386 0.2386 v₁ v₂ c' ∧
      0.0005 ≤ CEvNSRate.rateAbove 0.2312 w₁ w₂ 12e-6 - CEvNSRate.rateAbove 0.2386 v₁ v₂ 12e-6 := by
  obtain ⟨w₁, w₂, c, h⟩ := CEvNSRate.spectrum_exists_2312
  obtain ⟨v₁, v₂, c', h'⟩ := CEvNSRate.spectrum_exists_2386
  exact ⟨w₁, w₂, v₁, v₂, c, c', h, h', (CEvNSRate.csi_rate_12keV_s2w h h').1⟩

/-- `csi_rate_20keV`: a step-function SM spectrum with the declared bin weights exists
(`CEvNSRate.spectrum_exists_2312`), and the rate window then holds for it. -/
theorem witness_csi_rate_20keV :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 wCs wI c ∧
      0.0295 ≤ CEvNSRate.rateAbove 0.2312 wCs wI 20e-6 ∧ CEvNSRate.rateAbove 0.2312 wCs wI 20e-6 < 0.0305 := by
  obtain ⟨wCs, wI, c, h⟩ := CEvNSRate.spectrum_exists_2312
  exact ⟨wCs, wI, c, h, CEvNSRate.csi_rate_20keV h⟩

/-- `csi_rate_20keV_s2w`: spectra at both weak angles exist, and the difference window holds. -/
theorem witness_csi_rate_20keV_s2w :
    ∃ w₁ w₂ v₁ v₂ : ℝ → ℝ, ∃ c c' : ℝ, CEvNSRate.smSpectrum CEvNSRate.cs2312 CEvNSRate.i2312 0.2312 w₁ w₂ c ∧
      CEvNSRate.smSpectrum CEvNSRate.cs2386 CEvNSRate.i2386 0.2386 v₁ v₂ c' ∧
      0.0005 ≤ CEvNSRate.rateAbove 0.2312 w₁ w₂ 20e-6 - CEvNSRate.rateAbove 0.2386 v₁ v₂ 20e-6 := by
  obtain ⟨w₁, w₂, c, h⟩ := CEvNSRate.spectrum_exists_2312
  obtain ⟨v₁, v₂, c', h'⟩ := CEvNSRate.spectrum_exists_2386
  exact ⟨w₁, w₂, v₁, v₂, c, c', h, h', (CEvNSRate.csi_rate_20keV_s2w h h').1⟩

/-- `borexino_island_box`: the box is inhabited (its corner g_B = 5e-5, m_B = 100 MeV), and the
Borexino comparison holds there. -/
theorem witness_borexino_island_box :
    ∃ gCoupling mMass : ℝ, gCoupling ≤ 5e-5 ∧ 0.1 ≤ mMass ∧
      gCoupling / mMass < NeutrinoData2026.borexino_bl_gm.value :=
  ⟨5e-5, 0.1, by norm_num, by norm_num,
    NeutrinoData2026.borexino_island_box _ _ (by norm_num) (by norm_num)⟩

end
end JVGPhysicsProver.Theories.NonVacuity
