import JVGPhysicsProver.Theories.CassiniWindow

/-!
# The open puzzles, one by one, at the Cassini-safe benchmark (Nov 22, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

What the benchmark (M = 5e-4 M_Pl, ρ_c = 300 ρ_crit, β < 0.465) can and
cannot do for the well-known open problems. Most answers are "no", and each
"no" is a theorem: it says WHY, so nobody has to re-try it.

* Early universe (BBN / lithium, CMB sound horizon / Hubble tension,
  EDGES 21 cm at z ≈ 17): the field is exactly off — `off_above_zSSB`.
* S8 tension: the force raises growth (wrong sign) and, at 8 h⁻¹ Mpc, by
  less than 10⁻³ (the 74 kpc range cannot reach that scale).
* Cusp–core / too-big-to-fail: the force is attractive everywhere
  (min F > 0 on every profile), so it deepens cusps; in the Milky Way's
  inner kpc it is below 4×10⁻⁶ anyway.
* MOND-like rotation curves / radial acceleration relation: at 150 kpc a
  MOND boost is > 300%; the benchmark gives < 6.3%.
* Cepheid distances (late-time Hubble route): Cepheids sit in inner disks
  where ψ ≈ 0.018; ΔG/G < 1.4×10⁻⁴.
* Wide-binary anomaly: < 10⁻⁶ (`CassiniWindow.wide_binaries_w`).
* Dark energy: the field carries 2.5–3×10⁻⁵ of it (`Vmin_vs_darkEnergy_w`).

The one place the benchmark is LARGE: isolated (field/void) dwarf galaxies.
A dwarf's own potential is too shallow to screen it (κ² = 6Φ(M_Pl/M)² ≲ 1),
and in the symmetron the screening threshold is set by M, not by the range,
so a 74 kpc force can act inside an unscreened dwarf. Gas then feels
17–35% more gravity than stars (gas rotates 8–16% faster) in 1e10–1e9 M☉
halos. No published gas–star test covers a range below ~0.4 Mpc or
dwarf-only samples at this level (Landim et al. 2024 excludes dwarfs;
Desmond et al. 2018 starts at 0.4 Mpc), so this is a new prediction — and a
dwarf bound ΔG/G < 0.1 would cut the outer-halo signal to < 3.5% (1e10) or
< 1.9% (1e9).

Inputs: solvers/puzzles.py (isolated NFW halos c = 17/15/14, MW = halo + bulge).
-/

namespace JVGPhysicsProver.Theories.Puzzles
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Theories.Benchmark6FM
open JVGPhysicsProver.Theories.LegacyPort JVGPhysicsProver.Theories.CassiniWindow
noncomputable section

/-! ## 1. Early universe: the field is exactly off -/

/-- EDGES 21 cm absorption (z ≈ 17): symmetric phase, so no fifth force. -/
theorem off_at_edges : symmetricPhase Omega_m.value rho_c_over_crit.value 17 :=
  off_above_zSSB 17 (by norm_num)

/-- Recombination (z ≈ 1090): the CMB and the sound horizon are exactly ΛCDM,
    so the field cannot shift the CMB-inferred H₀ (no early-time Hubble fix). -/
theorem off_at_recombination : symmetricPhase Omega_m.value rho_c_over_crit.value 1090 :=
  off_above_zSSB 1090 (by norm_num)

/-- Nucleosynthesis (z ≳ 10⁸): light-element yields, lithium included, are untouched. -/
theorem off_at_bbn : symmetricPhase Omega_m.value rho_c_over_crit.value 1e8 :=
  off_above_zSSB 1e8 (by norm_num)

/-! ## 2. S8: wrong sign, and far too small at 8 h⁻¹ Mpc -/

/-- The growth enhancement 2β(a)² k²/(k² + a² m(a)²) with β(a)² = β²s,
    m(a)² = 2μ²s, written with K = k/μ (here μ = 1). -/
def growthEnh (β s a2 K2 : ℝ) : ℝ := 2 * β ^ 2 * s * K2 / (K2 + 2 * a2 * s)

/-- (k/μ)² at the S8 scale R = 8 h⁻¹ Mpc = 11 869 kpc, range 1/μ = 74.185 kpc. -/
def K2_S8 : ℝ := (74.185 / 11869) ^ 2

/-- The force can only RAISE growth (S8 tension needs it lowered). -/
theorem growth_enh_nonneg (β s a2 K2 : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a2) (hK : 0 < K2) :
    0 ≤ growthEnh β s a2 K2 := by
  unfold growthEnh; positivity

/-- At 8 h⁻¹ Mpc and any time after symmetry breaking (a ≥ 1/9.84, a² ≥ 1/98),
    for every allowed β and any switch-on fraction s ≥ 0, the enhancement is below 10⁻³. -/
theorem s8_negligible (β s a2 : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465)
    (hs0 : 0 ≤ s) (ha : 1 / 98 ≤ a2) :
    growthEnh β s a2 K2_S8 < 1e-3 := by
  have hK : (0:ℝ) < K2_S8 := by unfold K2_S8; norm_num
  have hKv : K2_S8 < 3.91e-5 := by unfold K2_S8; norm_num
  have hden : 0 < K2_S8 + 2 * a2 * s := by nlinarith
  unfold growthEnh
  rw [div_lt_iff₀ hden]
  have hb2 : β ^ 2 < 0.465 ^ 2 := by nlinarith
  have h1 : 2 * β ^ 2 * s * K2_S8 ≤ 2 * 0.465 ^ 2 * s * 3.91e-5 := by
    have : 0 ≤ s * K2_S8 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hKv.le (by positivity : (0:ℝ) ≤ 2 * β ^ 2 * s)]
  nlinarith [mul_le_mul_of_nonneg_right ha hs0]

/-! ## 3. Cusp–core and too-big-to-fail: the force deepens cusps -/

/-- With F ≥ 0 (solver: min F > 0 on every profile from 1e9 to 1e12 M☉) the
    effective gravity on any tracer is ≥ Newton: no core-forming repulsion. -/
theorem attractive (β F Q : ℝ) (hF : 0 ≤ F) (hQ : 0 ≤ Q) : 1 ≤ 1 + tracerExcess β F Q := by
  unfold tracerExcess; have : 0 ≤ β ^ 2 * F * Q := by positivity
  linarith

/-- [COMPUTED] Milky Way F at 1 kpc. -/
def F_mw_1kpc : Input := ⟨1.69755e-5, .computed, "puzzles.py: MW halo+bulge, r = 1 kpc"⟩

/-- In the Milky Way's inner kpc the effect is below 4×10⁻⁶ for every allowed β. -/
theorem mw_inner_negligible (β : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465) :
    tracerExcess β F_mw_1kpc.value 1 < 4e-6 := by
  have : β ^ 2 < 0.465 ^ 2 := by nlinarith
  unfold tracerExcess F_mw_1kpc; nlinarith

/-- [COMPUTED] F(2 kpc)/F(0.5 kpc) in the isolated 1e10 M☉ dwarf: within 20%,
    so inside a dwarf the force nearly rescales G and cannot flatten a cusp. -/
def F_ratio_1e10 : Input := ⟨1.1908, .computed, "puzzles.py: 1e10 halo, F(2)/F(0.5)"⟩
theorem dwarf_force_nearly_uniform : F_ratio_1e10.value < 1.2 := by
  unfold F_ratio_1e10; norm_num

/-! ## 4. MOND-like rotation curves: two orders of magnitude short -/

/-- [COMPUTED] Newtonian acceleration of the Milky Way at 150 kpc (m/s²). -/
def gN_150 : Input := ⟨5.183e-12, .computed, "puzzles.py: G Menc(150)/150^2"⟩
/-- [GRAY] MOND acceleration scale (m/s²). -/
def a0_mond : Input := ⟨1.2e-10, .gray, "McGaugh, Lelli & Schombert 2016, PRL 117, 201101"⟩

/-- Deep-MOND boost √(a₀/g_N) exceeds 4 at 150 kpc, i.e. > +300%… -/
theorem mond_boost_large : 16 * gN_150.value < a0_mond.value := by
  unfold gN_150 a0_mond; norm_num

/-- …while the benchmark gives under 6.3% there for every allowed β. -/
theorem benchmark_not_mond (β : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465) :
    tracerExcess β F150_w.value 1 < 0.063 := by
  have : β ^ 2 < 0.465 ^ 2 := by nlinarith
  unfold tracerExcess F150_w; nlinarith

/-! ## 5. Cepheid distances (late-time Hubble route) -/

/-- [COMPUTED] ψ at 5 kpc in the Milky Way (Cepheid-host inner disk). -/
def psi_mw_5kpc : Input := ⟨0.017697, .computed, "puzzles.py: MW halo+bulge, r = 5 kpc"⟩

/-- Even an unscreened star (Q = 1) at 5 kpc feels ΔG/G < 1.4×10⁻⁴: no
    percent-level change to Cepheid luminosities, so no H₀ shift. -/
theorem cepheid_negligible (β Q : ℝ) (hb : 0 ≤ β) (hβ : β < 0.465) (hQ1 : Q ≤ 1) :
    twoBodyRatio β psi_mw_5kpc.value Q 1 < 1.4e-4 := by
  have : β ^ 2 < 0.465 ^ 2 := by nlinarith
  unfold twoBodyRatio psi_mw_5kpc
  have hb2 : 0 ≤ β ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQ1 hb2]

/-! ## 6. The new prediction: isolated dwarfs -/

/-- [COMPUTED] F at 2 kpc in isolated halos. -/
def F_1e9_2kpc  : Input := ⟨1.66673,   .computed, "puzzles.py: 1e9 halo, c = 17, r = 2 kpc"⟩
def F_1e10_2kpc : Input := ⟨0.866881,  .computed, "puzzles.py: 1e10 halo, c = 15, r = 2 kpc"⟩
def F_1e11_2kpc : Input := ⟨0.0817907, .computed, "puzzles.py: 1e11 halo, c = 14, r = 2 kpc"⟩

/-- Gas minus stars, ΔG/G = β² F (1 − Q*), at the Cassini cap β = 0.464. -/
def gasStar (β F : ℝ) : ℝ := β ^ 2 * F * (1 - Q_star_w.value)

/-- 1e9 M☉ dwarf: gas feels 34–35% more gravity than stars. -/
theorem dwarf_1e9 : 0.34 < gasStar 0.464 F_1e9_2kpc.value ∧ gasStar 0.464 F_1e9_2kpc.value < 0.35 := by
  unfold gasStar F_1e9_2kpc Q_star_w; norm_num

/-- 1e10 M☉ dwarf: 17–18%. -/
theorem dwarf_1e10 : 0.17 < gasStar 0.464 F_1e10_2kpc.value ∧ gasStar 0.464 F_1e10_2kpc.value < 0.18 := by
  unfold gasStar F_1e10_2kpc Q_star_w; norm_num

/-- 1e11 M☉ galaxy: under 2% — the signal is a dwarf phenomenon. -/
theorem galaxy_1e11 : gasStar 0.464 F_1e11_2kpc.value < 0.02 := by
  unfold gasStar F_1e11_2kpc Q_star_w; norm_num

/-- Rotation speed ratio √(1 + ΔG/G): gas 15–16% faster in 1e9, 8–9% in 1e10. -/
theorem dwarf_speed_ratios :
    1.15 ^ 2 < 1 + gasStar 0.464 F_1e9_2kpc.value ∧ 1 + gasStar 0.464 F_1e9_2kpc.value < 1.16 ^ 2 ∧
    1.08 ^ 2 < 1 + gasStar 0.464 F_1e10_2kpc.value ∧ 1 + gasStar 0.464 F_1e10_2kpc.value < 1.09 ^ 2 := by
  unfold gasStar F_1e9_2kpc F_1e10_2kpc Q_star_w; norm_num

/-- If a dwarf gas–star test found ΔG/G ≤ 0.1 in 1e10 M☉ halos, β < 0.347 and the
    Milky Way outer-halo gas signal falls below 3.5%. -/
theorem dwarf_cap_1e10 (β : ℝ) (hb : 0 ≤ β) (h : gasStar β F_1e10_2kpc.value ≤ 0.1) :
    β < 0.347 ∧ tracerExcess β F150_w.value 1 < 0.035 := by
  unfold gasStar F_1e10_2kpc Q_star_w at h
  have hb' : β < 0.347 := by nlinarith
  refine ⟨hb', ?_⟩
  have : β ^ 2 < 0.347 ^ 2 := by nlinarith
  unfold tracerExcess F150_w; nlinarith

/-- Same test in 1e9 M☉ halos: β < 0.25 and the outer-halo signal below 1.9%. -/
theorem dwarf_cap_1e9 (β : ℝ) (hb : 0 ≤ β) (h : gasStar β F_1e9_2kpc.value ≤ 0.1) :
    β < 0.25 ∧ tracerExcess β F150_w.value 1 < 0.019 := by
  unfold gasStar F_1e9_2kpc Q_star_w at h
  have hb' : β < 0.25 := by nlinarith
  refine ⟨hb', ?_⟩
  have : β ^ 2 < 0.25 ^ 2 := by nlinarith
  unfold tracerExcess F150_w; nlinarith

end
end JVGPhysicsProver.Theories.Puzzles
