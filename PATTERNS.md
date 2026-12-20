# Lean 4 Structural Pattern Tracker

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

**Purpose:** this file tracks the structural patterns that show up in the formalization, so that a break in any of them gets noticed.
- These are **not discoveries**. They are features of how the theory is built, which the formalization makes explicit.
- If one stops holding, that is informative: the theory or the formalization has changed in a way worth understanding.
- A break is not necessarily bad.

**Checked automatically:** `python3 scripts/check_patterns.py audit-output.txt` checks every pattern on each CI run.
- It prints HOLDING or CHANGED per pattern.
- It fails the run when any pattern changes, so the break is seen and logged here.
- Patterns 6, 7 and 9 are Lean theorems in `JVGPhysicsProver/Theories/Patterns.lean`, so a change that breaks them also breaks the build.

**Origin:** the tracker was first written on Nov 22, 2026, against the 204-theorem scanner library (`JVGPhysicsProver-scanner`). It was moved here and updated to this library on Nov 24, 2026.

**Status (Nov 24, 2026):** 365 theorems, build green, standard axioms only, 11/11 HOLDING.

---

## Pattern 1: One lemma carries most of the bounds
- **What:** `coupling_bound` (Core/Lemmas.lean) states: if a coupling enters an observable as β²·S ≤ B, then β ≤ √(B/S).
  - It produces the MaNGA β bound (`beta_from_gas_star_cap`, ScreenedScalar.lean).
  - It produces the NA64 missing-energy limit (`missing_energy_limit`, VectorPortal.lean).
  - It produces the dwarf bound (`beta_bound_dwarf`, Benchmark6FM.lean).
- **Status:** HOLDING.
- **Note (Nov 24):** the newer dwarf-null caps (`dwarf_cap_1e9`, `dwarf_cap_1e10`, `open_dwarf_cap_{4,3,2}`) are proved directly with `nlinarith`, not through `coupling_bound`. That is the "new proof route" this pattern watches for. The mathematics is the same (β²·S ≤ B), so the pattern holds in substance.
- **Watch for:** a bound of a genuinely different form, or `coupling_bound` being refactored away.

## Pattern 2: The gates separate, so the viable region factorizes
- **What:** the scalar effects and the vector effects depend on separate parameters.
  - Scalar effects (MaNGA, Cassini, dwarfs, outer halo, the boost) depend on (β, M, ρ_c) only.
  - SN 1987A, CEνNS and the tilt depend on (g_B, m_B).
  - Freeze-in depends on (g_B, m_B, M_N). The lifetime depends on M_N.
- The viable region is therefore a Cartesian product of the scalar window and the vector window. The only bridge between the two sectors is the RHN.
- **Status:** HOLDING. No theorem uses both a β-sector and a vector-sector quantity.
- **Note (Nov 24):** since the Cassini fix the scalar window is three-dimensional: β ≤ 0.465 at M = 5×10⁻⁴ M_Pl, ρ_c = 300. It used to be the single number β ≤ 0.271.
- **Watch for:** a gate that couples β to the vector sector, which would force joint scans.

## Pattern 3: One threshold does double duty at M_N = m_B/2 = 50 MeV
- **What:** the NN decay channel closes at M_N = m_B/2 (`psNN_zero`, `widthNN_zero`). Br_inv runs from 0.75 to 0.60.
  - The freeze-in resonance switches on below the same line: R_max is 0.0159 at 50 MeV and 0.296 at 49 MeV.
  - The source flags the 49 MeV value as "magnitudes unreliable".
- This is expected, not a coincidence: both observables come from the same B ↔ NN vertex.
- **Status:** HOLDING.
- **Watch for:** the two observables no longer sharing the line. If m_B moves, the line moves with it; that is not a break.

## Pattern 4: Hard switches, not gradual turn-ons
- **What:** the theory switches exactly, not smoothly, in several places.
  - The scalar force is exactly zero before symmetry breaking (`off_above_zSSB`; in the scanner library, `facSSB_eq_zero`, `betaOfA_zero` and `massOfA_zero`).
  - The NN phase space is exactly 0 above threshold (`psNN_zero`).
  - ΔN_eff from RHNs is a step function, 0 or 3 (`dNeff_RHN`).
- **Related shape:** the halo boost is 1 at z = 10, about 1.014 at z = 5, and below 1 at z = 0 (0.9726, `boost_below_one_z0`).
- **Status:** HOLDING.
- **Caution:** the boost numbers were computed at β = 0.27 and 0.42, the pre-Cassini benchmark, and have not been rerun at the current one. Do not quote them as current.
- **Watch for:** a switch becoming gradual, or the z = 0 boost rising back above 1.

## Pattern 5: The anomaly cancellation is doubly determined
- **What:** the linear and cubic B−L conditions each force the RHN charge x = 1 on their own.
  - `anomaly_free_iff`: the linear condition reduces to x − 1 = 0.
  - `anomCubic_forces_one`: the cubic condition alone gives x = 1 over the reals.
- This is the textbook reason a right-handed neutrino is needed. It confirms consistency; it is not new physics.
- **Status:** HOLDING.
- **Watch for:** a change to the charge assignment, or a new anomaly condition that disagrees.

## Pattern 6: One coupling fits every CEνNS target
- **What:** the ratio of the shifts in two targets is exactly the ratio of their nuclear factors (N+Z)/(N−(1−4s²_W)Z). The coupling, the mediator mass and the momentum transfer all cancel (`cevns_target_ratio`).
  - Because 1 − 4s²_W ≈ 0.075, the factor is ≈ A/N for every target: Cs 1.801, I 1.814, Xe 1.796, Ge 1.869, Ar 1.937, Si 2.163.
  - The amplitude scales as g_B² (`shift_scales_g2`), while the tilt cancels g_B. So the amplitude measures g_B and the tilt measures m_B.
- **Sharp test:** argon's shift is 7.5–7.7% above cesium's (`argon_over_cesium`).
- **Status:** HOLDING.
- **Watch for:** a target whose shift departs from its nuclear-factor ratio, or the tilt gaining g_B dependence.

## Pattern 7: Freeze-in is the tighter vector gate
- **What:** this is the benchmark point, m_B = 100 MeV and M_N = 50 MeV.
  - With the exact g_B⁴ law, ΔN_eff < 0.17 needs g_B < 4.53×10⁻⁵ (proved: < 4.6×10⁻⁵).
  - NA64's limit is 7.54×10⁻⁵ (`freezeIn_tighter_than_na64`).
  - The benchmark g_B = 3.3×10⁻⁵ passes both (`benchmark_passes_both`), with margins of 1.37× and 2.28×.
- **Status:** HOLDING.
- **Watch for:** the ceilings crossing, so that NA64 becomes the binding gate.

## Pattern 8: The frontier is definitions plus conditional lemmas
- **What:** the 6FM scaffold's theorems all have the form "given these definitions, X follows", with RED assumptions passed as explicit arguments.
  - The three-way gate (transmit / bounce / unaffected) exists because a literal two-way gate would have trapped starlight.
  - The kick scaling |B−L| × 100 MeV is constant for real particles, since every Standard Model transmitter has |B−L| = 1.
- **Status:** HOLDING.
- **Dead lemma:** `excluded_of_fail` (Core/Constraints.lean) is defined and never used.
- **Watch for:** an assumption smuggled in as a result, a real particle with |B−L| ≠ 1, or `excluded_of_fail` being used or removed.

## Pattern 9: Ratios between scalar observables are β-free (new, Nov 24)
- **What:** every scalar observable is β² times a function of (M, ρ_c) and the environment, so the ratio of any two scalar observables does not depend on β.
  - `halo_gamma_link`: the outer-halo excess at 150 kpc is 2,700–2,720 × the Cassini shift |γ − 1|.
  - `dwarf_halo_link`: the isolated-dwarf gas–star offset (1e9 M☉, 2 kpc) is 5.5–5.6 × the outer-halo excess.
  - `gas_star_ratio_beta_free`: the gas/star ratio is 1/Q.
- **Why it matters:** the theory is rigid. One measured scalar effect fixes all the others at a given (M, ρ_c), and two measurements that disagree with the predicted ratio exclude that point. It is the physical side of Pattern 1.
- **Status:** HOLDING.
- **Watch for:** a scalar observable that is not proportional to β², for example a nonlinear back-reaction term. That would break the fixed ratios.

## Pattern 10: Lighter dwarfs always show more, up to a ceiling of 2β² (new, Nov 24)
- **What:** `solvers/dwarf_sweep.py` solved 3,432 isolated halos. The sweep covered:
  - halo masses 10⁸–10^11.5 M☉, read at 2 kpc;
  - all 143 (M, ρ_c) grid points;
  - concentration × {0.7, 1, 1.3}.
- **Results:**
  - The unit-coupling force F falls with halo mass at every point, with 0 violations.
  - F never exceeds 2 (max 1.993), so no dwarf's gas–star offset can exceed 2β²(1 − Q*). The smallest dwarfs approach that ceiling, so they measure β almost directly.
  - The knee, where F = 1, sits at a halo mass ∝ M^2.75 (rms 0.02 dex over 12 points; 10^9.9 M☉ at the benchmark).
  - The exponent is close to the naive 3, which follows from screening at a fixed potential Φ ∝ M².
- **Status:** HOLDING (checked against `solvers/dwarf_sweep_output.csv`). The sweep was run on the peer machine.
- **Watch for:** a heavier dwarf showing more offset than a lighter one, or F > 2.

## Pattern 11: Forward predictions (proved in `Theories/Patterns.lean`)
These are the patterns run forward. Each is a consequence of the model, not evidence for it; observation decides.

- **F1. Dwarf-to-dwarf ratio:** measuring it gives the coupling scale M (`dwarf_ratio_beta_free`). The offset ratio between a 10⁹ and a 10¹⁰ M☉ isolated dwarf contains no β and no Q*:

  | M (×10⁻⁴ M_Pl) | 2.0 | 2.9 | 4.3 | 5.2 | 7.7 | 11 | 20 |
  |---|---|---|---|---|---|---|---|
  | ratio (all ρ_c) | 7–22 | 3–6 | 1.9–2.6 | 1.6–2.0 | 1.3–1.4 | ~1.17 | ~1.05 |

  - Halo-concentration scatter (×0.7–1.3) moves the ratio by about ±10% at the benchmark, 1.92–1.93 (`dwarf_ratio_benchmark`).
  - The ratio is always > 1 (Pattern 10).
- **F2. Inverse chain:** the dwarf ratio gives M, and the offset of the smallest dwarfs gives β. Pattern 9 then fixes the outer-halo signal, |γ − 1| and BepiColombo's γ with nothing left to adjust.
- **F3. A lab–cosmology link with no free coupling** (`neff_cevns_link`): CEνNS ∝ g² and freeze-in ΔN_eff ∝ g⁴, so ΔN_eff ≈ 33 δ_Cs² at (m_B, M_N) = (100, 50) MeV.
  - ΔN_eff < 0.17 means a cesium CEνNS excess below 7.2% for every g (`cesium_excess_ceiling`).
  - A measured excess of 3.8% predicts ΔN_eff ≈ 0.048.
  - **Lab check (Nov 24, 2026): CONSISTENT, not yet decisive.**
    - COHERENT CsI (arXiv:2110.07730): measured 165 (+30/−25) against the Standard Model's 189 ± 6 (×10⁻⁴⁰ cm²), a ratio of 0.87 (+0.16/−0.14).
    - Every coupling that freeze-in allows passes CsI (`csi_allows_every_freezeIn_coupling`): the 7.2% ceiling is below the data's one-sided 95% upper edge of +13%.
    - The benchmark (+3.8%) is 1.04σ above the data, and the Standard Model 0.80σ (`csi_benchmark_vs_sm`). The data cannot tell them apart.
    - Germanium, by Pattern 6: the ceiling is 7.6% (`ge_excess_ceiling`). COHERENT Ge 2026 (PRL 137, 171801; 0.98 ± 0.14) allows every freeze-in coupling as well (`ge_allows_every_freezeIn_coupling`).
    - **Meaning:** at m_B = 100 MeV the cosmology bound is already about 2× tighter than the lab. A future percent-level CsI or Ge result decides it:
      - an excess above 7.2% (Cs) or 7.6% (Ge) at this mass breaks the freeze-in link (or the ΔN_eff bound);
      - an excess near 3.8% with ΔN_eff ≈ 0.05 seen by CMB-S4 confirms both together.
    - **Caveats:** the theory is evaluated at fixed q = 50 MeV, while the data are flux-averaged. The ceiling assumes M_N = 50 MeV and R_max ∝ g⁴ from the scan point.
    - **Reactor check (Nov 25, 2026, information only):** CONUS+ (arXiv:2610.37318, Ge at q ≈ 10 MeV) measures 1565 ± 155 events against the SM's 1701 ± 198, a ratio of 0.92 ± 0.15 (errors in quadrature). The benchmark shift there is +5.0% (cevnsShift at q = 10 MeV), 0.88σ from the data; the SM is 0.54σ. The one-sided 95% ceiling is +16%, so CONUS+ does not yet test the island.
- **F4. Gas pulled toward the host (an estimate).** In a host's scalar gradient the unscreened gas of a satellite is pulled toward the host relative to its stars, by x ≈ β²(1 − Q*)F_host(d)a_N(d)/ω².
  - The numbers are from the Milky Way's 1D profile, a test-particle estimate with no 3D solve.
  - For a dwarf with v_c(1 kpc) = 15 / 25 / 40 km/s:

    | d (kpc) | 50 | 75 | 100 | 150 | 200 | 300 |
    |---|---|---|---|---|---|---|
    | offset (pc), v_c 15 / 25 / 40 | 51 / 18 / 7 | 66 / 24 / 9 | 65 / 24 / 9 | 43 / 15 / 6 | 22 / 8 / 3 | 6 / 2 / 1 |

  - The offset peaks near the 74 kpc range and dies beyond about 300 kpc. Seen from Earth it is 0.5–3′, which HI maps can resolve.
  - **Discriminant:** the offset points **toward the host**. Ram pressure displaces gas against the orbital motion, and tides stretch the gas symmetrically.
  - **Prior art:** Jain & VanderPlas 2011 and Vikram+2013 (centroid offsets in ALFALFA dwarfs).
  - **Data status:** gas-rich dwarfs at 50–300 kpc from the Milky Way or M31 are few and disturbed: the LMC and SMC (51, 60 kpc, interacting), IC 10 (247 kpc from M31) and LGS3. Beyond the Local Group the offset falls under the HI beam (30 pc at 3.6 Mpc is 1.7″). The same scarcity limits Amendment 3 (the turn-on with distance).
- **First confrontation with data: WLM.** WLM is an isolated dwarf at 985 kpc with an NFW halo of 8.9×10⁹ M☉.
  - The benchmark predicts that its gas-derived mass exceeds its star-derived mass by > 17% (`wlm_predicted_gas_heavier`).
  - Leaman et al. 2012 (arXiv:1202.4474, Sec. V.1) find the opposite sign: the HI mass is 0.70× and 0.82× the asymmetric-drift-corrected stellar mass at 1.66 and 2.87 kpc (`wlm_observed_gas_lighter`).
  - No HI errors are quoted, and the asymmetric-drift correction and the gas asymmetry (ram pressure) are systematics of tens of percent. So this is not an exclusion, but it is the first datum to model properly.
  - **Status:** OPEN. Anisotropy check (Nov 25): `solvers/wlm_systematics.py`, see test 1.

## Pre-registered test: gas versus stars in isolated dwarfs (written Nov 24, 2026, before compiling any sample)
These rules are fixed before the sample is assembled and must not change after the data are looked at.
- **Disclosure:** WLM had already been seen (Pattern 11); it is included under the same rules as every other galaxy.

**Sample (test group):**
- Galaxies with both a gas rotation curve (HI or Hα) and resolved stellar line-of-sight kinematics (individual stars or integrated absorption lines), published before Nov 24, 2026.
- **Isolated** means more than 300 kpc (4 × the 74 kpc range) from the Milky Way, M31 and any galaxy with a halo above 10¹¹ M☉.
- Halo mass 10⁸–10^10.5 M☉: the authors' value, otherwise from the stellar mass by abundance matching (Moster et al. 2013).

**Controls:**
- Satellites within 100 kpc of the Milky Way or M31. Amendment 1 tightens this to 50 kpc.
- Galaxies with halos above 10^11.5 M☉.
- The same data requirements apply.

**Observable:** the fractional difference of circular velocity squared at a common radius r, D = (v_c,gas² − v_c,star²) / v_c,star² (equivalently M_gas/M_star − 1).
- Primary analysis: only galaxies where both the gas (pressure support) and the stars (asymmetric drift) were corrected by the authors.
- Secondary analysis: all galaxies, with the standard correction v_c² = v_rot² + σ²(2r/R_d − 1) applied where the authors did not apply one.
- If a galaxy has no quoted error on D, a 20% systematic error is used.

**Prediction:** D_pred = β²F(r; M_halo)(1 − Q*), at the benchmark (β = 0.464, M = 5×10⁻⁴ M_Pl, ρ_c = 300), read from the radial profiles of `solvers/dwarf_profiles.py`.

**Statistic:** the inverse-variance weighted mean of D for the test group (D̄_iso) and for the controls (D̄_ctl), and their difference Δ = D̄_iso − D̄_ctl.
The controls carry the ordinary effects (feedback, ram pressure, non-circular motion), which the difference removes.

**Decision rules:**
- **Supports the screened force:** Δ > 0 at ≥ 2σ, and the lighter half of the test group shows the larger D, as Pattern 10 requires.
- **Excludes the benchmark:** Δ is below the benchmark prediction by ≥ 2σ. The data then set the β cap β² < Δ_upper / ⟨F(1 − Q*)⟩.
- **Inconclusive:** anything else, including any sample with fewer than 5 test galaxies.

### Amendment 1 (Nov 24, 2026, before any control data was compiled)
- The control cutoff is tightened from 100 kpc to **50 kpc**.
- **Reason (from the model, not from data):** `solvers/dwarf_profiles.py` gives F(2 kpc) for a 10^9.5 M☉ satellite as 0.02, 0.08, 0.23, 0.46 and 0.92 at 30, 50, 75, 100 and 150 kpc, against 1.34 isolated.
  - At 100 kpc a satellite still feels about a third of the isolated force, so it is not a clean control.
  - The 300 kpc isolation cutoff is confirmed: F(300 kpc) = 1.28, or 96% of isolated.

### Amendment 2 (Nov 24, 2026, after Result v0, before any further galaxy is compiled)
- **Rule:** a galaxy is **flagged** if the literature reports an active central black hole:
  - a nuclear X-ray point source above 10³⁸ erg/s,
  - a compact radio nucleus, or
  - AGN-like optical line ratios at the centre.
- Flagged galaxies are **left out of the primary analysis** and kept in the secondary one, so the effect of dropping them is visible.
- **Reason:** an unseen black hole's gravity pulls gas and stars equally, so it cannot create D. Its sphere of influence is also only a few pc (about 4 pc for 10⁵ M☉ at σ = 10 km/s), far inside the 1–3 kpc radii used here. An *eating* black hole is different: its outflows can stir the gas without touching the stars, the same problem as supernova feedback.
- **Effect on Result v0:** none. It changes no score.
  - WLM: no central AGN reported. Its Chandra/XMM field has 38 sources, none identified as a nucleus.
  - IC 1613: no central source. The brightest X-ray source is the supernova remnant S8, and a compact-object limit of about 4×10³⁵ erg/s is published (Schlegel+2019, arXiv:1907.09506).
  - ESO 488-G049: checked Nov 24 with `scripts/galaxy_env_check.py` (SIMBAD was down; NED and HEASARC used). **Not flagged.**
    - Distance about 25.6 Mpc (NED, cz = 1794 km/s, Hubble flow at H₀ = 70).
    - Radio: no NVSS source within 60″. The nearest is 5.2′ away. Limit about 2.5 mJy, so L(1.4 GHz) < 2×10²⁰ W/Hz.
    - X-ray: no eRASS1 or ROSAT source within 60″. The nearest is 7.3′ away. The eRASS1 depth (about 5×10⁻¹⁴ erg/s/cm²) gives L_X < about 4×10³⁹ erg/s. That rules out a luminous AGN, but not a weak one below the 10³⁸ threshold. There is no XMM or Chandra pointing.
    - Optical line ratios: not checked.
    - Catalog check verified on a known radio galaxy (Fornax A, detected at 0.1′).
- **Disclosure:** this amendment was written after the three Result v0 galaxies were seen. It cannot move them, but that is why it is recorded as an amendment and not as part of the original rules.

### Result v0 (Nov 24, 2026)
Predictions are at the benchmark, from `dwarf_profiles_isolated.csv`. D is the gas-minus-star difference in v_c², as a fraction of the stellar value.

| Galaxy | Isolated? | log M_halo | r (kpc) | D observed | D predicted | Source |
|---|---|---|---|---|---|---|
| WLM | yes (985 kpc) | 9.95 (authors' NFW) | 1.66 / 2.87 | −0.30 / −0.18 (±0.20 assigned, no errors quoted) | +0.18 / +0.20 | Leaman+2012 Sec. V.1 |
| IC 1613 | yes (759 kpc from us, ~520 kpc from M31) | ~9.5 (not given; from M_dyn) | 2.0 | ≈ 0 ("excellent agreement"; numbers only in Fig. 8; stellar v_c 15 ± 2 km/s gives ±0.27) | +0.28 | Taibi+2024 Sec. 4.2, 6.2 |
| ESO 488-G049 | yes: no neighbour above its own brightness within 370 kpc projected (NED, Nov 24) | ~10.5 (from v ≈ 55 km/s; method not pre-registered) | — | +0.03 ± 0.37 | +0.08 | Vikram+2018 Table 4 |

- ESO 488-G049 isolation (NED near-position search, 50′ ≈ 370 kpc, 600–3000 km/s): the only neighbour is ESO 488-G053, at 11.7′ (≈ 87 kpc projected) and 1.1 mag fainter, so it is not a 10¹¹ M☉ halo. This is a projected check, with a Hubble-flow distance.
- The other five Vikram+2018 galaxies have v_c of 83–272 km/s, which puts their halos at 10^11 M☉ and above. They fall outside the test group.

**Verdict under the rules: INCONCLUSIVE.** Only 3 test galaxies have a usable D (the rules need 5), and there are no controls yet.

**For information only (not a verdict):**
- The inverse-variance mean of the three is D̄ = −0.14 ± 0.16, about 2σ below the benchmark's ≈ +0.19.
- That leans against the benchmark but does not decide it.
- If it held with more data, a null at this level would cap β at roughly 0.4, which would not by itself exclude the model.

**WLM systematics check (Nov 25, 2026, information only, changes no score):** `solvers/wlm_systematics.py`.
- WLM's D comes from Leaman+2012's stellar v_c, which is mostly asymmetric-drift correction: the drift term is 74–92% of v_c². Their correction assumes σ_φ²/σ_R² = 0.5 (a choice they say was made because it gives flat rotation curves in large galaxies). The HI curve they compare with is not drift-corrected.
- Re-reading the same data with σ_φ²/σ_R² = 0.5–1 (isotropic is plausible for WLM's thick stellar body) and v_φ = 10–17 km/s gives:
  - 1.66 kpc: D from −0.50 to −0.06 (published −0.30; predicted +0.18). Still below the prediction under every reading.
  - 2.87 kpc: D from −0.31 to +0.30 (published −0.18; predicted +0.20). Covers the prediction.
  - Drift-correcting the HI (V/σ ≈ 7) adds about +0.04 to both.
- The assigned ±0.20 understates WLM's error. Adding a 0.2–0.3 systematic in quadrature moves D̄ from −0.13 ± 0.15 to −0.10 ± 0.17: the lean against the benchmark goes from 2.1σ to 1.7σ. It weakens but does not remove the tension, because the inner WLM point and IC 1613 both sit low.
- Caveats on the gas side (2026 MeerKAT analysis, arXiv:2602.02652, A&A 2026): gas beyond about 1.5 kpc is disturbed by ram pressure, and the inner component (to about 1.7 kpc) shows bar-like non-circular motion. Both WLM radii are affected; the direction of the bias on D is not established.

**Next data to collect:**
- Digitize Taibi+2024 Fig. 8 (IC 1613).
- Pegasus DIG (Kirby+2014 stellar rotation, plus an HI curve).
- Further MUSE dwarfs.
- Controls within 50 kpc with both gas and stars measured. The LMC is a screened (10¹¹ M☉) control; most dSphs have no gas.

### Amendment 3 (Nov 24, 2026, before compiling any galaxy at 50–300 kpc): turn-on with host distance
- **Secondary statistic:** galaxies 50–300 kpc from the Milky Way or M31, which are neither test nor control, are scored against the satellite curve of `dwarf_profiles_satellite.csv`.
  - Prediction: D(d) = β²F(2 kpc; M_halo, d)(1 − Q*).
  - Statistic: the weighted slope of D_obs against F_pred(d)(1 − Q*). The benchmark predicts a slope of β² = 0.215; ordinary gravity predicts 0.
- **Ram-pressure guard:** stripping by the host also depends on distance and acts on gas only. So only radii inside half the HI extent (r ≤ 0.5 R_HI) are used, and a galaxy whose HI is visibly truncated or tailed in the source paper is dropped.
- At least 4 galaxies are needed, otherwise the result is inconclusive.

---

### Amendment 4 (Dec 2, 2026, before any new galaxy's gas or stellar velocities are read): expanding the sample
Written after outside reviews pointed out that Result v0 has 3 test galaxies (the rules need 5) and no controls.
Candidate sources, found by literature search on Dec 2: Adams et al. 2014 (ApJ 789, 63; arXiv:1405.4854): seven
late-type dwarfs with stellar and gas kinematics from the same integral-field data (NGC 959, UGC 2259, NGC 2552,
NGC 2976, NGC 5204, NGC 5949, UGC 11707); MaNGA dwarfs later.
- **Disclosure:** the Adams+2014 abstract was seen during the search. It reports that gas kinematics tend to give
  shallower dark-matter profiles than stellar kinematics. No per-galaxy velocity or D value has been seen.
- **Vetting comes first, from properties only:** distance, environment (NED neighbours, the rule's 300 kpc and
  10^11 M_sun criteria), halo mass (authors' value, otherwise Moster+2013 abundance matching from the stellar mass),
  AGN flags (Amendment 2), and whether the authors corrected the gas for pressure support and the stars for
  asymmetric drift. Each galaxy is then classed test / control / out under the original rules, **before** any
  gas or stellar velocity is read.
- **Controls by the original rules** are MW/M31 satellites within 50 kpc, or halos above 10^11.5 M_sun. Galaxies with
  halos between 10^10.5 and 10^11.5 are neither test nor control and are left out.
- **Scoring rule (fixed now):** D = (v_c,gas^2 - v_c,star^2)/v_c,star^2 from the authors' corrected circular
  velocities, at the common radius nearest the stellar effective radius and at the outermost common radius (as
  for WLM). Errors from the authors' quoted errors, propagated; 20% where none is quoted. Where the authors give
  only mass-model fits, not velocities, the galaxy is scored from their tabulated velocities if they exist and
  is otherwise listed as "no usable D".
- **WLM gas side (rule check, Dec 2):** Leaman+2012's HI curve is not corrected for pressure support, so under the
  original rules WLM belongs to the secondary analysis with the standard correction. The primary analysis
  is then the galaxies where the authors corrected both sides.
- The verdict rules are unchanged: at least 5 test galaxies, the difference Delta = D_iso - D_ctl, 2 sigma.

### Amendment 4 vetting result (Dec 2, 2026): Adams+2014 adds no test galaxy and no control
- Properties read (arXiv:1405.4854 Table 1): distances 3.25-15.0 Mpc (EDD), log L = 8.36-9.41 (R band), gas = ionized
  (H-beta, [O III]) from the same IFU data, stars = Jeans anisotropic models (JAM).
- **Leak, disclosed:** the reader also reported the paper's fitted log M200, separately from gas and stars
  (e.g. NGC 959: 11.06 gas / 11.64 stars). These are kinematic results and partly reveal the gas-star comparison.
  So classification does NOT use them. It uses the rule's fallback, abundance matching (Moster+2013) from the
  luminosity, which is independent of the kinematics.
- Moster+2013 with M/L = 0.5, 1 and 2: log M_halo = 10.59-11.33 for all seven (the smallest, UGC 2259 and NGC 5204,
  are 10.59-10.85). All are above the 10^10.5 test ceiling and below the 10^11.5 control floor, so **all seven are
  out** under the original rules. NGC 2976 is also an M81-group member.
- Consequence: the test still has 3 galaxies. The next candidates must be genuinely low-mass (M_* below about 10^8 M_sun)
  dwarfs with resolved stellar kinematics.

### Amendment 4 vetting, Local Group (Dec 2, 2026; properties only, velocities not read)
- Source: McConnachie (2012) catalogue, Jan 2021 version (`scripts/lg_candidates.py`, which prints yes/no flags
  for kinematic data and no values). It lists 30 galaxies that are isolated (>300 kpc from the MW and M31) and
  have HI.
- **Data requirement (gas rotation AND resolved stellar kinematics):** met only by IC 1613, WLM (already in),
  Pegasus (excluded on Nov 27: disequilibrium), **Sextans B** (stars: dispersion and rotation; gas: rotation)
  and **NGC 6822** (stars: dispersion; gas: rotation). Leo A, UGC 4879 (VV 124), Aquarius, Phoenix and Leo T
  have no gas rotation curve, and Sextans A, Leo P and NGC 3109 have no stellar kinematics. All of these are out.
- Halo mass by the rule's fallback (Moster+2013, M/L_V = 1): Sextans B log M_* = 7.76, so about 10^10.45 (inside the
  test range). NGC 6822 log M_* = 8.29, so about 10^10.6 by abundance matching. The rule prefers the authors'
  value, still to be found.
- Known disturbance, recorded before scoring: Sextans B has a ram-pressure-shaped outer HI envelope (Namumba+2026,
  arXiv:2606.23674), the same situation as WLM. NGC 6822 has stars kinematically distinct from the HI disk
  (polar-ring or spheroid readings). A Jeans estimate from the stars is still valid if the stars are in
  equilibrium, so it is not excluded on that ground.
- NGC 6822 has no author-corrected stellar circular velocity (dispersion only), so it falls in the secondary
  analysis with the rule's standard correction.
- **Controls are still missing.** Under the original rules, candidates are the LMC (about 50 kpc, a satellite with
  gas and stellar kinematics) and galaxies with halos above 10^11.5 that have gas and stellar kinematics
  (Vikram+2018's massive galaxies, MaNGA).

### Amendment 4 vetting, completion (Dec 2, 2026; properties only, velocities still not read)
- **Sextans B: out.** The catalogue's stellar-kinematics entry cites only gas sources (Hoffman+1996 HI, Epinat+2008
  GHASP H-alpha), and no red-giant or absorption-line study was found. It fails the data requirement.
- **UGCA 320 (6.0 Mpc; Alabi+2025, arXiv:2509.20359): weak.** Stars and ionized gas from MUSE/SALT full-spectrum
  fitting, but: an isolated pair with UGCA 319 at 33 kpc and a stated recent tidal interaction; the stellar disc
  possibly lies in a different plane from the gas; inclination 83 deg; stellar kinematics only to about 0.6 kpc;
  no circular velocities derived; log M_* = 7.91, so a halo near 10^10.5 (borderline). A galaxy the authors call
  tidally disturbed would add exactly the ordinary-physics D that the controls exist to remove.
- **NGC 6822: borderline mass.** Abundance matching gives about 10^10.6 (just above the ceiling); the rule prefers the
  authors' value, which comes from its HI rotation-curve fits (Weldrake+2003). Stars: dispersion only (Kirby+2014),
  so it can only enter the secondary analysis.
- **Controls:** the LMC (about 50 kpc, gas and stellar rotation both measured) is the one clean candidate under
  the original rules. Massive (>10^11.5) galaxies with both tracers exist in Vikram+2018 and MaNGA, but none is
  vetted yet.
- **Conclusion of the literature census:** published data cannot give five clean, isolated, test-range dwarfs
  with both gas and resolved stellar kinematics. The best case is WLM, IC 1613, ESO 488-G049, plus NGC 6822
  (borderline mass, secondary only), with UGCA 320 (disturbed) as the fifth. Under the pre-registered rules the
  test stays INCONCLUSIVE on existing data. The decisive measurement is new observations: resolved stellar
  kinematics in isolated gas-rich dwarfs that already have HI rotation curves (Sextans A, Sextans B, Leo P,
  NGC 3109 and LITTLE THINGS dwarfs), plus satellite controls.

### Literature check, Dec 18, 2026 (user: "look for any new data on dwarf galaxies"; properties only, velocities not read)
- **Disclosure before vetting:** a web-search snippet of the DIVE II abstract showed one summary kinematic
  ratio (stellar vs gas rotation support for one void dwarf). No per-galaxy velocity or D value was read.
  The vetting below was done from a properties-only read (velocity columns deliberately left out).
- **DIVE II** (Barba et al., arXiv:2612.13545v1, Dec 8, 2026; KCWI, 17 void + 12 field dwarfs, log M* 5.9-9.2,
  z 0.0008-0.033): stars from absorption lines, gas from ionized emission (H-beta). Under the rules:
  (1) published after the Nov 24, 2026 cutoff of the original sample rule, so it can enter only through a new
  amendment, which is the user's decision; (2) the authors correct neither the gas for pressure support nor the
  stars for asymmetric drift, and they publish global per-galaxy summaries and maps, not radial rotation curves,
  so the scoring rule (corrected v_c of both at a common radius) gives "no usable D" from the paper as published;
  (3) no halo masses, no distances in Mpc (redshifts only); half the void sample has a companion within 9-780 kpc
  projected, so the 300 kpc / 10^11 isolation test would need a NED check per galaxy. Verdict: no test galaxy
  and no control from the published paper. The same data could become usable if the authors released
  per-radius stellar and gas velocity and dispersion profiles.
- **Unified HI rotation-curve database** (Flynn, arXiv:2605.22163v2, Zenodo 10.5281/zenodo.23503221, 122 dwarfs):
  HI only, no stellar kinematics. Fails the data requirement; useful only as the gas side if stellar data appear.
- **WLM, MeerKAT 2026** (A&A 707, A309 = arXiv:2602.02652): already recorded above (ram pressure beyond ~1.5 kpc).
- **Methodological caveat, new:** arXiv:2512.11033 (MNRAS) argues equilibrium-based gas circular velocities in
  dwarfs carry errors of 10 % or more from gas disequilibrium. This is the size of the D signal itself; it
  supports the rule's use of controls (Delta = D_iso - D_ctl) and the 20 % default error.
- **Status unchanged:** the test stays INCONCLUSIVE (n = 3 < 5, no clean control besides the LMC).

## Pre-registered test 2: Cepheid versus TRGB distances (written Nov 24, 2026, before compiling any galaxy)
These rules are fixed before the sample is assembled.
- **Disclosure:** the aggregate result of Jain, Vikram & Sakstein 2013 (arXiv:1204.6044, Table 3: unscreened Δd/d = +0.003 ± 0.017, N = 13) was read before writing this. Their screening map is not this model's, so their galaxy split is not reused.

**Physics:**
- In an unscreened host, a Cepheid's envelope feels ΔG/G = 2β²ψ_host²Q_C, and its distance comes out short by Δd/d = −0.3 ΔG/G (Jain+2013, Eq. 14).
- TRGB stars have screened cores (Q ≈ 0.003 at the benchmark), so their distance is taken as unaffected.

**Prediction** (`solvers/cepheid_trgb.py`):
- Δd/d = β²P(M, M_halo), with P = −0.3 · 2ψ²(1 kpc) · Q_C.
- Q_C is for a 6 M☉, 50 R☉ Cepheid, bracketed by n = 3 and n = 4 polytropes. The prediction is the mean of the two, and their half-difference is a theory error added in quadrature.

**Data:** NED-D (NED's redshift-independent distances) as of Nov 24, 2026.
- Per galaxy and method (Cepheid, TRGB): the median distance modulus μ of all entries.
- Error: half the 16–84 percentile spread of the entries, with a floor of 0.05 mag; with one entry, its quoted error with the same floor.
- Δd/d = 10^((μ_Ceph − μ_TRGB)/5) − 1.
- Galaxies with a TRGB distance above 10 Mpc are dropped, as in Jain+2013.

**Groups** (absolute magnitude M_B from NED's B magnitude and the TRGB distance, no extinction correction):
- **Test (unscreened):**
  - The galaxy is a dwarf, M_B fainter than −18.0.
  - It is isolated: more than 300 kpc from the Milky Way and M31; beyond the Local Group, no brighter galaxy within 300 kpc projected and ±300 km/s (NED near-position search, as `scripts/galaxy_env_check.py`).
  - Halo mass for the prediction: 10^9.5 for M_B > −15, 10^10 for −16.5 < M_B ≤ −15, 10^10.5 for −18 < M_B ≤ −16.5.
- **Control (screened):** M_B brighter than −20.0, or within 50 kpc of the Milky Way.
- **Neither:** everything else, reported but not scored.

**Statistic:** inverse-variance weighted means of Δd/d, with Δ = test − control. A systematic error per galaxy is added in quadrature, chosen so that the control group's reduced χ² is 1 (Jain+2013's method).

**Decision rules (at least 5 galaxies per group, otherwise inconclusive):**
- **Supports:** Δ < 0 at ≥ 2σ.
- **Excludes the benchmark:** Δ is above the benchmark prediction by ≥ 2σ.
- **Always reported:** the largest M at β = 0.464 whose prediction lies within 2σ of Δ (a cap on M from this test).
- Anything else is inconclusive.

### Test 2, Amendment 1 (Nov 24, 2026, after listing the candidates, before computing any Δd/d)
- **Source:** the downloadable NED-D master file is version 17.1.2 (Apr 2020); NED has no newer bulk file. It is used as is, with no per-object updates, so the sample cannot be picked by result.
- **Entries:** entries carrying a NED exclusion code (N, R, RN) are dropped. "Type II Cepheids" are not classical Cepheids and are not used.
- **Zero point:** where an entry gives its adopted LMC modulus, μ is shifted to the common LMC modulus 18.477 (Pietrzyński+2019) before taking medians.
- **Objects:** 49 objects have both methods. ω Cen is a Milky Way cluster and is dropped. ARP 244, NGC 4038 and NGC 4039 are one system (the Antennae) and are merged.
- **Magnitudes and neighbours:** B magnitudes come from NED's object table. Neighbours come from the NED near-position search. For Local Group objects, the distances to the Milky Way and to M31 (μ = 24.45) are computed from position and the TRGB distance.
- **Amendment 2 (Nov 24, 2026, before any Δd/d was computed):**
  - The NED near-position search times out at the cone sizes needed (300 kpc at 2–4 Mpc is 4–9°).
  - Neighbours instead come from RC3 at HEASARC (`solvers/rc3_nearby.txt`, all RC3 galaxies with cz < 2000 km/s).
  - The test is the same: a galaxy brighter than the target (RC3 B_T, else its photographic magnitude) within 300 kpc projected and ±300 km/s.

### Test 2, Result v1 (Nov 24, 2026)
Scored by `scripts/score_cepheid_trgb.py` (NED replies cached in `solvers/cepheid_trgb_ned_cache.json`).

**Prediction** (`cepheid_trgb_output.csv`):
- The benchmark Cepheid charge is Q_C = 0.11–0.17, against 0.03 for the Sun. TRGB cores have Q ≈ 0.003.
- For isolated dwarfs the benchmark gives Δd/d = −0.2% (10^10.5 halo) to −1.1% (10^9.5).
- It rises steeply with M: −2% to −5% at M = 10⁻³, and −5% to −7% at 1.5×10⁻³.

**Sample (35 galaxies with both methods within 10 Mpc):**
- **Test (12):** Holmberg II, IC 1613, IC 4182, Leo A, NGC 3109, NGC 6822, NGC 7793, Peg DIG, Sextans A, Sextans B, UGC 9128, WLM.
- **Control (5):** M31, M83, M101, M106, NGC 5128.
- **Neither (18):** reported but not scored.
- The LMC lies 51 kpc from the Galactic centre, just outside the 50 kpc control rule, so it is not used.

**Result:**
- Test mean −0.037 ± 0.018; control mean −0.048 ± 0.026. Both groups are shifted the same way, which is a zero-point offset between the NED Cepheid and TRGB entries. The control subtraction exists to remove exactly this.
- **Δ = +0.011 ± 0.032.**
  - That is +0.35σ from zero (no detection) and +0.52σ from the benchmark's −0.55% (`ceph_trgb_benchmark_within_1sigma`, `ceph_trgb_no_detection`).
  - The systematic error fitted to the controls is 0.

**Verdict: INCONCLUSIVE.** Both groups have at least 5 galaxies, but neither the support rule nor the exclusion rule is met.

**M cap at β = 0.464:** M < 1.5×10⁻³ at 2σ (pull +2.14σ). **It is not robust:**
- UGC 9128 has Δd/d = +1.9, which is almost certainly a bad catalogue entry. Without it, Δ = −0.013 ± 0.032 and no grid M is excluded.
- The cap is in any case far weaker than Cassini's (M = 10⁻³ fails Cassini by more than 200×).

**Code fixes after the first run, both disclosed:**
- An RC3 self-match (NGC 55).
- Milky Way distances measured from the Sun instead of from the Galactic centre.
- Neither fix changed any group or any number of the result.

**Sensitivity (for information only):**
- Leave-one-out Δ ranges from −0.013 (dropping UGC 9128) to +0.050 (dropping Holmberg II). Leaving out one control gives −0.016 to +0.021.
- Adding the LMC and SMC as controls gives Δ = +0.006 ± 0.029.

**What would decide it:** the benchmark's −0.55% needs σ(Δ) ≈ 0.2% for a 3σ result, about 15× better than now. That means JWST Cepheid and TRGB distances to the same dwarfs, and more screened controls with homogeneous photometry.


---

## Pre-registered test 3: baryonic Tully-Fisher, gas rotation in unscreened halos (written Nov 25, 2026, before downloading any SPARC file)
These rules are fixed before the SPARC tables are downloaded or read.
- **Disclosure:** the published BTFR (McGaugh 2012; Lelli et al. 2016, 2019) is known to be a tight power law with slope near 4. No per-galaxy SPARC values have been looked at for this test.

**Physics:** SPARC's flat velocity V_f comes from HI (gas, charge 1). The gas feels ΔG/G = β² F(r; M200), so V_f is raised by √(1 + β²F) at fixed baryonic mass. Stars and dark matter only source the potential, so the effect is an upward shift of low-mass, unscreened galaxies off the BTFR. Massive halos (≥ 10¹² M☉) are screened at the radii SPARC samples.

**Data:** SPARC galaxy table (Lelli, McGaugh & Schombert 2016, `SPARC_Lelli2016c.mrt`, astroweb.case.edu/SPARC), saved unmodified.

**Sample (primary):** quality flag Q ≤ 2, inclination ≥ 30°, V_f > 0 with e_V_f > 0. No other cut.

**Per-galaxy inputs:**
- M_b = 0.5 L[3.6] + 1.33 M_HI. Error on log M_b: distance (2 e_D/D) plus 0.11 dex on the stellar part, in quadrature.
- Error on log V_f: e_V_f, plus inclination error e_i (cot i · e_i), in quadrature.
- Evaluation radius r = 0.5 R_HI (as in Amendment 3 of test 1; F rises with r, so this is conservative). If R_HI is missing, r = 3 R_disk.
- Halo mass: M200 = V200³/(10 G H₀) with H₀ = 70, V200 = V_f/√(1 + β²F) iterated to convergence at the benchmark (so the inflated V_f does not shrink its own prediction). Concentration from `dwarf_sweep.conc`.
- F from `solvers/btfr_grid.py` (isolated NFW, M = 5×10⁻⁴ M_Pl, ρ_c = 300, no baryons), interpolated in log M200 and r.
- Predictor x_i = ½ log₁₀(1 + β_b² F_i), β_b = 0.464.

**Statistic:** maximum-likelihood fit of log V_f = a + b log M_b + k x_i, with intrinsic scatter σ_int free and per-galaxy variance σ_logV² + b² σ_logMb² + σ_int². The benchmark predicts k = 1; standard gravity predicts k = 0. Error on k from the likelihood curvature, checked by 2000 bootstrap resamples (the larger is used).

**Verdict:**
- At least 10 galaxies with β_b²F_i ≥ 0.05, and σ_k ≤ 0.5, or the result is INCONCLUSIVE.
- **Benchmark excluded** if k̂ + 2σ_k < 1. **Standard gravity excluded** if k̂ − 3σ_k > 0. Otherwise INCONCLUSIVE.
- A cap on β is quoted as β_cap² = β_b² (k̂ + 2σ_k) when k̂ + 2σ_k < 1.

**Secondary (reported, not a verdict):**
- Add a quadratic term in log M_b, to show how much k trades against BTFR curvature (the main degeneracy: ordinary galaxy formation could bend the BTFR at low mass).
- Environment: galaxies at D ≤ 25 Mpc with a brighter RC3 neighbour within 300 kpc projected and ±300 km/s are dropped, and the fit is redone.
- Q = 1 only.

**Caveats fixed in advance:** halo masses from V200 = V_f are approximate (factor ~2); the F grid ignores baryons, which overstates F in massive spirals and so dilutes the contrast; SPARC distances for dwarfs are often Hubble-flow.

### Test 3 Result v0 (Nov 25, 2026)
`scripts/score_btfr.py --boot 2000 --mocks`; output in `solvers/btfr_score_output.txt`. SPARC table sha256 5aa0501f…8243, saved unmodified as `solvers/SPARC_Lelli2016c.mrt`.
- Sample: 123 galaxies pass the cuts. The predicted gas shift β_b²F has median 0.002 and maximum 0.20 (UGC 9992); 10 galaxies reach 0.05.
- **Primary (as pre-registered): k = −6.0 ± 1.6. Verdict: INCONCLUSIVE** (σ_k > 0.5).
- **The pre-registered statistic has no power, found after scoring.** Mock samples drawn with standard gravity give k = −5.5 ± 1.0, and mocks drawn with the benchmark give −5.5 ± 1.1. Taking the halo mass from the galaxy's own V_f makes a galaxy that scatters slow look lighter, and so more unscreened: x correlates with the residual by construction. The real −6.0 matches the null mocks, so it is this artefact, not a signal against the model. The quadratic and Q = 1 secondaries share the flaw.
- **Amendment 1 (post-data, disclosed as such):** halo mass from M_b through the k = 0 BTFR mean, independent of each galaxy's own V_f. Mocks: standard gravity → 0.26 ± 1.73, benchmark → 1.30 ± 1.74 (unbiased within the mock scatter).
  - **Result: k = 0.09 ± 1.99. INCONCLUSIVE.** Consistent with standard gravity (0.05σ) and with the benchmark (0.46σ).
  - Only 6 galaxies reach β_b²F ≥ 0.05 under this halo mapping. The rules need σ_k ≤ 0.5, about 16× more such galaxies than SPARC holds.
- **Environment (bug fixed after the first run, disclosed):** the first run flagged 6 galaxies, all self-matches (NGC0024 vs NGC 24, DDO 161 vs its alias A 1300−17). With names normalised and aliases (< 20 kpc, < 50 km/s) excluded, 0 of 94 galaxies at D ≤ 25 Mpc have a brighter neighbour within 300 kpc, so the environment-cleaned fit equals the primary.
- **Meaning for the paper:** the BTFR does not yet constrain this model. SPARC is dominated by halos ≥ 10¹¹ M☉ that the model screens; the effect lives in the few gas-rich dwarfs below V_f ≈ 40 km/s. A deep HI survey of isolated dwarfs (e.g. LITTLE THINGS-like, or WALLABY/MeerKAT with resolved rotation) is what could reach σ_k ≈ 0.5.

## CRITICAL (Nov 25, 2026): lunar laser ranging excludes the benchmark
`solvers/llr_check.py`, output in `solvers/llr_check_output.txt`.
- The paper's own two-body formula gives each planet-sized body an extra pull toward the Sun of 2β²ψ_☉²Q_☉Q_i. Earth (Q = 0.9934) and Moon (Q = 0.9997) differ by 0.0063, so they fall toward the Sun at different rates: Δa/a = 2β²ψ_☉²Q_☉(Q_Moon − Q_Earth).
- LLR measures Δa/a = (−3 ± 5)×10⁻¹⁴ (as quoted in arXiv:2405.14638; Williams, Turyshev & Boggs 2012, arXiv:1203.2150, give (−0.8 ± 1.3)×10⁻¹³). Requirement used: |Δa/a| ≤ 1.3×10⁻¹³.
- **At the benchmark (M = 5×10⁻⁴ M_Pl, ρ_c = 300, β = 0.464): Δa/a = 7.3×10⁻⁸, about 5.6×10⁵ times the limit.** LLR caps β < 6.2×10⁻⁴ there, which makes the 150 kpc gas signal 1×10⁻⁷ and the dwarf signal below 10⁻⁶. Predictions I and III are unobservable at this (M, ρ_c).
- Cassini bounds ε; LLR bounds ε·ΔQ with ΔQ ≈ 0.006, but at a precision 10⁸ times better, so LLR is the binding Solar System test wherever the planets are unscreened. The paper does not discuss it. It is the standard chameleon/symmetron requirement (Khoury & Weltman 2004; Hinterbichler & Khoury 2010, arXiv:1001.4525, use |η_N| ≲ 10⁻⁴).
- **What survives on the existing grid:** only M = 2×10⁻⁴ M_Pl, where ψ_☉ drops to 10⁻⁵–10⁻⁴. There LLR allows β ≈ 2.3 (ρ_c = 30), 0.8 (ρ_c = 100) or 0.25 (ρ_c = 300), with 150 kpc signals of 11%, 4% and 0.4% (MaNGA also applied). M = 3–10×10⁻⁴ is excluded to signals ≤ 10⁻⁴.
- **Caveats:** ψ_☉ at M = 2×10⁻⁴ (7×10⁻⁶ to 3×10⁻⁴) is close to the BVP tolerance (10⁻⁶) and must be re-solved at tighter tolerance and with the independent solver before it is relied on. The grid is coarse (2, 3, 4×10⁻⁴); the surviving boundary needs a fine scan.
- **Status: the v3 benchmark is EXCLUDED. The paper must not be submitted as written.** Next: fine scan of M ∈ [1, 3]×10⁻⁴ with LLR added to Cassini and MaNGA, pick a new benchmark, re-derive every number (Lean inputs, figures, decision table).

### Fine scan with LLR (Nov 25, 2026): `solvers/llr_window_scan.py`, output `solvers/llr_window_scan_output.csv`
- **Live bound used:** LLR Δ(m_g/m_i)_EM = (0.90 ± 3.18)×10⁻¹⁴ (EPM21, 1970–2024 data; arXiv:2609.15303, Sep 2026), so |Δa/a| ≤ 7.3×10⁻¹⁴ at 2σ. Earlier: (−2.1 ± 2.4)×10⁻¹⁴ (Biskupek+ 2020, arXiv:2012.12032).
- **Numerics verified:** ψ_☉ at tol 10⁻⁶ and 10⁻⁹ and from the independent finite-difference solver agree to ≤ 1×10⁻⁴ (relative) at every grid point, down to ψ_☉ = 3×10⁻¹¹. F(150 kpc) agrees between solvers to 10⁻⁶.
- **The window is a narrow band in M.** LLR binds everywhere on the grid (Cassini and MaNGA are 10²–10³ times weaker at M ≤ 3×10⁻⁴). The cap falls steeply with M because ψ_☉ grows steeply:
  - M ≥ 2.5×10⁻⁴: β ≤ 0.14, 150 kpc signal ≤ 0.08%. Unobservable.
  - M = 2×10⁻⁴: β ≤ 1.73 / 1.15 / 0.61 / 0.30 / 0.19 at ρ_c = 30 / 50 / 100 / 200 / 300; 150 kpc signal 6.4 / 4.8 / 2.5 / 0.7 / 0.2%.
  - M ≤ 1.75×10⁻⁴: LLR allows β > 1; the binding limit becomes the dwarf kinematics.
- **Existing dwarf data (test 1 inputs) at the LLR cap:** Δχ² (model − standard gravity) = +0.7 at (2×10⁻⁴, 100), +3.6 at (2×10⁻⁴, 50), +12.5 at (2×10⁻⁴, 30), +1.0 at (1.75×10⁻⁴, 300). The ρ_c ≤ 50 points are disfavoured by IC 1613 (predicted D = 0.34–0.75 against ≈ 0).
- **Other Solar System tests at the new band:** Cassini |γ−1| ≈ 3×10⁻¹² (BepiColombo cannot see it: the BepiColombo prediction of v3 is gone). Sun–Jupiter vs Sun–Earth differential ≈ 1×10⁻¹², below ephemeris limits of 10⁻¹⁰–10⁻⁶ (arXiv:1307.1202). MICROSCOPE: both test masses have Q = 1 to 10⁻¹⁷, so no signal.
- **Candidate new benchmark (not adopted; the author decides):** M = 2×10⁻⁴ M_Pl, ρ_c = 100 ρ_crit,0 (range 51 kpc, z_SSB = 5.8), β = 0.55 (90% of the LLR cap 0.612).
  - Milky Way gas at 150 kpc: 2.0%. Stars feel 1/Q* ≈ 130 times less (Q_☉ = 0.006, Q* = 0.0076).
  - Isolated dwarfs at 2 kpc: D = 0.23 (10⁹ M☉), 0.014 (10¹⁰ M☉). The signal moves to the smallest halos.
  - Cepheid vs TRGB in dwarfs: −0.01% to −0.23%. Unobservable.
  - **New sharp prediction:** LLR Δa/a = 5.9×10⁻¹⁴, just under today's 2σ limit. The outer-halo amplitude and the LLR signal are tied (both ∝ β²ψ-weighted), so mm-level LLR either sees it or caps the halo signal.
  - The CEνNS portal (Prediction II) is independent of the scalar and unchanged.


### Benchmark rule (Nov 25, 2026): `solvers/benchmark_select.py`, output `solvers/benchmark_select_coarse.json`
Author's instruction (Nov 25): everything is calculated and then verified in Lean; nothing is guessed, assumed or hand-picked. The rule was fixed in the script docstring before the run.
- **Rule:** each measurement is a Gaussian (published μ, σ). The prediction is linear in b = β². Each measurement gives a one-sided 95% profile-likelihood upper limit on b (Δχ² = 1.6449² = 2.7055, b ≥ 0).
  - Derived signs are used. Where a sign is not derived (Cassini), the stricter sign is used.
  - Where several analyses or readings of the same data exist, the strictest binds: five LLR solutions; WLM read at r_h, at the outer bin, or both.
  - MaNGA (ΔG/G < 0.1) is a hard cap.
  - The benchmark is the grid point with the largest Prediction I signal b_lim·F(150 kpc), provided it is interior.
- **Correction, LLR sign:** all three LLR papers report Δ(m_g/m_i)_EM = Earth − Moon. The model predicts 2β²ψ²Q_☉(Q_E − Q_M) < 0, because the Moon is less screened. The fine scan above used |Δa/a| ≤ μ + 2σ = 7.3×10⁻¹⁴, which treats the prediction as positive. With the sign, EPM21 (+0.90 ± 3.18)×10⁻¹⁴ caps β at **0.476** at (2×10⁻⁴, 100), not 0.612.
  - **The candidate β = 0.55 above is excluded at 95%.** It also used a hand-picked 90%.
- **Result: the rule has no interior optimum.** The largest allowed signal sits at the grid's low-M edge: M = 5×10⁻⁵, ρ_c = 100, β_lim = 120, F(150 kpc) excess = 86×.
  - At small M every galaxy and star self-screens. None of the listed constraints (LLR, Cassini, MaNGA, dwarf gas–star) can see the force, while unscreened diffuse gas still can.
  - This is a gap in the constraint list, not an allowed signal. Gas in the outer Milky Way halo feeling tens of times gravity would conflict with data not yet encoded: the Magellanic Stream, gas-rich satellites such as Leo T, and the hot corona.
  - The paper itself calls a β ~ 10² regime inconsistent with screening bounds (line 684), but states no prior on β.
- **With an explicit β ≤ 1 prior (information only):** the optimum is interior at M = 1.75×10⁻⁴, ρ_c = 200 (range 32 kpc), β = 1, signal 6.3%. The point moves if the prior's value changes, so it is a choice and is not adopted.
- **Consequence:** with the current constraint list, a single benchmark cannot be calculated without a choice. The two options without a hand-picked number:
  - (a) Report the allowed region and the maximum allowed signal at every (M, ρ_c), each Lean-verified, with no benchmark.
  - (b) First encode the constraints that bind at small M (outer-halo gas kinematics), and re-run the rule; it may then have an interior optimum.


### Allowed-region map (Nov 25, 2026): `solvers/benchmark_map.json`, Lean `Theories/ProfileLimit.lean` + `Theories/MapPoints/`
- **Grid:** 493 points: M = 0.5–4×10⁻⁴ M_Pl every 0.125×10⁻⁴, ρ_c = 10–1000 ρ_crit,0 every 1/8 dex. Half was computed on the peer machine, half here.
  - The two machines agree on b_lim to 5×10⁻¹¹ at the 10 overlap points (different scipy versions). No point failed.
- **Lean, generic** (`ProfileLimit.lean`): the 95% profile Δχ² is proved to be the true one. χ² is the stated quadratic, its minimum over β² ≥ 0 exists and is attained, and an upper-limit lemma follows.
- **Lean, per point** (986 theorems): Lean recomputes every LLR, Cassini, MaNGA and dwarf coefficient from the solver outputs and proves two things.
  - β² = b_lim(1 − 10⁻⁶) passes all 11 tests (5 LLR, Cassini both signs, MaNGA, 3 WLM readings).
  - Nothing at or above b_lim(1 + 10⁻⁶) passes the binding test.
- **Audit:** 1360/1360 theorems, standard axioms only.
- **Result:**
  - M ≥ 2.25×10⁻⁴: LLR (EPM21) binds everywhere. The 150 kpc signal is ≤ 0.43% and falls to < 0.01% by M = 2.9×10⁻⁴.
  - M = 2×10⁻⁴: up to 3.3% (ρ_c = 42, β ≤ 1.03).
  - M = 1.875×10⁻⁴: up to 6.3% (ρ_c = 75, β ≤ 1.15).
  - M ≤ 1.75×10⁻⁴: the dwarf data bind, and the allowed signal grows without limit as M falls (8600% at M = 5×10⁻⁵). This is the **untested region**: only diffuse, unscreened gas feels the force there. The planned test is small-scale structure in the intergalactic gas after z_SSB (Lyman-α forest).
- **Caveats, stated not hidden:**
  - Where the dwarfs bind, the limit rests on the WLM ±0.20 error, which is assigned under the pre-registered 20% rule, not measured.
  - The best ρ_c for M ≥ 2.25×10⁻⁴ sits on the grid's lower edge (10). The physical domain reaches down to ρ_c ≈ Ω_m ≈ 0.3, so the grid should be extended there.
  - The signals there are below 0.5%.

## Change log
- **Nov 30, 2026 (later): 0 < Q <= 1 for any density profile; LLR sign for the paper's models (`Theories/ScreeningProfile.lean`, 13 theorems).** Maximum principle in flux form (u^2 psi')' = u^2 m^2 psi: psi*g has derivative u^2 psi'^2 + u^2 m^2 psi^2 >= 0, so psi^2 >= psi(0)^2 > 0, psi > 0 by IVT, psi nondecreasing and <= psi_bg = psi(1) + psi'(1); g(1) > 0 and psi_bg I(1) - g(1) >= 0. Combined with the uniform Earth/Moon ordering: LLR signal < 0 for any screened Sun (`llr_sign_paper_models`). Witness `witness_profile_body` is genuinely non-uniform (psi = 1 + u^2, m^2 = 6/(1+u^2), Q ~ 0.39). Paper: one sentence after eq. llr. Audit 3281, check_paper 220 cited, 0 findings.
- **Nov 30, 2026 (later): screening charge of a uniform sphere; LLR sign is a theorem (`Theories/Screening.lean`, 17 theorems).** Interior psi = A sinh(kappa u)/u solves psi'' + (2/u)psi' = kappa^2 psi (derivatives proved); matching to psi_bg - C/u gives Q = 3(kappa cosh kappa - sinh kappa)/(kappa^3 cosh kappa) = (3/kappa^2)(1 - tanh kappa/kappa), the solver's analytic check (Sun, kappa^2 = 12.7: 0.170). 0 < Q < 1 and Q strictly decreasing in kappa, each by monotonicity from zero (three sinh/cosh inequalities). So for uniform spheres with kappa_E > kappa_M the LLR signal is strictly negative for every nonzero beta. Not covered: non-uniform density, interior linearization. Lesson: a new `def Q` made check_paper flag old hypotheses `0 <= Q1` as substantive (identifier collision); fixed by renaming to `screenCharge`, not by changing the checker. Witnesses `witness_matching`, `witness_llr_sign`. Audit 3268, check_paper 217 cited, 0 findings.
- **Nov 30, 2026 (later): the 2 beta^2 force law derived (`Theories/ForceLaw.lean`, 13 theorems).** A'(phi) = phi/M^2 (test coupling alpha = phi0/M^2); dV_eff/dphi via HasDerivAt, density enters at phi0 as rho*alpha (source coupling, same alpha). Yukawa delta-phi = -alpha Ms e^{-mr}/(4 pi r): first and second derivatives proved, solves the radial equation for r > 0; Gauss law fixes normalization at m = 0. Ratio to Newton (G = 1/(8 pi MPl^2)) = 2 beta^2 (1+mr) e^{-mr}, = 2 beta^2 at m = 0 = Lemmas.twoBodyRatio beta 1 1 1; Yukawa factor in (0,1]. Closes the loop on the solver check F -> 1.99. Not covered: linearization validity, screening. Paper: one sentence after the beta definition. Witness `witness_force_law` (beta = 1e-3). Audit 3251, check_paper 211 cited, 0 findings.
- **Nov 30, 2026 (later): bound bodies couple through total mass (`Theories/NucleonCoupling.lean`, 7 theorems).** The trace anomaly is replaced by one named assumption, the von Laue condition (zero net internal stress for a stable body at rest). From it: integrated trace = -E whatever the body is made of; the anomaly/quark-mass split is irrelevant; a gas of such bodies is the paper's cold matter and gives its V_eff; same mass density, different composition, same V_eff. `vonLaue_needed` shows the assumption is load-bearing. Paper footnote cites bodyTrace_vonLaue + composition_independent; von Laue 1911 added to bib. Witness `witness_vonLaue_bodies` (nonzero stresses that cancel). Audit 3238, check_paper 208 cited, 0 findings.
- **Nov 30, 2026 (later): trace coupling -> paper's V_eff (`Theories/TraceCoupling.lean`, 10 theorems).** Perfect fluid trace -rho + 3p computed from diag(rho,p,p,p) and eta; radiation traceless, dust -rho. V - T(A - 1) with dust equals ScreenedScalar.Veff exactly, and radiation leaves it unchanged. Species with 0 <= 3p <= rho add between 0 and rho, so matter-only 'field off' is conservative (`pinned_with_any_species`). Post-SSB phi^2 coefficient = -mu^2 s(a) (`mass_coeff_ssb`). Paper: V_eff line cites dust_trace + veff_from_trace; Sec. early adds one sentence (radiation_traceless, pinned_with_any_species); s(a) line adds mass_coeff_ssb. Witness `witness_trace_fluids` (photon gas at 3p = rho edge). Pipeline script docstrings now point to LICENSE-PIPELINE. Audit 3231, check_paper 206 cited, 0 findings.
- **Nov 30, 2026: v4 footnote cites MatterCoupling; massive witness.** Footnote adds: Yang-Mills trace-free (`yangMills_traceless_4d`); on-shell Dirac trace m psi-bar psi, zero for massless fermions (`diracTrace_onshell`, `dirac_massless_traceless`); nucleon coupling via the trace anomaly, not formalized. New witness `witness_dirac_rest`: a rest-frame spinor (gamma^0 psi = psi) solves the Dirac equation for every m and has nonzero trace for m = 1, so the on-shell results are not about the zero field only. Explainer updated (section 6). Audit 3221 theorems, check_paper 201 cited, 0 findings.
- **Nov 29, 2026 (later): PhysLean added; scalar couples to mass (`Theories/MatterCoupling.lean`, 5 theorems).** physlib pinned at af04d60 (SMLib's commit); all of SMLib vendored. On Dirac solutions the trace of SMLib's canonical stress tensor is m psi-bar psi (`diracTrace_onshell`), zero for massless fermions; Yang-Mills field strengths are trace-free in 4D. Stated limits: trace anomaly (loop level) and canonical vs symmetric tensor. Paper not changed. Audit 3214 theorems.
- **Nov 29, 2026 (later): paper cites the SMLib bridge.** Two sentences: B-L coupling frozen to 1e-8 up to the Planck scale (b = 32/3, or 12 with a charge-2 scalar; Machacek & Vaughn 1983 added); Z-pole sin^2 theta_W is conservative, island allowed for every value in [0.2312, 0.25]. Witnesses `witness_bl_running`, `witness_s2w_interval`. Misplaced cadeddu2021 citation moved. Audit 3209 theorems.
- **Nov 29, 2026: SMLib bridge (`Theories/SMLibBridge.lean`, 12 theorems; `smlib/` vendored from my-six-force-project@e4583da, Mathlib-only subset).** Inventory: GitHub has two Lean repos (screened-dark-sector, my-six-force-project); the peer has no Lean files; JVGPhysicsProver-scanner and the paper-lean4 branch are older snapshots of this library. New results: (1) SMLib and this library agree on V_eff, the CEvNS shift and both B-L anomaly sums; (2) b_{B-L} = 32/3 from SMLib charges (12 with a charge-2 scalar); no Landau pole below the Planck scale for b <= 1e8, and for b <= 12 1/g^2 changes by < 1e-8 up to the Planck scale; (3) the Ge island shift stays < 5.02% and the island stays allowed for every sin^2 theta_W in [0.2312, 0.25], so the Z-pole value is conservative. Solver cross-check `solvers/check_linear_limit.py`: F -> 1.99 in the unscreened limit, matching SMLib's G_eff/G = 1 + 2 beta^2. Paper not changed. Audit 3207 theorems.
- **Nov 29, 2026: v4 footnote, free light does not couple to the scalar.** Cites `PhotonHelicity.maxwell_trace` and the new hypothesis-free `maxwell_traceless_minkowski` (witness in NonVacuity: pure electric field, invariant −2, trace 0). The Nov 28 entry's "not cited by the paper" no longer holds for these two. Method-paper outline added (`paper/method-paper-outline.md`). Audit 3195 theorems.
- **Nov 28, 2026: `Theories/PhotonHelicity.lean` (side topic, not cited by the paper).** 14 theorems:
  - Reflection flips helicity: h = S·p̂ with p → −p.
  - A half-wave plate takes 2ħ per photon (angular momentum conserved).
  - A helicity-dependent delay is a rotation by half the phase difference, with each circular amplitude unchanged.
  - Plasma light: ω² = ω_p² + c²k² gives group speed < c, with mc² = ħω_p. Photon–axion mixing is resonant iff ω_p = m_a, at exactly one electron density.
  - The Maxwell stress-tensor trace is (1 − n/4) F_ab F^ab, so it is zero in 4D (applies to Minkowski) and nonzero in 3D. This means a trace-coupled (conformal) scalar has no tree-level coupling to free light.
- **Nov 28, 2026: other dwarfs checked; Leo T falls just short (paper, untested-region section).**
  - Read+2017 (arXiv:1607.03127) fits halo masses from rotation curves. The only Local Group isolated dwarfs lighter than WLM are DDO 210 (Aquarius) and DDO 216 (Pegasus). Pegasus is a disequilibrium rogue. Aquarius's stars are dispersion-supported and rotate misaligned with or counter to its HI (Kirby+2017; Hermosa Muñoz+2020). Neither gives an equilibrium gas-star comparison.
  - Leo T: M200 = 3.5–7.5e8 (Read+2017) closes every untested point if D = 0 ± 1.01 at the low end, or ± 0.33 at the high end (`solvers/untested_region.py`). Its stellar σ alone puts about ±0.38 on D, before the gas-side error, so current data fall just short at the cautious end. Not encoded; the decisive measurement is a Leo T gas-star offset to ±0.33.
- **Nov 27, 2026: map extended, WLM error measured, untested region assessed.**
  - Rule E1: every profile now includes the cosmic mean density Ω_m ρ_crit as a uniform background (far field √(1 − Ω_m/ρ_c)), and the ρ_c grid runs down to 0.316, the last 1/8-dex step above Ω_m (below Ω_m there is no broken phase today). The map has 841 points, none failed. `cassini_window.profile(..., bg=0)` reproduces the old solver.
  - Rule E2: points whose range exceeds half the M31 distance (785/2 kpc, McConnachie+2005) are computed and kept but flagged (207 points).
  - Rule W1 (`solvers/digitize_wlm_meerkat.py`): WLM's error now comes from measurements. Stars: the Leaman+2012 Table 3 mass errors. Gas: the approaching–receding spread of the MeerKAT Fig. 7 curve (arXiv:2602.02652v3, raster read by colour). Result: D = −0.30 ± 0.25 and −0.18 ± 0.23 (σ rounded down). MeerKAT is added as a second reading, D = −0.06 ± 0.30 and +0.29 ± 0.30, so there are 14 tests. The Leaman reading binds. The pre-registered 20% assignment is retired.
  - `benchmark_select.py --relimit` recomputes the limits from stored coefficients when the data change, with no new solves.
  - Headline: M ≥ 2e-4 gives < 3.277% (493 points); M ≥ 2.125e-4 gives < 1.241% (464 points). Both hold with or without the flagged points. The dwarf-bound row maxima are 7.01% (1.875e-4) through 20.98% (1.375e-4), and 72.55% at 1e-4. Where LLR binds, D/s = 8.33–57.2 at the unflagged row maxima. The row maxima for M ≥ 2.375e-4 sit beyond the isolation limit and are < 0.17%.
  - Untested region (`solvers/untested_region.py`, information only): the hot halo (Miller & Bregman 2015) cannot close it, because the gas–star pull at 50 kpc is ≤ 0.164. At 100 kpc it reaches 23. Leo T closes it at 95% if D = 0 ± 1.09 for a 10^8.5 halo, or ± 0.107 for 10^9; it cannot for 10^9.5. Leo T needs a hydrostatic D and a halo mass first; neither is encoded.
- **Nov 27, 2026: data-source refresh.**
  - COHERENT Ge is now published (PRL 137, 171801). Its central value is 0.98, not the preprint's 1.00; `ge_ratio` is updated and `ge_allows_every_freezeIn_coupling` still holds.
  - New data: CONUS+ reactor CEvNS (arXiv:2610.37318v2), 1565 ± 155 observed against 1701 ± 198 SM. `Theories/NeutrinoData2026.lean` shows the B−L island's total χ² against both germanium sets is below T95 at every momentum transfer (Ge shift ≤ 5.02%, the q = 0 value). Neither set is decisive.
  - Citations now point to the published versions: LLR Ke+ (PRD 114, 084008; arXiv has v1 only, so the inputs are unchanged), NUCLEUS (PRD 114, 012016), Cookson+ (MNRAS 547, stag342), PDG 2026 (IJMPA 41, 2630011).
  - arXiv sweep for June–Nov 2026 (LLR/EP, NA64 B−L, MaNGA, screened gravity in dwarfs, symmetron, WLM, IC 1613, Cassini/BepiColombo): no new data that changes an input. NA64 is still v2, the version that was digitized.
- **Nov 26, 2026: paper v4 (`paper/screened-dark-sector-v4.tex`), reframed around the allowed-region map; no benchmark.**
  - Rules R1–R4 are fixed in the header of `scripts/gen_map_headline.py`. It generates `Theories/MapHeadline.lean` (cap at every point, per-row caps plus attained maxima, region caps, coupling-free links, z_SSB brackets) and `solvers/map_headline.json`. Figures come from `solvers/map_figure.py`: fig5 is the map, fig6 the profiles at the three boundary row maxima.
  - Headline results: on every point with M ≥ 2e-4 the excess is < 3.263%; with M ≥ 2.125e-4 it is < 1.236%. Row maxima: 6.272% at 1.875e-4 (dwarf-bound) and 70.58% at 1e-4. Where LLR binds, D/s = 8.27–32.7, so a dwarf null at 0.1 caps the outer halo at about 1.2% at M = 2e-4. z_SSB ≤ 13.7 on the map and ≤ 6.51 at every row maximum.
  - Shape at the boundary points: half the vacuum field is reached at 163–251 kpc, R(100) = 0.15–0.18, and the force peaks at 213–371 kpc, beyond 150 kpc.
  - Withdrawn from v4 because they were computed only at the excluded v3 point: the early-structure boost table, the cusp-core slope numbers, the Cepheid entry, the satellite numbers and the MaNGA radial readings.
  - v3 numbers are added to `scripts/dead_numbers.txt`, and CI now checks v4. check_paper finds 0 issues; the audit has 2127 entries and no sorryAx; check_patterns holds 11/11. The PDF is 11 pages.
- **Nov 25, 2026: cluster check (consistency, not a prediction).** `solvers/btfr_grid.py`: an isolated 10^14.5 M☉ NFW cluster (c = 4) gives gas ΔG/G ≤ 0.3% at 0.7–2 Mpc, because the 74 kpc range is far below cluster scales. Hydrostatic-versus-lensing tests (systematics 10–30%) cannot see it. Caveat: 1D, no baryons, outer boundary at 3 Mpc.
- **Nov 25, 2026:** pre-registered test 3 (BTFR) written and committed before any SPARC file was downloaded.
- **Nov 25, 2026:** test 3 scored: pre-registered statistic shown by mocks to be biased (−5.5 under the null); Amendment 1 (halo from M_b) gives k = 0.09 ± 1.99, INCONCLUSIVE. Environment self-match bug fixed.
- **Nov 25, 2026: live data recheck.**
  - Pipeline rerun from clean: build OK, 367/367 theorems on standard axioms, check_paper 0 findings, check_patterns 11/11.
  - All 40 arXiv IDs in the paper's bibliography resolve on the live arXiv API with matching titles. NA64 B−L (2606.17320) has a v2 (Jun 30); no newer NA64 B−L or COHERENT collaboration result exists. No newer PPN γ measurement than Cassini; BepiColombo's conjunction results are not out. NED-D is still Version 17 (May 2020).
  - New since the paper was written, to cite or address:
    - CONUS+ precision reactor CEνNS (2610.37318): consistent, not decisive (F3 above).
    - Fifth forces in the SH0ES distance ladder (2512.14814): null in screened hosts; the hosts are screened in this model, so no conflict. Prior art for test 2.
    - TRGB under screened fifth forces (Desmond & Sakstein, 2003.12876): TRGB is shifted only if RGB cores are unscreened; here the core charge is about 0.003.
    - JWST TRGB to WLM and Sextans A (2505.03511): μ = 24.977 ± 0.058 and 25.740 ± 0.058; not in NED-D, so not in test 2 (would need an amendment).
    - Solar symmetrons (2604.09283) and neutron interferometry (2606.03440): bounds start at μ ≥ 1 meV, far from this model's μ ≈ 10⁻²⁸ eV. No reach.
    - Wide-binary anomaly claim, 36 systems (Chae+, 2601.21728): no effect, since the paper already shows wide binaries cannot bound β (both stars screened).
    - ΔN_eff: ACT DR6 + Planck give ΔN_eff < 0.14 (95%, arXiv:2503.14454), tighter than the paper's 0.17. Through F3 (ΔN_eff ≈ 33 δ²) the cesium ceiling drops from 7.2% to 6.5%; the benchmark (δ = 3.8%, ΔN_eff ≈ 0.048) still passes. The Lean ceiling theorems still use 0.17 and should be re-proved at 0.14 if the paper adopts it.
- **Nov 22, 2026:** tracker created against the scanner library (204 theorems). All eight patterns HOLDING.
- **Nov 24, 2026:** moved to this repository and updated to the current library (349 theorems).
  - Added `scripts/check_patterns.py` (runs in CI) and `Theories/Patterns.lean` (Patterns 6, 7, 9 as theorems).
  - Added Pattern 9.
  - Pattern 1: noted the direct `nlinarith` route of the dwarf caps.
  - Pattern 2: noted the three-dimensional scalar window.
  - Pattern 4: flagged that the boost numbers are pre-Cassini.
- **Nov 24, 2026 (later):** added Pattern 10 and the forward predictions (Pattern 11), with 9 new theorems (358 total).
  - Added `solvers/dwarf_sweep.py` and `dwarf_sweep_output.csv`.
  - Added the first data comparison (WLM: opposite sign, systematics-dominated, OPEN).
- **Nov 24, 2026:** pre-registered the dwarf gas–star test, before compiling the sample.
- **Nov 24, 2026:** Amendment 1 (control cutoff 50 kpc, from the model) and Result v0.
  - 3 galaxies scored; INCONCLUSIVE; the informational mean is 2σ below the benchmark.
  - Added `solvers/dwarf_profiles.py` and its two CSVs (computed on the peer machine).
- **Nov 24, 2026 (later):** Amendment 2 (flag galaxies with an active central black hole). No effect on Result v0.
- **Nov 24, 2026 (later):** lab check of the 7.2% ceiling against COHERENT CsI and Ge: consistent, with 4 theorems and 3 witnesses (365 total). `gen_audit.py` now ignores `/-` inside strings; it had silently skipped theorems after one.
- **Nov 24, 2026 (later):** ESO 488-G049 checked (radio and X-ray clear to survey depth; isolation verified in projection). Added `scripts/galaxy_env_check.py`.
- **Nov 24, 2026 (later):** Amendment 3 (turn-on with host distance) and pre-registered test 2 (Cepheid versus TRGB), both before compiling data. Added `solvers/cepheid_trgb.py`.
- **Nov 24, 2026 (later):** test 2, Amendment 1 (data handling, before any Δd/d was computed).
- **Nov 24, 2026 (later):** test 2, Amendment 2 (neighbours from RC3, because NED cones time out), before any Δd/d.
- **Nov 24, 2026 (later):** test 2 Result v1: INCONCLUSIVE; Δ = +0.011 ± 0.032 against a benchmark of −0.0055. Added F4 (gas-toward-host offset estimate) and the data status for Amendment 3. 2 new theorems.
- **Nov 25, 2026 (later):** benchmark rule written and run (`solvers/benchmark_select.py`). LLR sign corrected (Earth − Moon; prediction negative), so the candidate β = 0.55 is excluded; the rule has no interior optimum with the current constraints.
- **Nov 25, 2026 (later):** allowed-region map, 493 points (peer + local), every point Lean-verified (986 theorems; audit 1360/1360).
- **Dec 1, 2026: Earth and Moon map inputs proved (`Theories/BodyCharges.lean`, `MapPoints/Charges.lean` from `scripts/gen_body_charges.py`).** At each of the 29 grid masses, the declared uniform-sphere charges agree with `Screening.screenCharge` at κ = √(6Φ/m²) to within 1e-11. Method: rational bracket a ≤ κ ≤ b by squaring; Q decreasing; tanh through e^{2x}, which is bounded by Taylor sums (Mathlib `sum_le_exp_of_nonneg`, `exp_bound'`) after splitting e^{2x} = (e^{2x/N})^N. The generator pre-checks every certificate in exact rationals. One theorem per mass covers all 841 points; `gap_rel` and `gapNN` show the Earth–Moon gap (≥ 0.0098) is fixed to 3e-9 relative. Mutation test: shifting one declared charge by 2e-10 fails to compile. The paper's verification section adds one sentence. Audit 3406, check_paper 226 cited, 0 findings. Submission freeze applies after this.
- **Dec 2, 2026: the pre-registered WLM error is primary again (referee revision).** Three outside reviews (paper/reviews/TRIAGE.md) flagged that rule W1 replaced the pre-registered σ = 0.20 after the data were seen. The pre-registered rule is also the stricter one, so it is restored as primary (`benchmark_select.py` DWARF, `ProfileLimit.d_wlm_rh/out`). W1 and no-WLM are sensitivity cases (`solvers/sensitivity_map.py`). LLR-bound results unchanged (3.277%, 1.241%). Dwarf-bound caps tighten (row max at M = 1.875e-4: 7.014% -> 6.254%; at 1e-4: 72.55% -> 70.58%). The MeerKAT readings keep W1 errors and never bind (0 of 841). Without WLM the M = 2e-4 row rises to 3.789%, so the 3.277% cap uses WLM. An LLR joint fit treating the five solutions as independent would tighten the limit by a factor of 0.749. It is not used, because the solutions share data; every solution must pass (intersection rule). Audit 3406/3406, check_paper 0.
- **Dec 2, 2026: WLM under the pre-registered rules, and one radius per test.** (1) Leaman's HI curve is not corrected for pressure support, so the rule's standard correction v_c^2 = v_rot^2 + sigma^2(2r/R_d - 1) is applied to the gas (R_d = 0.989 kpc, V/sigma = 7): D = -0.30 -> -0.27 and -0.18 -> -0.10 (`solvers/wlm_systematics.py`, `rule_corrected`). (2) The "both radii" readings are dropped, because WLM's two radii share one stellar model and distance (outside review 4); the map now has 12 tests. Effect: the caps for M >= 2e-4 and M >= 2.125e-4 are 3.277% and 1.314% (was 1.241%); the dwarf caps loosen (7.94% at M = 1.875e-4, 74.6% at 1e-4); D/s where LLR binds is 8.3-73.9. Under W1 the M = 2e-4 row rises to 3.50% (dwarf-bound), so the 3.277% cap depends on WLM's pre-registered errors. Bindings: LLR 474, WLM outer 263, WLM r_h 104. Solar System margins unchanged (75, 22). Audit 4250/4250.
- **Dec 2, 2026: domain walls** (`solvers/domain_walls.py`): wall tension sigma = 2 phi0^2/(3 lambda0) (Llinares & Pogosian 2014); CMB bound delta T/T ~ 2 pi G sigma / H0 < 1e-5 (Zel'dovich-Kobzarev-Okun). Satisfied at all 841 points at the caps: margin > 1e4 where LLR binds, > 1e3 for M >= 1e-4, but only 1.8 at M = 0.5e-4, so walls may constrain the lowest-M edge of the untested region.
- **Dec 2, 2026: B-L plane figure** (`solvers/bl_exclusion.py`, Fig. bl_plane), drawn from the archived SN 1987A polygons, the NA64 curve (x sqrt(1.25)) and the 2026 Ge CEvNS chi^2. At the island the Ge margin in g is 1.58 and the NA64 margin is 2.55 (matches NA64Condition). Beam-dump, BaBar, LHCb, KLOE and CsI limits are cited, not drawn.
