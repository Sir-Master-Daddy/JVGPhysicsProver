import JVGPhysicsProver.Validated.Halo.P365
import JVGPhysicsProver.Validated.Halo.P365FluxData
import JVGPhysicsProver.Validated.Halo.MilkyWayMass

/-!
# Halo certificate H5, map point p365, Milky Way: F(150 kpc) proved (Dec 19, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The outer-halo force ratio of the map (`solvers/cassini_window.profile`, Prediction I) is
  F(R) = m² ψ(R) p(R) / ((G/c²) Menc(R)),  p = r² ψ',  m = M/M_Pl = 2·10⁻⁴,
  G/c² = 4.7857·10⁻¹⁷ kpc/M☉ (the solver's constant), R = 150 kpc.

For every positive solution ψ of the p365 field equation with ψ → v (the hypotheses of
`p365_sandwich`; existence assumed, as for the Sun):
* `p365_flux150`: (1 − 2·10⁻⁶) 150² S'(150) ≤ p(150) ≤ (1 + 2·10⁻⁶) 150² S'(150), S the trial
  field. Proof: on (0, 150] the density term A is positive (`Atrue_nonneg`), so the sandwich
  bounds the flux integrand (`Flux.g_between`); the exact per-cell checks of `P365FluxData`
  put the trial flux's derivative below / above those bounds (`fres_of_cert`); both fluxes start
  at 0 (`le_of_deriv_le`).
* `p365_psi150`, `p365_p150`: 0.3115103192 < ψ(150) < 0.3115105392 and
  97.66198038 < p(150) < 97.66237104 (floor / ceiling rounded outward to 10 significant digits).
* `p365_F150`: 3.039432712·10⁻² < F(150) < 3.039447017·10⁻² (relative half-width 2.4·10⁻⁶). The
  map's stored F150 = 3.039429811581·10⁻² lies 9.5·10⁻⁷ (relative) below this interval:
  solver tolerance, as for ψ(8). Under the proved-interval rule (user, Dec 18 2026) the stored
  value is not used; the row link re-proves for every F150 in this interval (next step).
-/

namespace JVGPhysicsProver.Validated.Halo.P365
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.Halo Filter Topology Set

theorem kf_fields : Kflo.σ = Ksub.σ ∧ Kflo.ε = Ksub.ε ∧ Kflo.ah = Ksub.ah ∧ Kflo.bh = Ksub.bh ∧
    Kfhi.σ = Ksup.σ ∧ Kfhi.ε = Ksup.ε ∧ Kfhi.ah = Ksup.ah ∧ Kfhi.bh = Ksup.bh ∧
    Kflo.μ2 = Ksub.μ2 ∧ Kfhi.μ2 = Ksub.μ2 := by decide +kernel

theorem kf_signs : 0 ≤ Kflo.bh ∧ 0 ≤ Kflo.rs ∧ 0 ≤ Kflo.ab ∧ Kflo.rc ≠ 0 ∧
    0 ≤ Kfhi.bh ∧ 0 ≤ Kfhi.rs ∧ 0 ≤ Kfhi.ab ∧ Kfhi.rc ≠ 0 := by decide +kernel

theorem Kflo_m (r : ℝ) : Kflo.m r = Ksub.m r := by
  obtain ⟨h1, h2, h3, h4, -⟩ := kf_fields
  unfold Cst.m; rw [h1, h2, h3, h4]

theorem Kfhi_m (r : ℝ) : Kfhi.m r = Ksup.m r := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, -⟩ := kf_fields
  unfold Cst.m; rw [h1, h2, h3, h4]

theorem Kflo_A (r : ℝ) : Kflo.A r = Ksup.A r := rfl
theorem Kfhi_A (r : ℝ) : Kfhi.A r = Ksub.A r := rfl

theorem ksup_dens_signs : 0 ≤ Ksup.C1 ∧ 0 ≤ Ksup.C2 ∧ 0 ≤ Ksup.rs ∧ 0 ≤ Ksup.ab ∧ 0 < Ksup.rc :=
  by decide +kernel

/-- The thin model's density term is positive at 150 kpc (A = 1.17). -/
theorem A150_nonneg : (0 : ℝ) ≤ Ksup.A 150 := by
  have h : (0 : ℚ) ≤ (Ksup.C1 / (150 * (150 + Ksup.rs) ^ 2) + Ksup.C2 / (150 * (150 + Ksup.ab) ^ 3))
      / Ksup.rc - Ksup.v2 := by decide +kernel
  unfold Cst.A
  exact_mod_cast h

/-- The true density term is nonnegative on (0, 150]. -/
theorem Atrue_nonneg {r : ℝ} (hr : 0 < r) (h150 : r ≤ 150) : 0 ≤ Atrue r := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := ksup_dens_signs
  exact le_trans (le_trans A150_nonneg (Cst.A_anti Ksup c1 c2 c3 c4 c5 hr h150)) (A_ge_sup hr)

theorem trial_flux_hasDerivAt (κ : ℚ) (r : ℝ) :
    HasDerivAt (fun x => (κ : ℝ) * x ^ 2 * Sf1 cells tailC x)
      ((κ : ℝ) * (r ^ 2 * Sf2 cells tailC r + 2 * r * Sf1 cells tailC r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h := (h1.mul (S_hd r).2).const_mul (κ : ℝ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ring
  · simp only [Pi.mul_apply]; ring

/-- **The flux at 150 kpc, p365, Milky Way.** -/
theorem p365_flux150 {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (kapLo : ℝ) * 150 ^ 2 * Sf1 cells tailC 150 ≤ p 150 ∧
      p 150 ≤ (kapHi : ℝ) * 150 ^ 2 * Sf1 cells tailC 150 := by
  have sand := p365_sandwich hψ hl
  obtain ⟨b1, s1, a1, r1, b2, s2, a2, r2⟩ := kf_signs
  obtain ⟨-, -, -, -, -, -, -, -, hm1, hm2⟩ := kf_fields
  have hB : Rflux < lastB 0 cells := by rw [last_eq]; decide +kernel
  have flo := fres_of_cert Kflo kapLo (-1) Rflux b1 s1 a1 r1 cells tailC chain_ok flo_all hB
  have fhi := fres_of_cert Kfhi kapHi 1 Rflux b2 s2 a2 r2 cells tailC chain_ok fhi_all hB
  have hμ0 : (0 : ℝ) ≤ Ksub.μ2 := by exact_mod_cast pos_consts.1.le
  have hR : ((Rflux : ℚ) : ℝ) = 150 := by unfold Rflux; norm_num
  have hpc : ContinuousOn p (Icc 0 150) := hψ.pcont.mono Icc_subset_Ici_self
  have hPc : ∀ κ : ℚ, ContinuousOn (fun x => (κ : ℝ) * x ^ 2 * Sf1 cells tailC x) (Icc 0 150) :=
    fun κ x _ => (trial_flux_hasDerivAt κ x).continuousAt.continuousWithinAt
  have hdp : ∀ r : ℝ, 0 < r → r < 150 → HasDerivAt p
      ((fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)) r) r :=
    fun r hr _ => hψ.pderiv r hr
  have h0 : ∀ κ : ℚ, (fun x => (κ : ℝ) * x ^ 2 * Sf1 cells tailC x) 0 = p 0 := by
    intro κ; simp [hψ.centre]
  constructor
  · refine le_of_deriv_le (by norm_num) hpc (hPc kapLo) hdp
      (fun r _ _ => trial_flux_hasDerivAt kapLo r) ?_ (h0 kapLo)
    intro r hr hr150
    have hle : r ≤ ((Rflux : ℚ) : ℝ) := by rw [hR]; linarith
    have h1 := flo r hr hle
    have hupos : 0 < Sf cells tailC r * Ksub.m r :=
      mul_pos (S_pos r hr.le) (m_pos Ksub (Or.inl rfl) hr.le)
    have hg := (g_between (r := r) hμ0 (Atrue_nonneg hr hr150.le) (A_ge_sup hr) (A_le_sub hr)
      hupos (sand r hr.le).1 (sand r hr.le).2).1
    have h1' : (kapLo : ℝ) * (r ^ 2 * Sf2 cells tailC r + 2 * r * Sf1 cells tailC r) ≤
        (Ksub.μ2 : ℝ) * r ^ 2 * (Ksup.A r * (Sf cells tailC r * Ksub.m r)
          + (Sf cells tailC r * Ksub.m r) ^ 3) := by
      unfold Cst.fres at h1
      rw [Kflo_m, Kflo_A, hm1] at h1
      simp only [Sf, Sf1, Sf2]
      push_cast at h1
      linarith
    linarith
  · refine le_of_deriv_le (by norm_num) (hPc kapHi) hpc
      (fun r _ _ => trial_flux_hasDerivAt kapHi r) hdp ?_ (h0 kapHi).symm
    intro r hr hr150
    have hle : r ≤ ((Rflux : ℚ) : ℝ) := by rw [hR]; linarith
    have h1 := fhi r hr hle
    have hupos : 0 < Sf cells tailC r * Ksub.m r :=
      mul_pos (S_pos r hr.le) (m_pos Ksub (Or.inl rfl) hr.le)
    have hg := (g_between (r := r) hμ0 (Atrue_nonneg hr hr150.le) (A_ge_sup hr) (A_le_sub hr)
      hupos (sand r hr.le).1 (sand r hr.le).2).2
    have h1' : (Ksub.μ2 : ℝ) * r ^ 2 * (Ksub.A r * (Sf cells tailC r * Ksup.m r)
          + (Sf cells tailC r * Ksup.m r) ^ 3) ≤
        (kapHi : ℝ) * (r ^ 2 * Sf2 cells tailC r + 2 * r * Sf1 cells tailC r) := by
      unfold Cst.fres at h1
      rw [Kfhi_m, Kfhi_A, hm2] at h1
      simp only [Sf, Sf1, Sf2]
      push_cast at h1
      linarith
    linarith

/-! ## Exact values at 150 kpc -/

def p365TrialS150 : ℚ := splQ cells (fun q => peQ tailC q⁻¹) 150
def p365TrialDS150 : ℚ := splQ (cells.map Seg.d) (fun q => peQ (tailD tailC) q⁻¹) 150
def p365FloorM150 : ℚ := 1 + Ksub.σ * Ksub.ε + Ksub.σ * Ksub.ε * Ksub.ah / (150 + Ksub.bh)
def p365CeilM150 : ℚ := 1 + Ksup.σ * Ksup.ε + Ksup.σ * Ksup.ε * Ksup.ah / (150 + Ksup.bh)

theorem S150_eq : Sf cells tailC 150 = ((p365TrialS150 : ℚ) : ℝ) := by
  have := spl_cast (T := fun x => pe tailC x⁻¹) (Tq := fun q => peQ tailC q⁻¹)
    (fun q => by
      show pe tailC (q : ℝ)⁻¹ = ((peQ tailC q⁻¹ : ℚ) : ℝ)
      rw [← pe_cast]; push_cast; rfl) 150 cells
  unfold Sf p365TrialS150; push_cast at this; exact this

theorem S1_150_eq : Sf1 cells tailC 150 = ((p365TrialDS150 : ℚ) : ℝ) := by
  have := spl_cast (T := fun x => pe (tailD tailC) x⁻¹) (Tq := fun q => peQ (tailD tailC) q⁻¹)
    (fun q => by
      show pe (tailD tailC) (q : ℝ)⁻¹ = ((peQ (tailD tailC) q⁻¹ : ℚ) : ℝ)
      rw [← pe_cast]; push_cast; rfl) 150 (cells.map Seg.d)
  unfold Sf1 p365TrialDS150; push_cast at this; exact this

theorem floorM150_eq : Ksub.m 150 = ((p365FloorM150 : ℚ) : ℝ) := by
  unfold Cst.m p365FloorM150; push_cast; ring

theorem ceilM150_eq : Ksup.m 150 = ((p365CeilM150 : ℚ) : ℝ) := by
  unfold Cst.m p365CeilM150; push_cast; ring

theorem psi150_q : (3115103192 / 10000000000 : ℚ) < p365TrialS150 * p365FloorM150 ∧
    p365TrialS150 * p365CeilM150 < 3115105392 / 10000000000 := by decide +kernel

theorem p150_q : (9766198038 / 100000000 : ℚ) < kapLo * 150 ^ 2 * p365TrialDS150 ∧
    kapHi * 150 ^ 2 * p365TrialDS150 < 9766237104 / 100000000 := by decide +kernel

/-- The F(150) bounds, checked on the exact floor and ceiling values (not on rounded ψ, p). -/
theorem F150_q : (3039432712 / 100000000000 : ℚ) * (47857 / 10 ^ 21 * (8366040291 * 100)) <
      (2 / 10000) ^ 2 * (p365TrialS150 * p365FloorM150) * (kapLo * 150 ^ 2 * p365TrialDS150) ∧
    (2 / 10000) ^ 2 * (p365TrialS150 * p365CeilM150) * (kapHi * 150 ^ 2 * p365TrialDS150) <
      (3039447017 / 100000000000 : ℚ) * (47857 / 10 ^ 21 * (8366040290 * 100)) ∧
    0 < p365TrialS150 * p365FloorM150 ∧ 0 < kapLo * 150 ^ 2 * p365TrialDS150 := by
  decide +kernel

theorem p365_psi150 {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (0.3115103192 : ℝ) < ψ 150 ∧ ψ 150 < 0.3115105392 := by
  obtain ⟨h1, h2⟩ := p365_sandwich hψ hl 150 (by norm_num)
  rw [S150_eq, floorM150_eq] at h1
  rw [S150_eq, ceilM150_eq] at h2
  obtain ⟨q1, q2⟩ := psi150_q
  have q1' := (Rat.cast_lt (K := ℝ)).2 q1
  have q2' := (Rat.cast_lt (K := ℝ)).2 q2
  push_cast at q1' q2' h1 h2
  constructor <;> norm_num at q1' q2' ⊢ <;> linarith

theorem p365_p150 {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (97.66198038 : ℝ) < p 150 ∧ p 150 < 97.66237104 := by
  obtain ⟨h1, h2⟩ := p365_flux150 hψ hl
  rw [S1_150_eq] at h1 h2
  obtain ⟨q1, q2⟩ := p150_q
  have q1' := (Rat.cast_lt (K := ℝ)).2 q1
  have q2' := (Rat.cast_lt (K := ℝ)).2 q2
  push_cast at q1' q2' h1 h2
  constructor <;> norm_num at q1' q2' ⊢ <;> linarith

/-- The map's force ratio at 150 kpc, from ψ and its flux (solver: m² ψ ψ' R² / (G/c² · Menc)). -/
noncomputable def p365ForceRatio150 (ψ p : ℝ → ℝ) : ℝ :=
  (2e-4 : ℝ) ^ 2 * ψ 150 * p 150 / (4.7857e-17 * MilkyWay.Menc 150)

/-- **F(150 kpc), p365, Milky Way: proved.** -/
theorem p365_F150 {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (3.039432712e-2 : ℝ) < p365ForceRatio150 ψ p ∧ p365ForceRatio150 ψ p < 3.039447017e-2 := by
  obtain ⟨a1, a2⟩ := p365_sandwich hψ hl 150 (by norm_num)
  obtain ⟨b1, b2⟩ := p365_flux150 hψ hl
  obtain ⟨c1, c2⟩ := MilkyWay.menc150_bounds
  rw [S150_eq, floorM150_eq] at a1
  rw [S150_eq, ceilM150_eq] at a2
  rw [S1_150_eq] at b1 b2
  obtain ⟨q1, q2, q3, q4⟩ := F150_q
  have q1' := (Rat.cast_lt (K := ℝ)).2 q1
  have q2' := (Rat.cast_lt (K := ℝ)).2 q2
  have q3' := (Rat.cast_lt (K := ℝ)).2 q3
  have q4' := (Rat.cast_lt (K := ℝ)).2 q4
  push_cast at q1' q2' q3' q4' a1 a2 b1 b2
  set X : ℝ := (p365TrialS150 : ℝ) * p365FloorM150
  set Y : ℝ := (kapLo : ℝ) * 150 ^ 2 * p365TrialDS150
  set X' : ℝ := (p365TrialS150 : ℝ) * p365CeilM150
  set Y' : ℝ := (kapHi : ℝ) * 150 ^ 2 * p365TrialDS150
  have hM : (0 : ℝ) < 4.7857e-17 * MilkyWay.Menc 150 := by
    have : (0 : ℝ) < MilkyWay.Menc 150 := by linarith
    positivity
  have hψ0 : 0 ≤ ψ 150 := by linarith
  have hp0 : 0 ≤ p 150 := by linarith
  unfold p365ForceRatio150
  constructor
  · rw [lt_div_iff₀ hM]
    have hxy : X * Y ≤ ψ 150 * p 150 := mul_le_mul a1 b1 q4'.le hψ0
    nlinarith [c2, q1', hxy]
  · rw [div_lt_iff₀ hM]
    have hxy : ψ 150 * p 150 ≤ X' * Y' := mul_le_mul a2 b2 hp0 (by linarith)
    nlinarith [c1, q2', hxy]

end JVGPhysicsProver.Validated.Halo.P365
