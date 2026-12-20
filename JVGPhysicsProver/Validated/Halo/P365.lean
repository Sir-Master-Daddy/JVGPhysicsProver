import JVGPhysicsProver.Validated.Halo.P365Data
import JVGPhysicsProver.Validated.Halo.Assemble
import JVGPhysicsProver.Validated.Halo.MilkyWay

/-!
# Halo certificate, map point p365, Milky Way: ψ bracketed on [0, ∞) (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Map point p365 (M = 2e-4, ρ_c = 42.1697 ρ_crit), Milky Way profile of `MilkyWay` (NFW
M200 = 1e12, c = 12, Hernquist bulge 1e10 at 0.7 kpc, h = 0.674). The field equation is
ψ'' + (2/r) ψ' = μ² (A ψ + ψ³), A = ρ/ρ_c − v², with μ² and v² the rationals of `Ksub`
(`mu2_eq`, `v2_eq` state them). Existence of ψ is assumed, as for the Sun; the theorems say
where any positive solution with ψ → v = √v² must lie.

`p365_sandwich`: every such ψ lies between the certificate floor u = S (1 − ε h) and ceiling
U = S (1 + ε h), h = 1 + 30/(r + 20), ε = 3e-7, at every r ≥ 0. `p365_psi8`: at the Sun's radius,
9.493822246e-6 < ψ(8 kpc) < 9.493834047e-6 (floor and ceiling at r = 8 rounded outward to
10 significant digits).
-/

namespace JVGPhysicsProver.Validated.Halo.P365
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.Halo Filter Topology

theorem mu2_eq : Ksub.μ2 = 1 / 148.37 ^ 2 * 42.1697 / 300 * (1 / 1000 / 2e-4) ^ 2 := by
  norm_num [Ksub]
theorem v2_eq : Ksub.v2 = 1 - 0.315 / 42.1697 := by norm_num [Ksub]
theorem same_eq : Ksup.μ2 = Ksub.μ2 ∧ Ksup.v2 = Ksub.v2 ∧ Ksup.rc = Ksub.rc := by decide +kernel

/-- ρ_c = 42.1697 ρ_crit. -/
theorem rc_eq : (Ksub.rc : ℝ) = 42.1697 * MilkyWay.rhocrit := by
  rw [MilkyWay.rhocrit_eq]
  have : Ksub.rc = 42.1697 * 126.06159 := by norm_num [Ksub]
  rw [this]; push_cast; norm_num

/-- The true density term. -/
noncomputable def Atrue (r : ℝ) : ℝ := MilkyWay.rho r / (Ksub.rc : ℝ) - (Ksub.v2 : ℝ)

theorem consts_hi : Ksub.C1 = MilkyWay.C1hi ∧ Ksub.C2 = MilkyWay.C2hi ∧ Ksub.rs = MilkyWay.rslo ∧
    Ksub.ab = MilkyWay.ab := by decide +kernel
theorem consts_lo : Ksup.C1 = MilkyWay.C1lo ∧ Ksup.C2 = MilkyWay.C2lo ∧ Ksup.rs = MilkyWay.rshi ∧
    Ksup.ab = MilkyWay.ab := by decide +kernel
theorem signs : Ksub.σ = -1 ∧ Ksup.σ = 1 ∧ Ksub.ε = 3 / 10000000 ∧ Ksup.ε = 3 / 10000000 ∧
    Ksub.ah = 30 ∧ Ksup.ah = 30 ∧ Ksub.bh = 20 ∧ Ksup.bh = 20 := by decide +kernel
theorem pos_consts : 0 < Ksub.μ2 ∧ 0 < Ksub.rc ∧ 0 ≤ Ksub.rs ∧ 0 ≤ Ksub.ab ∧
    0 ≤ Ksup.rs ∧ 0 ≤ Ksup.ab := by decide +kernel

theorem rc_pos : (0 : ℝ) < Ksub.rc := by exact_mod_cast pos_consts.2.1

theorem A_le_sub {r : ℝ} (hr : 0 < r) : Atrue r ≤ Ksub.A r := by
  unfold Atrue Cst.A
  obtain ⟨h1, h2, h3, h4⟩ := consts_hi
  rw [h1, h2, h3, h4]
  have := MilkyWay.rho_le_hi hr
  gcongr
  exact rc_pos.le

theorem A_ge_sup {r : ℝ} (hr : 0 < r) : Ksup.A r ≤ Atrue r := by
  unfold Atrue Cst.A
  obtain ⟨h1, h2, h3, h4⟩ := consts_lo
  obtain ⟨_, hv, hc⟩ := same_eq
  rw [h1, h2, h3, h4, hv, hc]
  have := MilkyWay.rho_ge_lo hr
  gcongr
  exact rc_pos.le

theorem cells_ne : cells ≠ [] := by decide +kernel

theorem m_pos (K : Cst) (hK : K = Ksub ∨ K = Ksup) {r : ℝ} (hr : 0 ≤ r) : 0 < K.m r := by
  obtain ⟨s1, s2, e1, e2, a1, a2, b1, b2⟩ := signs
  have h20 : (0 : ℝ) < r + 20 := by linarith
  rcases hK with rfl | rfl
  · have : Ksub.m r = ((1 - 3 / 10000000) * (r + 20) - 30 * (3 / 10000000)) / (r + 20) := by
      unfold Cst.m; rw [s1, e1, a1, b1]; push_cast; field_simp; ring
    rw [this]; apply div_pos _ h20; nlinarith
  · unfold Cst.m; rw [s2, e2, a2, b2]; push_cast; positivity

theorem S_hd (r : ℝ) :
    HasDerivAt (Sf cells tailC) (Sf1 cells tailC r) r ∧
      HasDerivAt (Sf1 cells tailC) (Sf2 cells tailC r) r :=
  Sf_hasDerivAt cells_ne (by norm_num) joins0 joins1 joins2 r

theorem S_pos : ∀ r : ℝ, 0 ≤ r → 0 < Sf cells tailC r :=
  Sf_pos chain_ok (by rw [last_eq]; norm_num) pos_all (by rw [last_eq]; exact tail_pos)

theorem lt_sqrt_of_rat {a v : ℚ} (h0 : 0 ≤ a) (h : a ^ 2 < v) : (a : ℝ) < √(v : ℝ) := by
  rw [Real.lt_sqrt (by exact_mod_cast h0)]; exact_mod_cast h

theorem sqrt_lt_of_rat {b v : ℚ} (h0 : 0 < b) (h : v < b ^ 2) : √(v : ℝ) < b := by
  rw [Real.sqrt_lt' (by exact_mod_cast h0)]; exact_mod_cast h

theorem far_lo : (peQ tailC 0 * (1 + Ksub.σ * Ksub.ε)) ^ 2 < Ksub.v2 ∧
    0 ≤ peQ tailC 0 * (1 + Ksub.σ * Ksub.ε) := by decide +kernel
theorem far_hi : Ksub.v2 < (peQ tailC 0 * (1 + Ksup.σ * Ksup.ε)) ^ 2 ∧
    0 < peQ tailC 0 * (1 + Ksup.σ * Ksup.ε) := by decide +kernel

theorem pe_tail0 : pe tailC 0 = ((peQ tailC 0 : ℚ) : ℝ) := by
  rw [← pe_cast]; push_cast; rfl

/-- **The p365 Milky Way sandwich.** Any positive solution ψ of the p365 field equation in the
Milky Way model that tends to v = √v² lies between the certificate floor and ceiling at every
r ≥ 0. -/
theorem p365_sandwich {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    ∀ r : ℝ, 0 ≤ r →
      Sf cells tailC r * Ksub.m r ≤ ψ r ∧ ψ r ≤ Sf cells tailC r * Ksup.m r := by
  have hμ : (0 : ℝ) < Ksub.μ2 := by exact_mod_cast pos_consts.1
  obtain ⟨s1, s2, e1, e2, a1, a2, b1, b2⟩ := signs
  have hbh1 : 0 < Ksub.bh := by rw [b1]; norm_num
  have hbh2 : 0 < Ksup.bh := by rw [b2]; norm_num
  have hrc : Ksub.rc ≠ 0 := pos_consts.2.1.ne'
  have hB : 0 < lastB 0 cells := by rw [last_eq]; norm_num
  -- floor
  have Fu := cert_flux Ksub hbh1 S_hd
    (fun r hr => mul_pos (S_pos r hr) (m_pos Ksub (Or.inl rfl) hr))
  have resu := res_of_cert Ksub 1 (Or.inl rfl) hbh1.le pos_consts.2.2.1 pos_consts.2.2.2.1 hrc
    cells tailC tailSub chain_ok sub_all hB (by rw [last_eq]; exact tail_sub)
  have hsub' : ∀ r, 0 < r → (Ksub.μ2 : ℝ) * r ^ 2 * (Ksub.A r * (Sf cells tailC r * Ksub.m r)
      + (Sf cells tailC r * Ksub.m r) ^ 3) ≤
      r ^ 2 * (Sf2 cells tailC r * Ksub.m r + 2 * Sf1 cells tailC r * Ksub.m1 r
        + Sf cells tailC r * Ksub.m2 r) + 2 * r * (Sf1 cells tailC r * Ksub.m r
        + Sf cells tailC r * Ksub.m1 r) := by
    intro r hr
    have := resu r hr
    rw [res_eq] at this; push_cast at this
    unfold Sf Sf1 Sf2; linarith
  have hsub := sub_of_denser hμ (A := Atrue) (fun r hr => A_le_sub hr)
    (fun r hr => mul_pos (S_pos r hr) (m_pos Ksub (Or.inl rfl) hr)) hsub'
  have hul := cert_tendsto Ksub (L := cells) (Tc := tailC) chain_ok
  have hlo : pe tailC 0 * (1 + (Ksub.σ : ℝ) * Ksub.ε) < √(Ksub.v2 : ℝ) := by
    rw [pe_tail0]
    have := lt_sqrt_of_rat far_lo.2 far_lo.1
    push_cast at this; exact this
  -- ceiling
  have FU := cert_flux Ksup hbh2 S_hd
    (fun r hr => mul_pos (S_pos r hr) (m_pos Ksup (Or.inr rfl) hr))
  have hrc2 : Ksup.rc ≠ 0 := by rw [same_eq.2.2]; exact hrc
  have hbh2' : 0 ≤ Ksup.bh := hbh2.le
  have resU := res_of_cert Ksup (-1) (Or.inr rfl) hbh2' pos_consts.2.2.2.2.1
    pos_consts.2.2.2.2.2 hrc2 cells tailC tailSup chain_ok sup_all hB
    (by rw [last_eq]; exact tail_sup)
  have hsup' : ∀ r, 0 < r →
      r ^ 2 * (Sf2 cells tailC r * Ksup.m r + 2 * Sf1 cells tailC r * Ksup.m1 r
        + Sf cells tailC r * Ksup.m2 r) + 2 * r * (Sf1 cells tailC r * Ksup.m r
        + Sf cells tailC r * Ksup.m1 r) ≤
      (Ksub.μ2 : ℝ) * r ^ 2 * (Ksup.A r * (Sf cells tailC r * Ksup.m r)
      + (Sf cells tailC r * Ksup.m r) ^ 3) := by
    intro r hr
    have := resU r hr
    rw [res_eq, same_eq.1] at this; push_cast at this
    unfold Sf Sf1 Sf2; linarith
  have hsup := sup_of_thinner hμ (A := Atrue) (fun r hr => A_ge_sup hr)
    (fun r hr => mul_pos (S_pos r hr) (m_pos Ksup (Or.inr rfl) hr)) hsup'
  have hUl := cert_tendsto Ksup (L := cells) (Tc := tailC) chain_ok
  have hhi : √(Ksub.v2 : ℝ) < pe tailC 0 * (1 + (Ksup.σ : ℝ) * Ksup.ε) := by
    rw [pe_tail0]
    have := sqrt_lt_of_rat far_hi.2 far_hi.1
    push_cast at this; exact this
  intro r hr
  exact ⟨below_of_limits hμ Atrue hψ Fu hsub hl hul hlo r hr,
    above_of_limits hμ Atrue hψ FU hsup hl hUl hhi r hr⟩

/-- Exact value of the trial field at r = 8 kpc and the floor/ceiling factors there. -/
theorem S8 : Sf cells tailC 8 = ((splQ cells (fun q => peQ tailC q⁻¹) 8 : ℚ) : ℝ) := by
  have := spl_cast (T := fun x => pe tailC x⁻¹) (Tq := fun q => peQ tailC q⁻¹)
    (fun q => by
      show pe tailC (q : ℝ)⁻¹ = ((peQ tailC q⁻¹ : ℚ) : ℝ)
      rw [← pe_cast]; push_cast; rfl) 8 cells
  unfold Sf; push_cast at this; exact this

theorem m8 (K : Cst) : K.m 8 = ((1 + K.σ * K.ε + K.σ * K.ε * K.ah / (8 + K.bh) : ℚ) : ℝ) := by
  unfold Cst.m; push_cast; ring

theorem psi8_q :
    (9493822246 / 1000000000000000 : ℚ) < splQ cells (fun q => peQ tailC q⁻¹) 8 *
      (1 + Ksub.σ * Ksub.ε + Ksub.σ * Ksub.ε * Ksub.ah / (8 + Ksub.bh)) ∧
    splQ cells (fun q => peQ tailC q⁻¹) 8 *
      (1 + Ksup.σ * Ksup.ε + Ksup.σ * Ksup.ε * Ksup.ah / (8 + Ksup.bh)) < (9493834047 / 1000000000000000 : ℚ) := by
  decide +kernel

/-- **ψ at the Sun's radius, p365, Milky Way.** -/
theorem p365_psi8 {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (9.493822246e-6 : ℝ) < ψ 8 ∧ ψ 8 < 9.493834047e-6 := by
  obtain ⟨h1, h2⟩ := p365_sandwich hψ hl 8 (by norm_num)
  rw [S8, m8] at h1
  rw [S8, m8] at h2
  obtain ⟨q1, q2⟩ := psi8_q
  have q1' := (Rat.cast_lt (K := ℝ)).2 q1
  have q2' := (Rat.cast_lt (K := ℝ)).2 q2
  push_cast at q1' q2' h1 h2
  constructor <;> norm_num at q1' q2' ⊢ <;> linarith

end JVGPhysicsProver.Validated.Halo.P365
