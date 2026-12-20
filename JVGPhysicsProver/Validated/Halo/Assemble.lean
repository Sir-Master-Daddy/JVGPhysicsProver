import JVGPhysicsProver.Validated.Halo.Cover
import JVGPhysicsProver.Validated.Halo.Sandwich

/-!
# Halo certificates H3f: the certificate field as a comparison function (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

From cells `L` and a tail `Tc`, `Sf` is the joined trial field (C² by the exact join checks),
and `u = Sf · m` the floor or ceiling. `cert_flux` packages u in the `Flux` form the comparison
theorems of `Sandwich` take; `cert_tendsto` gives its far value Tc(0)·(1 + σε); `res_eq` shows
the residual sign of `Cover.res_of_cert` is exactly the sub/super inequality of `Sandwich`.
-/

namespace JVGPhysicsProver.Validated.Halo
open JVGPhysicsProver.Validated Filter Topology Set

noncomputable def Sf (L : List Seg) (Tc : List ℚ) : ℝ → ℝ := spl L (fun x => pe Tc x⁻¹)
noncomputable def Sf1 (L : List Seg) (Tc : List ℚ) : ℝ → ℝ :=
  spl (L.map Seg.d) (fun x => pe (tailD Tc) x⁻¹)
noncomputable def Sf2 (L : List Seg) (Tc : List ℚ) : ℝ → ℝ :=
  spl ((L.map Seg.d).map Seg.d) (fun x => pe (tailD (tailD Tc)) x⁻¹)

theorem pe_continuous (c : List ℚ) : Continuous (pe c) :=
  continuous_iff_continuousAt.2 fun x => (pe_hasDerivAt c x).continuousAt

theorem tail_val {c : List ℚ} {B : ℚ} (_hB : 0 < B) :
    (fun x : ℝ => pe c x⁻¹) (B : ℝ) = ((peQ c (1 / B) : ℚ) : ℝ) := by
  simp only
  rw [← pe_cast]; push_cast; rw [one_div]

/-- The joined trial field is twice differentiable everywhere. -/
theorem Sf_hasDerivAt {L : List Seg} {Tc : List ℚ} {B : ℚ} (hL : L ≠ []) (hB : 0 < B)
    (j0 : joinsB (peQ Tc (1 / B)) B L = true)
    (j1 : joinsB (peQ (tailD Tc) (1 / B)) B (L.map Seg.d) = true)
    (j2 : joinsB (peQ (tailD (tailD Tc)) (1 / B)) B ((L.map Seg.d).map Seg.d) = true) (r : ℝ) :
    HasDerivAt (Sf L Tc) (Sf1 L Tc r) r ∧ HasDerivAt (Sf1 L Tc) (Sf2 L Tc r) r := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hT : ∀ (c : List ℚ) (x : ℝ), (B : ℝ) ≤ x →
      HasDerivAt (fun x => pe c x⁻¹) (pe (tailD c) x⁻¹) x :=
    fun c x hx => tail_hasDerivAt c (by linarith)
  have J0 := joins_of_B (T := fun x => pe Tc x⁻¹) (tail_val hB) L j0
  have J1 := joins_of_B (T := fun x => pe (tailD Tc) x⁻¹) (tail_val hB) _ j1
  have J2 := joins_of_B (T := fun x => pe (tailD (tailD Tc)) x⁻¹) (tail_val hB) _ j2
  have hL1 : L.map Seg.d ≠ [] := by simpa using hL
  exact ⟨spl_hasDerivAt (hT Tc) L hL J0 J1 r, spl_hasDerivAt (hT (tailD Tc)) _ hL1 J1 J2 r⟩

theorem m_hasDerivAt (K : Cst) {r : ℝ} (hr : 0 < r + K.bh) :
    HasDerivAt K.m (K.m1 r) r ∧ HasDerivAt K.m1 (K.m2 r) r := by
  have hne : r + (K.bh : ℝ) ≠ 0 := hr.ne'
  have h0 : HasDerivAt (fun x : ℝ => x + K.bh) 1 r := (hasDerivAt_id r).add_const _
  constructor
  · have h := ((hasDerivAt_const r (((K.σ : ℝ) * K.ε * K.ah))).div h0 hne).const_add
      (1 + (K.σ : ℝ) * K.ε)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    simp only [Cst.m1]; field_simp; ring
  · have h := (hasDerivAt_const r (-((K.σ : ℝ) * K.ε * K.ah))).div (h0.pow 2) (pow_ne_zero 2 hne)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    simp only [Cst.m2, Pi.pow_apply]; field_simp; ring

/-- The residual is the sub/super inequality of `Sandwich`. -/
theorem res_eq (K : Cst) (r a b c : ℝ) :
    K.res r a b c = (r ^ 2 * (c * K.m r + 2 * b * K.m1 r + a * K.m2 r) + 2 * r * (b * K.m r + a * K.m1 r))
      - K.μ2 * r ^ 2 * (K.A r * (a * K.m r) + (a * K.m r) ^ 3) := rfl

/-- **The certificate field in flux form.** -/
theorem cert_flux (K : Cst) (hbh : 0 < K.bh) {S S1 S2 : ℝ → ℝ}
    (hS : ∀ r, HasDerivAt S (S1 r) r ∧ HasDerivAt S1 (S2 r) r)
    (hpos : ∀ r, 0 ≤ r → 0 < S r * K.m r) :
    Flux (fun r => S r * K.m r) (fun r => r ^ 2 * (S1 r * K.m r + S r * K.m1 r))
      (fun r => r ^ 2 * (S2 r * K.m r + 2 * S1 r * K.m1 r + S r * K.m2 r)
        + 2 * r * (S1 r * K.m r + S r * K.m1 r)) := by
  have hbh' : (0 : ℝ) < K.bh := by exact_mod_cast hbh
  have hu : ∀ r, 0 ≤ r → HasDerivAt (fun r => S r * K.m r) (S1 r * K.m r + S r * K.m1 r) r :=
    fun r hr => (hS r).1.mul (m_hasDerivAt K (by linarith)).1
  have hP : ∀ r, 0 ≤ r → HasDerivAt (fun r => r ^ 2 * (S1 r * K.m r + S r * K.m1 r))
      (r ^ 2 * (S2 r * K.m r + 2 * S1 r * K.m1 r + S r * K.m2 r)
        + 2 * r * (S1 r * K.m r + S r * K.m1 r)) r := by
    intro r hr
    obtain ⟨hm, hm1⟩ := m_hasDerivAt K (r := r) (by linarith)
    have h := ((hasDerivAt_id r).mul (hasDerivAt_id r)).mul (((hS r).2.mul hm).add ((hS r).1.mul hm1))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp only [Pi.mul_apply, Pi.add_apply, id]; ring
    · simp only [Pi.mul_apply, Pi.add_apply, id]; ring
  refine ⟨fun r hr => (hu r hr).continuousAt.continuousWithinAt,
    fun r hr => (hP r hr).continuousAt.continuousWithinAt, fun r hr => ?_,
    fun r hr => hP r hr.le, by simp, hpos⟩
  convert hu r hr.le using 1
  field_simp

theorem lastB_ge : ∀ (L : List Seg) (a0 : ℚ), chainB a0 L = true → a0 ≤ lastB a0 L
  | [], _, _ => le_rfl
  | s :: rest, a0, h => by
      simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hab⟩, hc⟩ := h
      have := lastB_ge rest s.b hc
      simp only [lastB]; linarith

theorem spl_eq_tail {T : ℝ → ℝ} : ∀ (L : List Seg) (a0 : ℚ), chainB a0 L = true →
    ∀ r : ℝ, (lastB a0 L : ℝ) < r → spl L T r = T r
  | [], _, _, r, _ => rfl
  | s :: rest, a0, h, r, hr => by
      simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hab⟩, hc⟩ := h
      have hge : (s.b : ℝ) ≤ lastB s.b rest := by exact_mod_cast lastB_ge rest s.b hc
      have hr' : ¬ r ≤ (s.b : ℝ) := by simp only [lastB] at hr; intro h'; linarith
      simp only [spl, hr', ite_false]
      exact spl_eq_tail rest s.b hc r hr

/-- **Far value of the certificate field.** -/
theorem cert_tendsto (K : Cst) {L : List Seg} {Tc : List ℚ}
    (hc : chainB 0 L = true) :
    Tendsto (fun r => Sf L Tc r * K.m r) atTop
      (𝓝 (pe Tc 0 * (1 + (K.σ : ℝ) * K.ε))) := by
  have h1 : Tendsto (fun r : ℝ => pe Tc r⁻¹) atTop (𝓝 (pe Tc 0)) :=
    ((pe_continuous Tc).tendsto 0).comp tendsto_inv_atTop_zero
  have h1' : Tendsto (Sf L Tc) atTop (𝓝 (pe Tc 0)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop ((lastB 0 L : ℚ) : ℝ)] with r hr
    exact (spl_eq_tail (T := fun x => pe Tc x⁻¹) L 0 hc r hr).symm
  have h2 : Tendsto K.m atTop (𝓝 (1 + (K.σ : ℝ) * K.ε)) := by
    have : Tendsto (fun r : ℝ => (K.σ : ℝ) * K.ε * K.ah / (r + K.bh)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h3 := this.const_add (1 + (K.σ : ℝ) * K.ε)
    rw [add_zero] at h3
    exact h3.congr' (Eventually.of_forall fun x => rfl)
  exact h1'.mul h2

/-- Exact evaluation of a joined function at a rational point. -/
def splQ : List Seg → (ℚ → ℚ) → ℚ → ℚ
  | [], T, r => T r
  | s :: rest, T, r => if r ≤ s.b then peQ s.c (r - s.a) else splQ rest T r

theorem spl_cast {T : ℝ → ℝ} {Tq : ℚ → ℚ} (hT : ∀ q : ℚ, T q = Tq q) (r : ℚ) :
    ∀ L : List Seg, spl L T r = splQ L Tq r
  | [] => hT r
  | s :: rest => by
      by_cases h : r ≤ s.b
      · have h' : (r : ℝ) ≤ s.b := by exact_mod_cast h
        simp only [spl, splQ, h, h', ite_true]; rw [← pe_cast]; push_cast; rfl
      · have h' : ¬ (r : ℝ) ≤ s.b := by exact_mod_cast h
        simp only [spl, splQ, h, h', ite_false]; exact spl_cast hT r rest

/-- Positivity of the joined field on [0, ∞) from exact per-cell and tail checks. -/
theorem Sf_pos {L : List Seg} {Tc PT : List ℚ} (hc : chainB 0 L = true)
    (hB : 0 < lastB 0 L)
    (hcells : ∀ s ∈ L, ∃ P, coverB s.c (s.b - s.a) P = true)
    (htail : coverB Tc (1 / lastB 0 L) PT = true) : ∀ r : ℝ, 0 ≤ r → 0 < Sf L Tc r := by
  intro r hr
  have hB' : (0 : ℝ) < lastB 0 L := by exact_mod_cast hB
  refine spl_forall (T' := fun _ => 0) (T'' := fun _ => 0) (fun _ S0 _ _ => 0 < S0) L 0 hc
    ?_ ?_ r (by exact_mod_cast hr)
  · intro s hs t h0 h1
    obtain ⟨P, hP⟩ := hcells s hs
    exact coverB_sound P hP t h0 (by push_cast; linarith)
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hB' hx
    refine coverB_sound PT htail x⁻¹ (inv_pos.2 hx0).le ?_
    push_cast; rw [one_div]; exact inv_anti₀ hB' hx

end JVGPhysicsProver.Validated.Halo
