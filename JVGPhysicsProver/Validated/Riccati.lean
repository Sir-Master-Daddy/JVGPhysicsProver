import JVGPhysicsProver.Validated.LECert

/-!
# Riccati enclosures for a linear radial field (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The Sun's linear screening problem, in flux form p = r²u', p' = r² g u, grows like e^{500}
across the core at the strongest map mass, so a Grönwall enclosure of u is hopeless. Its log
slope v = p/(r²u) = u'/u instead obeys the Riccati equation v' = g − v² − 2v/r, which pulls
nearby solutions together; polynomial upper and lower solutions then bracket v tightly.

* `pcomp`/`pe_pcomp`: composition of rational polynomials (used to re-expand θ on a u-cell).
* `plow`/`plow_le`: a lower bound of a polynomial on [0, h] that keeps the linear part exact.
* `ricPoly`, `ric_upper`, `ric_lower`: on a cell [a, a + h], if (a+t)(w' − g⁺ + w²) + 2w > 0
  with g ≤ g⁺ and v(a) ≤ w(0), then v ≤ w on the cell (and the mirror statement); Mathlib's
  `image_le_of_deriv_right_lt_deriv_boundary'`.
* `ric_of_linear`: the log slope of a positive solution of the linear problem obeys the
  Riccati equation.
* `ric_start`: near the centre, with 0 ≤ g ≤ F on (0, r₀), 0 ≤ v(r₀) ≤ F r₀/3.
-/

namespace JVGPhysicsProver.Validated
open Set

/-! ## Polynomial tools -/

/-- Composition c ∘ g. -/
def pcomp (c g : List ℚ) : List ℚ := c.foldr (fun a acc => padd [a] (pmul g acc)) []

theorem pe_pcomp (c g : List ℚ) (x : ℝ) : pe (pcomp c g) x = pe c (pe g x) := by
  induction c with
  | nil => simp [pcomp, pe]
  | cons a t ih =>
    show pe (padd [a] (pmul g (pcomp t g))) x = _
    rw [pe_padd, pe_pmul, ih]; simp [pe]

/-- Lower bound on [0, h]: min(c₀, c₀ + c₁h) − h²·Σ|c_{k+2}|h^k. -/
def plow (c : List ℚ) (h : ℚ) : ℚ :=
  match c with
  | c0 :: c1 :: s => min c0 (c0 + c1 * h) - h * h * peQ (pabs s) h
  | [c0] => c0
  | [] => 0

theorem plow_le (c : List ℚ) {t : ℝ} {h : ℚ} (ht : 0 ≤ t) (hth : t ≤ h) :
    (plow c h : ℝ) ≤ pe c t := by
  match c with
  | [] => simp [plow, pe]
  | [c0] => simp [plow, pe]
  | c0 :: c1 :: s =>
    simp only [plow, pe]
    push_cast
    have hb := abs_pe_le s ht hth
    rw [pe_pabs_cast] at hb
    have hlin : min (c0 : ℝ) (c0 + c1 * h) ≤ c0 + c1 * t := by
      rcases le_or_gt 0 (c1 : ℝ) with hc | hc
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have hP : 0 ≤ ((peQ (pabs s) h : ℚ) : ℝ) := by
      rw [← pe_pabs_cast]; exact pe_pabs_nonneg s (ht.trans hth)
    have hq : -(t * t * ((peQ (pabs s) h : ℚ) : ℝ)) ≤ t * t * pe s t := by
      have := neg_abs_le (pe s t)
      have htt : 0 ≤ t * t := mul_self_nonneg t
      nlinarith
    have hhh : t * t * ((peQ (pabs s) h : ℚ) : ℝ) ≤ h * h * ((peQ (pabs s) h : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_self_le_mul_self ht hth) hP
    nlinarith

/-- (a + t)(w' − f + w²) + 2w as a polynomial in t. -/
def ricPoly (a : ℚ) (w f : List ℚ) : List ℚ :=
  padd (pmul [a, 1] (padd (padd (pd w) (psmul (-1) f)) (pmul w w))) (psmul 2 w)

theorem pe_ricPoly (a : ℚ) (w f : List ℚ) (t : ℝ) :
    pe (ricPoly a w f) t = (a + t) * (pe (pd w) t - pe f t + pe w t ^ 2) + 2 * pe w t := by
  simp only [ricPoly, pe_padd, pe_pmul, pe_psmul, pe]; push_cast; ring

/-! ## One cell -/

/-- **Upper solution on a cell.** -/
theorem ric_upper {v g : ℝ → ℝ} {a h : ℚ} {w fhi : List ℚ} (ha : 0 < (a : ℝ))
    (hvc : ContinuousOn v (Icc (a : ℝ) (a + h)))
    (hvd : ∀ x ∈ Ico (a : ℝ) (a + h), HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x)
    (hg : ∀ x ∈ Ico (a : ℝ) (a + h), g x ≤ pe fhi (x - a))
    (hS : 0 < plow (ricPoly a w fhi) h) (h0 : v a ≤ pe w 0) :
    ∀ x ∈ Icc (a : ℝ) (a + h), v x ≤ pe w (x - a) := by
  intro x hx
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => g x - v x ^ 2 - 2 * v x / x)
    hvc (fun x hx => (hvd x hx).hasDerivWithinAt) (B := fun x => pe w (x - a))
    (B' := fun x => pe (pd w) (x - a)) (by simpa using h0)
    (fun y _ => (hasDerivAt_shift w a y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_shift w a y).hasDerivWithinAt) ?_ hx
  intro y hy hvy
  have hy0 : 0 < y := ha.trans_le hy.1
  have hpos := plow_le (ricPoly a w fhi) (h := h) (t := y - a) (sub_nonneg.2 hy.1)
    (by linarith [hy.2])
  rw [pe_ricPoly, show (a : ℝ) + (y - a) = y by ring] at hpos
  have hS' : (0 : ℝ) < plow (ricPoly a w fhi) h := by exact_mod_cast hS
  have hgy := hg y hy
  rw [hvy]
  set B := pe w (y - a); set B' := pe (pd w) (y - a); set F := pe fhi (y - a)
  have key : 0 < y * (B' - F + B ^ 2) + 2 * B := by linarith
  have e : B' - (F - B ^ 2 - 2 * B / y) = (y * (B' - F + B ^ 2) + 2 * B) / y := by
    field_simp; ring
  have : 0 < B' - (F - B ^ 2 - 2 * B / y) := by rw [e]; positivity
  linarith

/-- **Lower solution on a cell.** -/
theorem ric_lower {v g : ℝ → ℝ} {a h : ℚ} {z flo : List ℚ} (ha : 0 < (a : ℝ))
    (hvc : ContinuousOn v (Icc (a : ℝ) (a + h)))
    (hvd : ∀ x ∈ Ico (a : ℝ) (a + h), HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x)
    (hg : ∀ x ∈ Ico (a : ℝ) (a + h), pe flo (x - a) ≤ g x)
    (hS : 0 < plow (psmul (-1) (ricPoly a z flo)) h) (h0 : pe z 0 ≤ v a) :
    ∀ x ∈ Icc (a : ℝ) (a + h), pe z (x - a) ≤ v x := by
  intro x hx
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => pe (pd z) (x - a))
    (fun y _ => (hasDerivAt_shift z a y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_shift z a y).hasDerivWithinAt) (B := v)
    (B' := fun x => g x - v x ^ 2 - 2 * v x / x) (by simpa using h0) hvc
    (fun y hy => (hvd y hy).hasDerivWithinAt) ?_ hx
  intro y hy hvy
  have hy0 : 0 < y := ha.trans_le hy.1
  have hpos := plow_le (psmul (-1) (ricPoly a z flo)) (h := h) (t := y - a) (sub_nonneg.2 hy.1)
    (by linarith [hy.2])
  rw [pe_psmul, pe_ricPoly, show (a : ℝ) + (y - a) = y by ring] at hpos
  have hS' : (0 : ℝ) < plow (psmul (-1) (ricPoly a z flo)) h := by exact_mod_cast hS
  have hgy := hg y hy
  rw [← hvy]
  set B := pe z (y - a); set B' := pe (pd z) (y - a); set F := pe flo (y - a)
  push_cast at hpos
  have key : y * (B' - F + B ^ 2) + 2 * B < 0 := by linarith
  have e : (F - B ^ 2 - 2 * B / y) - B' = -(y * (B' - F + B ^ 2) + 2 * B) / y := by
    field_simp; ring
  have : 0 < (F - B ^ 2 - 2 * B / y) - B' := by
    rw [e]; apply div_pos _ hy0; linarith
  linarith

/-! ## From the linear problem to the Riccati equation -/

/-- The log slope v = p/(r²u) of a positive solution of p = r²u', p' = r² g u obeys
v' = g − v² − 2v/r. -/
theorem ric_of_linear {u p q g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hu : 0 < u r)
    (hud : HasDerivAt u (p r / r ^ 2) r) (hpd : HasDerivAt p (q r) r)
    (hq : q r = r ^ 2 * g r * u r) :
    HasDerivAt (fun x => p x / (x ^ 2 * u x))
      (g r - (p r / (r ^ 2 * u r)) ^ 2 - 2 * (p r / (r ^ 2 * u r)) / r) r := by
  have hden : r ^ 2 * u r ≠ 0 := by positivity
  have h := hpd.div ((hasDerivAt_pow 2 r).mul hud) hden
  have e : (p / ((fun x => x ^ 2) * u)) = (fun x => p x / (x ^ 2 * u x)) := by
    funext x; simp [Pi.mul_apply, Pi.div_apply]
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [hq]
  field_simp
  ring

/-- **Start near the centre.** If 0 ≤ g ≤ F on (0, r₀) and u > 0, then
0 ≤ v(r₀) ≤ F r₀/3. -/
theorem ric_start {u p q g : ℝ → ℝ} {r0 F : ℝ} (hr0 : 0 < r0)
    (huc : ContinuousOn u (Icc 0 r0)) (hpc : ContinuousOn p (Icc 0 r0))
    (hud : ∀ r ∈ Ioo 0 r0, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo 0 r0, HasDerivAt p (q r) r)
    (hq : ∀ r ∈ Ioo 0 r0, q r = r ^ 2 * g r * u r)
    (hg0 : ∀ r ∈ Ioo 0 r0, 0 ≤ g r) (hgF : ∀ r ∈ Ioo 0 r0, g r ≤ F)
    (hup : ∀ r ∈ Icc 0 r0, 0 < u r) (hp0 : p 0 = 0) :
    0 ≤ p r0 / (r0 ^ 2 * u r0) ∧ p r0 / (r0 ^ 2 * u r0) ≤ F * r0 / 3 := by
  have hF : 0 ≤ F := (hg0 (r0 / 2) ⟨by linarith, by linarith⟩).trans
    (hgF (r0 / 2) ⟨by linarith, by linarith⟩)
  have hqn : ∀ r ∈ Ioo 0 r0, 0 ≤ q r := fun r hr => by
    rw [hq r hr]; have := hg0 r hr; have := hup r (Ioo_subset_Icc_self hr); positivity
  have hpm : MonotoneOn p (Icc 0 r0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r0) hpc
    · intro x hx; rw [interior_Icc] at hx
      exact (hpd x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hpd x hx).deriv]; exact hqn x hx
  have hpn : ∀ r ∈ Icc 0 r0, 0 ≤ p r := fun r hr => by
    have := hpm (left_mem_Icc.mpr hr0.le) hr hr.1; rwa [hp0] at this
  have hum : MonotoneOn u (Icc 0 r0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r0) huc
    · intro x hx; rw [interior_Icc] at hx
      exact (hud x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hud x hx).deriv]; have := hpn x (Ioo_subset_Icc_self hx); positivity
  have hr0I : r0 ∈ Icc 0 r0 := right_mem_Icc.mpr hr0.le
  have hu0 := hup r0 hr0I
  -- G(r) = F u(r0) r³/3 − p(r) is nondecreasing on [0, r0]
  have hGm : MonotoneOn (fun r => F * u r0 * r ^ 3 / 3 - p r) (Icc 0 r0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r0)
    · exact ((continuousOn_const.mul (continuousOn_pow 3)).div_const 3).sub hpc
    · intro x hx; rw [interior_Icc] at hx
      exact ((((hasDerivAt_pow 3 x).const_mul (F * u r0)).div_const 3).sub
        (hpd x hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd := (((hasDerivAt_pow 3 x).const_mul (F * u r0)).div_const 3).sub (hpd x hx)
      show 0 ≤ deriv ((fun x => F * u r0 * x ^ 3 / 3) - p) x
      rw [hd.deriv, hq x hx]
      have hux : u x ≤ u r0 := hum (Ioo_subset_Icc_self hx) hr0I hx.2.le
      have hux0 := hup x (Ioo_subset_Icc_self hx)
      have hgx := hgF x hx
      have hg0x := hg0 x hx
      have : g x * u x ≤ F * u r0 := by
        calc g x * u x ≤ F * u x := mul_le_mul_of_nonneg_right hgx hux0.le
          _ ≤ F * u r0 := mul_le_mul_of_nonneg_left hux hF
      push_cast
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith [mul_le_mul_of_nonneg_left this hx2]
  have hG := hGm (left_mem_Icc.mpr hr0.le) hr0I hr0.le
  simp only [hp0] at hG
  have hpr : p r0 ≤ F * u r0 * r0 ^ 3 / 3 := by
    have : (0:ℝ) ^ 3 = 0 := by norm_num
    simp [this] at hG; linarith
  refine ⟨div_nonneg (hpn r0 hr0I) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc p r0 ≤ F * u r0 * r0 ^ 3 / 3 := hpr
    _ = F * r0 / 3 * (r0 ^ 2 * u r0) := by ring

end JVGPhysicsProver.Validated
