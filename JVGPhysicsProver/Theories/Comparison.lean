import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import JVGPhysicsProver.Theories.Screening

/-!
# A comparison principle for the symmetron field equation (Dec 4, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The solvers find the static, spherically symmetric symmetron field ψ = φ/φ₀ from

  ψ'' + (2/r) ψ' = μ² [ A(r) ψ + ψ³ ],   A(r) = ρ(r)/ρ_c − 1,

and the Lean map so far *trusts* their output. This file is the first step to removing that
trust: a two-sided comparison principle.

* A **subsolution** u satisfies u'' + (2/r)u' ≥ μ²(A u + u³); a **supersolution** U the
  reverse inequality. If both are positive, and u ≤ U at the outer edge and at the inner edge
  (or the inner edge is the centre r = 0), then u ≤ U everywhere in between
  (`comparison`).
* The density profile A(r) is arbitrary: it cancels out of the proof. So the theorem holds
  for every galaxy, star or planet model the solvers use.
* The proof is first-order (no second-derivative test): with v = u/U, the Picone-type
  quantity W = r²(U u' − u U') = r² U² v' satisfies W' = r²(U·Lu − u·LU) ≥ μ² r² u U (u² − U²),
  which is positive wherever u > U. At the place where v is largest, W ≥ 0, so W grows,
  v grows, and v was not largest after all (`no_excess`).

Consequences proved here:
* `apriori_le_one`: every positive solution with ψ ≤ 1 at the outer edge stays ≤ 1, for any
  density ρ ≥ 0 (A ≥ −1).
* `unique_positive`: two positive solutions with the same edge values are equal, so "the"
  field the solver approximates is well defined.

* `sphere_sandwich`: inside a uniform sphere the full nonlinear field lies between two exact
  linear profiles sinh(κr)/r with κ² = μ²ρ/ρ_c (the solvers' linearization) and
  κ'² = μ²(ρ − ρ_c)/ρ_c. For a planet ρ_c/ρ is tiny, so the linearization the screening
  charges rest on is exact to that order.

* `sphere_slope`, `sphere_charge`: the sandwich touches the field at the surface, so the
  surface flux is squeezed too; matched to the exterior ψ_bg − C/r it gives
  (κ'²/κ²)Q(κ') ≤ C/C_u ≤ Q(κ), with Q = `Screening.screenCharge`.
* `linear_charge_exact`: (1 − ρ_c/ρ)·Q(κ) ≤ C/C_u ≤ Q(κ). The linearized charge every
  screening number rests on is an upper bound on the true one and is exact to relative order
  ρ_c/ρ (for the Earth or Moon, ρ_c/ρ is far below any quoted digit).

* `profile_sandwich`, `profile_slope`, `profile_charge` (any density profile): the true
  field lies between the linear solution with ρ (the one the solvers integrate, e.g.
  `Q_polytrope` for the Sun) and the linear solution with ρ − ρ_c; its charge lies between
  their charges `linCharge`. Linearizing never underestimates a body's charge.

What is NOT yet here: (1) a certified numerical solution of the Sun's linear problems (to put
numbers on `profile_charge`) and explicit sub- and supersolutions for the galaxy halo
models, the certificate step that turns each map point's
solver output into a proved interval; (2) existence of the solution (a standard
sub/supersolution result, assumed).
-/

namespace JVGPhysicsProver.Theories.Comparison
open Set Filter Topology

/-! ## The abstract step: no interior excess -/

/-- If W = c·v' with c > 0, W is continuous, W grows wherever v > 1, v ≤ 1 at the right end,
and at the left end either v ≤ 1 or W ≥ 0, then v ≤ 1 on the whole interval. -/
theorem no_excess {a b : ℝ} (hab : a < b) {v v' W W' c : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (hvd : ∀ r ∈ Ioo a b, HasDerivAt v (v' r) r)
    (hW : ContinuousOn W (Icc a b))
    (hWd : ∀ r ∈ Ioo a b, 1 < v r → HasDerivAt W (W' r) r ∧ 0 < W' r)
    (hWv : ∀ r ∈ Ioo a b, W r = c r * v' r) (hc : ∀ r ∈ Ioo a b, 0 < c r)
    (hb : v b ≤ 1) (ha : v a ≤ 1 ∨ 0 ≤ W a) :
    ∀ r ∈ Icc a b, v r ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, hr1, hvr1⟩ := hcon
  obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hv
  have hv0 : 1 < v r0 := lt_of_lt_of_le hvr1 (hmax hr1)
  -- r0 is not the right end
  have hr0b : r0 < b := by
    rcases eq_or_lt_of_le hr0.2 with h | h
    · rw [h] at hv0; linarith
    · exact h
  -- W ≥ 0 at r0
  have hW0 : 0 ≤ W r0 := by
    rcases eq_or_lt_of_le hr0.1 with h | h
    · subst h
      rcases ha with ha | ha
      · linarith
      · exact ha
    · have hin : r0 ∈ Ioo a b := ⟨h, hr0b⟩
      have hloc : IsLocalMax v r0 := hmax.isLocalMax (Icc_mem_nhds h hr0b)
      have hz : v' r0 = 0 := hloc.hasDerivAt_eq_zero (hvd r0 hin)
      rw [hWv r0 hin, hz, mul_zero]
  -- v > 1 on a short interval to the right of r0
  have hev : ∀ᶠ r in 𝓝[Ici r0] r0, 1 < v r := by
    have hcw : ContinuousWithinAt v (Icc r0 b) r0 :=
      (hv r0 hr0).mono (Icc_subset_Icc hr0.1 le_rfl)
    have h1 : ∀ᶠ r in 𝓝[Icc r0 b] r0, 1 < v r := hcw.eventually (lt_mem_nhds hv0)
    rwa [nhdsWithin_Icc_eq_nhdsGE hr0b] at h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hu' : r0 < u := hu
  -- choose t strictly between r0 and min u b
  obtain ⟨t, hrt, htu, htb⟩ : ∃ t, r0 < t ∧ t < u ∧ t < b :=
    ⟨min ((r0 + u) / 2) ((r0 + b) / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hgt : ∀ r ∈ Icc r0 t, 1 < v r := fun r hr => hsub ⟨hr.1, lt_of_le_of_lt hr.2 htu⟩
  have hIcc : Icc r0 t ⊆ Icc a b := Icc_subset_Icc hr0.1 htb.le
  have hIoo : ∀ r ∈ Ioo r0 t, r ∈ Ioo a b :=
    fun r hr => ⟨lt_of_le_of_lt hr0.1 hr.1, lt_trans hr.2 htb⟩
  -- W is strictly increasing on [r0, t]
  have hWmono : StrictMonoOn W (Icc r0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r0 t) (hW.mono hIcc)
    intro r hr
    rw [interior_Icc] at hr
    obtain ⟨hd, hpos⟩ := hWd r (hIoo r hr) (hgt r (Ioo_subset_Icc_self hr))
    rw [hd.deriv]; exact hpos
  -- so W > 0, hence v' > 0, on (r0, t)
  have hvpos : ∀ r ∈ Ioo r0 t, 0 < v' r := by
    intro r hr
    have hWr : W r0 < W r :=
      hWmono (left_mem_Icc.mpr hrt.le) (Ioo_subset_Icc_self hr) hr.1
    have hWp : 0 < W r := lt_of_le_of_lt hW0 hWr
    rw [hWv r (hIoo r hr)] at hWp
    exact pos_of_mul_pos_right hWp (hc r (hIoo r hr)).le
  -- so v is strictly increasing on [r0, t], and v t > v r0: r0 was not the maximum
  have hvmono : StrictMonoOn v (Icc r0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r0 t) (hv.mono hIcc)
    intro r hr
    rw [interior_Icc] at hr
    rw [(hvd r (hIoo r hr)).deriv]; exact hvpos r hr
  have hlt : v r0 < v t := hvmono (left_mem_Icc.mpr hrt.le) (right_mem_Icc.mpr hrt.le) hrt
  have hle : v t ≤ v r0 := hmax (hIcc (right_mem_Icc.mpr hrt.le))
  linarith

/-! ## The comparison principle for the symmetron equation -/

/-- **Comparison principle.** On [a, b] with 0 ≤ a < b, let u be a positive subsolution and
U a positive supersolution of ψ'' + (2/r)ψ' = μ²(A ψ + ψ³), for an arbitrary profile A.
If u ≤ U at r = b, and either u ≤ U at r = a or a = 0 (the centre), then u ≤ U on [a, b]. -/
theorem comparison {a b μ2 : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hμ : 0 < μ2) (A : ℝ → ℝ)
    {u U u1 U1 u2 U2 : ℝ → ℝ}
    (hu : ∀ r ∈ Icc a b, HasDerivAt u (u1 r) r) (hU : ∀ r ∈ Icc a b, HasDerivAt U (U1 r) r)
    (hu1 : ∀ r ∈ Icc a b, HasDerivAt u1 (u2 r) r) (hU1 : ∀ r ∈ Icc a b, HasDerivAt U1 (U2 r) r)
    (hup : ∀ r ∈ Icc a b, 0 < u r) (hUp : ∀ r ∈ Icc a b, 0 < U r)
    (hsub : ∀ r ∈ Ioo a b, μ2 * (A r * u r + u r ^ 3) ≤ u2 r + 2 / r * u1 r)
    (hsup : ∀ r ∈ Ioo a b, U2 r + 2 / r * U1 r ≤ μ2 * (A r * U r + U r ^ 3))
    (hb : u b ≤ U b) (ha : u a ≤ U a ∨ a = 0) :
    ∀ r ∈ Icc a b, u r ≤ U r := by
  have hIoo : ∀ r ∈ Ioo a b, r ∈ Icc a b := fun r hr => Ioo_subset_Icc_self hr
  have hne : ∀ r ∈ Icc a b, U r ≠ 0 := fun r hr => (hUp r hr).ne'
  set v : ℝ → ℝ := fun r => u r / U r with hv_def
  set v' : ℝ → ℝ := fun r => (u1 r * U r - u r * U1 r) / U r ^ 2 with hv'_def
  set W : ℝ → ℝ := fun r => r ^ 2 * (U r * u1 r - u r * U1 r) with hW_def
  set W' : ℝ → ℝ := fun r =>
    2 * r * (U r * u1 r - u r * U1 r) + r ^ 2 * (U r * u2 r - u r * U2 r) with hW'_def
  set c : ℝ → ℝ := fun r => r ^ 2 * U r ^ 2 with hc_def
  have hWderiv : ∀ r ∈ Icc a b, HasDerivAt W (W' r) r := by
    intro r hr
    have h := (hasDerivAt_pow 2 r).mul
      (((hU r hr).mul (hu1 r hr)).sub ((hu r hr).mul (hU1 r hr)))
    exact h.congr_deriv (by simp only [hW'_def, Pi.sub_apply, Pi.mul_apply]; push_cast; ring)
  have key := no_excess (v := v) (v' := v') (W := W) (W' := W') (c := c) hab
    (fun r hr => ((hu r hr).continuousAt.div (hU r hr).continuousAt (hne r hr)).continuousWithinAt)
    (fun r hr => (hu r (hIoo r hr)).div (hU r (hIoo r hr)) (hne r (hIoo r hr)))
    (fun r hr => (hWderiv r hr).continuousAt.continuousWithinAt)
    (by
      intro r hr hv1
      refine ⟨hWderiv r (hIoo r hr), ?_⟩
      have hr0 : 0 < r := lt_of_le_of_lt ha0 hr.1
      have hUr := hUp r (hIoo r hr)
      have hur := hup r (hIoo r hr)
      have hgt : U r < u r := by
        have := (one_lt_div hUr).mp hv1; exact this
      have e1 := mul_le_mul_of_nonneg_left (hsub r hr) hUr.le
      have e2 := mul_le_mul_of_nonneg_left (hsup r hr) hur.le
      have hW'eq : W' r = r ^ 2 * (U r * (u2 r + 2 / r * u1 r) - u r * (U2 r + 2 / r * U1 r)) := by
        simp only [hW'_def]; field_simp; ring
      have hlow : μ2 * (u r * U r * (u r ^ 2 - U r ^ 2)) ≤
          U r * (u2 r + 2 / r * u1 r) - u r * (U2 r + 2 / r * U1 r) := by
        nlinarith [e1, e2]
      have hposq : 0 < μ2 * (u r * U r * (u r ^ 2 - U r ^ 2)) := by
        apply mul_pos hμ
        apply mul_pos (mul_pos hur hUr)
        nlinarith
      rw [hW'eq]
      exact mul_pos (by positivity) (lt_of_lt_of_le hposq hlow))
    (by
      intro r hr
      have := hne r (hIoo r hr)
      simp only [hW_def, hc_def, hv'_def]; field_simp)
    (fun r hr => by
      have := hUp r (hIoo r hr)
      have hr0 : 0 < r := lt_of_le_of_lt ha0 hr.1
      positivity)
    (by simpa [hv_def] using (div_le_one (hUp b (right_mem_Icc.mpr hab.le))).mpr hb)
    (by
      rcases ha with ha | ha
      · left; simpa [hv_def] using (div_le_one (hUp a (left_mem_Icc.mpr hab.le))).mpr ha
      · right; simp [hW_def, ha])
  intro r hr
  have := key r hr
  simpa [hv_def] using (div_le_one (hUp r hr)).mp this

/-- **A priori bound.** For any density ρ ≥ 0 (A ≥ −1), a positive subsolution that is ≤ 1
at the edges (or ≤ 1 at the outer edge, with the inner edge at the centre) is ≤ 1 everywhere:
the field never exceeds its vacuum value φ₀. -/
theorem apriori_le_one {a b μ2 : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hμ : 0 < μ2) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Ioo a b, -1 ≤ A r) {u u1 u2 : ℝ → ℝ}
    (hu : ∀ r ∈ Icc a b, HasDerivAt u (u1 r) r) (hu1 : ∀ r ∈ Icc a b, HasDerivAt u1 (u2 r) r)
    (hup : ∀ r ∈ Icc a b, 0 < u r)
    (hsub : ∀ r ∈ Ioo a b, μ2 * (A r * u r + u r ^ 3) ≤ u2 r + 2 / r * u1 r)
    (hb : u b ≤ 1) (ha : u a ≤ 1 ∨ a = 0) :
    ∀ r ∈ Icc a b, u r ≤ 1 :=
  comparison (U := fun _ => 1) (U1 := fun _ => 0) (U2 := fun _ => 0) hab ha0 hμ A hu
    (fun r _ => hasDerivAt_const r 1) hu1 (fun r _ => hasDerivAt_const r 0) hup
    (fun _ _ => one_pos)
    hsub (fun r hr => by
      have := hA r hr
      simp only [mul_zero, add_zero, one_pow, mul_one]
      nlinarith) hb ha

/-- **Uniqueness.** Two positive solutions with the same edge values coincide, so the field
that the solvers approximate is well defined. -/
theorem unique_positive {a b μ2 : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hμ : 0 < μ2) (A : ℝ → ℝ)
    {u w u1 w1 u2 w2 : ℝ → ℝ}
    (hu : ∀ r ∈ Icc a b, HasDerivAt u (u1 r) r) (hw : ∀ r ∈ Icc a b, HasDerivAt w (w1 r) r)
    (hu1 : ∀ r ∈ Icc a b, HasDerivAt u1 (u2 r) r) (hw1 : ∀ r ∈ Icc a b, HasDerivAt w1 (w2 r) r)
    (hup : ∀ r ∈ Icc a b, 0 < u r) (hwp : ∀ r ∈ Icc a b, 0 < w r)
    (heu : ∀ r ∈ Ioo a b, u2 r + 2 / r * u1 r = μ2 * (A r * u r + u r ^ 3))
    (hew : ∀ r ∈ Ioo a b, w2 r + 2 / r * w1 r = μ2 * (A r * w r + w r ^ 3))
    (hb : u b = w b) (ha : u a = w a ∨ a = 0) :
    ∀ r ∈ Icc a b, u r = w r := by
  intro r hr
  apply le_antisymm
  · exact comparison hab ha0 hμ A hu hw hu1 hw1 hup hwp (fun r hr => (heu r hr).ge)
      (fun r hr => (hew r hr).le) hb.le (ha.imp (fun h => h.le) id) r hr
  · exact comparison hab ha0 hμ A hw hu hw1 hu1 hwp hup (fun r hr => (hew r hr).ge)
      (fun r hr => (heu r hr).le) hb.ge (ha.imp (fun h => h.ge) id) r hr

/-! ## Flux (divergence) form: no derivative needed at the centre

With the flux p = r² ψ', the equation reads p' = μ² r² (A ψ + ψ³). This form needs no
derivative of ψ at r = 0, only that the flux vanishes there; it is the form used for the
sphere below, whose natural profiles sinh(κr)/r are only defined by a limit at the centre. -/

theorem comparison_flux {a b μ2 : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hμ : 0 < μ2) (A : ℝ → ℝ)
    {u U p P q Q : ℝ → ℝ}
    (huc : ContinuousOn u (Icc a b)) (hUc : ContinuousOn U (Icc a b))
    (hpc : ContinuousOn p (Icc a b)) (hPc : ContinuousOn P (Icc a b))
    (hud : ∀ r ∈ Ioo a b, HasDerivAt u (p r / r ^ 2) r)
    (hUd : ∀ r ∈ Ioo a b, HasDerivAt U (P r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo a b, HasDerivAt p (q r) r) (hPd : ∀ r ∈ Ioo a b, HasDerivAt P (Q r) r)
    (hup : ∀ r ∈ Icc a b, 0 < u r) (hUp : ∀ r ∈ Icc a b, 0 < U r)
    (hsub : ∀ r ∈ Ioo a b, μ2 * r ^ 2 * (A r * u r + u r ^ 3) ≤ q r)
    (hsup : ∀ r ∈ Ioo a b, Q r ≤ μ2 * r ^ 2 * (A r * U r + U r ^ 3))
    (hb : u b ≤ U b) (ha : u a ≤ U a ∨ (p a = 0 ∧ P a = 0)) :
    ∀ r ∈ Icc a b, u r ≤ U r := by
  have hIoo : ∀ r ∈ Ioo a b, r ∈ Icc a b := fun r hr => Ioo_subset_Icc_self hr
  have hne : ∀ r ∈ Icc a b, U r ≠ 0 := fun r hr => (hUp r hr).ne'
  have hr0 : ∀ r ∈ Ioo a b, 0 < r := fun r hr => lt_of_le_of_lt ha0 hr.1
  set v : ℝ → ℝ := fun r => u r / U r with hv_def
  set v' : ℝ → ℝ := fun r => (p r / r ^ 2 * U r - u r * (P r / r ^ 2)) / U r ^ 2 with hv'_def
  set W : ℝ → ℝ := fun r => U r * p r - u r * P r with hW_def
  set W' : ℝ → ℝ := fun r => U r * q r - u r * Q r with hW'_def
  set c : ℝ → ℝ := fun r => r ^ 2 * U r ^ 2 with hc_def
  have key := no_excess (v := v) (v' := v') (W := W) (W' := W') (c := c) hab
    (huc.div hUc hne)
    (fun r hr => (hud r hr).div (hUd r hr) (hne r (hIoo r hr)))
    ((hUc.mul hpc).sub (huc.mul hPc))
    (by
      intro r hr hv1
      refine ⟨((hUd r hr).mul (hpd r hr)).sub ((hud r hr).mul (hPd r hr)) |>.congr_deriv
        (by simp only [hW'_def]; ring), ?_⟩
      have hUr := hUp r (hIoo r hr)
      have hur := hup r (hIoo r hr)
      have hgt : U r < u r := (one_lt_div hUr).mp hv1
      have e1 := mul_le_mul_of_nonneg_left (hsub r hr) hUr.le
      have e2 := mul_le_mul_of_nonneg_left (hsup r hr) hur.le
      have hr2 : 0 < r ^ 2 := by have := hr0 r hr; positivity
      have hposq : 0 < μ2 * r ^ 2 * (u r * U r * (u r ^ 2 - U r ^ 2)) := by
        apply mul_pos (mul_pos hμ hr2)
        apply mul_pos (mul_pos hur hUr)
        nlinarith
      simp only [hW'_def]
      nlinarith [e1, e2, hposq])
    (by
      intro r hr
      have := hne r (hIoo r hr)
      have := (hr0 r hr).ne'
      simp only [hW_def, hc_def, hv'_def]; field_simp)
    (fun r hr => by
      have := hUp r (hIoo r hr)
      have := hr0 r hr
      positivity)
    (by simpa [hv_def] using (div_le_one (hUp b (right_mem_Icc.mpr hab.le))).mpr hb)
    (by
      rcases ha with ha | ⟨hp0, hP0⟩
      · left; simpa [hv_def] using (div_le_one (hUp a (left_mem_Icc.mpr hab.le))).mpr ha
      · right; simp [hW_def, hp0, hP0])
  intro r hr
  have := key r hr
  simpa [hv_def] using (div_le_one (hUp r hr)).mp this

/-! ## The uniform sphere: the linearization is exact up to ρ_c/ρ

In units of the body radius (r ∈ [0, 1]), the interior equation is
(r²ψ')' = μ² r² (A ψ + ψ³) with A = ρ/ρ_c − 1 > 0 constant. The linear profile
S_k(r) = sinh(kr)/r (value k at the centre) solves (r²S')' = k² r² S exactly. -/

/-- sinh(kr)/r, continued by its limit k at r = 0. -/
noncomputable def S (k r : ℝ) : ℝ := if r = 0 then k else Real.sinh (k * r) / r

/-- The flux r² S_k'(r) = kr cosh(kr) − sinh(kr). -/
noncomputable def F (k r : ℝ) : ℝ := k * r * Real.cosh (k * r) - Real.sinh (k * r)

theorem F_zero (k : ℝ) : F k 0 = 0 := by simp [F]

theorem F_hasDerivAt (k r : ℝ) : HasDerivAt (F k) (k ^ 2 * r * Real.sinh (k * r)) r := by
  have h1 : HasDerivAt (fun x => k * x) k r := by simpa using (hasDerivAt_id r).const_mul k
  have hc := (Real.hasDerivAt_cosh (k * r)).comp r h1
  have hs := (Real.hasDerivAt_sinh (k * r)).comp r h1
  have := (h1.mul hc).sub hs
  exact this.congr_deriv (by simp only [Function.comp]; ring)

theorem S_eq (k : ℝ) {r : ℝ} (hr : r ≠ 0) : S k r = Real.sinh (k * r) / r := by simp [S, hr]

theorem S_hasDerivAt (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (S k) (F k r / r ^ 2) r := by
  have h1 : HasDerivAt (fun x => k * x) k r := by simpa using (hasDerivAt_id r).const_mul k
  have hs := (Real.hasDerivAt_sinh (k * r)).comp r h1
  have hq := hs.div (hasDerivAt_id r) hr
  have hev : (fun x => Real.sinh (k * x) / x) =ᶠ[𝓝 r] S k := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [S_eq k hx]
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [F, Function.comp, id]
  field_simp

theorem S_continuous (k : ℝ) : Continuous (S k) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    have hd : HasDerivAt (fun x => Real.sinh (k * x)) k 0 := by
      have h1 : HasDerivAt (fun x => k * x) k 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
      have h2 := (Real.hasDerivAt_sinh (k * 0)).comp 0 h1
      rw [mul_zero, Real.cosh_zero, one_mul] at h2
      exact h2
    have ht := hasDerivAt_iff_tendsto_slope.mp hd
    have heq : S k = Function.update (fun x => Real.sinh (k * x) / x) 0 k := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [S]
      · simp [S, hx]
    rw [heq, continuousAt_update_same]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [slope_fun_def_field, div_eq_inv_mul]
  · exact (S_hasDerivAt k hr).continuousAt

theorem S_pos {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) : 0 < S k r := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h; simp [S, hk]
  · rw [S_eq k h.ne']
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk h)) h

theorem S_le_one_end {k r : ℝ} (hk : 0 < k) (hr : r ∈ Icc (0 : ℝ) 1) : S k r ≤ S k 1 := by
  have hmono : MonotoneOn (S k) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (S_continuous k).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (S_hasDerivAt k hx.1.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(S_hasDerivAt k hx.1.ne').deriv]
      have := Screening.m_pos (k * x) (mul_pos hk hx.1)
      have hF : 0 < F k x := by simp only [F]; linarith
      positivity
  exact hmono hr (right_mem_Icc.mpr zero_le_one) hr.2

/-- The linear flux equation (r² S')' = k² r² S, written with the explicit derivative. -/
theorem F_deriv_eq {k r : ℝ} (hr : r ≠ 0) : k ^ 2 * r * Real.sinh (k * r) = k ^ 2 * r ^ 2 * S k r := by
  rw [S_eq k hr]; field_simp

/-- **The uniform sphere sandwich.** Let ψ be any positive field inside a uniform sphere
(units of its radius) solving the full nonlinear equation (r²ψ')' = μ² r² (A ψ + ψ³), with
A = ρ/ρ_c − 1 > 0, zero flux at the centre and ψ(1) ≤ 1 at the surface. Then

  ψ(1) S_κ(r)/S_κ(1) ≤ ψ(r) ≤ ψ(1) S_κ'(r)/S_κ'(1),   κ² = μ²(A + 1),  κ'² = μ² A:

the true field lies between the linear profile the solvers use (κ² = μ²ρ/ρ_c) and the
same profile with ρ replaced by ρ − ρ_c. The two differ only at relative order ρ_c/ρ.
(A > 0 is implied by κ'² = μ²A with κ' > 0.) Existence of such a ψ is assumed, not proved:
the theorem says where the field must lie *if* it exists, which is what certifies a solver. -/
theorem sphere_sandwich {μ2 A κ κ' : ℝ} (hμ : 0 < μ2) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκ2 : κ ^ 2 = μ2 * (A + 1)) (hκ'2 : κ' ^ 2 = μ2 * A)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1) :
    ∀ r ∈ Icc (0 : ℝ) 1, ψ 1 * (S κ r / S κ 1) ≤ ψ r ∧ ψ r ≤ ψ 1 * (S κ' r / S κ' 1) := by
  have h01 : (0 : ℝ) < 1 := one_pos
  have hψ1p : 0 < ψ 1 := hψp 1 (right_mem_Icc.mpr zero_le_one)
  -- a generic linear profile c·S_k and its flux
  have lin : ∀ k : ℝ, 0 < k →
      ContinuousOn (fun r => ψ 1 * (S k r / S k 1)) (Icc 0 1) ∧
      ContinuousOn (fun r => ψ 1 * (F k r / S k 1)) (Icc 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => ψ 1 * (S k r / S k 1))
          ((fun r => ψ 1 * (F k r / S k 1)) r / r ^ 2) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => ψ 1 * (F k r / S k 1))
          (ψ 1 * (k ^ 2 * r * Real.sinh (k * r) / S k 1)) r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ 1 * (S k r / S k 1)) := by
    intro k hk
    have hS1 := S_pos hk zero_le_one
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ((S_continuous k).continuousOn.div_const _).const_smul (ψ 1)
    · have : Continuous (F k) := (F_hasDerivAt k · |>.continuousAt) |> continuous_iff_continuousAt.mpr
      exact ((this.continuousOn).div_const _).const_smul (ψ 1)
    · intro r hr
      exact (((S_hasDerivAt k hr.1.ne').div_const (S k 1)).const_mul (ψ 1)).congr_deriv
        (by ring)
    · intro r _
      exact ((F_hasDerivAt k r).div_const (S k 1)).const_mul (ψ 1)
    · intro r hr
      exact mul_pos hψ1p (div_pos (S_pos hk hr.1) hS1)
  obtain ⟨c1, c2, c3, c4, c5⟩ := lin κ hκ
  obtain ⟨d1, d2, d3, d4, d5⟩ := lin κ' hκ'
  intro r hr
  constructor
  · -- lower bound: the κ-profile is a subsolution (uses ψ ≤ 1 for it)
    refine comparison_flux (A := fun _ => A) h01 le_rfl hμ c1 hψc c2 hPc c3 hψd c4 hPd c5 hψp
      ?_ (fun r hr => (heq r hr).le) ?_ ?_ r hr
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hS1 := S_pos hκ zero_le_one
      set u := ψ 1 * (S κ x / S κ 1) with hu
      have hu0 : 0 < u := c5 x (Ioo_subset_Icc_self hx)
      have hu1 : u ≤ 1 := by
        have hle := S_le_one_end hκ (Ioo_subset_Icc_self hx)
        have : S κ x / S κ 1 ≤ 1 := (div_le_one hS1).mpr hle
        calc u ≤ ψ 1 * 1 := mul_le_mul_of_nonneg_left this hψ1p.le
          _ ≤ 1 := by linarith
      have hq : ψ 1 * (κ ^ 2 * x * Real.sinh (κ * x) / S κ 1) = κ ^ 2 * x ^ 2 * u := by
        rw [hu, F_deriv_eq hx0]; ring
      rw [hq, hκ2]
      have h3 : u ^ 3 ≤ u := by
        have hu2 : u * u ≤ 1 := by nlinarith
        calc u ^ 3 = u * (u * u) := by ring
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2 hu0.le
          _ = u := mul_one u
      have hd : μ2 * (A + 1) * x ^ 2 * u - μ2 * x ^ 2 * (A * u + u ^ 3)
          = μ2 * x ^ 2 * (u - u ^ 3) := by ring
      have hnn : 0 ≤ μ2 * x ^ 2 * (u - u ^ 3) := by
        have : 0 ≤ u - u ^ 3 := by linarith
        positivity
      show μ2 * x ^ 2 * (A * u + u ^ 3) ≤ μ2 * (A + 1) * x ^ 2 * u
      linarith
    · simp [div_self (S_pos hκ zero_le_one).ne']
    · right; exact ⟨by simp [F_zero], hP0⟩
  · -- upper bound: the κ'-profile is a supersolution
    refine comparison_flux (A := fun _ => A) h01 le_rfl hμ hψc d1 hPc d2 hψd d3 hPd d4 hψp d5
      (fun r hr => (heq r hr).ge) ?_ ?_ ?_ r hr
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      set U := ψ 1 * (S κ' x / S κ' 1) with hU
      have hU0 : 0 < U := d5 x (Ioo_subset_Icc_self hx)
      have hq : ψ 1 * (κ' ^ 2 * x * Real.sinh (κ' * x) / S κ' 1) = κ' ^ 2 * x ^ 2 * U := by
        rw [hU, F_deriv_eq hx0]; ring
      rw [hq, hκ'2]
      have : 0 ≤ μ2 * x ^ 2 * U ^ 3 := by positivity
      have hd : μ2 * x ^ 2 * (A * U + U ^ 3) - μ2 * A * x ^ 2 * U = μ2 * x ^ 2 * U ^ 3 := by ring
      show μ2 * A * x ^ 2 * U ≤ μ2 * x ^ 2 * (A * U + U ^ 3)
      linarith
    · simp [div_self (S_pos hκ' zero_le_one).ne']
    · right; exact ⟨hP0, by simp [F_zero]⟩

/-! ## From the profile sandwich to the screening charge

The sandwich touches the true field at the surface r = 1 from both sides, so the slopes must
be ordered there too: a function that is ≥ 0 on [0, 1] and = 0 at r = 1 cannot be increasing
at r = 1. This turns the profile bounds into bounds on the surface flux, and hence on the
screening charge the map uses. -/

/-- A function that is ≥ its value at b just to the left of b has derivative ≤ 0 at b. -/
theorem deriv_nonpos_of_left_ge {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b) (hf : HasDerivAt f f' b)
    (h : ∀ r ∈ Ioo a b, f b ≤ f r) : f' ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio b) (by simp)).mp hf.hasDerivWithinAt
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with r hr
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [h r hr]) (by linarith [hr.2])

theorem S_one (k : ℝ) : S k 1 = Real.sinh k := by simp [S]

theorem F_one (k : ℝ) : F k 1 = k * Real.cosh k - Real.sinh k := by simp [F]

/-- **Surface slope sandwich.** Under the hypotheses of `sphere_sandwich`, and if ψ has the
derivative P(1) at the surface, the surface flux obeys
  ψ(1)·F_κ'(1)/S_κ'(1) ≤ ψ'(1) ≤ ψ(1)·F_κ(1)/S_κ(1),
i.e. the logarithmic slope lies between κ' coth κ' − 1 and κ coth κ − 1. -/
theorem sphere_slope {μ2 A κ κ' : ℝ} (hμ : 0 < μ2) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκ2 : κ ^ 2 = μ2 * (A + 1)) (hκ'2 : κ' ^ 2 = μ2 * A)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    (hψd1 : HasDerivAt ψ (P 1) 1) :
    ψ 1 * (F κ' 1 / S κ' 1) ≤ P 1 ∧ P 1 ≤ ψ 1 * (F κ 1 / S κ 1) := by
  have hs := sphere_sandwich hμ hκ hκ' hκ2 hκ'2 hψc hPc hψd hPd heq hψp hP0 hψ1
  have h01 : (0 : ℝ) < 1 := one_pos
  have hprof : ∀ k : ℝ, HasDerivAt (fun r => ψ 1 * (S k r / S k 1)) (ψ 1 * (F k 1 / S k 1)) 1 :=
    fun k => (((S_hasDerivAt k one_ne_zero).div_const (S k 1)).const_mul (ψ 1)).congr_deriv
      (by simp)
  constructor
  · have hd := (hprof κ').sub hψd1
    have := deriv_nonpos_of_left_ge h01 hd (fun r hr => by
      have := (hs r (Ioo_subset_Icc_self hr)).2
      have h1 : S κ' 1 / S κ' 1 = 1 := div_self (S_pos hκ' zero_le_one).ne'
      show ψ 1 * (S κ' 1 / S κ' 1) - ψ 1 ≤ ψ 1 * (S κ' r / S κ' 1) - ψ r
      rw [h1]; linarith)
    linarith
  · have hd := hψd1.sub (hprof κ)
    have := deriv_nonpos_of_left_ge h01 hd (fun r hr => by
      have := (hs r (Ioo_subset_Icc_self hr)).1
      have h1 : S κ 1 / S κ 1 = 1 := div_self (S_pos hκ zero_le_one).ne'
      show ψ 1 - ψ 1 * (S κ 1 / S κ 1) ≤ ψ r - ψ 1 * (S κ r / S κ 1)
      rw [h1]; linarith)
    linarith

/-- The algebra of matching: if the surface flux C and value ψ_bg − C obey C ≤ (ψ_bg − C)·L
with L = F_k(1)/S_k(1), then C·k cosh k ≤ ψ_bg (k cosh k − sinh k); and the reverse. -/
private theorem match_le {k ψbg C : ℝ} (hk : 0 < k) (h : C ≤ (ψbg - C) * (F k 1 / S k 1)) :
    C * (k * Real.cosh k) ≤ ψbg * (k * Real.cosh k - Real.sinh k) := by
  rw [F_one, S_one] at h
  have hs := Real.sinh_pos_iff.mpr hk
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc, div_mul_cancel₀ _ hs.ne'] at h'
  nlinarith

private theorem match_ge {k ψbg C : ℝ} (hk : 0 < k) (h : (ψbg - C) * (F k 1 / S k 1) ≤ C) :
    ψbg * (k * Real.cosh k - Real.sinh k) ≤ C * (k * Real.cosh k) := by
  rw [F_one, S_one] at h
  have hs := Real.sinh_pos_iff.mpr hk
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc, div_mul_cancel₀ _ hs.ne'] at h'
  nlinarith

/-- **Charge sandwich for a uniform sphere.** Let the interior field solve the full nonlinear
equation and match at the surface to the exterior ψ_bg − C/r (value ψ_bg − C, flux C), the
model `Screening.charge_from_matching` uses. Then the true screening charge C/C_u, with
C_u = ψ_bg κ²/3, obeys

  (κ'²/κ²)·Q(κ') ≤ C/C_u ≤ Q(κ),

where Q = `Screening.screenCharge`, κ² = μ²ρ/ρ_c (the solvers' linearization) and
κ'² = μ²(ρ − ρ_c)/ρ_c. In particular the linearized charge is an upper bound. -/
theorem sphere_charge {μ2 A κ κ' ψbg C : ℝ} (hμ : 0 < μ2) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκ2 : κ ^ 2 = μ2 * (A + 1)) (hκ'2 : κ' ^ 2 = μ2 * A)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hbg : 0 < ψbg)
    (hval : ψ 1 = ψbg - C) (hslope : P 1 = C) :
    κ' ^ 2 / κ ^ 2 * Screening.screenCharge κ' ≤ C / (ψbg * κ ^ 2 / 3) ∧
      C / (ψbg * κ ^ 2 / 3) ≤ Screening.screenCharge κ := by
  obtain ⟨hlo, hhi⟩ := sphere_slope hμ hκ hκ' hκ2 hκ'2 hψc hPc hψd hPd heq hψp hP0 hψ1 hψd1
  rw [hval, hslope] at hlo hhi
  have kup := match_le hκ hhi
  have klo := match_ge hκ' hlo
  have hc := Real.cosh_pos κ
  have hc' := Real.cosh_pos κ'
  have hD : 0 < ψbg * κ ^ 2 / 3 := by positivity
  unfold Screening.screenCharge
  constructor
  · rw [le_div_iff₀ hD]
    have e : κ' ^ 2 / κ ^ 2 * (3 * (κ' * Real.cosh κ' - Real.sinh κ') / (κ' ^ 3 * Real.cosh κ'))
        * (ψbg * κ ^ 2 / 3) = ψbg * (κ' * Real.cosh κ' - Real.sinh κ') / (κ' * Real.cosh κ') := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ hD]
    have e : 3 * (κ * Real.cosh κ - Real.sinh κ) / (κ ^ 3 * Real.cosh κ) * (ψbg * κ ^ 2 / 3)
        = ψbg * (κ * Real.cosh κ - Real.sinh κ) / (κ * Real.cosh κ) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-- **The linearized charge is exact to relative order ρ_c/ρ, and conservative.** With
A + 1 = ρ/ρ_c, the true charge of a uniform sphere satisfies

  (1 − ρ_c/ρ)·Q(κ) ≤ C/C_u ≤ Q(κ),

where Q(κ) is the linearized charge `Screening.screenCharge` the solvers and the map use.
(A/(A+1) = 1 − ρ_c/ρ.) -/
theorem linear_charge_exact {μ2 A κ κ' ψbg C : ℝ} (hμ : 0 < μ2) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκ2 : κ ^ 2 = μ2 * (A + 1)) (hκ'2 : κ' ^ 2 = μ2 * A)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hbg : 0 < ψbg)
    (hval : ψ 1 = ψbg - C) (hslope : P 1 = C) :
    A / (A + 1) * Screening.screenCharge κ ≤ C / (ψbg * κ ^ 2 / 3) ∧
      C / (ψbg * κ ^ 2 / 3) ≤ Screening.screenCharge κ := by
  obtain ⟨hlo, hhi⟩ := sphere_charge hμ hκ hκ' hκ2 hκ'2 hψc hPc hψd hPd heq hψp hP0 hψ1 hψd1
    hbg hval hslope
  refine ⟨le_trans ?_ hlo, hhi⟩
  have hA1 : 0 < A + 1 := by
    have : 0 < κ ^ 2 := by positivity
    rw [hκ2] at this; exact pos_of_mul_pos_right this hμ.le
  have hratio : κ' ^ 2 / κ ^ 2 = A / (A + 1) := by
    rw [hκ2, hκ'2]; field_simp
  have hlt : κ' < κ := by
    have : κ' ^ 2 < κ ^ 2 := by rw [hκ2, hκ'2]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hκ.le this
  have hQ : Screening.screenCharge κ ≤ Screening.screenCharge κ' :=
    (Screening.Q_strictAnti (Set.mem_Ioi.mpr hκ') (Set.mem_Ioi.mpr hκ) hlt).le
  rw [hratio]
  have : 0 ≤ A / (A + 1) := by
    rw [← hratio]; positivity
  exact mul_le_mul_of_nonneg_left hQ this

/-! ## Any density profile: the true charge lies between two linear charges

The uniform-sphere argument never used uniformity except to name the two linear profiles.
For an arbitrary profile A(r) = ρ(r)/ρ_c − 1 ≥ −1, let

* u solve the linear equation with the full density, (r²u')' = μ² r² (A + 1) u (this is the
  problem the solvers integrate, e.g. `Q_polytrope` for the Sun), and
* U solve the linear equation with ρ − ρ_c, (r²U')' = μ² r² A U (A may be negative here),

both positive with zero flux at the centre. Then the true field is squeezed between the two,
and so is its charge. -/

/-- A positive solution of the linear equation with nonnegative coefficient and zero central
flux has nonnegative flux and is nondecreasing on [0, 1]. -/
theorem linear_mono {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1))
    (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hq : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ q r) (hp0 : p 0 = 0) :
    (∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ p r) ∧ MonotoneOn u (Icc 0 1) := by
  have hpm : MonotoneOn p (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hpc
    · intro x hx; rw [interior_Icc] at hx
      exact (hpd x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hpd x hx).deriv]; exact hq x hx
  have hpn : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ p r := fun r hr => by
    have := hpm (left_mem_Icc.mpr zero_le_one) hr hr.1
    rwa [hp0] at this
  refine ⟨hpn, ?_⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) huc
  · intro x hx; rw [interior_Icc] at hx
    exact (hud x hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    rw [(hud x hx).deriv]
    exact div_nonneg (hpn x (Ioo_subset_Icc_self hx)) (sq_nonneg x)

/-- **Profile sandwich (any density).** With u, U the two linear solutions above,
  ψ(1)·u(r)/u(1) ≤ ψ(r) ≤ ψ(1)·U(r)/U(1)  on [0, 1]. -/
theorem profile_sandwich {μ2 : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ A r + 1)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hqe : ∀ r ∈ Ioo (0 : ℝ) 1, q r = μ2 * r ^ 2 * ((A r + 1) * u r))
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0)
    {U P' Q' : ℝ → ℝ} (hUc : ContinuousOn U (Icc 0 1)) (hP'c : ContinuousOn P' (Icc 0 1))
    (hUd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U (P' r / r ^ 2) r)
    (hP'd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P' (Q' r) r)
    (hQe : ∀ r ∈ Ioo (0 : ℝ) 1, Q' r = μ2 * r ^ 2 * (A r * U r))
    (hUp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < U r) (hP'0 : P' 0 = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1, ψ 1 * (u r / u 1) ≤ ψ r ∧ ψ r ≤ ψ 1 * (U r / U 1) := by
  have h01 : (0 : ℝ) < 1 := one_pos
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hψ1p := hψp 1 h1
  have hu1 := hup 1 h1
  have hU1 := hUp 1 h1
  obtain ⟨-, humono⟩ := linear_mono huc hpc hud hpd (fun r hr => by
    rw [hqe r hr]; have := hA r hr; have := hup r (Ioo_subset_Icc_self hr); positivity) hp0
  intro r hr
  constructor
  · refine comparison_flux (A := A) (u := fun r => ψ 1 * (u r / u 1))
      (p := fun r => ψ 1 * (p r / u 1)) (q := fun r => ψ 1 * (q r / u 1)) h01 le_rfl hμ
      ((huc.div_const _).const_smul (ψ 1)) hψc ((hpc.div_const _).const_smul (ψ 1)) hPc
      (fun x hx => ((hud x hx).div_const (u 1)).const_mul (ψ 1) |>.congr_deriv (by ring))
      hψd (fun x hx => ((hpd x hx).div_const (u 1)).const_mul (ψ 1)) hPd
      (fun x hx => mul_pos hψ1p (div_pos (hup x hx) hu1)) hψp ?_ (fun x hx => (heq x hx).le)
      (by simp [div_self hu1.ne']) (Or.inr ⟨by simp [hp0], hP0⟩) r hr
    intro x hx
    have hxI := Ioo_subset_Icc_self hx
    set w := ψ 1 * (u x / u 1) with hw
    have hw0 : 0 < w := mul_pos hψ1p (div_pos (hup x hxI) hu1)
    have hw1 : w ≤ 1 := by
      have : u x / u 1 ≤ 1 := (div_le_one hu1).mpr (humono hxI h1 hxI.2)
      calc w ≤ ψ 1 * 1 := mul_le_mul_of_nonneg_left this hψ1p.le
        _ ≤ 1 := by linarith
    have hqx : ψ 1 * (q x / u 1) = μ2 * x ^ 2 * ((A x + 1) * w) := by
      rw [hqe x hx, hw]; field_simp
    rw [hqx]
    have h3 : w ^ 3 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left hw1 hw0.le]
    have : 0 ≤ μ2 * x ^ 2 * (w - w ^ 3) := by
      have : 0 ≤ w - w ^ 3 := by linarith
      positivity
    nlinarith
  · refine comparison_flux (A := A) (U := fun r => ψ 1 * (U r / U 1))
      (P := fun r => ψ 1 * (P' r / U 1)) (Q := fun r => ψ 1 * (Q' r / U 1)) h01 le_rfl hμ
      hψc ((hUc.div_const _).const_smul (ψ 1)) hPc ((hP'c.div_const _).const_smul (ψ 1))
      hψd (fun x hx => ((hUd x hx).div_const (U 1)).const_mul (ψ 1) |>.congr_deriv (by ring))
      hPd (fun x hx => ((hP'd x hx).div_const (U 1)).const_mul (ψ 1))
      hψp (fun x hx => mul_pos hψ1p (div_pos (hUp x hx) hU1)) (fun x hx => (heq x hx).ge) ?_
      (by simp [div_self hU1.ne']) (Or.inr ⟨hP0, by simp [hP'0]⟩) r hr
    intro x hx
    have hxI := Ioo_subset_Icc_self hx
    set w := ψ 1 * (U x / U 1) with hw
    have hw0 : 0 < w := mul_pos hψ1p (div_pos (hUp x hxI) hU1)
    have hqx : ψ 1 * (Q' x / U 1) = μ2 * x ^ 2 * (A x * w) := by
      rw [hQe x hx, hw]; field_simp
    rw [hqx]
    have : 0 ≤ μ2 * x ^ 2 * w ^ 3 := by positivity
    nlinarith

/-- **Profile slope.** Under `profile_sandwich`, with derivatives at the surface, the
logarithmic surface slope of the true field lies between those of U and u:
  ψ(1)·P'(1)/U(1) ≤ ψ'(1) ≤ ψ(1)·p(1)/u(1). -/
theorem profile_slope {μ2 : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ A r + 1)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hqe : ∀ r ∈ Ioo (0 : ℝ) 1, q r = μ2 * r ^ 2 * ((A r + 1) * u r))
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0)
    {U P' Q' : ℝ → ℝ} (hUc : ContinuousOn U (Icc 0 1)) (hP'c : ContinuousOn P' (Icc 0 1))
    (hUd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U (P' r / r ^ 2) r)
    (hP'd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P' (Q' r) r)
    (hQe : ∀ r ∈ Ioo (0 : ℝ) 1, Q' r = μ2 * r ^ 2 * (A r * U r))
    (hUp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < U r) (hP'0 : P' 0 = 0)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hud1 : HasDerivAt u (p 1) 1) (hUd1 : HasDerivAt U (P' 1) 1) :
    ψ 1 * (P' 1 / U 1) ≤ P 1 ∧ P 1 ≤ ψ 1 * (p 1 / u 1) := by
  have hs := profile_sandwich hμ A hA hψc hPc hψd hPd heq hψp hP0 hψ1 huc hpc hud hpd hqe hup
    hp0 hUc hP'c hUd hP'd hQe hUp hP'0
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hu1 := (hup 1 h1).ne'
  have hU1 := (hUp 1 h1).ne'
  constructor
  · have hd := ((hUd1.div_const (U 1)).const_mul (ψ 1)).sub hψd1
    have := deriv_nonpos_of_left_ge one_pos hd (fun r hr => by
      have := (hs r (Ioo_subset_Icc_self hr)).2
      show ψ 1 * (U 1 / U 1) - ψ 1 ≤ ψ 1 * (U r / U 1) - ψ r
      rw [div_self hU1]; linarith)
    linarith
  · have hd := hψd1.sub ((hud1.div_const (u 1)).const_mul (ψ 1))
    have := deriv_nonpos_of_left_ge one_pos hd (fun r hr => by
      have := (hs r (Ioo_subset_Icc_self hr)).1
      show ψ 1 - ψ 1 * (u 1 / u 1) ≤ ψ r - ψ 1 * (u r / u 1)
      rw [div_self hu1]; linarith)
    linarith

/-- The charge of a linear solution with log-slope L at the surface, matched to ψ_bg − C/r,
in units of the unscreened normalization I: L / ((1 + L) I). For u this is exactly
`ScreeningProfile.profileCharge` and what `Q_polytrope` returns, dp/((p + dp)·κ²/3). -/
noncomputable def linCharge (L I : ℝ) : ℝ := L / ((1 + L) * I)

theorem linCharge_eq {v d I : ℝ} (hv : v ≠ 0) : d / ((v + d) * I) = linCharge (d / v) I := by
  unfold linCharge
  rcases eq_or_ne (v + d) 0 with h | h
  · have : 1 + d / v = 0 := by field_simp; linarith
    simp [h, this]
  · have : 1 + d / v = (v + d) / v := by field_simp
    rw [this]; field_simp

/-- **Profile charge sandwich (any density).** With the exterior match ψ(1) = ψ_bg − C,
ψ'(1) = C, ψ_bg > 0 and any normalization I > 0,

  linCharge(L_U, I) ≤ C/(ψ_bg I) ≤ linCharge(L_u, I),

where L_u = p(1)/u(1) and L_U = P'(1)/U(1) are the linear log-slopes (the lower bound needs
1 + L_U > 0, which a computed U shows directly). The upper bound is the charge the linear
solver reports: linearizing never underestimates the screening charge, for any profile. -/
theorem profile_charge {μ2 ψbg C I : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ A r + 1)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hqe : ∀ r ∈ Ioo (0 : ℝ) 1, q r = μ2 * r ^ 2 * ((A r + 1) * u r))
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0)
    {U P' Q' : ℝ → ℝ} (hUc : ContinuousOn U (Icc 0 1)) (hP'c : ContinuousOn P' (Icc 0 1))
    (hUd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U (P' r / r ^ 2) r)
    (hP'd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P' (Q' r) r)
    (hQe : ∀ r ∈ Ioo (0 : ℝ) 1, Q' r = μ2 * r ^ 2 * (A r * U r))
    (hUp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < U r) (hP'0 : P' 0 = 0)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hud1 : HasDerivAt u (p 1) 1) (hUd1 : HasDerivAt U (P' 1) 1)
    (hbg : 0 < ψbg) (hI : 0 < I) (hval : ψ 1 = ψbg - C) (hslope : P 1 = C)
    (hLU : 0 < 1 + P' 1 / U 1) :
    linCharge (P' 1 / U 1) I ≤ C / (ψbg * I) ∧ C / (ψbg * I) ≤ linCharge (p 1 / u 1) I := by
  obtain ⟨hlo, hhi⟩ := profile_slope hμ A hA hψc hPc hψd hPd heq hψp hP0 hψ1 huc hpc hud hpd
    hqe hup hp0 hUc hP'c hUd hP'd hQe hUp hP'0 hψd1 hud1 hUd1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hpn, -⟩ := linear_mono huc hpc hud hpd (fun r hr => by
    rw [hqe r hr]; have := hA r hr; have := hup r (Ioo_subset_Icc_self hr); positivity) hp0
  have hLu : 0 ≤ p 1 / u 1 := div_nonneg (hpn 1 h1) (hup 1 h1).le
  rw [hval, hslope] at hlo hhi
  set Lu := p 1 / u 1
  set LU := P' 1 / U 1
  unfold linCharge
  have hD : 0 < ψbg * I := mul_pos hbg hI
  constructor
  · rw [div_le_div_iff₀ (mul_pos hLU hI) hD]
    nlinarith [mul_le_mul_of_nonneg_left hlo hI.le]
  · rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hhi hI.le]

end JVGPhysicsProver.Theories.Comparison
