import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import JVGPhysicsProver.Validated.Poly
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Lane–Emden profile: a priori bound and the centre enclosure (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The paper's Sun is the n = 3 polytrope: θ'' + (2/ξ)θ' + θ³ = 0, θ(0) = 1, θ'(0) = 0.
This file is the first layer of its certificate.

* `energy_bound`: E = θ'²/2 + θ⁴/4 never increases (E' = −2θ'²/ξ), so θ⁴ ≤ 1 and θ'² ≤ 1/2
  everywhere, whatever the sign of θ (`abs_le_one`).
* `cube_lip`: hence |θ³ − p³| ≤ 3|θ − p| whenever |p| ≤ 1.
* `cube_lipB`, `cell_step`: on a cell [a, b] away from the centre, Mathlib's Grönwall bound
  (`norm_le_gronwallBound_of_norm_deriv_right_le`) in the weighted max norm of
  (θ − p, w(θ' − p')), with K ≥ max(1/w, 3wB² + 2/a); `gronwall_le` turns it into rationals
  given an upper bound on exp(Kh).
* `centre_bound`: on [0, ξ₀], any approximation p with p(0) = 1, |p| ≤ 1 and
  defect |p'' + 2p'/ξ + p³| ≤ ρ satisfies |θ − p| ≤ ξ₀²ρ/(6 − 3ξ₀²), and the slope error at
  ξ₀ is at most ξ₀(3D + ρ)/3. Proof in flux form (no 1/ξ singularity): with D the largest
  error on [0, ξ₀], |ξ²(θ − p)'| ≤ ξ³(3D + ρ)/3, so |θ − p| ≤ ξ²(3D + ρ)/6, and at the worst
  point D ≤ ξ₀²(3D + ρ)/6.

Existence of θ is assumed (it is a hypothesis); the theorems say where it must lie.
-/

namespace JVGPhysicsProver.Validated
open Set

/-- θ solves Lane–Emden (n = 3) on [0, X]: θ' = θ1 on [0, X], θ1' = θ2 inside, with
θ2 + (2/ξ)θ1 + θ³ = 0, θ(0) = 1, θ1(0) = 0. -/
structure LE (θ θ1 θ2 : ℝ → ℝ) (X : ℝ) : Prop where
  hX : 0 < X
  hθ : ∀ x ∈ Icc 0 X, HasDerivAt θ (θ1 x) x
  hθ1c : ContinuousOn θ1 (Icc 0 X)
  hθ1 : ∀ x ∈ Ioo 0 X, HasDerivAt θ1 (θ2 x) x
  heq : ∀ x ∈ Ioo 0 X, θ2 x + 2 / x * θ1 x + θ x ^ 3 = 0
  h0 : θ 0 = 1
  h10 : θ1 0 = 0

variable {θ θ1 θ2 : ℝ → ℝ} {X : ℝ}

/-- Energy E = θ1²/2 + θ⁴/4 is at most its central value 1/4. -/
theorem energy_bound (L : LE θ θ1 θ2 X) :
    ∀ x ∈ Icc 0 X, θ1 x ^ 2 / 2 + θ x ^ 4 / 4 ≤ 1 / 4 := by
  have hθc : ContinuousOn θ (Icc 0 X) := fun x hx => (L.hθ x hx).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun x => θ1 x ^ 2 / 2 + θ x ^ 4 / 4) (Icc 0 X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
    · exact ((L.hθ1c.pow 2).div_const 2).add ((hθc.pow 4).div_const 4)
    · intro x hx; rw [interior_Icc] at hx
      exact ((((L.hθ1 x hx).pow 2).div_const 2).add
        (((L.hθ x (Ioo_subset_Icc_self hx)).pow 4).div_const 4)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd : HasDerivAt (fun x => θ1 x ^ 2 / 2 + θ x ^ 4 / 4) _ x :=
        (((L.hθ1 x hx).pow 2).div_const 2).add
          (((L.hθ x (Ioo_subset_Icc_self hx)).pow 4).div_const 4)
      rw [hd.deriv]
      have he := L.heq x hx
      have hx0 : 0 < x := hx.1
      have : θ2 x = -(2 / x * θ1 x) - θ x ^ 3 := by linarith
      rw [this]
      norm_num
      have : 0 ≤ 2 / x * θ1 x ^ 2 := by positivity
      have e : θ1 x * (-(2 / x * θ1 x) - θ x ^ 3) + θ x ^ 3 * θ1 x = -(2 / x * θ1 x ^ 2) := by ring
      linarith
  intro x hx
  have := hanti (left_mem_Icc.mpr L.hX.le) hx hx.1
  simp only [L.h0, L.h10] at this
  norm_num at this ⊢; linarith

theorem abs_le_one (L : LE θ θ1 θ2 X) : ∀ x ∈ Icc 0 X, |θ x| ≤ 1 := by
  intro x hx
  have h := energy_bound L x hx
  have h4 : θ x ^ 4 ≤ 1 := by nlinarith [sq_nonneg (θ1 x)]
  have : |θ x| ^ 4 ≤ 1 := by rwa [pow_abs, abs_of_nonneg (by positivity)]
  exact (pow_le_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).mp this

theorem slope_sq_le (L : LE θ θ1 θ2 X) : ∀ x ∈ Icc 0 X, θ1 x ^ 2 ≤ 1 / 2 := by
  intro x hx
  have h := energy_bound L x hx
  nlinarith [pow_two_nonneg (θ x ^ 2)]

theorem cube_lip {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a ^ 3 - b ^ 3| ≤ 3 * |a - b| := by
  have e : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [e, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h1 : a ^ 2 ≤ 1 := by nlinarith [abs_nonneg a, sq_abs a]
  have h2 : b ^ 2 ≤ 1 := by nlinarith [abs_nonneg b, sq_abs b]
  have h3 : |a * b| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  calc |a ^ 2 + a * b + b ^ 2| ≤ |a ^ 2| + |a * b| + |b ^ 2| := abs_add_three _ _ _
    _ ≤ 3 := by rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg b)]; linarith

/-- Monotone-difference bound: if g(0) = 0 and |g'| ≤ k·x^j on (0, x₀), g continuous on
[0, x₀], then |g(x)| ≤ k x^(j+1)/(j+1). -/
theorem abs_le_of_deriv_le_pow {g g' : ℝ → ℝ} {x₀ k : ℝ} (j : ℕ) (hx₀ : 0 < x₀)
    (hgc : ContinuousOn g (Icc 0 x₀)) (hgd : ∀ x ∈ Ioo 0 x₀, HasDerivAt g (g' x) x)
    (hg0 : g 0 = 0) (hb : ∀ x ∈ Ioo 0 x₀, |g' x| ≤ k * x ^ j) :
    ∀ x ∈ Icc 0 x₀, |g x| ≤ k * x ^ (j + 1) / (j + 1) := by
  have hP : ∀ x, HasDerivAt (fun y => k * y ^ (j + 1) / (j + 1)) (k * x ^ j) x := by
    intro x
    have := ((hasDerivAt_pow (j + 1) x).const_mul k).div_const ((j : ℝ) + 1)
    refine this.congr_deriv ?_
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  have mono : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      MonotoneOn (fun y => k * y ^ (j + 1) / (j + 1) - s * g y) (Icc 0 x₀) := by
    intro s hs
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
    · exact (Continuous.continuousOn (by fun_prop)).sub (hgc.const_smul s)
    · intro x hx; rw [interior_Icc] at hx
      exact ((hP x).sub ((hgd x hx).const_mul s)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y => k * y ^ (j + 1) / (j + 1) - s * g y) _ x :=
        (hP x).sub ((hgd x hx).const_mul s)
      rw [hd.deriv]
      have := hb x hx
      rcases hs with rfl | rfl
      · have := le_abs_self (g' x); linarith
      · have := neg_abs_le (g' x); linarith
  intro x hx
  have h1 := mono 1 (Or.inl rfl) (left_mem_Icc.mpr hx₀.le) hx hx.1
  have h2 := mono (-1) (Or.inr rfl) (left_mem_Icc.mpr hx₀.le) hx hx.1
  simp only [hg0, mul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_div, one_mul, neg_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- **Centre enclosure.** Let p be an approximation on [0, ξ₀] (ξ₀ ≤ X, ξ₀² < 2) with
p' = p1 on [0, ξ₀], p1' = p2 inside, p(0) = 1, |p| ≤ 1, and defect
|ξ²(p2 + (2/ξ)p1 + p³)| ≤ ρ ξ² (i.e. |p2 + 2p1/ξ + p³| ≤ ρ). Then
|θ − p| ≤ D := ξ₀²ρ/(6 − 3ξ₀²) on [0, ξ₀] and |θ1(ξ₀) − p1(ξ₀)| ≤ ξ₀(3D + ρ)/3. -/
theorem centre_bound (L : LE θ θ1 θ2 X) {p p1 p2 : ℝ → ℝ} {ξ₀ ρ : ℝ} (hξ₀ : 0 < ξ₀)
    (hξX : ξ₀ ≤ X) (hξ2 : ξ₀ ^ 2 < 2)
    (hp : ∀ x ∈ Icc 0 ξ₀, HasDerivAt p (p1 x) x) (hp1c : ContinuousOn p1 (Icc 0 ξ₀))
    (hp1 : ∀ x ∈ Ioo 0 ξ₀, HasDerivAt p1 (p2 x) x)
    (hp0 : p 0 = 1) (hpb : ∀ x ∈ Icc 0 ξ₀, |p x| ≤ 1)
    (hdef : ∀ x ∈ Ioo 0 ξ₀, |p2 x + 2 / x * p1 x + p x ^ 3| ≤ ρ) :
    (∀ x ∈ Icc 0 ξ₀, |θ x - p x| ≤ ξ₀ ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2)) ∧
    |θ1 ξ₀ - p1 ξ₀| ≤ ξ₀ * (3 * (ξ₀ ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2)) + ρ) / 3 := by
  have hsub : Icc 0 ξ₀ ⊆ Icc 0 X := Icc_subset_Icc le_rfl hξX
  have hIoo : ∀ x ∈ Ioo 0 ξ₀, x ∈ Ioo 0 X := fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hξX⟩
  have hθc : ContinuousOn θ (Icc 0 ξ₀) :=
    fun x hx => (L.hθ x (hsub hx)).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 ξ₀) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) (hdef (ξ₀ / 2) ⟨by linarith, by linarith⟩)
  -- the largest error D on [0, ξ₀]
  obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hξ₀.le)
    ((hθc.sub hpc).abs)
  set D := |θ x₁ - p x₁| with hD
  have hDall : ∀ x ∈ Icc 0 ξ₀, |θ x - p x| ≤ D := fun x hx => hmax hx
  -- flux error w = x²(θ1 − p1), w' = −x²(θ³ − p³) − x²·defect
  set w : ℝ → ℝ := fun x => x ^ 2 * (θ1 x - p1 x) with hw
  have hwbound : ∀ x ∈ Icc 0 ξ₀, |w x| ≤ (3 * D + ρ) * x ^ 3 / 3 := by
    have := abs_le_of_deriv_le_pow (g := w)
      (g' := fun x => 2 * x * (θ1 x - p1 x) + x ^ 2 * (θ2 x - p2 x)) (k := 3 * D + ρ) 2 hξ₀
      ((continuous_pow 2).continuousOn.mul ((L.hθ1c.mono hsub).sub hp1c))
      (fun x hx => ((hasDerivAt_pow 2 x).mul ((L.hθ1 x (hIoo x hx)).sub (hp1 x hx))).congr_deriv
        (by simp only [Pi.sub_apply]; push_cast; ring))
      (by simp [hw])
      (by
        intro x hx
        have hx0 : 0 < x := hx.1
        have he := L.heq x (hIoo x hx)
        have hd := hdef x hx
        have hl := cube_lip (abs_le_one L x (hsub (Ioo_subset_Icc_self hx)))
          (hpb x (Ioo_subset_Icc_self hx))
        have hDx := hDall x (Ioo_subset_Icc_self hx)
        have e : 2 * x * (θ1 x - p1 x) + x ^ 2 * (θ2 x - p2 x) =
            -(x ^ 2 * (θ x ^ 3 - p x ^ 3)) - x ^ 2 * (p2 x + 2 / x * p1 x + p x ^ 3) := by
          have : θ2 x = -(2 / x * θ1 x) - θ x ^ 3 := by linarith
          rw [this]; field_simp; ring
        rw [e]
        calc |-(x ^ 2 * (θ x ^ 3 - p x ^ 3)) - x ^ 2 * (p2 x + 2 / x * p1 x + p x ^ 3)|
            ≤ x ^ 2 * |θ x ^ 3 - p x ^ 3| + x ^ 2 * |p2 x + 2 / x * p1 x + p x ^ 3| := by
              refine (abs_sub _ _).trans ?_
              rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
          _ ≤ x ^ 2 * (3 * D) + x ^ 2 * ρ := by gcongr; linarith
          _ = (3 * D + ρ) * x ^ 2 := by ring)
    intro x hx
    have h := this x hx
    norm_num at h ⊢; linarith
  -- error bound |θ − p| ≤ (3D + ρ) x²/6
  have herr : ∀ x ∈ Icc 0 ξ₀, |θ x - p x| ≤ (3 * D + ρ) / 3 * x ^ 2 / 2 := by
    have := abs_le_of_deriv_le_pow (g := fun x => θ x - p x) (g' := fun x => θ1 x - p1 x)
      (k := (3 * D + ρ) / 3) 1 hξ₀ (hθc.sub hpc)
      (fun x hx => (L.hθ x (hsub (Ioo_subset_Icc_self hx))).sub (hp x (Ioo_subset_Icc_self hx)))
      (by simp [L.h0, hp0])
      (by
        intro x hx
        have hx0 : 0 < x := hx.1
        have h := hwbound x (Ioo_subset_Icc_self hx)
        simp only [hw, abs_mul, abs_of_nonneg (sq_nonneg x)] at h
        have hx2 : 0 < x ^ 2 := by positivity
        rw [pow_one]
        have : x ^ 2 * |θ1 x - p1 x| ≤ x ^ 2 * ((3 * D + ρ) / 3 * x) := by
          calc x ^ 2 * |θ1 x - p1 x| ≤ (3 * D + ρ) * x ^ 3 / 3 := h
            _ = x ^ 2 * ((3 * D + ρ) / 3 * x) := by ring
        exact le_of_mul_le_mul_left this hx2)
    intro x hx
    have h := this x hx
    norm_num at h ⊢; linarith
  -- at the worst point: D ≤ ξ₀²(3D + ρ)/6
  have hD0 : 0 ≤ D := abs_nonneg _
  have hDle : D ≤ (3 * D + ρ) / 3 * ξ₀ ^ 2 / 2 := by
    have h := herr x₁ hx₁
    have : x₁ ^ 2 ≤ ξ₀ ^ 2 := pow_le_pow_left₀ hx₁.1 hx₁.2 2
    have : (3 * D + ρ) / 3 * x₁ ^ 2 / 2 ≤ (3 * D + ρ) / 3 * ξ₀ ^ 2 / 2 := by
      have : 0 ≤ (3 * D + ρ) / 3 := by positivity
      gcongr
    linarith
  have hden : 0 < 6 - 3 * ξ₀ ^ 2 := by linarith
  have hDfin : D ≤ ξ₀ ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2) := by
    rw [le_div_iff₀ hden]; nlinarith
  refine ⟨fun x hx => (hDall x hx).trans hDfin, ?_⟩
  -- slope at ξ₀
  have h := hwbound ξ₀ (right_mem_Icc.mpr hξ₀.le)
  simp only [hw, abs_mul, abs_of_nonneg (sq_nonneg ξ₀)] at h
  have hx2 : 0 < ξ₀ ^ 2 := by positivity
  have h' : ξ₀ ^ 2 * |θ1 ξ₀ - p1 ξ₀| ≤ ξ₀ ^ 2 * (ξ₀ * (3 * D + ρ) / 3) := by
    calc ξ₀ ^ 2 * |θ1 ξ₀ - p1 ξ₀| ≤ (3 * D + ρ) * ξ₀ ^ 3 / 3 := h
      _ = ξ₀ ^ 2 * (ξ₀ * (3 * D + ρ) / 3) := by ring
  have := le_of_mul_le_mul_left h' hx2
  calc |θ1 ξ₀ - p1 ξ₀| ≤ ξ₀ * (3 * D + ρ) / 3 := this
    _ ≤ ξ₀ * (3 * (ξ₀ ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2)) + ρ) / 3 := by gcongr

/-- |a³ − b³| ≤ 3B²|a − b| for |a|, |b| ≤ B. -/
theorem cube_lipB {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a ^ 3 - b ^ 3| ≤ 3 * B ^ 2 * |a - b| := by
  have e : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [e, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have h1 : a ^ 2 ≤ B ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h2 : b ^ 2 ≤ B ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have h3 : |a * b| ≤ B ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg b) hB
  calc |a ^ 2 + a * b + b ^ 2| ≤ |a ^ 2| + |a * b| + |b ^ 2| := abs_add_three _ _ _
    _ ≤ 3 * B ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg b)]; linarith

/-- **Grönwall cell step.** On a cell [a, b] ⊆ (0, X], let p approximate θ with p' = p1,
p1' = p2, |θ|, |p| ≤ B and defect |p2 + 2p1/x + p³| ≤ ρ. With a weight w > 0 and
K ≥ max(1/w, 3wB² + 2/a), the error vector (θ − p, w(θ' − p')) in the max norm stays below
gronwallBound δ K (wρ) (x − a) if it starts below δ. -/
theorem cell_step (L : LE θ θ1 θ2 X) {a b B w ρ δ K : ℝ} (ha : 0 < a)
    (hbX : b ≤ X) (hw : 0 < w) {p p1 p2 : ℝ → ℝ}
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p1 x) x) (hp1 : ∀ x ∈ Icc a b, HasDerivAt p1 (p2 x) x)
    (hθB : ∀ x ∈ Icc a b, |θ x| ≤ B) (hpB : ∀ x ∈ Icc a b, |p x| ≤ B)
    (hdef : ∀ x ∈ Icc a b, |p2 x + 2 / x * p1 x + p x ^ 3| ≤ ρ)
    (hK1 : 1 / w ≤ K) (hK2 : w * (3 * B ^ 2) + 2 / a ≤ K)
    (h0 : |θ a - p a| ≤ δ) (h1 : w * |θ1 a - p1 a| ≤ δ) :
    ∀ x ∈ Icc a b, |θ x - p x| ≤ gronwallBound δ K (w * ρ) (x - a) ∧
      w * |θ1 x - p1 x| ≤ gronwallBound δ K (w * ρ) (x - a) := by
  have hsub : Icc a b ⊆ Icc 0 X := Icc_subset_Icc ha.le hbX
  set f : ℝ → ℝ × ℝ := fun x => (θ x - p x, w * (θ1 x - p1 x)) with hf
  set f' : ℝ → ℝ × ℝ := fun x => (θ1 x - p1 x, w * (θ2 x - p2 x)) with hf'
  have hnorm : ∀ x, ‖f x‖ = max |θ x - p x| (w * |θ1 x - p1 x|) := by
    intro x
    simp only [hf, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (a := a) (b := b)
    (δ := δ) (K := K) (ε := w * ρ)
    (by
      apply ContinuousOn.prodMk
      · exact fun x hx => ((L.hθ x (hsub hx)).sub (hp x hx)).continuousAt.continuousWithinAt
      · exact ((L.hθ1c.mono hsub).sub
          (fun x hx => (hp1 x hx).continuousAt.continuousWithinAt)).const_smul w)
    (by
      intro x hx
      have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx
      have hxO : x ∈ Ioo 0 X := ⟨lt_of_lt_of_le ha hx.1, lt_of_lt_of_le hx.2 hbX⟩
      exact (HasDerivAt.prodMk ((L.hθ x (hsub hxI)).sub (hp x hxI))
        (((L.hθ1 x hxO).sub (hp1 x hxI)).const_mul w)).hasDerivWithinAt)
    (by rw [hnorm]; exact max_le h0 h1)
    (by
      intro x hx
      have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx
      have hxO : x ∈ Ioo 0 X := ⟨lt_of_lt_of_le ha hx.1, lt_of_lt_of_le hx.2 hbX⟩
      have hx0 : 0 < x := hxO.1
      have hn := hnorm x
      have hA : |θ x - p x| ≤ ‖f x‖ := hn ▸ le_max_left _ _
      have hB : w * |θ1 x - p1 x| ≤ ‖f x‖ := hn ▸ le_max_right _ _
      have hfn : 0 ≤ ‖f x‖ := norm_nonneg _
      have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
      rw [show ‖f' x‖ = max |θ1 x - p1 x| (w * |θ2 x - p2 x|) by
        simp only [hf', Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hw]]
      apply max_le
      · -- |θ1 − p1| ≤ (1/w)‖f‖ ≤ K‖f‖
        have : |θ1 x - p1 x| ≤ 1 / w * ‖f x‖ := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hw]; linarith
        have : 1 / w * ‖f x‖ ≤ K * ‖f x‖ := mul_le_mul_of_nonneg_right hK1 hfn
        have : 0 ≤ w * ρ := mul_nonneg hw.le ((abs_nonneg _).trans (hdef x hxI))
        linarith
      · have he := L.heq x hxO
        have e : θ2 x - p2 x = -(2 / x) * (θ1 x - p1 x) - (θ x ^ 3 - p x ^ 3)
            - (p2 x + 2 / x * p1 x + p x ^ 3) := by linarith
        have hcube := cube_lipB (hθB x hxI) (hpB x hxI)
        have hd := hdef x hxI
        have hxa : 2 / x ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha hx.1
        have t1 : |θ2 x - p2 x| ≤ 2 / x * |θ1 x - p1 x| + 3 * B ^ 2 * |θ x - p x| + ρ := by
          rw [e]
          calc |-(2 / x) * (θ1 x - p1 x) - (θ x ^ 3 - p x ^ 3) - (p2 x + 2 / x * p1 x + p x ^ 3)|
              ≤ |-(2 / x) * (θ1 x - p1 x)| + |θ x ^ 3 - p x ^ 3|
                + |p2 x + 2 / x * p1 x + p x ^ 3| := by
                refine (abs_sub _ _).trans ?_
                gcongr
                exact abs_sub _ _
            _ ≤ 2 / x * |θ1 x - p1 x| + 3 * B ^ 2 * |θ x - p x| + ρ := by
                rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 / x)]
                gcongr
        have t2 : w * |θ2 x - p2 x| ≤ 2 / a * ‖f x‖ + w * (3 * B ^ 2) * ‖f x‖ + w * ρ := by
          have := mul_le_mul_of_nonneg_left t1 hw.le
          have k1 : w * (2 / x * |θ1 x - p1 x|) ≤ 2 / a * ‖f x‖ := by
            calc w * (2 / x * |θ1 x - p1 x|) = 2 / x * (w * |θ1 x - p1 x|) := by ring
              _ ≤ 2 / a * ‖f x‖ := mul_le_mul hxa hB (by positivity) (by positivity)
          have k2 : w * (3 * B ^ 2 * |θ x - p x|) ≤ w * (3 * B ^ 2) * ‖f x‖ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)
          nlinarith
        have : (2 / a + w * (3 * B ^ 2)) * ‖f x‖ ≤ K * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hfn
        nlinarith)
  intro x hx
  have h := key x hx
  rw [hnorm] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- A numeric form of the Grönwall bound: if K > 0, 0 ≤ δ, 0 ≤ ε and exp(K t) ≤ E, then
gronwallBound δ K ε t ≤ δE + (ε/K)(E − 1). -/
theorem gronwall_le {δ K ε t E : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hE : Real.exp (K * t) ≤ E) :
    gronwallBound δ K ε t ≤ δ * E + ε / K * (E - 1) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have : 0 ≤ ε / K := div_nonneg hε hK.le
  show δ * Real.exp (K * t) + ε / K * (Real.exp (K * t) - 1) ≤ δ * E + ε / K * (E - 1)
  gcongr

end JVGPhysicsProver.Validated
