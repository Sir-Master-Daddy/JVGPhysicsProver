import JVGPhysicsProver.Theories.ProfileLimit

/-!
# Profile limits under a change of the solar field ψ (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map's `Point.psi` is a solver value. Where ψ at 8 kpc is proved to lie in an interval
(Validated/Halo), the rule (user, Dec 18 2026) is: use the proved interval, no tolerance.
Every ψ-dependent prediction (LLR, Cassini) is ψ² times a ψ-free factor, so replacing ψ by ψ'
multiplies those slopes by λ = ψ'²/ψ². This file proves, once and for all:

* `dchi2_one_rescale`: for one Gaussian measurement, Δχ² at slope λk and coupling b equals
  Δχ² at slope k and coupling λb (λ > 0). Hence a limit proved at the stored ψ transfers.
* `dchi2_le_of_between`: Δχ² is convex with Δχ² ≥ 0, so if b = 0 and b₁ are allowed by one
  test, every b in [0, b₁] is too.
* `kLLR_withPsi`, `kCas_withPsi`: the slopes at ψ' are λ times the slopes at the stored ψ.
-/

namespace JVGPhysicsProver.Theories.ProfileLimit
open JVGPhysicsProver
noncomputable section

/-- The map point with the solar field ψ replaced (all other solver outputs kept). -/
def Point.withPsi (P : Point) (ψ : ℝ) : Point := { P with psi := ψ }

theorem dchi2_one (k : ℝ) (m : ℝ × ℝ) (b : ℝ) :
    dchi2 (one k m) b =
      q (k ^ 2 / m.2 ^ 2) (k * m.1 / m.2 ^ 2) b - qmin (k ^ 2 / m.2 ^ 2) (k * m.1 / m.2 ^ 2) := by
  simp [dchi2, one, qa, qc]

theorem qa_one_nonneg (k : ℝ) (m : ℝ × ℝ) : 0 ≤ qa (one k m) := by
  simp only [qa, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  positivity

/-- Rescaling the slope by λ > 0 is the same as rescaling the coupling by λ. -/
theorem dchi2_one_rescale {l k : ℝ} (b : ℝ) (m : ℝ × ℝ) (hl : 0 < l) (hk : k ≠ 0) (hσ : m.2 ≠ 0) :
    dchi2 (one (l * k) m) b = dchi2 (one k m) (l * b) := by
  rw [dchi2_one, dchi2_one]
  have hc : (0 < l * k * m.1 / m.2 ^ 2) ↔ (0 < k * m.1 / m.2 ^ 2) := by
    rw [show l * k * m.1 / m.2 ^ 2 = l * (k * m.1 / m.2 ^ 2) by ring]
    exact mul_pos_iff_of_pos_left hl
  have hl0 : l ≠ 0 := hl.ne'
  unfold qmin q
  split_ifs with h1 h2 h2
  · field_simp
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · ring

/-- Convexity: a test that allows b = 0 and b = b₁ allows every b between them. -/
theorem dchi2_le_of_between {ms : List (ℝ × ℝ × ℝ)} {T b b₁ : ℝ} (ha : 0 ≤ qa ms)
    (h0 : dchi2 ms 0 ≤ T) (h1 : dchi2 ms b₁ ≤ T) (hb : 0 ≤ b) (hb₁ : b ≤ b₁) :
    dchi2 ms b ≤ T := by
  unfold dchi2 q at *
  set a := qa ms
  set c := qc ms
  set m := qmin a c
  have h0' : -m ≤ T := by simpa using h0
  rcases eq_or_lt_of_le (hb.trans hb₁) with hz | hpos
  · have : b = 0 := le_antisymm (hz ▸ hb₁) hb
    subst this; simpa using h0
  · -- b₁ (q b − m) ≤ b (q b₁ − m) + (b₁ − b)(−m) ≤ b₁ T
    have key : b₁ * (a * b ^ 2 - 2 * c * b) ≤ b * (a * b₁ ^ 2 - 2 * c * b₁) := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hpos.le (sub_nonneg.mpr hb₁))]
    have e1 : b * (a * b₁ ^ 2 - 2 * c * b₁ - m) ≤ b * T := mul_le_mul_of_nonneg_left h1 hb
    have e2 : (b₁ - b) * (-m) ≤ (b₁ - b) * T := mul_le_mul_of_nonneg_left h0' (sub_nonneg.mpr hb₁)
    have : b₁ * (a * b ^ 2 - 2 * c * b - m) ≤ b₁ * T := by nlinarith
    exact le_of_mul_le_mul_left this hpos

theorem kLLR_withPsi (P : Point) (ψ : ℝ) (h : P.psi ≠ 0) :
    kLLR (P.withPsi ψ) = ψ ^ 2 / P.psi ^ 2 * kLLR P := by
  unfold kLLR Point.withPsi; field_simp

theorem kCas_withPsi (P : Point) (ψ : ℝ) (h : P.psi ≠ 0) :
    kCas (P.withPsi ψ) = ψ ^ 2 / P.psi ^ 2 * kCas P := by
  unfold kCas Point.withPsi; field_simp

theorem negkCas_withPsi (P : Point) (ψ : ℝ) (h : P.psi ≠ 0) :
    -kCas (P.withPsi ψ) = ψ ^ 2 / P.psi ^ 2 * -kCas P := by
  rw [kCas_withPsi P ψ h]; ring

end
end JVGPhysicsProver.Theories.ProfileLimit
