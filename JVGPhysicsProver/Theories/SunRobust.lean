import JVGPhysicsProver.Theories.ProfileLimit

/-!
# The map's limits survive the certified solar charge (Dec 7, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Each map point P carries the solver's Sun charge `P.Qs` and the main-sequence charge
`P.Qstar = 0.12 Q⊙(M)/Q⊙(10⁻³)`. The Sun certificate (Validated/SunQ, SunCharge) proves an
interval for the true charge; this file shows the map's conclusions move by at most a factor
1 ± ε when both values are replaced by any Qs, Qstar within relative distance ε.

The reason is exact: every prediction is k·b, and changing Qs (or 1 − Qstar) by a factor s
multiplies every LLR and Cassini k (or every MaNGA and dwarf k) by s, which is the same as
testing b·s (`dchi2_scale`). Every test also passes at b = 0 (Cauchy–Schwarz bounds the
profile Δχ² at 0 by Σ(μ/σ)², at most 1.83 < 2.7055), and a convex test that passes at 0 and at
L passes on [0, L] (`allowed_mono`). So

  `robust`: allowed P L ⇒ allowed P' (L/(1+ε)), and (allowed P b ⇒ b < U) ⇒ (allowed P' b ⇒ b < U/(1−ε)).
-/

namespace JVGPhysicsProver.Theories.ProfileLimit
open JVGPhysicsProver
noncomputable section

/-- P with the Sun's charge and the main-sequence charge replaced. -/
def withSun (P : Point) (Qs Qstar : ℝ) : Point := { P with Qs := Qs, Qstar := Qstar }

/-- Every prediction coefficient multiplied by s. -/
def scale (s : ℝ) (ms : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  ms.map fun m => (s * m.1, m.2.1, m.2.2)

theorem qa_scale (s : ℝ) (ms : List (ℝ × ℝ × ℝ)) : qa (scale s ms) = s ^ 2 * qa ms := by
  induction ms with
  | nil => simp [qa, scale]
  | cons m ms ih =>
    simp only [qa, scale, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [show (List.map ((fun m : ℝ × ℝ × ℝ => m.1 ^ 2 / m.2.2 ^ 2) ∘
      fun m : ℝ × ℝ × ℝ => (s * m.1, m.2.1, m.2.2)) ms).sum = s ^ 2 *
      (List.map (fun m : ℝ × ℝ × ℝ => m.1 ^ 2 / m.2.2 ^ 2) ms).sum from ih]
    ring

theorem qc_scale (s : ℝ) (ms : List (ℝ × ℝ × ℝ)) : qc (scale s ms) = s * qc ms := by
  induction ms with
  | nil => simp [qc, scale]
  | cons m ms ih =>
    simp only [qc, scale, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [show (List.map ((fun m : ℝ × ℝ × ℝ => m.1 * m.2.1 / m.2.2 ^ 2) ∘
      fun m : ℝ × ℝ × ℝ => (s * m.1, m.2.1, m.2.2)) ms).sum = s *
      (List.map (fun m : ℝ × ℝ × ℝ => m.1 * m.2.1 / m.2.2 ^ 2) ms).sum from ih]
    ring

/-- Scaling every k by s > 0 is testing b·s. -/
theorem dchi2_scale {s : ℝ} (hs : 0 < s) (ms : List (ℝ × ℝ × ℝ)) (b : ℝ) :
    dchi2 (scale s ms) b = dchi2 ms (s * b) := by
  unfold dchi2
  rw [qa_scale, qc_scale]
  have hmin : qmin (s ^ 2 * qa ms) (s * qc ms) = qmin (qa ms) (qc ms) := by
    unfold qmin
    by_cases hc : 0 < qc ms
    · simp only [mul_pos hs hc, hc, ↓reduceIte]
      rw [mul_pow, neg_div, neg_div, mul_div_mul_left _ _ (by positivity)]
    · have hsc : ¬ 0 < s * qc ms := by intro h; exact hc (pos_of_mul_pos_right h hs.le)
      simp only [hsc, hc, ↓reduceIte]
  rw [hmin]; unfold q; ring

theorem qa_nonneg (ms : List (ℝ × ℝ × ℝ)) : 0 ≤ qa ms :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
    positivity)

/-- A test that passes at 0 and at L passes on [0, L] (the quadratic is convex). -/
theorem dchi2_mono {ms : List (ℝ × ℝ × ℝ)} {T L x : ℝ} (h0 : dchi2 ms 0 ≤ T)
    (hL : dchi2 ms L ≤ T) (hx0 : 0 ≤ x) (hxL : x ≤ L) : dchi2 ms x ≤ T := by
  unfold dchi2 q at *
  have ha := qa_nonneg ms
  set a := qa ms; set c := qc ms; set m := qmin a c
  rcases eq_or_lt_of_le (hx0.trans hxL) with hL0 | hLp
  · have : x = 0 := le_antisymm (hL0 ▸ hxL) hx0
    subst this; exact h0
  · have key : L * (a * x ^ 2 - 2 * c * x) ≤ (L - x) * (a * 0 ^ 2 - 2 * c * 0) +
        x * (a * L ^ 2 - 2 * c * L) := by
      nlinarith [mul_nonneg (mul_nonneg ha hx0) (mul_nonneg hLp.le (sub_nonneg.2 hxL))]
    have h1 : (L - x) * (a * 0 ^ 2 - 2 * c * 0 - m) ≤ (L - x) * T :=
      mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hxL)
    have h2 : x * (a * L ^ 2 - 2 * c * L - m) ≤ x * T := mul_le_mul_of_nonneg_left hL hx0
    by_contra hc; push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hLp]

/-- Δχ² at b = 0 is at most S whenever qc² ≤ qa · S (Cauchy–Schwarz gives S = Σ(μ/σ)²). -/
theorem dchi2_zero_le {ms : List (ℝ × ℝ × ℝ)} {S : ℝ} (hS : 0 ≤ S)
    (h : qc ms ^ 2 ≤ qa ms * S) : dchi2 ms 0 ≤ S := by
  unfold dchi2 q qmin
  by_cases hc : 0 < qc ms
  · simp only [hc, ↓reduceIte]
    have ha : 0 < qa ms := by
      rcases eq_or_lt_of_le (qa_nonneg ms) with h0 | h0
      · rw [← h0, zero_mul] at h; nlinarith
      · exact h0
    rw [show qa ms * 0 ^ 2 - 2 * qc ms * 0 - -(qc ms ^ 2) / qa ms = qc ms ^ 2 / qa ms by ring,
      div_le_iff₀ ha]
    linarith
  · simp only [hc, ↓reduceIte]; simpa using hS

theorem cs_one (k : ℝ) (m : ℝ × ℝ) :
    qc (one k m) ^ 2 ≤ qa (one k m) * (m.1 ^ 2 / m.2 ^ 2) := by
  simp only [qc, qa, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show k * m.1 / m.2 ^ 2 = (k / m.2) * (m.1 / m.2) by rw [div_mul_div_comm, sq],
    show k ^ 2 / m.2 ^ 2 = (k / m.2) ^ 2 by rw [div_pow],
    show m.1 ^ 2 / m.2 ^ 2 = (m.1 / m.2) ^ 2 by rw [div_pow]]
  ring_nf; rfl

theorem cs_three (k₁ k₂ k₃ μ₁ μ₂ μ₃ σ₁ σ₂ σ₃ : ℝ) :
    qc [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂), (k₃, μ₃, σ₃)] ^ 2 ≤
      qa [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂), (k₃, μ₃, σ₃)] *
        (μ₁ ^ 2 / σ₁ ^ 2 + μ₂ ^ 2 / σ₂ ^ 2 + μ₃ ^ 2 / σ₃ ^ 2) := by
  simp only [qc, qa, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e1 : ∀ k μ σ : ℝ, k * μ / σ ^ 2 = (k / σ) * (μ / σ) := fun k μ σ => by
    rw [div_mul_div_comm, sq]
  have e2 : ∀ k σ : ℝ, k ^ 2 / σ ^ 2 = (k / σ) ^ 2 := fun k σ => by rw [div_pow]
  rw [e1, e1, e1, e2 k₁, e2 k₂, e2 k₃, e2 μ₁, e2 μ₂, e2 μ₃]
  set x₁ := k₁ / σ₁; set x₂ := k₂ / σ₂; set x₃ := k₃ / σ₃
  set y₁ := μ₁ / σ₁; set y₂ := μ₂ / σ₂; set y₃ := μ₃ / σ₃
  nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
    sq_nonneg (x₂ * y₃ - x₃ * y₂)]

/-! ## The two groups of tests -/

/-- The seven LLR and Cassini tests at x (coefficients kLLR, ±kCas). -/
def solTests (P : Point) (x : ℝ) : Prop :=
  dchi2 (one (kLLR P) llr_epm21) x ≤ T95.value ∧
  dchi2 (one (kLLR P) llr_inpop21) x ≤ T95.value ∧
  dchi2 (one (kLLR P) llr_de430) x ≤ T95.value ∧
  dchi2 (one (kLLR P) llr_biskupek) x ≤ T95.value ∧
  dchi2 (one (kLLR P) llr_williams) x ≤ T95.value ∧
  dchi2 (one (kCas P) cassini) x ≤ T95.value ∧
  dchi2 (one (-kCas P) cassini) x ≤ T95.value

/-- The MaNGA and four dwarf tests at x (coefficients kD). -/
def dwTests (P : Point) (x : ℝ) : Prop :=
  kD P P.Fm5 * x ≤ manga_max ∧
  dchi2 [(kD P P.Fwrh, d_wlm_rh.1, d_wlm_rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwout, d_wlm_out.1, d_wlm_out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwrh, d_wlm_mk_rh.1, d_wlm_mk_rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwout, d_wlm_mk_out.1, d_wlm_mk_out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value

theorem allowed_iff (P : Point) (b : ℝ) : allowed P b ↔ solTests P b ∧ dwTests P b := by
  unfold allowed solTests dwTests; simp only [and_assoc]

theorem one_le (k : ℝ) {m : ℝ × ℝ} (h : m.1 ^ 2 / m.2 ^ 2 ≤ T95.value) :
    dchi2 (one k m) 0 ≤ T95.value :=
  (dchi2_zero_le (by positivity) (cs_one k m)).trans h

theorem three_le (k₁ k₂ k₃ : ℝ) {m₁ m₂ m₃ : ℝ × ℝ}
    (h : m₁.1 ^ 2 / m₁.2 ^ 2 + m₂.1 ^ 2 / m₂.2 ^ 2 + m₃.1 ^ 2 / m₃.2 ^ 2 ≤ T95.value) :
    dchi2 [(k₁, m₁.1, m₁.2), (k₂, m₂.1, m₂.2), (k₃, m₃.1, m₃.2)] 0 ≤ T95.value :=
  (dchi2_zero_le (by positivity) (cs_three k₁ k₂ k₃ _ _ _ _ _ _)).trans h

/-- Every test passes at b = 0, at every point: the largest (μ/σ)² sum is 1.83 < 2.7055. -/
theorem solTests_zero (P : Point) : solTests P 0 := by
  refine ⟨one_le _ ?_, one_le _ ?_, one_le _ ?_, one_le _ ?_, one_le _ ?_, one_le _ ?_,
    one_le _ ?_⟩ <;>
  norm_num [T95, llr_epm21, llr_inpop21, llr_de430, llr_biskupek, llr_williams, cassini]

theorem dwTests_zero (P : Point) : dwTests P 0 := by
  refine ⟨by norm_num [manga_max], three_le _ _ _ ?_, three_le _ _ _ ?_, three_le _ _ _ ?_,
    three_le _ _ _ ?_⟩ <;>
  norm_num [T95, d_wlm_rh, d_wlm_out, d_wlm_mk_rh, d_wlm_mk_out, d_ic1613, d_eso488]

theorem solTests_mono {P : Point} {L x : ℝ} (h : solTests P L) (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    solTests P x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := solTests_zero P
  exact ⟨dchi2_mono z1 a1 hx0 hxL, dchi2_mono z2 a2 hx0 hxL, dchi2_mono z3 a3 hx0 hxL,
    dchi2_mono z4 a4 hx0 hxL, dchi2_mono z5 a5 hx0 hxL, dchi2_mono z6 a6 hx0 hxL,
    dchi2_mono z7 a7 hx0 hxL⟩

theorem dwTests_mono {P : Point} {L x : ℝ} (h : dwTests P L) (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    dwTests P x := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨-, z2, z3, z4, z5⟩ := dwTests_zero P
  refine ⟨?_, dchi2_mono z2 a2 hx0 hxL, dchi2_mono z3 a3 hx0 hxL, dchi2_mono z4 a4 hx0 hxL,
    dchi2_mono z5 a5 hx0 hxL⟩
  rcases le_or_gt 0 (kD P P.Fm5) with hk | hk
  · exact (mul_le_mul_of_nonneg_left hxL hk).trans a1
  · have : kD P P.Fm5 * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk.le hx0
    exact this.trans (by norm_num [manga_max])

/-- Replacing the charges multiplies the LLR/Cassini tests' b by s and the dwarf tests' b by s'. -/
theorem withSun_tests {P : Point} {Qs Qst : ℝ} (hP : P.Qs ≠ 0) (hP' : P.Qstar ≠ 1)
    {s s' : ℝ} (hs : s = Qs / P.Qs) (hs' : s' = (1 - Qst) / (1 - P.Qstar)) (h0 : 0 < s)
    (h0' : 0 < s') (b : ℝ) :
    allowed (withSun P Qs Qst) b ↔ solTests P (s * b) ∧ dwTests P (s' * b) := by
  have hl : kLLR (withSun P Qs Qst) = s * kLLR P := by
    simp only [kLLR, withSun, hs]; field_simp
  have hc : kCas (withSun P Qs Qst) = s * kCas P := by
    simp only [kCas, withSun, hs]; field_simp
  have hd : ∀ F, kD (withSun P Qs Qst) F = s' * kD P F := by
    intro F
    have : (1 : ℝ) - P.Qstar ≠ 0 := sub_ne_zero.2 (Ne.symm hP')
    simp only [kD, withSun, hs']; field_simp
  have o : ∀ k m, one (s * k) m = scale s (one k m) := fun _ _ => rfl
  have o' : ∀ (k₁ k₂ k₃ : ℝ) (m₁ m₂ m₃ : ℝ × ℝ),
      [(s' * k₁, m₁.1, m₁.2), (s' * k₂, m₂.1, m₂.2), (s' * k₃, m₃.1, m₃.2)] =
        scale s' [(k₁, m₁.1, m₁.2), (k₂, m₂.1, m₂.2), (k₃, m₃.1, m₃.2)] := fun _ _ _ _ _ _ => rfl
  rw [allowed_iff]
  unfold solTests dwTests
  rw [hl, hc, show -(s * kCas P) = s * -kCas P by ring, o, o, o, o, o, o, o,
    dchi2_scale h0, dchi2_scale h0, dchi2_scale h0, dchi2_scale h0, dchi2_scale h0,
    dchi2_scale h0, dchi2_scale h0, hd, hd, hd, hd, hd, o', o', o', o',
    dchi2_scale h0', dchi2_scale h0', dchi2_scale h0', dchi2_scale h0']
  simp only [withSun]
  rw [show s' * kD P P.Fm5 * b = kD P P.Fm5 * (s' * b) by ring]

/-- **Robustness.** If the charges move by a relative ε < 1, the lower limit L survives as
L/(1+ε) and the upper limit U as U/(1−ε). -/
theorem robust {P : Point} {Qs Qst ε L U : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hP : 0 < P.Qs)
    (hPs : P.Qstar < 1) (h1 : |Qs / P.Qs - 1| ≤ ε) (h2 : |(1 - Qst) / (1 - P.Qstar) - 1| ≤ ε)
    (hL0 : 0 ≤ L) (hL : allowed P L) (hU : ∀ b, allowed P b → b < U) :
    allowed (withSun P Qs Qst) (L / (1 + ε)) ∧
      ∀ b, allowed (withSun P Qs Qst) b → b < U / (1 - ε) := by
  set s := Qs / P.Qs; set s' := (1 - Qst) / (1 - P.Qstar)
  obtain ⟨hs1, hs2⟩ := abs_sub_le_iff.1 h1
  obtain ⟨hs1', hs2'⟩ := abs_sub_le_iff.1 h2
  have hs0 : 0 < s := by linarith
  have hs0' : 0 < s' := by linarith
  have hT := withSun_tests (Qs := Qs) (Qst := Qst) hP.ne' hPs.ne rfl rfl hs0 hs0'
  have hU0 : 0 < U := hU 0 ((allowed_iff P 0).2 ⟨solTests_zero P, dwTests_zero P⟩)
  refine ⟨?_, fun b hb => ?_⟩
  · have hb0 : 0 ≤ L / (1 + ε) := div_nonneg hL0 (by linarith)
    have hsb : ∀ t, t ≤ 1 + ε → t * (L / (1 + ε)) ≤ L := fun t ht => by
      calc t * (L / (1 + ε)) ≤ (1 + ε) * (L / (1 + ε)) := mul_le_mul_of_nonneg_right ht hb0
        _ = L := by field_simp
    obtain ⟨hsL, hdL⟩ := (allowed_iff P L).1 hL
    exact (hT _).2 ⟨solTests_mono hsL (mul_nonneg hs0.le hb0) (hsb s (by linarith)),
      dwTests_mono hdL (mul_nonneg hs0'.le hb0) (hsb s' (by linarith))⟩
  · rcases lt_or_ge b 0 with hneg | hb0
    · exact hneg.trans (div_pos hU0 (by linarith))
    obtain ⟨hsb, hdb⟩ := (hT b).1 hb
    set μ := min s s'
    have hμ0 : 0 ≤ μ * b := mul_nonneg (le_min hs0.le hs0'.le) hb0
    have hA : allowed P (μ * b) := (allowed_iff P _).2
      ⟨solTests_mono hsb hμ0 (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0),
        dwTests_mono hdb hμ0 (mul_le_mul_of_nonneg_right (min_le_right _ _) hb0)⟩
    have hμ : 1 - ε ≤ μ := le_min (by linarith) (by linarith)
    rw [lt_div_iff₀ (by linarith)]
    calc b * (1 - ε) ≤ μ * b := by nlinarith
      _ < U := hU _ hA

theorem rel_le {x lo hi d ε : ℝ} (hd : 0 < d) (hx : lo ≤ x ∧ x ≤ hi) (h1 : d * (1 - ε) ≤ lo)
    (h2 : hi ≤ d * (1 + ε)) : |x / d - 1| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', div_le_iff₀ hd]; linarith
  · rw [sub_le_comm, le_div_iff₀ hd]; linarith

/-- **Robustness against a certified interval.** If the true Sun charge Qs lies in [lo, hi], the
true charge at M = 10⁻³ in [a, a'], and both intervals sit within relative ε of the declared
`P.Qs` and `P.Qstar`, then with Qstar = 0.12 Qs/Q(10⁻³) (the map's rule) the point's limits
survive as L/(1+ε) and U/(1−ε). -/
theorem robust_cert {P : Point} {lo hi a a' ε L U Qs Q₃ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a')
    (hL0 : 0 ≤ L) (hL : allowed P L) (hU : ∀ b, allowed P b → b < U) :
    allowed (withSun P Qs (12 / 100 * Qs / Q₃)) (L / (1 + ε)) ∧
      ∀ b, allowed (withSun P Qs (12 / 100 * Qs / Q₃)) b → b < U / (1 - ε) := by
  obtain ⟨hq1, hq2⟩ := hQs
  obtain ⟨hr1, hr2⟩ := hQ₃
  have hPq : 0 < P.Qs := by
    by_contra h; push Not at h; nlinarith
  have ha' : 0 < a' := ha.trans_le (hr1.trans hr2)
  have hQ3 : 0 < Q₃ := ha.trans_le hr1
  have hs1 : 12 / 100 * Qs / Q₃ ≤ 12 / 100 * hi / a := by
    rw [div_le_div_iff₀ hQ3 ha]; nlinarith
  have hs2 : 12 / 100 * lo / a' ≤ 12 / 100 * Qs / Q₃ := by
    rw [div_le_div_iff₀ ha' hQ3]; nlinarith
  have hpos : 0 < 1 - 12 / 100 * hi / a := by
    rw [sub_pos, div_lt_one ha]; exact h5
  have hPs : P.Qstar < 1 := by
    by_contra h; push Not at h
    have : (1 - P.Qstar) * (1 + ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have : 1 - 12 / 100 * hi / a ≤ 1 - 12 / 100 * lo / a' := by linarith
    linarith
  exact robust hε0 hε1 hPq hPs (rel_le hPq ⟨hq1, hq2⟩ h1 h2)
    (rel_le (by linarith) ⟨by linarith, by linarith⟩ h3 h4) hL0 hL hU

end
end JVGPhysicsProver.Theories.ProfileLimit
