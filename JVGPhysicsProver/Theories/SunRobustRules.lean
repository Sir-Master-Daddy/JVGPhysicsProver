import JVGPhysicsProver.Theories.SunRobust
import JVGPhysicsProver.Theories.SensitivityRules

/-!
# Table III survives the certified solar charge (Dec 10, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

`SunRobust.robust_cert` carries the certified Sun charge through the primary rule `allowed`.
Table III (`SensitivityRules`) uses five more rules. Every rule is the seven Solar System tests
(`solTests`) together with a set of dwarf/MaNGA tests whose coefficients are all `kD`, so the
argument of `SunRobust` applies to any such rule. `DwRule` packages what it needs from the dwarf
part: it passes at b = 0, it is down-closed on [0, L], and replacing the main-sequence charge
rescales its b by s' = (1 − Qst)/(1 − P.Qstar).

* `DwRule.cap_cert`: a cap S on the 150 kpc excess under the rule becomes S/(1 − ε) with the
  certified charges; `DwRule.lower_cert`: an allowed L stays allowed as L/(1 + ε).
* Instances: `dPrimary` (= `allowed`, rules PRIMARY and ISO), `dV rh out` (W1, UNCORR),
  `dBoth`, `dNoWLM`, each with an `_iff` showing the instance is exactly the rule in
  `SensitivityRules`.
-/

namespace JVGPhysicsProver.Theories.SunRobustRules
open JVGPhysicsProver JVGPhysicsProver.Theories.ProfileLimit JVGPhysicsProver.Theories.SensitivityRules
noncomputable section

/-! ## Scaling the coefficients -/

theorem scale_cons (s : ℝ) (m : ℝ × ℝ × ℝ) (ms : List (ℝ × ℝ × ℝ)) :
    scale s (m :: ms) = (s * m.1, m.2.1, m.2.2) :: scale s ms := rfl
theorem scale_nil (s : ℝ) : scale s [] = [] := rfl

theorem dchi2_smul {s : ℝ} (hs : 0 < s) (ms : List (ℝ × ℝ × ℝ)) (b : ℝ) :
    dchi2 ms (s * b) = dchi2 (scale s ms) b := (dchi2_scale hs ms b).symm

theorem kD_withSun (P : Point) (Qs Qst F : ℝ) (hP : P.Qstar ≠ 1) :
    kD (withSun P Qs Qst) F = (1 - Qst) / (1 - P.Qstar) * kD P F := by
  have : (1 : ℝ) - P.Qstar ≠ 0 := sub_ne_zero.2 (Ne.symm hP)
  simp only [kD, withSun]; field_simp

theorem kLLR_withSun (P : Point) (Qs Qst : ℝ) (hP : P.Qs ≠ 0) :
    kLLR (withSun P Qs Qst) = Qs / P.Qs * kLLR P := by
  simp only [kLLR, withSun]; field_simp

theorem kCas_withSun (P : Point) (Qs Qst : ℝ) (hP : P.Qs ≠ 0) :
    kCas (withSun P Qs Qst) = Qs / P.Qs * kCas P := by
  simp only [kCas, withSun]; field_simp

/-- The Solar System tests rescale with the Sun charge alone. -/
theorem sol_scale {P : Point} {Qs Qst : ℝ} (hP : P.Qs ≠ 0) (h0 : 0 < Qs / P.Qs) (b : ℝ) :
    solTests (withSun P Qs Qst) b ↔ solTests P (Qs / P.Qs * b) := by
  unfold solTests
  simp only [kLLR_withSun P Qs Qst hP, kCas_withSun P Qs Qst hP, dchi2_smul h0, one, scale_cons,
    scale_nil, mul_neg]

/-! ## A rule = the Solar System tests and a dwarf part -/

structure DwRule where
  dw : Point → ℝ → Prop
  zero : ∀ P, dw P 0
  mono : ∀ {P : Point} {L x : ℝ}, dw P L → 0 ≤ x → x ≤ L → dw P x
  scale : ∀ {P : Point} {Qs Qst : ℝ}, P.Qstar ≠ 1 → 0 < (1 - Qst) / (1 - P.Qstar) → ∀ b,
    dw (withSun P Qs Qst) b ↔ dw P ((1 - Qst) / (1 - P.Qstar) * b)

/-- The rule: every Solar System test and the dwarf part. -/
def DwRule.rule (D : DwRule) (P : Point) (b : ℝ) : Prop := solTests P b ∧ D.dw P b

variable (D : DwRule)

theorem DwRule.lower {P : Point} {Qs Qst ε L : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hP : 0 < P.Qs)
    (hPs : P.Qstar < 1) (h1 : |Qs / P.Qs - 1| ≤ ε) (h2 : |(1 - Qst) / (1 - P.Qstar) - 1| ≤ ε)
    (hL0 : 0 ≤ L) (hL : D.rule P L) : D.rule (withSun P Qs Qst) (L / (1 + ε)) := by
  obtain ⟨hs1, hs2⟩ := abs_sub_le_iff.1 h1
  obtain ⟨hs1', hs2'⟩ := abs_sub_le_iff.1 h2
  have hb0 : 0 ≤ L / (1 + ε) := div_nonneg hL0 (by linarith)
  have hsb : ∀ t, t ≤ 1 + ε → t * (L / (1 + ε)) ≤ L := fun t ht => by
    calc t * (L / (1 + ε)) ≤ (1 + ε) * (L / (1 + ε)) := mul_le_mul_of_nonneg_right ht hb0
      _ = L := by field_simp
  have hs0 : 0 < Qs / P.Qs := by linarith
  have hs0' : 0 < (1 - Qst) / (1 - P.Qstar) := by linarith
  exact ⟨(sol_scale hP.ne' hs0 _).2 (solTests_mono hL.1 (mul_nonneg hs0.le hb0) (hsb _ (by linarith))),
    (D.scale hPs.ne hs0' _).2 (D.mono hL.2 (mul_nonneg hs0'.le hb0) (hsb _ (by linarith)))⟩

/-- A coupling allowed with the new charges is, scaled by some μ ≥ 1 − ε, allowed with the old. -/
theorem DwRule.down {P : Point} {Qs Qst ε b : ℝ} (hP : 0 < P.Qs) (hPs : P.Qstar < 1)
    (hε1 : ε < 1) (h1 : |Qs / P.Qs - 1| ≤ ε) (h2 : |(1 - Qst) / (1 - P.Qstar) - 1| ≤ ε)
    (hb0 : 0 ≤ b) (hb : D.rule (withSun P Qs Qst) b) : ∃ μ, 1 - ε ≤ μ ∧ D.rule P (μ * b) := by
  obtain ⟨hs1, hs2⟩ := abs_sub_le_iff.1 h1
  obtain ⟨hs1', hs2'⟩ := abs_sub_le_iff.1 h2
  set s := Qs / P.Qs; set s' := (1 - Qst) / (1 - P.Qstar)
  have hs0 : 0 < s := by linarith
  have hs0' : 0 < s' := by linarith
  have hsol := (sol_scale hP.ne' hs0 b).1 hb.1
  have hdw := (D.scale hPs.ne hs0' b).1 hb.2
  have hμ0 : 0 ≤ min s s' * b := mul_nonneg (le_min hs0.le hs0'.le) hb0
  exact ⟨min s s', le_min (by linarith) (by linarith),
    solTests_mono hsol hμ0 (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0),
    D.mono hdw hμ0 (mul_le_mul_of_nonneg_right (min_le_right _ _) hb0)⟩

/-- **A cap on the 150 kpc excess survives** as S/(1 − ε). -/
theorem DwRule.cap {P : Point} {Qs Qst ε S : ℝ} (hP : 0 < P.Qs) (hPs : P.Qstar < 1)
    (hε1 : ε < 1) (h1 : |Qs / P.Qs - 1| ≤ ε) (h2 : |(1 - Qst) / (1 - P.Qstar) - 1| ≤ ε)
    (hF : 0 < P.F150) (hS : cappedBy D.rule P S) :
    cappedBy D.rule (withSun P Qs Qst) (S / (1 - ε)) := by
  intro b hb
  have hS0 : 0 < S := by
    have := hS 0 ⟨solTests_zero P, D.zero P⟩
    simpa [signal150] using this
  have hd : 0 < 1 - ε := by linarith
  have e : signal150 (withSun P Qs Qst) b = b * P.F150 := rfl
  rw [e, lt_div_iff₀ hd]
  rcases lt_or_ge b 0 with hneg | hb0
  · have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hF) hd
    linarith
  · obtain ⟨μ, hμ, hA⟩ := D.down hP hPs hε1 h1 h2 hb0 hb
    have := hS _ hA
    unfold signal150 at this
    nlinarith [mul_nonneg hb0 hF.le]

/-! ## From the certified intervals (the hypotheses of `robust_cert`) -/

theorem cert_rel {P : Point} {lo hi a a' ε Qs Q₃ : ℝ} (hε0 : 0 ≤ ε)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a') :
    0 < P.Qs ∧ P.Qstar < 1 ∧ |Qs / P.Qs - 1| ≤ ε ∧
      |(1 - 12 / 100 * Qs / Q₃) / (1 - P.Qstar) - 1| ≤ ε := by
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
  exact ⟨hPq, hPs, rel_le hPq ⟨hq1, hq2⟩ h1 h2,
    rel_le (by linarith) ⟨by linarith, by linarith⟩ h3 h4⟩

/-- `cap` with the certificate's hypotheses (same order as `robust_cert`). -/
theorem DwRule.cap_cert {P : Point} {lo hi a a' ε S Qs Q₃ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a') (hF : 0 < P.F150)
    (hS : cappedBy D.rule P S) :
    cappedBy D.rule (withSun P Qs (12 / 100 * Qs / Q₃)) (S / (1 - ε)) := by
  obtain ⟨hP, hPs, r1, r2⟩ := cert_rel hε0 hlo ha h5 h1 h2 h3 h4 hQs hQ₃
  exact D.cap hP hPs hε1 r1 r2 hF hS

/-- `lower` with the certificate's hypotheses. -/
theorem DwRule.lower_cert {P : Point} {lo hi a a' ε L Qs Q₃ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a') (hL0 : 0 ≤ L) (hL : D.rule P L) :
    D.rule (withSun P Qs (12 / 100 * Qs / Q₃)) (L / (1 + ε)) := by
  obtain ⟨hP, hPs, r1, r2⟩ := cert_rel hε0 hlo ha h5 h1 h2 h3 h4 hQs hQ₃
  exact D.lower hε0 hε1 hP hPs r1 r2 hL0 hL

/-! ## The rules of Table III as instances -/

theorem cs_two (k₁ k₂ μ₁ μ₂ σ₁ σ₂ : ℝ) :
    qc [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂)] ^ 2 ≤
      qa [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂)] * (μ₁ ^ 2 / σ₁ ^ 2 + μ₂ ^ 2 / σ₂ ^ 2) := by
  simp only [qc, qa, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e1 : ∀ k μ σ : ℝ, k * μ / σ ^ 2 = (k / σ) * (μ / σ) := fun k μ σ => by
    rw [div_mul_div_comm, sq]
  have e2 : ∀ k σ : ℝ, k ^ 2 / σ ^ 2 = (k / σ) ^ 2 := fun k σ => by rw [div_pow]
  rw [e1, e1, e2 k₁, e2 k₂, e2 μ₁, e2 μ₂]
  nlinarith [sq_nonneg (k₁ / σ₁ * (μ₂ / σ₂) - k₂ / σ₂ * (μ₁ / σ₁))]

theorem cs_four (k₁ k₂ k₃ k₄ μ₁ μ₂ μ₃ μ₄ σ₁ σ₂ σ₃ σ₄ : ℝ) :
    qc [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂), (k₃, μ₃, σ₃), (k₄, μ₄, σ₄)] ^ 2 ≤
      qa [(k₁, μ₁, σ₁), (k₂, μ₂, σ₂), (k₃, μ₃, σ₃), (k₄, μ₄, σ₄)] *
        (μ₁ ^ 2 / σ₁ ^ 2 + μ₂ ^ 2 / σ₂ ^ 2 + μ₃ ^ 2 / σ₃ ^ 2 + μ₄ ^ 2 / σ₄ ^ 2) := by
  simp only [qc, qa, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e1 : ∀ k μ σ : ℝ, k * μ / σ ^ 2 = (k / σ) * (μ / σ) := fun k μ σ => by
    rw [div_mul_div_comm, sq]
  have e2 : ∀ k σ : ℝ, k ^ 2 / σ ^ 2 = (k / σ) ^ 2 := fun k σ => by rw [div_pow]
  rw [e1, e1, e1, e1, e2 k₁, e2 k₂, e2 k₃, e2 k₄, e2 μ₁, e2 μ₂, e2 μ₃, e2 μ₄]
  set x₁ := k₁ / σ₁; set x₂ := k₂ / σ₂; set x₃ := k₃ / σ₃; set x₄ := k₄ / σ₄
  set y₁ := μ₁ / σ₁; set y₂ := μ₂ / σ₂; set y₃ := μ₃ / σ₃; set y₄ := μ₄ / σ₄
  nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
    sq_nonneg (x₁ * y₄ - x₄ * y₁), sq_nonneg (x₂ * y₃ - x₃ * y₂),
    sq_nonneg (x₂ * y₄ - x₄ * y₂), sq_nonneg (x₃ * y₄ - x₄ * y₃)]

theorem manga_mono {P : Point} {L x : ℝ} (h : kD P P.Fm5 * L ≤ manga_max) (hx0 : 0 ≤ x)
    (hxL : x ≤ L) : kD P P.Fm5 * x ≤ manga_max := by
  rcases le_or_gt 0 (kD P P.Fm5) with hk | hk
  · exact (mul_le_mul_of_nonneg_left hxL hk).trans h
  · have : kD P P.Fm5 * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk.le hx0
    exact this.trans (by norm_num [manga_max])

theorem manga_scale {P : Point} {Qs Qst : ℝ} (hP : P.Qstar ≠ 1) (b : ℝ) :
    kD (withSun P Qs Qst) (withSun P Qs Qst).Fm5 * b ≤ manga_max ↔
      kD P P.Fm5 * ((1 - Qst) / (1 - P.Qstar) * b) ≤ manga_max := by
  rw [show (withSun P Qs Qst).Fm5 = P.Fm5 from rfl, kD_withSun P Qs Qst _ hP]
  ring_nf

/-- The primary dwarf part (`dwTests`): rules PRIMARY and ISO. -/
def dPrimary : DwRule where
  dw := dwTests
  zero := dwTests_zero
  mono := dwTests_mono
  scale := by
    intro P Qs Qst hP h0 b
    unfold dwTests
    rw [manga_scale hP]
    simp only [show ∀ F, kD (withSun P Qs Qst) F = _ from fun F => kD_withSun P Qs Qst F hP,
      dchi2_smul h0, scale_cons, scale_nil]
    rfl

theorem primary_iff (P : Point) (b : ℝ) : allowed P b ↔ dPrimary.rule P b := ProfileLimit.allowed_iff P b

/-- The WLM dwarf part with readings rh, out (rules W1 and UNCORR). -/
def dwV (rh out : ℝ × ℝ) (P : Point) (x : ℝ) : Prop :=
  kD P P.Fm5 * x ≤ manga_max ∧
  dchi2 [(kD P P.Fwrh, rh.1, rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwout, out.1, out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwrh, d_wlm_mk_rh.1, d_wlm_mk_rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwout, d_wlm_mk_out.1, d_wlm_mk_out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
         (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value

def dV (rh out : ℝ × ℝ)
    (hrh : rh.1 ^ 2 / rh.2 ^ 2 + d_ic1613.1 ^ 2 / d_ic1613.2 ^ 2 +
      d_eso488.1 ^ 2 / d_eso488.2 ^ 2 ≤ T95.value)
    (hout : out.1 ^ 2 / out.2 ^ 2 + d_ic1613.1 ^ 2 / d_ic1613.2 ^ 2 +
      d_eso488.1 ^ 2 / d_eso488.2 ^ 2 ≤ T95.value) : DwRule where
  dw := dwV rh out
  zero := fun P => by
    refine ⟨by norm_num [manga_max], three_le _ _ _ hrh, three_le _ _ _ hout, three_le _ _ _ ?_,
      three_le _ _ _ ?_⟩ <;>
    norm_num [T95, d_wlm_mk_rh, d_wlm_mk_out, d_ic1613, d_eso488]
  mono := by
    intro P L x h hx0 hxL
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    have z := (show dwV rh out P 0 by
      refine ⟨by norm_num [manga_max], three_le _ _ _ hrh, three_le _ _ _ hout,
        three_le _ _ _ ?_, three_le _ _ _ ?_⟩ <;>
      norm_num [T95, d_wlm_mk_rh, d_wlm_mk_out, d_ic1613, d_eso488])
    obtain ⟨-, z2, z3, z4, z5⟩ := z
    exact ⟨manga_mono a1 hx0 hxL, dchi2_mono z2 a2 hx0 hxL, dchi2_mono z3 a3 hx0 hxL,
      dchi2_mono z4 a4 hx0 hxL, dchi2_mono z5 a5 hx0 hxL⟩
  scale := by
    intro P Qs Qst hP h0 b
    unfold dwV
    rw [manga_scale hP]
    simp only [show ∀ F, kD (withSun P Qs Qst) F = _ from fun F => kD_withSun P Qs Qst F hP,
      dchi2_smul h0, scale_cons, scale_nil]
    rfl

def dW1 : DwRule := dV w1_rh w1_out (by norm_num [w1_rh, T95, d_ic1613, d_eso488])
  (by norm_num [w1_out, T95, d_ic1613, d_eso488])
def dUncorr : DwRule := dV unc_rh unc_out (by norm_num [unc_rh, T95, d_ic1613, d_eso488])
  (by norm_num [unc_out, T95, d_ic1613, d_eso488])

theorem w1_iff (P : Point) (b : ℝ) : allowedW1 P b ↔ dW1.rule P b := by
  unfold allowedW1 allowedV dW1 dV DwRule.rule solTests dwV; simp only [and_assoc]
theorem uncorr_iff (P : Point) (b : ℝ) : allowedUncorr P b ↔ dUncorr.rule P b := by
  unfold allowedUncorr allowedV dUncorr dV DwRule.rule solTests dwV; simp only [and_assoc]

/-- Rule BOTH: the primary dwarf part and WLM's two radii combined, for each gas curve. -/
def dwBoth (P : Point) (x : ℝ) : Prop :=
  dwTests P x ∧
  dchi2 [(kD P P.Fwrh, d_wlm_rh.1, d_wlm_rh.2), (kD P P.Fwout, d_wlm_out.1, d_wlm_out.2),
         (kD P P.Fic, d_ic1613.1, d_ic1613.2), (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value ∧
  dchi2 [(kD P P.Fwrh, d_wlm_mk_rh.1, d_wlm_mk_rh.2), (kD P P.Fwout, d_wlm_mk_out.1, d_wlm_mk_out.2),
         (kD P P.Fic, d_ic1613.1, d_ic1613.2), (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value

theorem four_le (k₁ k₂ k₃ k₄ : ℝ) {m₁ m₂ m₃ m₄ : ℝ × ℝ}
    (h : m₁.1 ^ 2 / m₁.2 ^ 2 + m₂.1 ^ 2 / m₂.2 ^ 2 + m₃.1 ^ 2 / m₃.2 ^ 2 + m₄.1 ^ 2 / m₄.2 ^ 2
      ≤ T95.value) :
    dchi2 [(k₁, m₁.1, m₁.2), (k₂, m₂.1, m₂.2), (k₃, m₃.1, m₃.2), (k₄, m₄.1, m₄.2)] 0 ≤ T95.value :=
  (dchi2_zero_le (by positivity) (cs_four k₁ k₂ k₃ k₄ _ _ _ _ _ _ _ _)).trans h

theorem two_le (k₁ k₂ : ℝ) {m₁ m₂ : ℝ × ℝ}
    (h : m₁.1 ^ 2 / m₁.2 ^ 2 + m₂.1 ^ 2 / m₂.2 ^ 2 ≤ T95.value) :
    dchi2 [(k₁, m₁.1, m₁.2), (k₂, m₂.1, m₂.2)] 0 ≤ T95.value :=
  (dchi2_zero_le (by positivity) (cs_two k₁ k₂ _ _ _ _)).trans h

theorem dwBoth_zero (P : Point) : dwBoth P 0 :=
  ⟨dwTests_zero P, four_le _ _ _ _ (by norm_num [T95, d_wlm_rh, d_wlm_out, d_ic1613, d_eso488]),
    four_le _ _ _ _ (by norm_num [T95, d_wlm_mk_rh, d_wlm_mk_out, d_ic1613, d_eso488])⟩

def dBoth : DwRule where
  dw := dwBoth
  zero := dwBoth_zero
  mono := by
    intro P L x h hx0 hxL
    obtain ⟨a1, a2, a3⟩ := h
    obtain ⟨-, z2, z3⟩ := dwBoth_zero P
    exact ⟨dwTests_mono a1 hx0 hxL, dchi2_mono z2 a2 hx0 hxL, dchi2_mono z3 a3 hx0 hxL⟩
  scale := by
    intro P Qs Qst hP h0 b
    unfold dwBoth
    rw [show dwTests (withSun P Qs Qst) b ↔ dwTests P ((1 - Qst) / (1 - P.Qstar) * b) from
      dPrimary.scale hP h0 b]
    simp only [show ∀ F, kD (withSun P Qs Qst) F = _ from fun F => kD_withSun P Qs Qst F hP,
      dchi2_smul h0, scale_cons, scale_nil]
    rfl

theorem both_iff (P : Point) (b : ℝ) : allowedBoth P b ↔ dBoth.rule P b := by
  unfold allowedBoth dBoth DwRule.rule dwBoth
  rw [ProfileLimit.allowed_iff]; simp only [and_assoc]

/-- Rule NOWLM: MaNGA and the dwarf test on IC 1613 and ESO 488-G049 only. -/
def dwNoWLM (P : Point) (x : ℝ) : Prop :=
  kD P P.Fm5 * x ≤ manga_max ∧
  dchi2 [(kD P P.Fic, d_ic1613.1, d_ic1613.2), (kD P P.Feso, d_eso488.1, d_eso488.2)] x ≤ T95.value

theorem dwNoWLM_zero (P : Point) : dwNoWLM P 0 :=
  ⟨by norm_num [manga_max], two_le _ _ (by norm_num [T95, d_ic1613, d_eso488])⟩

def dNoWLM : DwRule where
  dw := dwNoWLM
  zero := dwNoWLM_zero
  mono := by
    intro P L x h hx0 hxL
    obtain ⟨a1, a2⟩ := h
    obtain ⟨-, z2⟩ := dwNoWLM_zero P
    exact ⟨manga_mono a1 hx0 hxL, dchi2_mono z2 a2 hx0 hxL⟩
  scale := by
    intro P Qs Qst hP h0 b
    unfold dwNoWLM
    rw [manga_scale hP]
    simp only [show ∀ F, kD (withSun P Qs Qst) F = _ from fun F => kD_withSun P Qs Qst F hP,
      dchi2_smul h0, scale_cons, scale_nil]
    rfl

theorem nowlm_iff (P : Point) (b : ℝ) : allowedNoWLM P b ↔ dNoWLM.rule P b := by
  unfold allowedNoWLM dNoWLM DwRule.rule solTests dwNoWLM; simp only [and_assoc]

/-- A cap stated for a rule R transfers along R ↔ D.rule. -/
theorem cappedBy_iff {R : Point → ℝ → Prop} {D : DwRule} (h : ∀ P b, R P b ↔ D.rule P b)
    {P : Point} {S : ℝ} : cappedBy R P S ↔ cappedBy D.rule P S :=
  ⟨fun c b hb => c b ((h P b).2 hb), fun c b hb => c b ((h P b).1 hb)⟩

/-! ## The forms the generated Table III rows use (rule R given by an `_iff`) -/

theorem cap_cert_of {R : Point → ℝ → Prop} {D : DwRule} (hR : ∀ P b, R P b ↔ D.rule P b)
    {P : Point} {lo hi a a' ε S Qs Q₃ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a') (hF : 0 < P.F150)
    (hS : cappedBy R P S) : cappedBy R (withSun P Qs (12 / 100 * Qs / Q₃)) (S / (1 - ε)) :=
  (cappedBy_iff hR).2 (D.cap_cert hε0 hε1 hlo ha h5 h1 h2 h3 h4 hQs hQ₃ hF ((cappedBy_iff hR).1 hS))

/-- The row maximum: L stays allowed as L/(1+ε) and its excess lower bound becomes lo'/(1+ε). -/
theorem lower_cert_of {R : Point → ℝ → Prop} {D : DwRule} (hR : ∀ P b, R P b ↔ D.rule P b)
    {P : Point} {lo hi a a' ε L lo' Qs Q₃ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : 0 < lo) (ha : 0 < a) (h5 : 12 / 100 * hi < a)
    (h1 : P.Qs * (1 - ε) ≤ lo) (h2 : hi ≤ P.Qs * (1 + ε))
    (h3 : (1 - P.Qstar) * (1 - ε) ≤ 1 - 12 / 100 * hi / a)
    (h4 : 1 - 12 / 100 * lo / a' ≤ (1 - P.Qstar) * (1 + ε))
    (hQs : Qs ∈ Set.Icc lo hi) (hQ₃ : Q₃ ∈ Set.Icc a a') (hL0 : 0 ≤ L)
    (hL : R P L ∧ lo' ≤ signal150 P L) :
    R (withSun P Qs (12 / 100 * Qs / Q₃)) (L / (1 + ε)) ∧
      lo' / (1 + ε) ≤ signal150 (withSun P Qs (12 / 100 * Qs / Q₃)) (L / (1 + ε)) := by
  refine ⟨(hR _ _).2 (D.lower_cert hε0 hε1 hlo ha h5 h1 h2 h3 h4 hQs hQ₃ hL0 ((hR _ _).1 hL.1)), ?_⟩
  have e : signal150 (withSun P Qs (12 / 100 * Qs / Q₃)) (L / (1 + ε)) = signal150 P L / (1 + ε) := by
    simp only [signal150, withSun]; ring
  rw [e]; exact div_le_div_of_nonneg_right hL.2 (by linarith)

end
end JVGPhysicsProver.Theories.SunRobustRules
