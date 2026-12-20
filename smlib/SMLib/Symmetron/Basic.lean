/-
  Verified algebraic core of
  "Density-Triggered Screening and Early Structure Formation" (J. Gomez).

  This file formalises, in Lean 4 with Mathlib, the real-number claims of
  Sections 3–5 of the paper that can be checked by pure algebra.  Everything
  stated here as a `theorem` has been compiled with zero errors and zero
  `sorry`; see the `#print axioms` block at the end.

  Conventions (as printed in the paper, Section 4.1):
  * `η = G_eff / G` with `G_eff = G (1 + 2β²)`, `β ≡ M_Pl φ₀ / M²`.
    (The paper prints `1 + 2β²`; the `2` is a superscript.)
  * `p(η) = (√(1 + 24η) − 1) / 4` is the linear growth exponent in the
    matter era; the collapse time shortens by the factor `η ^ (−1/2)`.
  * `χ_crit = M² / (6 M_Pl²)` is the self-screening threshold (Section 3);
    the Milky Way is screened when `Φ_MW ≳ χ_crit`.
  * `V_eff(φ) = ½ (ρ / M² − μ²) φ² + (λ / 4) φ⁴` is the effective
    potential (Section 3), with critical density `ρ_c = μ² M²`.

  What is NOT proved here (and is not claimed to be):
  * the solved Milky Way field profile of Section 5 (a numerical ODE solve);
  * the halo mass-function boost of Section 4.3 (Sheth–Tormen numerics);
  * the CEvNS window of Section 6 (a likelihood scan over published limits).
  Those are numerical / data-analysis results, not algebra, and are out of
  scope for this file.  What this file does pin down is the exact arithmetic
  the paper's headline numbers rest on — including the corrected values at
  the capped coupling β = 0.2, where the paper's own Section 4.2 cap applies.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! ### 1. The coupling enhancement η(β) = 1 + 2β² -/

/-- Section 4.1: `η = G_eff / G = 1 + 2β²`. -/
def eta (β : ℝ) : ℝ := 1 + 2 * β ^ 2

/-- At the maximal coupling, `η(1) = 3`. -/
theorem eta_one : eta 1 = 3 := by
  norm_num [eta]

/-- At the wide-binary-capped coupling (Section 4.2), `η(0.2) = 1.08`
    — not 1.40, which is what the linear form `1 + 2β` would give. -/
theorem eta_two_tenths : eta 0.2 = 1.08 := by
  norm_num [eta]

/-! ### 2. The growth exponent p(η) = (√(1 + 24η) − 1) / 4 -/

/-- Section 4.1: linear growth exponent in the matter era. -/
noncomputable def growthExp (η : ℝ) : ℝ := (Real.sqrt (1 + 24 * η) - 1) / 4

/-- `p` satisfies the quadratic `2p² + p = 3η` for every `η ≥ 0`.
    This is the identity the paper's values of `p` must obey. -/
theorem growthExp_sq (η : ℝ) (hη : 0 ≤ η) :
    2 * (growthExp η) ^ 2 + growthExp η = 3 * η := by
  have hs : (Real.sqrt (1 + 24 * η)) ^ 2 = 1 + 24 * η :=
    Real.sq_sqrt (by linarith)
  unfold growthExp
  linear_combination hs / 8

/-- Helper: from `a² < x < b²` (with `a, b ≥ 0`) deduce `a < √x < b`. -/
lemma sqrt_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : (0 : ℝ) ≤ x := by
    have h := sq_nonneg a
    linarith
  constructor
  · calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ < Real.sqrt x := Real.sqrt_lt_sqrt (sq_nonneg a) h1
  · calc Real.sqrt x < Real.sqrt (b ^ 2) := Real.sqrt_lt_sqrt hx h2
      _ = b := Real.sqrt_sq hb

lemma sqrt_73_bounds : 8.54 < Real.sqrt 73 ∧ Real.sqrt 73 < 8.55 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sqrt_2692_bounds : 5.18 < Real.sqrt 26.92 ∧ Real.sqrt 26.92 < 5.19 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sqrt_3_bounds : 1.73 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sqrt_108_bounds : 1.039 < Real.sqrt 1.08 ∧ Real.sqrt 1.08 < 1.04 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At β = 1 (η = 3): `p ≈ 1.89`, as quoted in Section 4.1. -/
theorem growthExp_three_bounds : 1.88 < growthExp 3 ∧ growthExp 3 < 1.89 := by
  have e : growthExp 3 = (Real.sqrt 73 - 1) / 4 := by norm_num [growthExp]
  rw [e]
  have h := sqrt_73_bounds
  constructor <;> linarith

/-- At the capped coupling β = 0.2 (η = 1.08): `p ≈ 1.05`, not 1.22.
    (1.22 is what the linear form `1 + 2β` would give.) -/
theorem growthExp_108_bounds : 1.04 < growthExp 1.08 ∧ growthExp 1.08 < 1.05 := by
  have e : growthExp 1.08 = (Real.sqrt 26.92 - 1) / 4 := by norm_num [growthExp]
  rw [e]
  have h := sqrt_2692_bounds
  constructor <;> linarith

/-! ### 3. The collapse-time factor η ^ (−1/2) = 1 / √η -/

/-- At β = 1: the collapse time is `1 / √3 ≈ 0.577` of the standard
    value, i.e. collapse runs ~42% faster (Section 4.1). -/
theorem inv_sqrt_three_bounds : 0.57 < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 0.58 := by
  have h := sqrt_3_bounds
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : (0.57 : ℝ) < 1 / 1.74 := by norm_num
  have h0' : (1 : ℝ) / 1.73 < 0.58 := by norm_num
  constructor
  · have h1 : (1 : ℝ) / 1.74 < 1 / Real.sqrt 3 :=
      one_div_lt_one_div_of_lt hpos h.2
    linarith
  · have h2 : (1 : ℝ) / Real.sqrt 3 < 1 / 1.73 :=
      one_div_lt_one_div_of_lt (by norm_num) h.1
    linarith

/-- At the capped coupling β = 0.2: the collapse time is
    `1 / √1.08 ≈ 0.962` of the standard value, i.e. only ~4% faster. -/
theorem inv_sqrt_108_bounds : 0.96 < 1 / Real.sqrt 1.08 ∧ 1 / Real.sqrt 1.08 < 0.97 := by
  have h := sqrt_108_bounds
  have hpos : (0 : ℝ) < Real.sqrt 1.08 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : (0.96 : ℝ) < 1 / 1.04 := by norm_num
  have h0' : (1 : ℝ) / 1.039 < 0.97 := by norm_num
  constructor
  · have h1 : (1 : ℝ) / 1.04 < 1 / Real.sqrt 1.08 :=
      one_div_lt_one_div_of_lt hpos h.2
    linarith
  · have h2 : (1 : ℝ) / Real.sqrt 1.08 < 1 / 1.039 :=
      one_div_lt_one_div_of_lt (by norm_num) h.1
    linarith

/-- The "~42% faster" figure at β = 1, as a tight bound. -/
theorem collapse_faster_beta_one :
    0.42 < 1 - 1 / Real.sqrt 3 ∧ 1 - 1 / Real.sqrt 3 < 0.43 := by
  have h := inv_sqrt_three_bounds
  constructor <;> linarith

/-- The "~4% faster" figure at β = 0.2, as a tight bound. -/
theorem collapse_faster_beta_two_tenths :
    0.03 < 1 - 1 / Real.sqrt 1.08 ∧ 1 - 1 / Real.sqrt 1.08 < 0.04 := by
  have h := inv_sqrt_108_bounds
  constructor <;> linarith

/-! ### 4. The self-screening bound χ_crit = M² / (6 M_Pl²) -/

/-- Section 3: whenever `M ≤ 10⁻³ M_Pl` (with `M_Pl > 0` and `M ≥ 0`),
    the screening threshold obeys `χ_crit ≤ 2 × 10⁻⁷`.
    The paper's benchmark `M = 10⁻³ M_Pl` gives `χ_crit = 10⁻⁶ / 6 ≈ 1.67 × 10⁻⁷`,
    below the Milky Way's surface potential `Φ_MW ∼ 5 × 10⁻⁷`, so the
    Milky Way is self-screened. -/
theorem chi_crit_bound {M MPl : ℝ} (hMPl : 0 < MPl) (hM0 : 0 ≤ M)
    (hM : M ≤ (1 / 1000) * MPl) :
    M ^ 2 / (6 * MPl ^ 2) ≤ 1 / 5000000 := by
  have hMPl2 : (0 : ℝ) < MPl ^ 2 := by positivity
  have h6 : (0 : ℝ) < 6 * MPl ^ 2 := by positivity
  have hsq : M ^ 2 ≤ ((1 / 1000) * MPl) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hM0 hM
  rw [div_le_iff₀ h6]
  nlinarith [hsq, sq_nonneg MPl, hMPl2]

/-! ### 5. The effective potential and its minima -/

/-- Section 3: `V_eff(φ) = ½ (ρ / M² − μ²) φ² + (λ / 4) φ⁴`.
    Here `μsq` stands for `μ²` and `lam` for `λ`. -/
noncomputable def Veff (ρ M μsq lam φ : ℝ) : ℝ :=
  (1 / 2) * (ρ / M ^ 2 - μsq) * φ ^ 2 + (lam / 4) * φ ^ 4

/-- Sum-of-squares form of the potential, with `c = μ² − ρ / M²`:
    `V(φ) = (λ/4) (φ² − c/λ)² − c²/(4λ)`. -/
theorem veff_sos {ρ M μsq lam φ : ℝ} (hM : M ≠ 0) (hlam : lam ≠ 0) :
    Veff ρ M μsq lam φ =
      (lam / 4) * (φ ^ 2 - (μsq - ρ / M ^ 2) / lam) ^ 2
        - (μsq - ρ / M ^ 2) ^ 2 / (4 * lam) := by
  unfold Veff
  field_simp
  ring

/-- The derivative of the potential.  The stationary-point equation is
    `(ρ / M² − μ²) φ + λ φ³ = 0`. -/
theorem veff_hasDerivAt (ρ M μsq lam φ : ℝ) :
    HasDerivAt (Veff ρ M μsq lam)
      ((ρ / M ^ 2 - μsq) * φ + lam * φ ^ 3) φ := by
  have h2 : HasDerivAt (fun x : ℝ => ((1 / 2) * (ρ / M ^ 2 - μsq)) * x ^ 2)
      (((1 / 2) * (ρ / M ^ 2 - μsq)) * (2 * φ)) φ := by
    have h := HasDerivAt.const_mul ((1 / 2) * (ρ / M ^ 2 - μsq)) (hasDerivAt_pow 2 φ)
    simpa using h
  have h4 : HasDerivAt (fun x : ℝ => (lam / 4) * x ^ 4)
      ((lam / 4) * (4 * φ ^ 3)) φ := by
    have h := HasDerivAt.const_mul (lam / 4) (hasDerivAt_pow 4 φ)
    simpa using h
  have h := HasDerivAt.add h2 h4
  have hder : ((1 / 2) * (ρ / M ^ 2 - μsq)) * (2 * φ) + (lam / 4) * (4 * φ ^ 3)
      = (ρ / M ^ 2 - μsq) * φ + lam * φ ^ 3 := by ring
  rw [hder] at h
  show HasDerivAt
    (fun x : ℝ => (1 / 2) * (ρ / M ^ 2 - μsq) * x ^ 2 + (lam / 4) * x ^ 4) _ φ
  exact h

/-- Critical-point algebra: the stationary-point equation holds iff
    `φ = 0` or `φ² = (μ² − ρ / M²) / λ`. -/
theorem critical_point_iff {ρ M μsq lam φ : ℝ} (hlam : lam ≠ 0) :
    (ρ / M ^ 2 - μsq) * φ + lam * φ ^ 3 = 0 ↔
      φ = 0 ∨ φ ^ 2 = (μsq - ρ / M ^ 2) / lam := by
  constructor
  · intro h
    have hfac : φ * ((ρ / M ^ 2 - μsq) + lam * φ ^ 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with hφ | h2
    · exact Or.inl hφ
    · right
      rw [eq_div_iff hlam]
      linarith
  · rintro (rfl | h)
    · simp
    · have h2 : lam * φ ^ 2 = μsq - ρ / M ^ 2 := by
        rw [eq_div_iff hlam] at h
        linarith
      have heq : (ρ / M ^ 2 - μsq) * φ + lam * φ ^ 3
          = φ * ((ρ / M ^ 2 - μsq) + lam * φ ^ 2) := by ring
      rw [heq]
      have hz : (ρ / M ^ 2 - μsq) + lam * φ ^ 2 = 0 := by linarith
      rw [hz]
      simp

/-- The non-trivial minimum in terms of the critical density
    `ρ_c = μ² M²`: `φ₀² = (μ² / λ) (1 − ρ / ρ_c)`. -/
theorem phi0_sq_rhoc {ρ M μsq lam : ℝ} (hM : M ≠ 0) (hμ : μsq ≠ 0)
    (hlam : lam ≠ 0) :
    (μsq - ρ / M ^ 2) / lam = (μsq / lam) * (1 - ρ / (μsq * M ^ 2)) := by
  field_simp

/-- Value of the potential at a non-trivial critical point. -/
theorem veff_at_min {ρ M μsq lam φ₀ : ℝ} (hM : M ≠ 0) (hlam : lam ≠ 0)
    (hφ₀ : φ₀ ^ 2 = (μsq - ρ / M ^ 2) / lam) :
    Veff ρ M μsq lam φ₀ = -((μsq - ρ / M ^ 2) ^ 2 / (4 * lam)) := by
  rw [veff_sos hM hlam, hφ₀]
  simp

/-- When `ρ > ρ_c = μ² M²` (and `λ > 0`), the field is screened:
    `φ = 0` is the unique global minimum of the potential.
    (`μ² > 0` is a standing hypothesis of the setup; the proof itself
    uses only `ρ > μ²M²` and `λ > 0`.) -/
theorem veff_min_at_zero {ρ M μsq lam φ : ℝ} (hM : M ≠ 0) (hlam : 0 < lam)
    (_hμ : 0 < μsq) (hρ : μsq * M ^ 2 < ρ) :
    Veff ρ M μsq lam 0 ≤ Veff ρ M μsq lam φ ∧
      (Veff ρ M μsq lam φ = Veff ρ M μsq lam 0 → φ = 0) := by
  have hM2 : (0 : ℝ) < M ^ 2 := sq_pos_of_ne_zero hM
  have hc : μsq < ρ / M ^ 2 := (lt_div_iff₀ hM2).mpr hρ
  have hV0 : Veff ρ M μsq lam 0 = 0 := by simp [Veff]
  have hdiff : Veff ρ M μsq lam φ - Veff ρ M μsq lam 0 =
      (1 / 2) * (ρ / M ^ 2 - μsq) * φ ^ 2 + (lam / 4) * φ ^ 4 := by
    simp [Veff]
  have hpos1 : (0 : ℝ) ≤ (1 / 2) * (ρ / M ^ 2 - μsq) * φ ^ 2 := by
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg φ)
  have hpos2 : (0 : ℝ) ≤ (lam / 4) * φ ^ 4 := by
    apply mul_nonneg (by linarith) (by positivity)
  constructor
  · rw [← sub_nonneg, hdiff]
    linarith
  · intro h
    have hsum : (1 / 2) * (ρ / M ^ 2 - μsq) * φ ^ 2 + (lam / 4) * φ ^ 4 = 0 := by
      have h2 : Veff ρ M μsq lam φ - Veff ρ M μsq lam 0 = 0 := by
        rw [h, hV0, sub_self]
      rw [hdiff] at h2
      exact h2
    have h1 : (1 / 2) * (ρ / M ^ 2 - μsq) * φ ^ 2 = 0 := by linarith
    have hcoeff : (0 : ℝ) < (1 / 2) * (ρ / M ^ 2 - μsq) := by
      apply mul_pos (by norm_num) (by linarith)
    have hφ2 : φ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd h0 (ne_of_gt hcoeff)
      · exact h0
    exact sq_eq_zero_iff.mp hφ2

/-- When `ρ < ρ_c` (so a non-trivial `φ₀` exists) and `λ > 0`, that
    `φ₀` is a global minimiser of the potential: symmetry is broken
    exactly where the local density drops below the critical value. -/
theorem veff_min_nontrivial {ρ M μsq lam φ φ₀ : ℝ} (hM : M ≠ 0)
    (hlam : 0 < lam) (hφ₀ : φ₀ ^ 2 = (μsq - ρ / M ^ 2) / lam) :
    Veff ρ M μsq lam φ₀ ≤ Veff ρ M μsq lam φ := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  have h1 : Veff ρ M μsq lam φ₀ = -((μsq - ρ / M ^ 2) ^ 2 / (4 * lam)) :=
    veff_at_min hM hne hφ₀
  have h2 : Veff ρ M μsq lam φ =
      (lam / 4) * (φ ^ 2 - (μsq - ρ / M ^ 2) / lam) ^ 2
        - (μsq - ρ / M ^ 2) ^ 2 / (4 * lam) :=
    veff_sos hM hne
  rw [h1, h2]
  have h3 : (0 : ℝ) ≤ (lam / 4) * (φ ^ 2 - (μsq - ρ / M ^ 2) / lam) ^ 2 := by
    positivity
  calc -((μsq - ρ / M ^ 2) ^ 2 / (4 * lam))
      = (0 : ℝ) - (μsq - ρ / M ^ 2) ^ 2 / (4 * lam) := by ring
    _ ≤ (lam / 4) * (φ ^ 2 - (μsq - ρ / M ^ 2) / lam) ^ 2
        - (μsq - ρ / M ^ 2) ^ 2 / (4 * lam) :=
      sub_le_sub_right h3 _

/-! ### Axiom audit -/

#print axioms eta_one
#print axioms eta_two_tenths
#print axioms growthExp_sq
#print axioms growthExp_three_bounds
#print axioms growthExp_108_bounds
#print axioms inv_sqrt_three_bounds
#print axioms inv_sqrt_108_bounds
#print axioms collapse_faster_beta_one
#print axioms collapse_faster_beta_two_tenths
#print axioms chi_crit_bound
#print axioms veff_sos
#print axioms veff_hasDerivAt
#print axioms critical_point_iff
#print axioms phi0_sq_rhoc
#print axioms veff_at_min
#print axioms veff_min_at_zero
#print axioms veff_min_nontrivial
