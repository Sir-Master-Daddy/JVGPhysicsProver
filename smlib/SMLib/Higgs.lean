/-
  Higgs potential and electroweak symmetry breaking.

  With the radial mode `φ` (so `φ² = |H|²` for the Higgs doublet) and
  the convention `V(φ) = −(μ²/2) φ² + (λ/4) φ⁴`, where `μsq` stands for
  `μ²` and `lam` for `λ`:

  * the stationary points are `φ = 0` and `φ² = μ²/λ`;
  * for `μ² > 0, λ > 0` the non-trivial point is the global minimum, with
    vacuum expectation value `v = √(μ²/λ) = μ/√λ` and
    `V(v) = −μ⁴/(4λ)`;
  * the curvature at the minimum is `V″(v) = 2μ²`, i.e. the Higgs mass
    satisfies `m_h² = 2μ²` in this normalisation;
  * for `μ² ≤ 0, λ > 0` symmetry is unbroken: `φ = 0` is the unique
    global minimum.

  This is the same quartic structure as the symmetron effective potential
  in `SMLib/Symmetron/Basic.lean` at zero density, with the coefficients
  above. What is NOT claimed here: the gauge-boson and fermion masses
  after symmetry breaking (they need the kinetic and Yukawa modules),
  and any numerical value of `μ` or `λ`.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace SMLib

/-- The Higgs potential `V(φ) = −(μ²/2) φ² + (λ/4) φ⁴`.
    Here `μsq` stands for `μ²` and `lam` for `λ`. -/
noncomputable def higgsPotential (μsq lam φ : ℝ) : ℝ :=
  -(μsq / 2) * φ ^ 2 + (lam / 4) * φ ^ 4

/-- The vacuum expectation value `v = √(μ²/λ)`. -/
noncomputable def higgsVev (μsq lam : ℝ) : ℝ := Real.sqrt (μsq / lam)

/-! ### 1. Sum-of-squares form and the minimum value -/

/-- Sum-of-squares form: `V(φ) = (λ/4)(φ² − μ²/λ)² − μ⁴/(4λ)`. -/
theorem higgs_sos {μsq lam φ : ℝ} (hlam : lam ≠ 0) :
    higgsPotential μsq lam φ =
      (lam / 4) * (φ ^ 2 - μsq / lam) ^ 2 - μsq ^ 2 / (4 * lam) := by
  unfold higgsPotential
  field_simp
  ring

/-- `v² = μ²/λ` when `μ² ≥ 0` and `λ > 0`. -/
theorem higgsVev_sq {μsq lam : ℝ} (hμ : 0 ≤ μsq) (hlam : 0 < lam) :
    (higgsVev μsq lam) ^ 2 = μsq / lam := by
  unfold higgsVev
  exact Real.sq_sqrt (div_nonneg hμ (le_of_lt hlam))

/-- Value of the potential at the vacuum: `V(v) = −μ⁴/(4λ)`. -/
theorem higgs_at_min {μsq lam : ℝ} (hμ : 0 ≤ μsq) (hlam : 0 < lam) :
    higgsPotential μsq lam (higgsVev μsq lam) = -(μsq ^ 2 / (4 * lam)) := by
  rw [higgs_sos (ne_of_gt hlam), higgsVev_sq hμ hlam]
  simp

/-! ### 2. Stationary points -/

/-- The derivative of the potential: `V′(φ) = −μ²φ + λφ³`. -/
theorem higgs_hasDerivAt (μsq lam φ : ℝ) :
    HasDerivAt (higgsPotential μsq lam)
      (-μsq * φ + lam * φ ^ 3) φ := by
  have h2 : HasDerivAt (fun x : ℝ => (-(μsq / 2)) * x ^ 2)
      ((-(μsq / 2)) * (2 * φ)) φ := by
    have h := HasDerivAt.const_mul (-(μsq / 2)) (hasDerivAt_pow 2 φ)
    simpa using h
  have h4 : HasDerivAt (fun x : ℝ => (lam / 4) * x ^ 4)
      ((lam / 4) * (4 * φ ^ 3)) φ := by
    have h := HasDerivAt.const_mul (lam / 4) (hasDerivAt_pow 4 φ)
    simpa using h
  have h := HasDerivAt.add h2 h4
  have hder : (-(μsq / 2)) * (2 * φ) + (lam / 4) * (4 * φ ^ 3)
      = -μsq * φ + lam * φ ^ 3 := by ring
  rw [hder] at h
  show HasDerivAt
    (fun x : ℝ => -(μsq / 2) * x ^ 2 + (lam / 4) * x ^ 4) _ φ
  exact h

/-- Critical-point algebra: the stationary-point equation holds iff
    `φ = 0` or `φ² = μ²/λ`. -/
theorem higgs_critical_point_iff {μsq lam φ : ℝ} (hlam : lam ≠ 0) :
    -μsq * φ + lam * φ ^ 3 = 0 ↔
      φ = 0 ∨ φ ^ 2 = μsq / lam := by
  constructor
  · intro h
    have hfac : φ * (-μsq + lam * φ ^ 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with hφ | h2
    · exact Or.inl hφ
    · right
      rw [eq_div_iff hlam]
      linarith
  · rintro (rfl | h)
    · simp
    · have h2 : lam * φ ^ 2 = μsq := by
        rw [eq_div_iff hlam] at h
        linarith
      have heq : -μsq * φ + lam * φ ^ 3
          = φ * (-μsq + lam * φ ^ 2) := by ring
      rw [heq]
      have hz : -μsq + lam * φ ^ 2 = 0 := by linarith
      rw [hz]
      simp

/-! ### 3. Broken and unbroken phases -/

/-- When `μ² > 0` and `λ > 0`, the vacuum `v` is a global minimiser of
    the potential: symmetry is broken. -/
theorem higgs_min_broken {μsq lam φ : ℝ} (hμ : 0 < μsq) (hlam : 0 < lam) :
    higgsPotential μsq lam (higgsVev μsq lam) ≤ higgsPotential μsq lam φ := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  have h1 : higgsPotential μsq lam (higgsVev μsq lam)
      = -(μsq ^ 2 / (4 * lam)) := higgs_at_min (le_of_lt hμ) hlam
  have h2 : higgsPotential μsq lam φ =
      (lam / 4) * (φ ^ 2 - μsq / lam) ^ 2 - μsq ^ 2 / (4 * lam) :=
    higgs_sos hne
  rw [h1, h2]
  have h3 : (0 : ℝ) ≤ (lam / 4) * (φ ^ 2 - μsq / lam) ^ 2 := by
    positivity
  calc -(μsq ^ 2 / (4 * lam))
      = (0 : ℝ) - μsq ^ 2 / (4 * lam) := by ring
    _ ≤ (lam / 4) * (φ ^ 2 - μsq / lam) ^ 2 - μsq ^ 2 / (4 * lam) :=
      sub_le_sub_right h3 _

/-- When `μ² ≤ 0` and `λ > 0`, symmetry is unbroken: `φ = 0` is the
    unique global minimum of the potential. -/
theorem higgs_min_unbroken {μsq lam φ : ℝ} (hμ : μsq ≤ 0) (hlam : 0 < lam) :
    higgsPotential μsq lam 0 ≤ higgsPotential μsq lam φ ∧
      (higgsPotential μsq lam φ = higgsPotential μsq lam 0 → φ = 0) := by
  have hV0 : higgsPotential μsq lam 0 = 0 := by simp [higgsPotential]
  have hdiff : higgsPotential μsq lam φ - higgsPotential μsq lam 0 =
      -(μsq / 2) * φ ^ 2 + (lam / 4) * φ ^ 4 := by
    simp [higgsPotential]
  have hpos1 : (0 : ℝ) ≤ -(μsq / 2) * φ ^ 2 := by
    apply mul_nonneg (by linarith) (sq_nonneg φ)
  have hpos2 : (0 : ℝ) ≤ (lam / 4) * φ ^ 4 := by
    apply mul_nonneg (by linarith) (by positivity)
  constructor
  · rw [← sub_nonneg, hdiff]
    linarith
  · intro h
    have hsum : -(μsq / 2) * φ ^ 2 + (lam / 4) * φ ^ 4 = 0 := by
      have h2 : higgsPotential μsq lam φ - higgsPotential μsq lam 0 = 0 := by
        rw [h, hV0, sub_self]
      rw [hdiff] at h2
      exact h2
    -- If `μ² < 0` the first term alone forces `φ = 0`; if `μ² = 0`
    -- the second term does.
    by_cases hμ0 : μsq = 0
    · have h2 : (lam / 4) * φ ^ 4 = 0 := by
        rw [hμ0] at hsum
        simpa using hsum
      have hφ4 : φ ^ 4 = 0 := by
        rcases mul_eq_zero.mp h2 with h0 | h0
        · exact absurd h0 (by positivity : (lam / 4 : ℝ) ≠ 0)
        · exact h0
      have hφ2 : φ ^ 2 = 0 := by
        have : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
        rw [this] at hφ4
        exact sq_eq_zero_iff.mp hφ4
      exact sq_eq_zero_iff.mp hφ2
    · have hμlt : μsq < 0 := lt_of_le_of_ne hμ hμ0
      have hcoeff : (0 : ℝ) < -(μsq / 2) := by linarith
      have h1 : -(μsq / 2) * φ ^ 2 = 0 := by linarith
      have hφ2 : φ ^ 2 = 0 := by
        rcases mul_eq_zero.mp h1 with h0 | h0
        · exact absurd h0 (ne_of_gt hcoeff)
        · exact h0
      exact sq_eq_zero_iff.mp hφ2

/-! ### 4. Curvature at the minimum: the Higgs mass -/

/-- The derivative of `V′`: `V″(φ) = −μ² + 3λφ²`. -/
theorem higgs_second_deriv (μsq lam φ : ℝ) :
    HasDerivAt (fun x : ℝ => -μsq * x + lam * x ^ 3)
      (-μsq + 3 * lam * φ ^ 2) φ := by
  have h1 : HasDerivAt (fun x : ℝ => (-μsq) * x) (-μsq) φ := by
    have h := HasDerivAt.const_mul (-μsq) (hasDerivAt_id φ)
    simpa using h
  have h3 : HasDerivAt (fun x : ℝ => lam * x ^ 3) (lam * (3 * φ ^ 2)) φ := by
    have h := HasDerivAt.const_mul lam (hasDerivAt_pow 3 φ)
    simpa using h
  have h := HasDerivAt.add h1 h3
  have hder : -μsq + lam * (3 * φ ^ 2) = -μsq + 3 * lam * φ ^ 2 := by ring
  rw [hder] at h
  exact h

/-- At the vacuum, `V″(v) = 2μ²`: the Higgs (mass)² is `2μ²` in this
    normalisation. -/
theorem higgs_mass_sq {μsq lam : ℝ} (hμ : 0 < μsq) (hlam : 0 < lam) :
    -μsq + 3 * lam * (higgsVev μsq lam) ^ 2 = 2 * μsq := by
  rw [higgsVev_sq (le_of_lt hμ) hlam]
  field_simp
  ring

/-! ### Axiom audit -/

#print axioms higgs_sos
#print axioms higgsVev_sq
#print axioms higgs_at_min
#print axioms higgs_hasDerivAt
#print axioms higgs_critical_point_iff
#print axioms higgs_min_broken
#print axioms higgs_min_unbroken
#print axioms higgs_second_deriv
#print axioms higgs_mass_sq

end SMLib
