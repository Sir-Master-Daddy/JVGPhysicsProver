import SMLib.Higgs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # One-loop running of a gauge coupling (RGE, Level 0)

The renormalization group equations (RGEs) say how the couplings of the
Standard Model change with the energy scale `μ`. This module is Level 0 of
the RGE programme: **one gauge coupling first**, `g₃` being the cleanest
(`b₃ = −7`, asymptotically free, no Yukawa mixing at one loop).

## Conventions

* `t = ln (μ / μ₀)`, the logarithm of the renormalization scale.
* `MS`-bar scheme.
* `g₁` is GUT-normalized (the convention used in the three-coupling module
  to come; at one loop it is the only place the normalization matters).
* `λ` is the Higgs quartic as in `SMLib/Higgs.lean`:
  `V(φ) = −(μ²/2) φ² + (λ/4) φ⁴`.

## What is stated, and what is NOT proved here

The one-loop beta-function coefficients are **stated, not derived**. Their
source is the literature:

* Machacek & Vaughn, *Nucl. Phys. B* **222** (1983) 83 — the general
  two-loop beta functions for gauge theories.
* Buttazzo et al., *JHEP* **1312** (2013) 089 — the SM RGEs in the
  conventions used here.
* Particle Data Group, *Prog. Theor. Exp. Phys.* **2022**, §10.3 —
  the one-loop coefficients `b₁ = 41/10`, `b₂ = −19/6`, `b₃ = −7`
  (GUT-normalized `g₁`).

Deriving these coefficients from the Lagrangian — dimensional
regularization, loop integrals, counterterms — is a very large research
programme in its own right: none of that machinery exists in Mathlib or
PhysLib. It is future work, explicitly out of scope here. What *is* proved
here, with no gaps, is everything that follows from the stated beta
functions: the closed-form one-loop running, that it satisfies the RGE,
its initial value, its inverse-square law, positivity, asymptotic freedom
for `b < 0`, and the explicit Landau-pole boundary.

No numerical result is claimed as a Lean theorem. No beta function is
claimed to have been derived from the Lagrangian.
-/

namespace SMLib

/-! ## The one-loop beta-function coefficients -/

/-- The one-loop gauge beta-function coefficients, GUT-normalized `g₁`:
    `b₁ = 41/10`, `b₂ = −19/6`, `b₃ = −7`. Stated from the literature
    (Machacek & Vaughn 1983; Buttazzo et al. 2013; PDG 2022 §10.3), not
    derived. The index is `0, 1, 2` for `g₁, g₂, g₃`. -/
def gaugeBetaCoeff : Fin 3 → ℚ := ![41 / 10, -19 / 6, -7]

/-- `b₁ = 41/10`. -/
lemma gaugeBetaCoeff_zero : gaugeBetaCoeff 0 = 41 / 10 := by simp [gaugeBetaCoeff]

/-- `b₂ = −19/6`. -/
lemma gaugeBetaCoeff_one : gaugeBetaCoeff 1 = -19 / 6 := by simp [gaugeBetaCoeff]

/-- `b₃ = −7`. -/
lemma gaugeBetaCoeff_two : gaugeBetaCoeff 2 = -7 := by simp [gaugeBetaCoeff]

/-! ## The beta function and its closed-form solution -/

/-- The one-loop beta function for a gauge coupling with coefficient `b`:
    `β(g) = b g³ / (16π²)`. Stated from the literature, not derived. -/
noncomputable def gaugeBeta (b : ℚ) (g : ℝ) : ℝ :=
  (b : ℝ) * g ^ 3 / (16 * Real.pi ^ 2)

/-- The closed-form one-loop running coupling: `g(t) = 1 / √(1/g₀² − (b/8π²) t)`,
    i.e. `1/g(t)² = 1/g₀² − (b/8π²) t`. Valid only while the radicand is
    positive; the boundary is the Landau pole (for `b > 0`) or the point
    where the coupling would diverge (for `b < 0`, the pole is at negative
    `t`, i.e. in the infrared). -/
noncomputable def gaugeRunning (b : ℚ) (g₀ t : ℝ) : ℝ :=
  1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t)

/-- Core computation (verified in the scoping pass): `1 / √(c − k t)`
    differentiates to `(k/2) * (1 / √(c − k t))³`. -/
lemma hasDerivAt_one_div_sqrt (c k t : ℝ) (hpos : 0 < c - k * t) :
    HasDerivAt (fun s => 1 / Real.sqrt (c - k * s))
      ((k / 2) * (1 / Real.sqrt (c - k * t)) ^ 3) t := by
  have hne : c - k * t ≠ 0 := ne_of_gt hpos
  have hsqrt_ne : Real.sqrt (c - k * t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hu : HasDerivAt (fun s => c - k * s) (-k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_sub c
  have hsqrt : HasDerivAt (fun s => Real.sqrt (c - k * s))
      ((-k) / (2 * Real.sqrt (c - k * t))) t :=
    hu.sqrt hne
  have hinv := hsqrt.inv hsqrt_ne
  rw [show (fun s => 1 / Real.sqrt (c - k * s)) = (fun s => (Real.sqrt (c - k * s))⁻¹) from
    funext fun s => one_div _]
  convert hinv using 1
  have h3 : (Real.sqrt (c - k * t)) ^ 3 = (c - k * t) * Real.sqrt (c - k * t) := by
    rw [pow_succ, Real.sq_sqrt (le_of_lt hpos)]
  rw [div_pow, one_pow, h3]
  field_simp
  rw [Real.sq_sqrt (le_of_lt hpos)]

/-- The closed form satisfies the RGE: `dg/dt = β(g)` on its domain. -/
theorem gaugeRunning_hasDerivAt (b : ℚ) (g₀ t : ℝ)
    (hpos : 0 < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t) :
    HasDerivAt (fun s => gaugeRunning b g₀ s)
      (gaugeBeta b (gaugeRunning b g₀ t)) t := by
  have h := hasDerivAt_one_div_sqrt (1 / g₀ ^ 2) ((b : ℝ) / (8 * Real.pi ^ 2)) t hpos
  have hfun : (fun s => gaugeRunning b g₀ s)
      = (fun s => 1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * s)) := rfl
  rw [hfun]
  convert h using 1
  simp only [gaugeBeta, gaugeRunning]
  ring

/-- The initial value: `g(0) = g₀` (for `g₀ > 0`). -/
theorem gaugeRunning_initial (b : ℚ) {g₀ : ℝ} (hg₀ : 0 < g₀) :
    gaugeRunning b g₀ 0 = g₀ := by
  simp only [gaugeRunning, mul_zero, sub_zero]
  rw [show (1 : ℝ) / g₀ ^ 2 = (1 / g₀) ^ 2 by rw [div_pow, one_pow]]
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / g₀)]
  exact one_div_one_div g₀

/-- The inverse-square law: `1/g(t)² = 1/g₀² − (b/8π²) t`. -/
theorem gaugeRunning_inv_sq (b : ℚ) (g₀ t : ℝ)
    (hpos : 0 < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t) :
    1 / (gaugeRunning b g₀ t) ^ 2
      = 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t := by
  simp only [gaugeRunning]
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos), one_div_one_div]

/-- The running coupling is positive on its domain. -/
theorem gaugeRunning_pos (b : ℚ) (g₀ t : ℝ)
    (hpos : 0 < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t) :
    0 < gaugeRunning b g₀ t := by
  unfold gaugeRunning
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hpos)

/-- Asymptotic freedom: for `b < 0` (i.e. `g₂, g₃`) the coupling is
    strictly decreasing in `t` — it gets weaker at higher energies. -/
theorem gaugeRunning_strictAnti_of_neg (b : ℚ) (hb : (b : ℝ) < 0) (g₀ : ℝ) :
    StrictAntiOn (fun t => gaugeRunning b g₀ t)
      {t | 0 < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  have hk : (b : ℝ) / (8 * Real.pi ^ 2) < 0 :=
    div_neg_of_neg_of_pos hb (by positivity)
  have hAB : 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x
      < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y := by
    have hmul : ((b : ℝ) / (8 * Real.pi ^ 2)) * y
        < ((b : ℝ) / (8 * Real.pi ^ 2)) * x :=
      mul_lt_mul_of_neg_left hxy hk
    linarith
  have hsqrt : Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x)
      < Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y) :=
    Real.sqrt_lt_sqrt (le_of_lt hx) hAB
  show 1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y)
      < 1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) hsqrt

/-- Mirror statement: for `b > 0` (i.e. `g₁`) the coupling is strictly
    increasing in `t` — it gets stronger at higher energies, towards the
    Landau pole. -/
theorem gaugeRunning_strictMono_of_pos (b : ℚ) (hb : 0 < (b : ℝ)) (g₀ : ℝ) :
    StrictMonoOn (fun t => gaugeRunning b g₀ t)
      {t | 0 < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  have hk : 0 < (b : ℝ) / (8 * Real.pi ^ 2) :=
    div_pos hb (by positivity)
  have hAB : 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y
      < 1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x := by
    have hmul : ((b : ℝ) / (8 * Real.pi ^ 2)) * x
        < ((b : ℝ) / (8 * Real.pi ^ 2)) * y :=
      mul_lt_mul_of_pos_left hxy hk
    linarith
  have hsqrt : Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y)
      < Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x) :=
    Real.sqrt_lt_sqrt (le_of_lt hy) hAB
  show 1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * x)
      < 1 / Real.sqrt (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * y)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hy) hsqrt

/-- `g₃` is asymptotically free: with `b₃ = −7` the strong coupling is
    strictly decreasing in `t`. -/
theorem gaugeRunning_g3_asymptotically_free (g₀ : ℝ) :
    StrictAntiOn (fun t => gaugeRunning (gaugeBetaCoeff 2) g₀ t)
      {t | 0 < 1 / g₀ ^ 2 - (((gaugeBetaCoeff 2 : ℚ) : ℝ) / (8 * Real.pi ^ 2)) * t} := by
  rw [gaugeBetaCoeff_two]
  exact gaugeRunning_strictAnti_of_neg (-7) (by norm_num) g₀

/-- The Landau-pole boundary, made explicit: for `b ≠ 0` the radicand
    vanishes exactly at `t = (8π²/b) · (1/g₀²)`, so the closed form is
    valid only for `t` on the side of that point where the radicand is
    positive. -/
theorem gaugeRunning_landau_pole (b : ℚ) (hb : (b : ℝ) ≠ 0) (g₀ t : ℝ)
    (hg₀ : g₀ ≠ 0) :
    (1 / g₀ ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t = 0) ↔
      t = (8 * Real.pi ^ 2) / (b : ℝ) * (1 / g₀ ^ 2) := by
  have hpi : (8 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hk : (b : ℝ) / (8 * Real.pi ^ 2) ≠ 0 := div_ne_zero hb hpi
  constructor
  · intro h
    have hkt : ((b : ℝ) / (8 * Real.pi ^ 2)) * t = 1 / g₀ ^ 2 := by linarith
    have h2 : t = (1 / g₀ ^ 2) / ((b : ℝ) / (8 * Real.pi ^ 2)) := by
      rw [eq_div_iff hk, mul_comm]
      exact hkt
    rw [h2, div_div_eq_mul_div]
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-! ### Axiom audit -/

#print axioms gaugeBetaCoeff_zero
#print axioms gaugeBetaCoeff_one
#print axioms gaugeBetaCoeff_two
#print axioms hasDerivAt_one_div_sqrt
#print axioms gaugeRunning_hasDerivAt
#print axioms gaugeRunning_initial
#print axioms gaugeRunning_inv_sq
#print axioms gaugeRunning_pos
#print axioms gaugeRunning_strictAnti_of_neg
#print axioms gaugeRunning_strictMono_of_pos
#print axioms gaugeRunning_g3_asymptotically_free
#print axioms gaugeRunning_landau_pole

end SMLib
