import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Field.Basic

/-!
# Halo certificates H3c: the Milky Way model and its constants (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map's Milky Way (`solvers/cassini_window.py`, `galaxy` and `profile`): an NFW halo,
M₂₀₀ = 10¹² M☉, concentration 12, plus a Hernquist bulge 10¹⁰ M☉ with scale 0.7 kpc, in units
of kpc and M☉, with ρ_crit = 2.775·10¹¹ h² M☉/Mpc³, h = 0.674 (Planck 2018). Its density is

  ρ(r) = C₁ / (r (r + r_s)²) + C₂ / (r (r + a)³),
  C₁ = ρ_s r_s³ = M₂₀₀ / (4π (ln 13 − 12/13)),  C₂ = M_b a / (2π),
  r_s = R₂₀₀/12,  R₂₀₀ = (3 M₂₀₀ / (4π · 200 ρ_crit))^{1/3}.

Three constants are irrational (π, ln 13, a cube root). Each is bracketed here by rationals,
to about 10⁻¹⁷ relative: π from Mathlib's 20-digit bounds, ln 13 = 4 ln 2 + ln(13/16) from the
alternating log series with its proved remainder (ln 2 = −ln(2/3) − ln(3/4)), and r_s from
cubing. The certificate needs brackets of 10⁻¹⁰ or better (10⁻⁹ fails, measured with
`scripts/halo/exact_p365.py`).

`rho_le_hi`, `rho_ge_lo`: the true density lies between two rational-coefficient densities,
which is what the field certificate is checked against (`Sandwich.sub_of_denser`).
-/

namespace JVGPhysicsProver.Validated.Halo.MilkyWay
open Real Finset

/-! ## Logarithms by series -/

theorem log_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤ log (1 - x) ∧
    log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

theorem log2_bounds : (0.693147180559945309 : ℝ) < log 2 ∧ log 2 < 0.693147180559945310 := by
  have h3 := log_one_sub_bounds (x := 1/3) (by norm_num) 40
  have h4 := log_one_sub_bounds (x := 1/4) (by norm_num) 32
  have e1 : log (1 - 1/3 : ℝ) + log (1 - 1/4) = -log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3 h4
  norm_num at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem log13_bounds : (2.564949357461536730 : ℝ) < log 13 ∧ log 13 < 2.564949357461536742 := by
  have h2 := log2_bounds
  have h := log_one_sub_bounds (x := 3/16) (by norm_num) 26
  have e : log 13 = 4 * log 2 + log (13 / 16) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [e]; constructor <;> linarith [h.1, h.2, h2.1, h2.2]

/-! ## The model -/

noncomputable def rhocrit : ℝ := 2.775e11 * 0.674 ^ 2 / 1e9
noncomputable def R200 : ℝ := (3 * 1e12 / (4 * π * 200 * rhocrit)) ^ ((1 : ℝ) / 3)
noncomputable def rs : ℝ := R200 / 12
noncomputable def C1 : ℝ := 1e12 / (4 * π * (log 13 - 12 / 13))
noncomputable def C2 : ℝ := 1e10 * 0.7 / (2 * π)
/-- Bulge scale (kpc). -/
def ab : ℚ := 7 / 10

/-- The density (M☉/kpc³) at radius r > 0. -/
noncomputable def rho (r : ℝ) : ℝ := C1 / (r * (r + rs) ^ 2) + C2 / (r * (r + ab) ^ 3)

theorem rhocrit_eq : rhocrit = 126.06159 := by unfold rhocrit; norm_num

/-! ## Rational brackets -/

def C1lo : ℚ := 48467511774.612326
def C1hi : ℚ := 48467511774.612328
def C2lo : ℚ := 1114084601.64326734
def C2hi : ℚ := 1114084601.64326736
def rslo : ℚ := 17.6299721178195337
def rshi : ℚ := 17.6299721178195339

theorem C1_bounds : (C1lo : ℝ) < C1 ∧ C1 < C1hi := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hl := log13_bounds
  have hd : 0 < 4 * π * (log 13 - 12 / 13) := by
    have := Real.pi_pos; nlinarith [hl.1]
  unfold C1 C1lo C1hi
  constructor
  · rw [lt_div_iff₀ hd]; push_cast; nlinarith [hl.1, hl.2]
  · rw [div_lt_iff₀ hd]; push_cast; nlinarith [hl.1, hl.2]

theorem C2_bounds : (C2lo : ℝ) < C2 ∧ C2 < C2hi := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hd : 0 < 2 * π := by have := Real.pi_pos; linarith
  unfold C2 C2lo C2hi
  constructor
  · rw [lt_div_iff₀ hd]; push_cast; nlinarith
  · rw [div_lt_iff₀ hd]; push_cast; nlinarith

/-- Cube roots by cubing. -/
theorem cbrt_cube {X : ℝ} (hX : 0 ≤ X) : (X ^ ((1 : ℝ) / 3)) ^ 3 = X := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num

theorem lt_cbrt {X a : ℝ} (hX : 0 ≤ X) (_ha : 0 ≤ a) (h : a ^ 3 < X) : a < X ^ ((1 : ℝ) / 3) := by
  by_contra hc
  push Not at hc
  have := pow_le_pow_left₀ (Real.rpow_nonneg hX _) hc 3
  rw [cbrt_cube hX] at this; linarith

theorem cbrt_lt {X a : ℝ} (hX : 0 ≤ X) (h : X < a ^ 3) : X ^ ((1 : ℝ) / 3) < a := by
  by_contra hc
  push Not at hc
  have ha : 0 ≤ a := by
    by_contra hn; push Not at hn
    have : a ^ 3 < 0 := Odd.pow_neg (by decide) hn
    linarith
  have := pow_le_pow_left₀ ha hc 3
  rw [cbrt_cube hX] at this; linarith

theorem rs_bounds : (rslo : ℝ) < rs ∧ rs < rshi := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hpos : 0 < 4 * π * 200 * rhocrit := by rw [rhocrit_eq]; have := Real.pi_pos; positivity
  have hX : 0 ≤ 3 * 1e12 / (4 * π * 200 * rhocrit) := by positivity
  unfold rs R200 rslo rshi
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    apply lt_cbrt hX (by norm_num)
    rw [lt_div_iff₀ hpos, rhocrit_eq]; push_cast; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    apply cbrt_lt hX
    rw [div_lt_iff₀ hpos, rhocrit_eq]; push_cast; nlinarith

theorem rs_pos : 0 < rs := lt_trans (by unfold rslo; norm_num) rs_bounds.1

/-- The true density lies below the rational density with the high constants and the low r_s. -/
theorem rho_le_hi {r : ℝ} (hr : 0 < r) :
    rho r ≤ (C1hi : ℝ) / (r * (r + rslo) ^ 2) + (C2hi : ℝ) / (r * (r + ab) ^ 3) := by
  have hb := rs_bounds
  have h1 := C1_bounds
  have h2 := C2_bounds
  have hrs : (0 : ℝ) < rslo := by unfold rslo; norm_num
  have hab : (0 : ℝ) < (ab : ℝ) := by unfold ab; norm_num
  have hC1 : (0 : ℝ) ≤ C1hi := by unfold C1hi; norm_num
  have hC2 : (0 : ℝ) ≤ C2hi := by unfold C2hi; norm_num
  unfold rho
  gcongr
  all_goals linarith [h1.1, h1.2, h2.1, h2.2, hb.1, hb.2]

theorem rho_ge_lo {r : ℝ} (hr : 0 < r) :
    (C1lo : ℝ) / (r * (r + rshi) ^ 2) + (C2lo : ℝ) / (r * (r + ab) ^ 3) ≤ rho r := by
  have hb := rs_bounds
  have h1 := C1_bounds
  have h2 := C2_bounds
  have hrs := rs_pos
  have hab : (0 : ℝ) < (ab : ℝ) := by unfold ab; norm_num
  have hC1 : (0 : ℝ) ≤ C1lo := by unfold C1lo; norm_num
  have hC2 : (0 : ℝ) ≤ C2lo := by unfold C2lo; norm_num
  unfold rho
  gcongr
  all_goals linarith [h1.1, h1.2, h2.1, h2.2, hb.1, hb.2]

end JVGPhysicsProver.Validated.Halo.MilkyWay
