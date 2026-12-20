import JVGPhysicsProver.Validated.Halo.MilkyWay

/-!
# Halo certificates H5b: the Milky Way's enclosed mass at 150 kpc (Dec 19, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map's force ratio F(R) (`solvers/cassini_window.profile`) divides the scalar force by the
Newtonian one, so it needs the enclosed mass of the same model as `MilkyWay.rho`:

  Menc(r) = 4π C₁ (ln(1 + x) − x/(1 + x)) + M_b r²/(r + a)²,   x = r / r_s,

(NFW part 4π ρ_s r_s³ (…), Hernquist part M_b r²/(r + a)², M_b = 10¹⁰ M☉, a = 0.7 kpc).
Since 4π C₁ = 10¹²/(ln 13 − 12/13), only ln(1 + 150/r_s) is new. It is bracketed through
1 + x = 2³ · (19/16) · (1 − z) with |z| < 10⁻³ (two fast log series and `log2_bounds`), for
x between two 13-digit rationals that bracket 150/r_s (`rs_bounds`).

Result `menc150_bounds`: 8.366040290·10¹¹ < Menc(150) < 8.366040291·10¹¹ M☉ (rule: the
computed bracket rounded outward to 10 significant digits).
-/

namespace JVGPhysicsProver.Validated.Halo.MilkyWay
open Real Finset

/-- Enclosed mass of the Milky Way model (M☉, r in kpc). -/
noncomputable def Menc (r : ℝ) : ℝ :=
  4 * π * C1 * (log (1 + r / rs) - (r / rs) / (1 + r / rs)) + 1e10 * r ^ 2 / (r + ab) ^ 2

def x150lo : ℚ := 850823807307 / 100000000000
def x150hi : ℚ := 8508238073071 / 1000000000000

theorem x150_bounds : (x150lo : ℝ) < 150 / rs ∧ 150 / rs < x150hi := by
  have hb := rs_bounds
  have hrs := rs_pos
  constructor
  · rw [lt_div_iff₀ hrs]
    have : (x150lo : ℝ) * rshi < 150 := by unfold x150lo rshi; norm_num
    nlinarith [hb.2, show (0 : ℝ) < x150lo by unfold x150lo; norm_num]
  · rw [div_lt_iff₀ hrs]
    have : (150 : ℝ) < x150hi * rslo := by unfold x150hi rslo; norm_num
    nlinarith [hb.1, show (0 : ℝ) < x150hi by unfold x150hi; norm_num]

/-- ln(1 + y) = 3 ln 2 + ln(1 + 3/16) + ln(1 − z) for 1 + y = 8 · (19/16) · (1 − z). -/
theorem log_split {y z : ℝ} (hz : z < 1) (h : 1 + y = 2 ^ 3 * (1 - (-3 / 16)) * (1 - z)) :
    log (1 + y) = 3 * log 2 + log (1 - (-3 / 16)) + log (1 - z) := by
  rw [h, Real.log_mul (by norm_num) (sub_pos.2 hz).ne', Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem log150_lo : (2.252158588421 : ℝ) < log (1 + (x150lo : ℝ)) := by
  have h2 := log2_bounds
  have h19 := log_one_sub_bounds (x := -3 / 16) (by rw [abs_lt]; constructor <;> norm_num) 20
  have hz := log_one_sub_bounds (x := -823807307 / 950000000000) (by rw [abs_lt]; constructor <;> norm_num) 4
  rw [log_split (y := (x150lo : ℝ)) (z := -823807307 / 950000000000) (by norm_num) (by unfold x150lo; norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h19 hz
  norm_num [abs_of_neg] at h19 hz
  linarith [h2.1, h19.1, hz.1]

theorem log150_hi : log (1 + (x150hi : ℝ)) < 2.252158588423 := by
  have h2 := log2_bounds
  have h19 := log_one_sub_bounds (x := -3 / 16) (by rw [abs_lt]; constructor <;> norm_num) 20
  have hz := log_one_sub_bounds (x := -8238073071 / 9500000000000) (by rw [abs_lt]; constructor <;> norm_num) 4
  rw [log_split (y := (x150hi : ℝ)) (z := -8238073071 / 9500000000000) (by norm_num) (by unfold x150hi; norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h19 hz
  norm_num [abs_of_neg] at h19 hz
  linarith [h2.2, h19.2, hz.2]

theorem fourpiC1 : 4 * π * C1 = 1e12 / (log 13 - 12 / 13) := by
  have h := log13_bounds
  have hd : log 13 - 12 / 13 ≠ 0 := by linarith [h.1]
  unfold C1
  field_simp

/-- **Enclosed mass at 150 kpc.** -/
theorem menc150_bounds : (8.366040290e11 : ℝ) < Menc 150 ∧ Menc 150 < 8.366040291e11 := by
  have hx := x150_bounds
  have h13 := log13_bounds
  have hlo := log150_lo
  have hhi := log150_hi
  have hxlo : (0 : ℝ) < x150lo := by unfold x150lo; norm_num
  set x := 150 / rs with hxdef
  -- the log part, by monotonicity of log
  have hL1 : log (1 + (x150lo : ℝ)) < log (1 + x) := Real.log_lt_log (by linarith) (by linarith)
  have hL2 : log (1 + x) < log (1 + (x150hi : ℝ)) := Real.log_lt_log (by linarith) (by linarith)
  -- x/(1+x) = 1 − 1/(1+x), increasing
  have hq1 : (x150lo : ℝ) / (1 + x150lo) < x / (1 + x) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hq2 : x / (1 + x) < (x150hi : ℝ) / (1 + x150hi) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  -- the normalisation 10¹²/(ln 13 − 12/13)
  have hd1 : (0 : ℝ) < 2.564949357461536730 - 12 / 13 := by norm_num
  have hN1 : 1e12 / ((2.564949357461536742 : ℝ) - 12 / 13) < 1e12 / (log 13 - 12 / 13) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith [h13.1]) (by linarith [h13.2])
  have hN2 : 1e12 / (log 13 - 12 / 13) < 1e12 / ((2.564949357461536730 : ℝ) - 12 / 13) :=
    div_lt_div_of_pos_left (by norm_num) hd1 (by linarith [h13.1])
  have hD1 : (2.252158588421 : ℝ) - x150hi / (1 + x150hi) < log (1 + x) - x / (1 + x) := by
    linarith
  have hD2 : log (1 + x) - x / (1 + x) < (2.252158588423 : ℝ) - x150lo / (1 + x150lo) := by
    linarith
  have hD0 : (0 : ℝ) ≤ (2.252158588421 : ℝ) - x150hi / (1 + x150hi) := by
    unfold x150hi; norm_num
  have hN0 : (0 : ℝ) ≤ 1e12 / ((2.564949357461536742 : ℝ) - 12 / 13) := by norm_num
  have P1 := mul_lt_mul'' hN1 hD1 hN0 hD0
  have P2 := mul_lt_mul'' hN2 hD2 (lt_of_le_of_lt hN0 hN1).le (by linarith)
  have hH : (1e10 : ℝ) * 150 ^ 2 / (150 + (ab : ℝ)) ^ 2 = 1e10 * 150 ^ 2 / (150 + 7 / 10) ^ 2 := by
    unfold ab; push_cast; ring
  unfold Menc
  rw [fourpiC1, ← hxdef, hH]
  constructor
  · have : (8.366040290e11 : ℝ) < 1e12 / ((2.564949357461536742 : ℝ) - 12 / 13) *
        ((2.252158588421 : ℝ) - x150hi / (1 + x150hi)) + 1e10 * 150 ^ 2 / (150 + 7 / 10) ^ 2 := by
      unfold x150hi; norm_num
    linarith
  · have : 1e12 / ((2.564949357461536730 : ℝ) - 12 / 13) *
        ((2.252158588423 : ℝ) - x150lo / (1 + x150lo)) + 1e10 * 150 ^ 2 / (150 + 7 / 10) ^ 2 <
        (8.366040291e11 : ℝ) := by
      unfold x150lo; norm_num
    linarith

end JVGPhysicsProver.Validated.Halo.MilkyWay
