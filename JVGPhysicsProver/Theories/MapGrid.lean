import Mathlib

/-!
# The map's grid and the isolation flag (rule E2), checked in exact arithmetic (Dec 10, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map (solvers/benchmark_select.py) solves the field at every pair of

* `Ms`: M/M_Pl = 0.5–4 × 10⁻⁴ in steps of 0.125 × 10⁻⁴ (`Ms_eq`, 29 values), and
* `RCs`: ρ_c/ρ_crit,0 = 10^(−1/2 + k/8), k = 0…28, as stored (rounded); each within relative
  2 × 10⁻⁴ of 10^(−1/2 + k/8) (`RCs_dex`, checked on eighth powers),

in this order (`grid = Ms ×ˢ RCs`, point p_{29i+k} = (Ms[i], RCs[k])), 841 points (`grid_length`).

The range is the Compton wavelength in the cosmic background (Ω_m = 0.315): with the solver's
μ = (1/148.37 kpc) √(ρ_c/300) (10⁻³/m) and s₀ = 1 − 0.315/ρ_c, range = 1/(μ √(2 s₀)) (`rangeKpc`,
the same expression as the solver). Rule E2 flags a point when its range exceeds half the
Milky Way–M31 distance, 785/2 = 392.5 kpc. Everything is decided on the exact rational square
`rangeSqQ` (`rangeKpc_sq` links the two):

* `flagged_count`: 157 points are flagged;
* `isolated_range`: every unflagged point has range < 391 kpc (the paper's "below 391 kpc");
* `flagged_range`: every flagged point has range > 394 kpc, so the flag has a 1.5 kpc gap on
  both sides and does not depend on rounding.
-/

namespace JVGPhysicsProver.Theories.MapGrid

/-- [GRID] M/M_Pl. -/
def Ms : List ℚ := [5e-5, 6.25e-5, 7.5e-5, 8.75e-5, 1e-4, 1.125e-4, 1.25e-4, 1.375e-4, 1.5e-4,
  1.625e-4, 1.75e-4, 1.875e-4, 2e-4, 2.125e-4, 2.25e-4, 2.375e-4, 2.5e-4, 2.625e-4, 2.75e-4,
  2.875e-4, 3e-4, 3.125e-4, 3.25e-4, 3.375e-4, 3.5e-4, 3.625e-4, 3.75e-4, 3.875e-4, 4e-4]

/-- [GRID] ρ_c/ρ_crit,0, as stored in solvers/benchmark_map.json. -/
def RCs : List ℚ := [0.3162, 0.4217, 0.5623, 0.7499, 1, 1.3335, 1.7783, 2.3714, 3.1623, 4.217,
  5.6234, 7.4989, 10, 13.3352, 17.7828, 23.7137, 31.6228, 42.1697, 56.2341, 74.9894, 100,
  133.3521, 177.8279, 237.1374, 316.2278, 421.6965, 562.3413, 749.8942, 1000]

/-- M = (0.5 + 0.125 i) × 10⁻⁴, i = 0…28. -/
theorem Ms_eq : Ms = (List.range 29).map (fun i => ((4 + i : ℕ) : ℚ) / 80000) := by
  decide +kernel

/-- ρ_c[k] is 10^(−1/2 + k/8) to relative 2 × 10⁻⁴: (1 ∓ 2e-4)⁸ 10^(k−4) brackets ρ_c[k]⁸. -/
theorem RCs_dex : RCs.length = 29 ∧ ∀ k ∈ List.range 29,
    (1 - 2e-4 : ℚ) ^ 8 * (10 : ℚ) ^ ((k : ℤ) - 4) ≤ (RCs.getD k 0) ^ 8 ∧
      (RCs.getD k 0) ^ 8 ≤ (1 + 2e-4 : ℚ) ^ 8 * (10 : ℚ) ^ ((k : ℤ) - 4) := by
  decide +kernel

/-- The map's points, in map order. -/
def grid : List (ℚ × ℚ) := Ms ×ˢ RCs

theorem grid_length : grid.length = 841 := by decide +kernel

/-- Every ρ_c is above the cosmic mean 0.315 (rule E1: the broken phase exists in the background). -/
theorem grid_above_bg : ∀ x ∈ grid, 315 / 1000 < x.2 ∧ 0 < x.1 := by decide +kernel

/-- range² in kpc², exact. -/
def rangeSqQ (m rc : ℚ) : ℚ := (14837 / 100) ^ 2 * (300 / rc) * (1000 * m) ^ 2 / (2 * (1 - 315 / 1000 / rc))

/-- Rule E2: unflagged ("isolated") when range² ≤ 392.5². -/
def isoQ (x : ℚ × ℚ) : Bool := decide (rangeSqQ x.1 x.2 ≤ (785 / 2) ^ 2)

theorem flagged_count : (grid.filter (fun x => !isoQ x)).length = 157 := by decide +kernel

theorem iso_sq : ∀ x ∈ grid, isoQ x = true → rangeSqQ x.1 x.2 < 391 ^ 2 := by decide +kernel

theorem flag_sq : ∀ x ∈ grid, isoQ x = false → 394 ^ 2 < rangeSqQ x.1 x.2 := by decide +kernel

/-- The solver's range, kpc: 1/(μ √(2(1 − 0.315/ρ_c))). -/
noncomputable def rangeKpc (m rc : ℝ) : ℝ :=
  1 / ((1 / 148.37) * Real.sqrt (rc / 300) * (1e-3 / m) * Real.sqrt (2 * (1 - 0.315 / rc)))

theorem rangeKpc_pos {m rc : ℝ} (hm : 0 < m) (hrc : 0.315 < rc) : 0 < rangeKpc m rc := by
  unfold rangeKpc
  have h1 : 0 < Real.sqrt (rc / 300) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < 2 * (1 - 0.315 / rc) := by
    have : 0.315 / rc < 1 := by rw [div_lt_one (by linarith)]; exact hrc
    linarith
  have h3 : 0 < Real.sqrt (2 * (1 - 0.315 / rc)) := Real.sqrt_pos.2 h2
  positivity

theorem rangeKpc_sq {m rc : ℚ} (hm : 0 < m) (hrc : 315 / 1000 < rc) :
    rangeKpc m rc ^ 2 = (rangeSqQ m rc : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrc' : (0.315 : ℝ) < rc := by
    have : ((315 / 1000 : ℚ) : ℝ) < rc := by exact_mod_cast hrc
    norm_num at this ⊢; linarith
  have hrc0 : (0 : ℝ) < rc := by linarith
  have hs : 0 < 2 * (1 - 0.315 / (rc : ℝ)) := by
    have : 0.315 / (rc : ℝ) < 1 := by rw [div_lt_one hrc0]; exact hrc'
    linarith
  unfold rangeKpc rangeSqQ
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
  push_cast
  have e : (1 : ℝ) - 0.315 / rc = (rc - 0.315) / rc := by field_simp
  have hne : (rc : ℝ) - 0.315 ≠ 0 := by linarith
  have h2 : (-315 + (rc : ℝ) * 1000) ≠ 0 := by linarith
  rw [e]
  field_simp
  ring_nf
  field_simp
  ring

theorem range_lt {m rc : ℚ} {R : ℝ} (hm : 0 < m) (hrc : 315 / 1000 < rc) (hR : 0 < R)
    (h : (rangeSqQ m rc : ℝ) < R ^ 2) : rangeKpc m rc < R := by
  rw [← rangeKpc_sq hm hrc] at h
  exact lt_of_pow_lt_pow_left₀ 2 hR.le h

theorem range_gt {m rc : ℚ} {R : ℝ} (hm : 0 < m) (hrc : 315 / 1000 < rc) (hR : 0 ≤ R)
    (h : R ^ 2 < (rangeSqQ m rc : ℝ)) : R < rangeKpc m rc := by
  rw [← rangeKpc_sq hm hrc] at h
  have hp : 0 < rangeKpc m rc := rangeKpc_pos (by exact_mod_cast hm) (by
    have : ((315 / 1000 : ℚ) : ℝ) < rc := by exact_mod_cast hrc
    norm_num at this ⊢; linarith)
  exact lt_of_pow_lt_pow_left₀ 2 hp.le h

/-- **Every unflagged map point has range below 391 kpc.** -/
theorem isolated_range : ∀ x ∈ grid, isoQ x = true → rangeKpc x.1 x.2 < 391 := by
  intro x hx hi
  obtain ⟨hrc, hm⟩ := grid_above_bg x hx
  exact range_lt hm hrc (by norm_num) (by exact_mod_cast iso_sq x hx hi)

/-- **Every flagged map point has range above 394 kpc** (> 392.5, half the M31 distance). -/
theorem flagged_range : ∀ x ∈ grid, isoQ x = false → 394 < rangeKpc x.1 x.2 := by
  intro x hx hf
  obtain ⟨hrc, hm⟩ := grid_above_bg x hx
  exact range_gt hm hrc (by norm_num) (by exact_mod_cast flag_sq x hx hf)

end JVGPhysicsProver.Theories.MapGrid
