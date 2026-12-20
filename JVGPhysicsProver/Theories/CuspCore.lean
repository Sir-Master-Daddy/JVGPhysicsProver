import JVGPhysicsProver.Theories.DwarfWindow

/-!
# Cusp–core: the scalar neither creates cores nor fakes them (Nov 23, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Two routes were checked.

1. **Real cores.** The force switches on after z_SSB and only grows, so the
   effective G felt by dark matter and gas rises with time. For a slowly
   changing G the angular momentum L of a circular orbit is conserved and
   L² = G M r, so every orbit shrinks by G_old/G_new and the enclosed density
   rises by (G_new/G_old)³: switching the force on CONTRACTS halos
   (`switch_on_contracts`, `switch_on_densifies`). It deepens cusps.

2. **Apparent cores** (the chameleon mechanism of Lombriser & Peñarrubia
   2015, PRD 91, 084022). Gas rotation measures G(1 + β²F(r)) M(r), so if F
   rises through a partly screened dwarf centre, a Newtonian observer infers a
   flatter profile than the true one. solvers/cusp_core.py computes the true
   and apparent inner slope at 0.5 kpc for isolated 1e9/1e10/1e11 M☉ NFW halos
   at M = 5, 4, 3, 2 × 10⁻⁴ M_Pl, at the benchmark β and at couplings that
   raise gravity at 2 kpc by 10%, 30% and even 100% (39 cases, β up to 153).
   The flattening never exceeds 0.2, and no apparent slope is flatter than
   −0.955; observed dwarf cores have mean slope −0.32 ± 0.24 (Oh et al. 2015,
   AJ 149, 180, LITTLE THINGS). Every case stays steeper than that mean minus
   2σ (−0.80). Stellar kinematics (dSph cores) are untouched: stars are
   screened and see Newtonian gravity.

Why it fails: inside a dwarf F varies slowly (`Puzzles.dwarf_force_nearly_uniform`);
where F does vary steeply (partly screened centres) β²F is small there, so
the flattening is bounded by the logarithmic change of 1 + β²F, never the ~1
needed to turn a −1.3 cusp into a core.
-/

namespace JVGPhysicsProver.Theories.CuspCore
open JVGPhysicsProver
noncomputable section

/-! ## 1. Switching the force on contracts orbits -/

/-- Circular-orbit radius at fixed angular momentum: L² = G M r. -/
def orbitRadius (L G M : ℝ) : ℝ := L ^ 2 / (G * M)

/-- If G rises (G₁ ≤ G₂), every orbit at fixed L shrinks. -/
theorem switch_on_contracts (L G₁ G₂ M : ℝ) (hG : 0 < G₁) (hG12 : G₁ ≤ G₂) (hM : 0 < M) :
    orbitRadius L G₂ M ≤ orbitRadius L G₁ M := by
  unfold orbitRadius
  apply div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
  exact mul_le_mul_of_nonneg_right hG12 hM.le

/-- The mean density inside an orbit, M / r³, rises by (G₂/G₁)³ ≥ 1. -/
theorem switch_on_densifies (L G₁ G₂ M : ℝ) (hL : L ≠ 0) (hG : 0 < G₁) (hG12 : G₁ ≤ G₂) (hM : 0 < M) :
    M / orbitRadius L G₂ M ^ 3 = (G₂ / G₁) ^ 3 * (M / orbitRadius L G₁ M ^ 3) ∧ 1 ≤ (G₂ / G₁) ^ 3 := by
  have hG2 : 0 < G₂ := lt_of_lt_of_le hG hG12
  constructor
  · unfold orbitRadius; field_simp
  · have : 1 ≤ G₂ / G₁ := by rw [le_div_iff₀ hG]; linarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) this 3]

/-! ## 2. No apparent core either -/

/-- [COMPUTED] (true, apparent) inner slope d ln ρ / d ln r at 0.5 kpc,
    solvers/cusp_core.py, in its print order (39 cases). -/
def slopeRows : List (ℝ × ℝ) := [
  (-1.573, -1.561), (-1.573, -1.569), (-1.573, -1.562), (-1.573, -1.549),
  (-1.283, -1.267), (-1.283, -1.274), (-1.283, -1.26), (-1.283, -1.231),
  (-1.133, -1.13), (-1.133, -1.117), (-1.133, -1.092), (-1.133, -1.035),
  (-1.573, -1.567), (-1.573, -1.557), (-1.573, -1.537), (-1.283, -1.27),
  (-1.283, -1.249), (-1.283, -1.206), (-1.133, -1.113), (-1.133, -1.079),
  (-1.133, -1.0), (-1.573, -1.562), (-1.573, -1.545), (-1.573, -1.511),
  (-1.283, -1.263), (-1.283, -1.232), (-1.283, -1.162), (-1.133, -1.109),
  (-1.133, -1.066), (-1.133, -0.956), (-1.573, -1.553), (-1.573, -1.52),
  (-1.573, -1.449), (-1.283, -1.255), (-1.283, -1.207), (-1.283, -1.088),
  (-1.133, -1.112), (-1.133, -1.073), (-1.133, -0.955)]

/-- [GRAY] Observed mean inner slope of dwarf cores and its scatter. -/
def core_slope_mean : Input := ⟨-0.32, .gray, "Oh et al. 2015, AJ 149, 180 (LITTLE THINGS, 26 dwarfs)"⟩
def core_slope_sigma : Input := ⟨0.24, .gray, "Oh et al. 2015, AJ 149, 180"⟩

/-- In every case the apparent slope is steeper than −0.95, and steeper than
    the observed core mean minus 2σ. -/
theorem no_apparent_core :
    slopeRows.Forall (fun p => p.2 < -0.95 ∧ p.2 < core_slope_mean.value - 2 * core_slope_sigma.value) := by
  simp only [slopeRows, core_slope_mean, core_slope_sigma, List.forall_cons, List.Forall]
  norm_num

/-- The flattening apparent − true never reaches 0.2 (a core needs ≈ 1). -/
theorem flattening_small : slopeRows.Forall (fun p => p.2 - p.1 < 0.2) := by
  simp only [slopeRows, List.forall_cons, List.Forall]
  norm_num

/-- At the paper's benchmark (first, fifth and ninth rows: β = 0.464) the flattening is below 0.02. -/
theorem benchmark_flattening :
    (-1.561:ℝ) - (-1.573) < 0.02 ∧ (-1.267:ℝ) - (-1.283) < 0.02 ∧ (-1.13:ℝ) - (-1.133) < 0.02 := by
  norm_num

end
end JVGPhysicsProver.Theories.CuspCore
