import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Photon helicity: what can change it (Nov 28, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Five exact statements behind the plain-language explanation of photon helicity. Lean
proves that each conclusion follows from its stated model; it does not prove that
nature follows the model. Units: ħ is kept explicit; c is kept explicit in §4.

1. Mirror: helicity is spin along the direction of travel, h = S·p̂. Reversing p with S
   unchanged flips the sign of h (`mirror_flips_helicity`).
2. Half-wave plate: flipping h = +1 to h = −1 with total angular momentum conserved hands
   the plate exactly 2ħ (`plate_receives_two_hbar`), as measured by Beth (1936).
3. Rotation is not flipping: an equal mix of the two circular states, each delayed by its
   own phase, is linear polarization rotated by half the phase difference, and the amount of
   each handedness is unchanged (`delay_is_rotation`, `delay_keeps_amounts`).
4. Plasma: ω² = ω_p² + c²k² makes light slower than c (`plasma_group_speed_lt_c`) and obey
   E² = (pc)² + (mc²)² with mc² = ħω_p (`plasma_effective_mass`). Photon–axion mixing is
   resonant exactly where ω_p = m_a (`axion_resonance_iff`), at one density
   (`resonant_density_unique`), since ω_p² is proportional to the electron density.
5. Electromagnetism is trace-free in four dimensions: the trace of the Maxwell stress tensor
   is (1 − n/4) F_{ab}F^{ab} in n dimensions (`maxwell_trace`), hence zero for n = 4
   (`maxwell_traceless_4d`). A scalar that couples to matter through the trace of the stress
   tensor, as a conformally coupled symmetron does, therefore has no tree-level coupling to
   free light.
-/

namespace JVGPhysicsProver.Theories.PhotonHelicity
open Complex Finset
noncomputable section

/-! ## 1. Reflection flips helicity -/

/-- Dot product in three dimensions. -/
def dot (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

/-- Helicity: spin projected on the unit direction of travel. -/
def helicity (S p : Fin 3 → ℝ) : ℝ := dot S p / Real.sqrt (dot p p)

theorem mirror_flips_helicity (S p : Fin 3 → ℝ) : helicity S (-p) = -helicity S p := by
  unfold helicity dot
  simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  ring

/-! ## 2. A half-wave plate absorbs 2ħ per photon -/

/-- Photon angular momentum along the beam is h ħ with h = ±1. If the photon goes from
    h = +1 to h = −1 and photon plus plate conserve angular momentum, the plate gains 2ħ. -/
theorem plate_receives_two_hbar (ħ L₀ L₁ : ℝ) (h : 1 * ħ + L₀ = (-1) * ħ + L₁) :
    L₁ - L₀ = 2 * ħ := by linarith

/-- The same in general: any change of helicity from h₀ to h₁ is paid for by the partner. -/
theorem partner_takes_difference (ħ h₀ h₁ L₀ L₁ : ℝ) (h : h₀ * ħ + L₀ = h₁ * ħ + L₁) :
    L₁ - L₀ = (h₀ - h₁) * ħ := by linarith

/-! ## 3. A helicity-dependent delay rotates, it does not flip -/

/-- x and y components of (e^{iα} e_R + e^{iβ} e_L)/√2 with e_R = (1, −i)/√2, e_L = (1, i)/√2. -/
def ex (α β : ℝ) : ℂ := (exp (α * I) + exp (β * I)) / 2
def ey (α β : ℝ) : ℂ := (-I * exp (α * I) + I * exp (β * I)) / 2

theorem delay_is_rotation (α β : ℝ) :
    ex α β = exp (((α + β) / 2 : ℝ) * I) * Real.cos ((α - β) / 2) ∧
    ey α β = exp (((α + β) / 2 : ℝ) * I) * Real.sin ((α - β) / 2) := by
  have hx : (exp (α * I) : ℂ) = exp (((α + β) / 2 : ℝ) * I) * exp (((α - β) / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hy : (exp (β * I) : ℂ) = exp (((α + β) / 2 : ℝ) * I) * exp (-(((α - β) / 2 : ℝ)) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : ((Real.cos ((α - β) / 2) : ℝ) : ℂ) =
      (exp (((α - β) / 2 : ℝ) * I) + exp (-(((α - β) / 2 : ℝ)) * I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hs : ((Real.sin ((α - β) / 2) : ℝ) : ℂ) =
      (exp (-(((α - β) / 2 : ℝ)) * I) - exp (((α - β) / 2 : ℝ) * I)) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  constructor
  · unfold ex; rw [hc, hx, hy]; ring
  · unfold ey; rw [hs, hx, hy]; ring_nf

/-- Each circular amplitude keeps its size under the delay: |e^{iθ}| = 1. -/
theorem delay_keeps_amounts (θ : ℝ) : ‖exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-! ## 4. Light in a plasma -/

/-- Plasma dispersion ω² = ω_p² + c²k²: the group speed c²k/ω is below c when ω_p > 0. -/
theorem plasma_group_speed_lt_c (ω ωp c k : ℝ) (hω : 0 < ω) (hc : 0 < c) (hp : 0 < ωp)
    (hd : ω ^ 2 = ωp ^ 2 + c ^ 2 * k ^ 2) : |c ^ 2 * k / ω| < c := by
  apply abs_lt_of_sq_lt_sq _ hc.le
  rw [div_pow, div_lt_iff₀ (by positivity), hd]
  nlinarith [mul_pos (pow_pos hc 2) (pow_pos hp 2)]

/-- With E = ħω and p = ħk the plasma relation is that of a particle of rest energy ħω_p. -/
theorem plasma_effective_mass (ħ ω ωp c k : ℝ) (hd : ω ^ 2 = ωp ^ 2 + c ^ 2 * k ^ 2) :
    (ħ * ω) ^ 2 = (ħ * k * c) ^ 2 + (ħ * ωp) ^ 2 := by
  rw [mul_pow, hd]; ring

/-- Photon–axion mixing: the phase mismatch (m_a² − ω_p²)/(2ω) vanishes iff ω_p = m_a. -/
def mismatch (ma ωp ω : ℝ) : ℝ := (ma ^ 2 - ωp ^ 2) / (2 * ω)

theorem axion_resonance_iff (ma ωp ω : ℝ) (hω : 0 < ω) (ha : 0 ≤ ma) (hp : 0 ≤ ωp) :
    mismatch ma ωp ω = 0 ↔ ωp = ma := by
  unfold mismatch
  rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]
  constructor
  · intro h; nlinarith [sq_nonneg (ma - ωp), sq_nonneg (ma + ωp)]
  · intro h; rw [h]

/-- ω_p² = K n_e with K = e²/(ε₀ m_e) > 0: exactly one electron density is resonant. -/
theorem resonant_density_unique (K ma n : ℝ) (hK : 0 < K) (ha : 0 ≤ ma) (hn : 0 ≤ n) :
    Real.sqrt (K * n) = ma ↔ n = ma ^ 2 / K := by
  constructor
  · intro h
    have := Real.sq_sqrt (by positivity : 0 ≤ K * n)
    rw [h] at this; field_simp; linarith
  · intro h
    rw [h, mul_div_cancel₀ _ hK.ne', Real.sqrt_sq ha]

/-- Denser plasma, larger plasma frequency. -/
theorem plasma_freq_mono (K n₁ n₂ : ℝ) (hK : 0 < K) (h : n₁ ≤ n₂) :
    Real.sqrt (K * n₁) ≤ Real.sqrt (K * n₂) :=
  Real.sqrt_le_sqrt (by nlinarith)

/-! ## 5. The Maxwell stress tensor is trace-free in four dimensions -/

/-- F_{ab}F^{ab} for a diagonal metric g (entries ±1). -/
def invariant {n : ℕ} (g : Fin n → ℝ) (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, g a * g b * F a b ^ 2

/-- T^{μν} = F^{μα}F^{ν}{}_{α} − ¼ g^{μν} F_{ab}F^{ab}. -/
def maxwellT {n : ℕ} (g : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  (∑ α, F μ α * F ν α * g α) - (1 / 4) * (if μ = ν then g μ else 0) * invariant g F

/-- The trace T^μ_μ = Σ_μ g_μ T^{μμ}. -/
def maxwellTrace {n : ℕ} (g : Fin n → ℝ) (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ μ, g μ * maxwellT g F μ μ

theorem maxwell_trace {n : ℕ} (g : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (hg : ∀ i, g i ^ 2 = 1) :
    maxwellTrace g F = (1 - (n : ℝ) / 4) * invariant g F := by
  unfold maxwellTrace maxwellT
  simp only [ite_true]
  have h1 : ∀ μ : Fin n, g μ * ((∑ α, F μ α * F μ α * g α) - (1 / 4) * g μ * invariant g F) =
      (∑ α, g μ * g α * F μ α ^ 2) - (1 / 4) * invariant g F := by
    intro μ
    rw [mul_sub, Finset.mul_sum]
    have := hg μ
    congr 1
    · exact Finset.sum_congr rfl (fun α _ => by ring)
    · rw [show g μ * (1 / 4 * g μ * invariant g F) = (1 / 4) * g μ ^ 2 * invariant g F by ring, this]
      ring
  rw [Finset.sum_congr rfl (fun μ _ => h1 μ), Finset.sum_sub_distrib]
  simp [invariant, Finset.card_univ]
  ring

theorem maxwell_traceless_4d (g : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) (hg : ∀ i, g i ^ 2 = 1) :
    maxwellTrace g F = 0 := by
  rw [maxwell_trace g F hg]; norm_num

/-- Minkowski signature (−,+,+,+) satisfies the hypothesis, so the result applies to it. -/
theorem minkowski_signs : ∀ i : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) i ^ 2 = 1 := by
  intro i; fin_cases i <;> norm_num

/-- The case the paper cites: Minkowski signature, every field strength F. No hypotheses. -/
theorem maxwell_traceless_minkowski (F : Fin 4 → Fin 4 → ℝ) :
    maxwellTrace (![-1, 1, 1, 1] : Fin 4 → ℝ) F = 0 :=
  maxwell_traceless_4d _ F minkowski_signs

/-- In any other dimension the trace is not identically zero (here n = 3, one component). -/
theorem maxwell_trace_3d_nonzero : maxwellTrace (fun _ : Fin 3 => (1 : ℝ))
    (fun a b => if a = 0 ∧ b = 1 then 1 else 0) ≠ 0 := by
  rw [maxwell_trace _ _ (fun _ => by norm_num)]
  simp [invariant, Fin.sum_univ_three]
  norm_num

end
end JVGPhysicsProver.Theories.PhotonHelicity
