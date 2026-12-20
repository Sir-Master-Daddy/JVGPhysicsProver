import JVGPhysicsProver.Theories.TraceCoupling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import JVGPhysicsProver.Core.Lemmas

/-!
# Where the factor 2β² comes from (Nov 30, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The paper writes the unscreened fifth force as 2β² times Newtonian gravity, with
β = M_Pl φ₀/M² (`Lemmas.twoBodyRatio`, the target of the solver check F → 2). Here that
factor is derived from the model, in the linear regime around the vacuum value φ₀:

1. Test bodies. The force per unit mass is −∇ ln A(φ); A'(φ) = φ/M² (`A_deriv`), so near φ₀
   a test body couples with strength α = φ₀/M² (to first order in φ₀²/M², since A ≈ 1).
2. Sources. ∂V_eff/∂φ = (ρ/M² − μ²)φ + λφ³ (`Veff_deriv`); the part linear in ρ at φ₀ is
   ρ·α (`source_coeff`). The body that sources the field and the body that feels it couple
   with the same α, which is why the force goes as α².
3. Field of a point mass. δφ(r) = −α M_s e^{−mr}/(4πr) solves δφ'' + (2/r)δφ' = m²δφ for
   r > 0 (`yukawa_solves`), and for m = 0 the flux 4πr²δφ' equals α M_s at every r
   (`gauss_law`), which fixes the normalization.
4. Force law. The acceleration α δφ' divided by Newton's G M_s/r², with G = 1/(8π M_Pl²),
   is exactly 2β²(1 + mr)e^{−mr} (`yukawa_ratio`): 2β² inside the Compton wavelength
   (`unscreened_ratio`), equal to the paper's `twoBodyRatio β 1 1 1` (`matches_paper`).

Not covered: the linearization itself (δφ small), and screening, which the solver handles.
-/

namespace JVGPhysicsProver.Theories.ForceLaw
open Real JVGPhysicsProver.Models.ScreenedScalar JVGPhysicsProver.Theories.TraceCoupling
noncomputable section

/-! ## 1–2. Couplings of test bodies and sources -/

theorem A_deriv (M φ : ℝ) (hM : M ≠ 0) : HasDerivAt (A M) (φ / M ^ 2) φ := by
  have h := ((hasDerivAt_pow 2 φ).div_const (2 * M ^ 2)).const_add 1
  unfold A
  convert h using 1
  field_simp; ring

theorem Veff_deriv (ρ μ M lam φ : ℝ) :
    HasDerivAt (fun x => Veff ρ μ M lam x) ((ρ / M ^ 2 - μ ^ 2) * φ + lam * φ ^ 3) φ := by
  have h := ((hasDerivAt_pow 2 φ).const_mul ((1/2) * (ρ / M ^ 2 - μ ^ 2))).add
    ((hasDerivAt_pow 4 φ).const_mul ((1/4) * lam))
  unfold Veff
  convert h using 1
  push_cast; ring

/-- Coupling strength α = φ₀/M². -/
def alpha (φ₀ M : ℝ) : ℝ := φ₀ / M ^ 2

/-- At φ₀ the density enters ∂V_eff/∂φ as ρ·α: the source couples with the same α. -/
theorem source_coeff (ρ μ M lam φ₀ : ℝ) :
    (ρ / M ^ 2 - μ ^ 2) * φ₀ + lam * φ₀ ^ 3 = ((-μ ^ 2) * φ₀ + lam * φ₀ ^ 3) + ρ * alpha φ₀ M := by
  unfold alpha; ring

/-! ## 3. The field of a point mass -/

/-- δφ(r) = −α M_s e^{−mr}/(4πr). -/
def yuk (α Ms m r : ℝ) : ℝ := -(α * Ms) * exp (-m * r) / (4 * π * r)

/-- δφ'(r) = α M_s e^{−mr}(1 + mr)/(4πr²). -/
def dyuk (α Ms m r : ℝ) : ℝ := α * Ms * exp (-m * r) * (1 + m * r) / (4 * π * r ^ 2)

/-- δφ''(r) = −α M_s e^{−mr}(m²r² + 2mr + 2)/(4πr³). -/
def d2yuk (α Ms m r : ℝ) : ℝ :=
  -(α * Ms) * exp (-m * r) * (m ^ 2 * r ^ 2 + 2 * m * r + 2) / (4 * π * r ^ 3)

theorem hasDerivAt_expm (m r : ℝ) :
    HasDerivAt (fun x => exp (-m * x)) (exp (-m * r) * (-m)) r := by
  have := ((hasDerivAt_id r).const_mul (-m)).exp
  simpa using this

theorem yuk_deriv (α Ms m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (yuk α Ms m) (dyuk α Ms m r) r := by
  have hden : HasDerivAt (fun x => 4 * π * x) (4 * π) r := by
    simpa using (hasDerivAt_id r).const_mul (4 * π)
  have h := ((hasDerivAt_expm m r).const_mul (-(α * Ms))).div hden
    (by positivity : (4 * π * r) ≠ 0)
  have hfun : yuk α Ms m = fun x => -(α * Ms) * exp (-m * x) / (4 * π * x) := rfl
  rw [hfun]
  convert h using 1
  unfold dyuk; field_simp; ring

theorem dyuk_deriv (α Ms m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (dyuk α Ms m) (d2yuk α Ms m r) r := by
  have hnum : HasDerivAt (fun x => α * Ms * exp (-m * x) * (1 + m * x))
      (α * Ms * (exp (-m * r) * (-m)) * (1 + m * r) + α * Ms * exp (-m * r) * m) r := by
    have h1 := (hasDerivAt_expm m r).const_mul (α * Ms)
    have h2 : HasDerivAt (fun x => 1 + m * x) m r := by
      simpa using ((hasDerivAt_id r).const_mul m).const_add 1
    convert h1.mul h2 using 1
  have hden : HasDerivAt (fun x => 4 * π * x ^ 2) (4 * π * (2 * r)) r := by
    have := (hasDerivAt_pow 2 r).const_mul (4 * π)
    simpa using this
  have h := hnum.div hden (by positivity : (4 * π * r ^ 2) ≠ 0)
  have hfun : dyuk α Ms m = fun x => α * Ms * exp (-m * x) * (1 + m * x) / (4 * π * x ^ 2) := rfl
  rw [hfun]
  convert h using 1
  unfold d2yuk; field_simp; ring

/-- δφ solves the linearized radial equation δφ'' + (2/r)δφ' = m²δφ away from the source. -/
theorem yukawa_solves (α Ms m r : ℝ) (hr : r ≠ 0) :
    d2yuk α Ms m r + 2 / r * dyuk α Ms m r = m ^ 2 * yuk α Ms m r := by
  unfold d2yuk dyuk yuk; field_simp; ring

/-- Gauss's law (m = 0): the flux 4πr²δφ' equals the source charge α M_s at every r > 0. -/
theorem gauss_law (α Ms r : ℝ) (hr : r ≠ 0) : 4 * π * r ^ 2 * dyuk α Ms 0 r = α * Ms := by
  unfold dyuk; field_simp; simp

/-! ## 4. The force law -/

/-- Newton's acceleration with G = 1/(8π M_Pl²). -/
def newton (MPl Ms r : ℝ) : ℝ := Ms / (8 * π * MPl ^ 2 * r ^ 2)

/-- β = M_Pl φ₀/M², as in the paper. -/
def beta (MPl φ₀ M : ℝ) : ℝ := MPl * φ₀ / M ^ 2

/-- Scalar acceleration α δφ' over Newton: 2β²(1 + mr)e^{−mr}. -/
theorem yukawa_ratio (MPl φ₀ M Ms m r : ℝ) (hP : MPl ≠ 0) (hM : M ≠ 0) (hS : Ms ≠ 0)
    (hr : r ≠ 0) :
    alpha φ₀ M * dyuk (alpha φ₀ M) Ms m r / newton MPl Ms r =
      2 * beta MPl φ₀ M ^ 2 * (1 + m * r) * exp (-m * r) := by
  unfold alpha dyuk newton beta; field_simp; ring

/-- Inside the Compton wavelength (m → 0): exactly 2β². -/
theorem unscreened_ratio (MPl φ₀ M Ms r : ℝ) (hP : MPl ≠ 0) (hM : M ≠ 0) (hS : Ms ≠ 0)
    (hr : r ≠ 0) :
    alpha φ₀ M * dyuk (alpha φ₀ M) Ms 0 r / newton MPl Ms r = 2 * beta MPl φ₀ M ^ 2 := by
  rw [yukawa_ratio MPl φ₀ M Ms 0 r hP hM hS hr]; simp

/-- The same number the paper uses for two unscreened bodies (Q₁ = Q₂ = 1, ψ = 1). -/
theorem matches_paper (MPl φ₀ M Ms r : ℝ) (hP : MPl ≠ 0) (hM : M ≠ 0) (hS : Ms ≠ 0)
    (hr : r ≠ 0) :
    alpha φ₀ M * dyuk (alpha φ₀ M) Ms 0 r / newton MPl Ms r =
      Core.Lemmas.twoBodyRatio (beta MPl φ₀ M) 1 1 1 := by
  rw [unscreened_ratio MPl φ₀ M Ms r hP hM hS hr]; unfold Core.Lemmas.twoBodyRatio; ring

/-- The Yukawa factor (1 + mr)e^{−mr} lies in (0, 1] for mr ≥ 0: range only weakens the force. -/
theorem yukawa_factor_le_one (x : ℝ) (hx : 0 ≤ x) : 0 < (1 + x) * exp (-x) ∧ (1 + x) * exp (-x) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  have h := add_one_le_exp x
  rw [← le_div_iff₀ (exp_pos _), exp_neg, div_inv_eq_mul, one_mul]
  linarith

end
end JVGPhysicsProver.Theories.ForceLaw
