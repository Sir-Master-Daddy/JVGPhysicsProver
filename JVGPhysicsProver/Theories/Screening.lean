import JVGPhysicsProver.Core.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The screening charge of a uniform sphere, and the sign of the LLR signal (Nov 30, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Inside a dense body the field is small and obeys ψ'' + (2/u)ψ' = κ²ψ (u = r/R), with
κ² = ρR²/M² the screening parameter (κ² = 6Φ M_Pl²/M² in the paper). Outside, within the
Compton wavelength, ψ = ψ_bg − C/u. An unscreened body would carry the charge
C_u = ψ_bg κ²/3; the screening charge is screenCharge = C/C_u.

* ψ = A sinh(κu)/u solves the interior equation (`interior_solves`).
* Matching ψ and ψ' at the surface gives screenCharge = 3(κ cosh κ − sinh κ)/(κ³ cosh κ)
  = (3/κ²)(1 − tanh κ/κ) (`charge_from_matching`), the formula `stellar_screening.py`
  uses as its analytic check.
* 0 < Q < 1 for every κ > 0 (`Q_pos`, `Q_lt_one`): screening never removes the charge
  entirely, and never adds to it.
* Q strictly decreases with κ (`Q_strictAnti`): a body with a deeper surface potential
  hides more of its charge.
* Hence for uniform spheres with κ_⊕ > κ_☾ the LLR signal 2β²ψ²Q_⊙(Q_⊕ − Q_☾) is strictly
  negative for every nonzero β and ψ (`llr_sign_uniform`): the sign in the paper's
  equation (llr) is a theorem, not a solver output.

Not covered: non-uniform density (the paper's polytropic Sun and the solver's Earth and Moon
models), and the linearization inside the body.
-/

namespace JVGPhysicsProver.Theories.Screening
open Real
noncomputable section

/-! ## Three positivity lemmas, each by monotonicity from zero -/

private theorem mono_pos {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hpos : ∀ y, 0 < y → 0 < f' y) (x : ℝ) (hx : 0 < x) : 0 < f x := by
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (fun y => (hf y).continuousAt) |> continuous_iff_continuousAt.mpr |>.continuousOn
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]; exact hpos y hy
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rwa [h0] at this

/-- x cosh x − sinh x > 0 for x > 0. -/
theorem m_pos (x : ℝ) (hx : 0 < x) : 0 < x * cosh x - sinh x := by
  refine mono_pos (f := fun y => y * cosh y - sinh y) (f' := fun y => y * sinh y) ?_ (by simp)
    (fun y hy => mul_pos hy (sinh_pos_iff.mpr hy)) x hx
  intro y
  exact (((hasDerivAt_id' (x := y)).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).congr_deriv
    (by ring)

/-- x³ cosh x − 3x cosh x + 3 sinh x > 0 for x > 0 (this is Q < 1). -/
theorem p_pos (x : ℝ) (hx : 0 < x) : 0 < x ^ 3 * cosh x - 3 * x * cosh x + 3 * sinh x := by
  refine mono_pos (f := fun y => y ^ 3 * cosh y - 3 * y * cosh y + 3 * sinh y)
    (f' := fun y => y * (3 * (y * cosh y - sinh y) + y ^ 2 * sinh y)) ?_ (by simp)
    (fun y hy => mul_pos hy (by
      have := m_pos y hy; have := sinh_pos_iff.mpr hy; positivity)) x hx
  intro y
  exact ((((hasDerivAt_pow 3 y).mul (hasDerivAt_cosh y)).sub
    (((hasDerivAt_id' (x := y)).const_mul 3).mul (hasDerivAt_cosh y))).add
    ((hasDerivAt_sinh y).const_mul 3)).congr_deriv (by push_cast; ring)

/-- 3x cosh² x − 3 sinh x cosh x − x sinh² x > 0 for x > 0 (this is Q' < 0). -/
theorem k_pos (x : ℝ) (hx : 0 < x) :
    0 < 3 * x * cosh x ^ 2 - 3 * sinh x * cosh x - x * sinh x ^ 2 := by
  refine mono_pos (f := fun y => 3 * y * cosh y ^ 2 - 3 * sinh y * cosh y - y * sinh y ^ 2)
    (f' := fun y => 4 * sinh y * (y * cosh y - sinh y)) ?_ (by simp)
    (fun y hy => by have := m_pos y hy; have := sinh_pos_iff.mpr hy; positivity) x hx
  intro y
  have hc2 := (hasDerivAt_cosh y).pow 2
  have hs2 := (hasDerivAt_sinh y).pow 2
  have hcs : cosh y ^ 2 = sinh y ^ 2 + 1 := cosh_sq y
  exact ((((hasDerivAt_id' (x := y)).const_mul 3).mul hc2).sub
    (((hasDerivAt_sinh y).const_mul 3).mul (hasDerivAt_cosh y))).sub
    ((hasDerivAt_id' (x := y)).mul hs2) |>.congr_deriv (by
      simp only [Pi.pow_apply]; push_cast; ring)

/-! ## The charge -/

/-- Q(κ) = 3(κ cosh κ − sinh κ)/(κ³ cosh κ). -/
def screenCharge (κ : ℝ) : ℝ := 3 * (κ * cosh κ - sinh κ) / (κ ^ 3 * cosh κ)

theorem Q_eq_tanh (κ : ℝ) (hκ : κ ≠ 0) : screenCharge κ = 3 / κ ^ 2 * (1 - tanh κ / κ) := by
  have hc := (cosh_pos κ).ne'
  unfold screenCharge; rw [tanh_eq_sinh_div_cosh]; field_simp

theorem Q_pos (κ : ℝ) (hκ : 0 < κ) : 0 < screenCharge κ := by
  have hm := m_pos κ hκ; have hc := cosh_pos κ; unfold screenCharge
  exact div_pos (by linarith) (mul_pos (pow_pos hκ 3) hc)

theorem Q_lt_one (κ : ℝ) (hκ : 0 < κ) : screenCharge κ < 1 := by
  have hp := p_pos κ hκ
  have hD : 0 < κ ^ 3 * cosh κ := by have := cosh_pos κ; positivity
  unfold screenCharge; rw [div_lt_one hD]; linarith

/-- The derivative of Q. -/
theorem Q_deriv (κ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt screenCharge (-3 * (3 * κ * cosh κ ^ 2 - 3 * sinh κ * cosh κ - κ * sinh κ ^ 2) /
      (κ ^ 4 * cosh κ ^ 2)) κ := by
  have hc := (cosh_pos κ).ne'
  have hN := (((hasDerivAt_id' (x := κ)).mul (hasDerivAt_cosh κ)).sub
    (hasDerivAt_sinh κ)).const_mul 3
  have hD := (hasDerivAt_pow 3 κ).mul (hasDerivAt_cosh κ)
  have h := hN.div hD (mul_ne_zero (pow_ne_zero 3 hκ) hc)
  have hcs : cosh κ ^ 2 = sinh κ ^ 2 + 1 := cosh_sq κ
  exact h.congr_deriv (by
    simp only [Pi.mul_apply, Pi.sub_apply]; push_cast; field_simp; ring)

theorem Q_strictAnti : StrictAntiOn screenCharge (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro y hy; exact (Q_deriv y (ne_of_gt hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(Q_deriv y (ne_of_gt hy)).deriv]
    have hk := k_pos y hy
    have : 0 < y ^ 4 * cosh y ^ 2 := mul_pos (pow_pos hy 4) (pow_pos (cosh_pos y) 2)
    apply div_neg_of_neg_of_pos _ this
    linarith

/-! ## Where Q comes from: interior solution and matching -/

/-- ψ(u) = A sinh(κu)/u. -/
def psiIn (A κ u : ℝ) : ℝ := A * sinh (κ * u) / u
def dpsiIn (A κ u : ℝ) : ℝ := A * (κ * u * cosh (κ * u) - sinh (κ * u)) / u ^ 2
def d2psiIn (A κ u : ℝ) : ℝ :=
  A * ((κ ^ 2 * u ^ 2 + 2) * sinh (κ * u) - 2 * κ * u * cosh (κ * u)) / u ^ 3

theorem hasDerivAt_sinh_mul (κ u : ℝ) :
    HasDerivAt (fun x => sinh (κ * x)) (cosh (κ * u) * κ) u := by
  exact ((hasDerivAt_id' (x := u)).const_mul κ).sinh.congr_deriv (by ring)

theorem hasDerivAt_cosh_mul (κ u : ℝ) :
    HasDerivAt (fun x => cosh (κ * x)) (sinh (κ * u) * κ) u := by
  exact ((hasDerivAt_id' (x := u)).const_mul κ).cosh.congr_deriv (by ring)

theorem psiIn_deriv (A κ u : ℝ) (hu : u ≠ 0) : HasDerivAt (psiIn A κ) (dpsiIn A κ u) u := by
  have h := ((hasDerivAt_sinh_mul κ u).const_mul A).div (hasDerivAt_id' (x := u)) hu
  exact h.congr_deriv (by unfold dpsiIn; field_simp)

theorem dpsiIn_deriv (A κ u : ℝ) (hu : u ≠ 0) : HasDerivAt (dpsiIn A κ) (d2psiIn A κ u) u := by
  have hnum : HasDerivAt (fun x => A * (κ * x * cosh (κ * x) - sinh (κ * x)))
      (A * (κ * cosh (κ * u) + κ * u * (sinh (κ * u) * κ) - cosh (κ * u) * κ)) u := by
    have h1 := ((hasDerivAt_id' (x := u)).const_mul κ).mul (hasDerivAt_cosh_mul κ u)
    exact ((h1.sub (hasDerivAt_sinh_mul κ u)).const_mul A).congr_deriv (by ring)
  have h := hnum.div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)
  exact h.congr_deriv (by unfold d2psiIn; push_cast; field_simp; ring)

/-- The interior field equation ψ'' + (2/u)ψ' = κ²ψ holds for u ≠ 0. -/
theorem interior_solves (A κ u : ℝ) (hu : u ≠ 0) :
    d2psiIn A κ u + 2 / u * dpsiIn A κ u = κ ^ 2 * psiIn A κ u := by
  unfold d2psiIn dpsiIn psiIn; field_simp; ring

/-- Matching at the surface u = 1 to the exterior ψ_bg − C/u (value ψ_bg − C, slope C) gives
    C / C_u = Q(κ), with C_u = ψ_bg κ²/3 the unscreened charge. -/
theorem charge_from_matching (A κ ψbg C : ℝ) (hA : A ≠ 0) (hκ : 0 < κ)
    (hval : psiIn A κ 1 = ψbg - C) (hslope : dpsiIn A κ 1 = C) :
    C / (ψbg * κ ^ 2 / 3) = screenCharge κ := by
  unfold psiIn at hval; unfold dpsiIn at hslope
  simp only [mul_one, div_one, one_pow] at hval hslope
  have hψ : ψbg = A * κ * cosh κ := by linarith
  have hc := (cosh_pos κ).ne'
  rw [hψ, ← hslope]; unfold screenCharge
  field_simp

/-! ## The sign of the LLR signal -/

/-- For uniform spheres with κ_⊕ > κ_☾ > 0, the Earth–Moon signal is strictly negative. -/
theorem llr_sign_uniform (β ψ Qs κE κM : ℝ) (hβ : β ≠ 0) (hψ : ψ ≠ 0) (hQs : 0 < Qs)
    (hM : 0 < κM) (hEM : κM < κE) :
    2 * β ^ 2 * ψ ^ 2 * Qs * (screenCharge κE - screenCharge κM) < 0 := by
  have hlt : screenCharge κE < screenCharge κM := Q_strictAnti (Set.mem_Ioi.mpr hM)
    (Set.mem_Ioi.mpr (hM.trans hEM)) hEM
  have hpos : 0 < 2 * β ^ 2 * ψ ^ 2 * Qs := by positivity
  nlinarith

end
end JVGPhysicsProver.Theories.Screening
