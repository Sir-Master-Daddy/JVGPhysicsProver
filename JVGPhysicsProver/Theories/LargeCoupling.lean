import Mathlib

/-!
# Large coupling: why every prediction is exactly linear in β², and what a large β could break (Dec 3, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

An outside review asked whether the map's treatment holds at the low-M edge, where β reaches about 10².

**Linearity is exact.** With φ = φ₀ψ and λφ₀² = μ² (φ₀ the vacuum value), the radial equation
φ'' + (2/r)φ' = (ρ/M² − μ²)φ + λφ³ becomes ψ'' + (2/r)ψ' = (ρ/M² − μ²)ψ + μ²ψ³, which has no λ
(`radial_lambda_free`, stated pointwise on the values of ψ, ψ', ψ''). At fixed (M, ρ_c), β = M_Pl φ₀/M²
changes only through λ, so ψ(r) and every screening charge are independent of β, and the force
φφ'/M² is β²(M/M_Pl)² ψψ' (`force_linear_in_beta_sq`).

**What a large β could break.** The metric matter feels, A − 1 = φ²/2M² ≤ β²(M/M_Pl)²/2 when ψ² ≤ 1
(`conformal_le`), and the field's vacuum energy relative to ρ_c = μ²M², which is φ₀²/4M², half of that
(`vacuum_ratio`). `MapPoints/ConformalNN.lean` bounds β²(M/M_Pl)²/2 at every map point.
-/

namespace JVGPhysicsProver.Theories.LargeCoupling
noncomputable section

/-- Residual of the radial equation for φ, at one radius: φ'' + (2/r)φ' − (ρ/M² − μ²)φ − λφ³. -/
def resPhi (rhoM2 mu lam r phi dphi d2phi : ℝ) : ℝ :=
  d2phi + 2 / r * dphi - ((rhoM2 - mu ^ 2) * phi + lam * phi ^ 3)

/-- Residual of the rescaled equation for ψ = φ/φ₀, which contains no λ. -/
def resPsi (rhoM2 mu r psi dpsi d2psi : ℝ) : ℝ :=
  d2psi + 2 / r * dpsi - ((rhoM2 - mu ^ 2) * psi + mu ^ 2 * psi ^ 3)

/-- With λφ₀² = μ², the φ residual is φ₀ times the λ-free ψ residual. -/
theorem radial_lambda_free (rhoM2 mu lam r phi0 psi dpsi d2psi : ℝ) (h : lam * phi0 ^ 2 = mu ^ 2) :
    resPhi rhoM2 mu lam r (phi0 * psi) (phi0 * dpsi) (phi0 * d2psi) = phi0 * resPsi rhoM2 mu r psi dpsi d2psi := by
  unfold resPhi resPsi
  linear_combination (-(phi0 * psi ^ 3)) * h

/-- So φ = φ₀ψ solves the field equation exactly when ψ solves the λ-free one (φ₀ ≠ 0). -/
theorem solves_iff (rhoM2 mu lam r phi0 psi dpsi d2psi : ℝ) (h : lam * phi0 ^ 2 = mu ^ 2) (h0 : phi0 ≠ 0) :
    resPhi rhoM2 mu lam r (phi0 * psi) (phi0 * dpsi) (phi0 * d2psi) = 0 ↔ resPsi rhoM2 mu r psi dpsi d2psi = 0 := by
  rw [radial_lambda_free rhoM2 mu lam r phi0 psi dpsi d2psi h, mul_eq_zero]
  simp [h0]

/-- The scalar force φφ'/M² with φ₀ = βM²/M_Pl is exactly β² times a β-free factor. -/
theorem force_linear_in_beta_sq (beta M Mpl psi dpsi : ℝ) (hM : M ≠ 0) (hP : Mpl ≠ 0) :
    (beta * M ^ 2 / Mpl * psi) * (beta * M ^ 2 / Mpl * dpsi) / M ^ 2 = beta ^ 2 * (M / Mpl) ^ 2 * (psi * dpsi) := by
  field_simp

/-- The conformal factor: A − 1 = φ²/2M² ≤ β²(M/M_Pl)²/2 wherever ψ² ≤ 1. -/
theorem conformal_le (beta M Mpl psi : ℝ) (hM : M ≠ 0) (hP : Mpl ≠ 0) (hpsi : psi ^ 2 ≤ 1) :
    (beta * M ^ 2 / Mpl * psi) ^ 2 / (2 * M ^ 2) ≤ beta ^ 2 * (M / Mpl) ^ 2 / 2 := by
  have e : (beta * M ^ 2 / Mpl * psi) ^ 2 / (2 * M ^ 2) = beta ^ 2 * (M / Mpl) ^ 2 / 2 * psi ^ 2 := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (by positivity) hpsi

/-- The field's vacuum energy μ⁴/4λ relative to ρ_c = μ²M² is φ₀²/4M² = β²(M/M_Pl)²/4. -/
theorem vacuum_ratio (mu lam phi0 M : ℝ) (hmu : mu ≠ 0) (hM : M ≠ 0) (hl : lam ≠ 0)
    (h : lam * phi0 ^ 2 = mu ^ 2) :
    mu ^ 4 / (4 * lam) / (mu ^ 2 * M ^ 2) = phi0 ^ 2 / (4 * M ^ 2) := by
  have hp : phi0 ^ 2 = mu ^ 2 / lam := by field_simp; linarith
  rw [hp]
  field_simp

end
end JVGPhysicsProver.Theories.LargeCoupling
