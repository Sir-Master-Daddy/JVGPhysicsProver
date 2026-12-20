import JVGPhysicsProver.Theories.ProfileLimit

/-!
# Solar System tests the map does not encode: PPN β and planetary equivalence-principle limits (Dec 2, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

An outside review asked whether lunar laser ranging is really the binding Solar System test, or
whether PPN β (Mercury's perihelion) or planetary equivalence-principle tests are stronger.

**PPN β.** With A(φ) = 1 + φ²/2M² and the field held at φ∞ = ψ φ₀ near the Sun, the Sun perturbs
it by φ = φ∞(1 + u), u = −2 Q⊙ (GM⊙/rc²)/m². A planet of charge Q_p feels
a ∝ −Q_p β²ψ²m² (1 + u)∇u: the leading term is the map's 2β²ψ²Q⊙Q_p GM/r², and the (1 + u) factor
adds an outward (GM)²/r³ force, which in PPN form is
    β_PPN − 1 = 2 β² ψ² Q⊙² Q_p / m²    (> 0)
(Damour & Esposito-Farèse's β₀α₀²/2 with α₀² = 2β²ψ², β₀ = 2/m², and the screening charges).
The derivation is in `solvers/ppn_beta.py`; here it is a stated input formula (`kBeta`), with
Q_Mercury ≤ 1 replaced by 1, which can only make the test stricter.
Measurement: β − 1 = (−2.7 ± 3.9) × 10⁻⁵ (Park et al. 2017, MESSENGER), under the map's one-sided
95% profile rule. `perihelion_passes`: any prediction 0 ≤ x ≤ 4.2 × 10⁻⁵ passes.

**Planetary equivalence principle.** A planet's anomalous pull toward the Sun is 2β²ψ²Q⊙Q_p; only
differences between bodies are observable. As an over-strict check the strictest single-body
bound, |Δ| < 10⁻¹⁰ (Earth; Overduin, Mitcham & Warecki 2014, Table 4), is applied to the whole
2β²ψ²Q⊙ (Q_p = 1).

`MapPoints/SolarSystem.lean` proves, for every map point, that every allowed b ≥ 0 passes both.
-/

namespace JVGPhysicsProver.Theories.SolarSystemTests
open JVGPhysicsProver JVGPhysicsProver.Theories.ProfileLimit
noncomputable section

/-- [GRAY] Mercury perihelion, β_PPN − 1 = (−2.7 ± 3.9) × 10⁻⁵ (Park et al. 2017, AJ 153, 121). -/
def betaPPN : ℝ × ℝ := (-2.7e-5, 3.9e-5)
/-- [GRAY] Strictest single-body equivalence-principle bound, Earth (Overduin+2014, Table 4). -/
def deltaEarth : ℝ := 1e-10

/-- β_PPN − 1 per unit b at a map point, with mass parameter m = M/M_Pl and Q_Mercury set to 1. -/
def kBeta (P : Point) (m : ℝ) : ℝ := 2 * P.psi ^ 2 * P.Qs ^ 2 / m ^ 2
/-- A planet's anomalous Sun-pull per unit b, with Q_p set to 1. -/
def kPlanet (P : Point) : ℝ := 2 * P.psi ^ 2 * P.Qs

/-- Any non-negative prediction up to 4.2 × 10⁻⁵ passes the perihelion test at 95% (one-sided). -/
theorem perihelion_passes {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : k * b ≤ 4.2e-5) :
    dchi2 (one k betaPPN) b ≤ T95.value := by
  have hx0 : 0 ≤ k * b := mul_nonneg hk.le hb
  simp only [dchi2, qmin, q, qa, qc, one, betaPPN, T95, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  split_ifs with hc
  · exfalso
    have : k * (-2.7e-5 : ℝ) / (3.9e-5 : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  · have e : k ^ 2 / (3.9e-5 : ℝ) ^ 2 * b ^ 2 - 2 * (k * (-2.7e-5) / (3.9e-5) ^ 2) * b - 0
        = ((k * b) ^ 2 + 5.4e-5 * (k * b)) / (3.9e-5 : ℝ) ^ 2 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith

/-- One map point passes both tests for every allowed b ≥ 0, given its proved upper limit U. -/
theorem passes_of_upper {P : Point} {m U b : ℝ} (hb : 0 ≤ b) (hbU : b < U)
    (hk : 0 < kBeta P m) (hkU : kBeta P m * U ≤ 4.2e-5)
    (hp : 0 < kPlanet P) (hpU : kPlanet P * U ≤ deltaEarth) :
    dchi2 (one (kBeta P m) betaPPN) b ≤ T95.value ∧ kPlanet P * b < deltaEarth := by
  refine ⟨perihelion_passes hk hb ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hbU hk]
  · nlinarith [mul_lt_mul_of_pos_left hbU hp]

end
end JVGPhysicsProver.Theories.SolarSystemTests
