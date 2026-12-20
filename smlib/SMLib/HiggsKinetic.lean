import Physlib.Relativity.PauliMatrices.Basic
import Physlib.Relativity.LorentzGroup.Basic
import SMLib.GaugeKinetic
import SMLib.Higgs
import Mathlib.Tactic

namespace SMLib

open Matrix Complex
open PauliMatrix
open minkowskiMatrix

/-! ### The Higgs doublet and its covariant derivative

The Higgs doublet is a two-component complex field. Its covariant
derivative couples it to the SU(2) gauge field `W` (coupling `g`) and the
U(1) gauge field `B` (coupling `g'`), with hypercharge `Y = 1`:
`D_μ H = ∂_μ H - i g W^a_μ (σ^a/2) H - i g' B_μ (1/2) H`.
-/

/-- The SU(2) generators `σ^a / 2`, from the Pauli matrices. -/
noncomputable def su2Generator (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • σ (Sum.inr a)

/-- A Higgs doublet configuration: the field and its spacetime derivative. -/
structure HiggsDoubletConfig where
  H : Fin 2 → ℂ
  dH : STIdx → (Fin 2 → ℂ)

/-- The zero doublet configuration. -/
def HiggsDoubletConfig.zero : HiggsDoubletConfig where
  H := 0
  dH := fun _ => 0

/-- The Higgs vacuum expectation value: `H = (0, v/√2)`. -/
noncomputable def vevHiggs (v : ℝ) : Fin 2 → ℂ := ![0, (v / Real.sqrt 2 : ℂ)]

/-- The doublet configuration at the vacuum expectation value (constant,
    so the derivative vanishes). -/
noncomputable def vevConfig (v : ℝ) : HiggsDoubletConfig where
  H := vevHiggs v
  dH := fun _ => 0

/-- The covariant derivative of the Higgs doublet. -/
noncomputable def higgsCovDeriv (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (cfg : HiggsDoubletConfig) (μ : STIdx) : Fin 2 → ℂ :=
  cfg.dH μ - Complex.I • ((g : ℂ) • (∑ a, (W a μ : ℂ) • (su2Generator a *ᵥ cfg.H))
    + (g' * B μ : ℂ) • ((1/2 : ℂ) • cfg.H))

/-- The Higgs kinetic term `(D_μ H)† (D^μ H)`, with the Minkowski metric. -/
noncomputable def higgsKineticTerm (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (cfg : HiggsDoubletConfig) : ℂ :=
  ∑ μ, (minkowskiMatrix μ μ : ℂ)
    * ∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B cfg μ i)
      * (higgsCovDeriv g g' W B cfg μ i)

/-! ### Lorentz transformations of the Higgs sector

The Higgs field `H` is a Lorentz scalar, so it is unchanged; the
derivative `dH` and the gauge fields `W`, `B` transform as covectors:
each spacetime component is mixed by `Λ`. -/

/-- The Lorentz transform of a Higgs doublet configuration: `H` is
    unchanged (a scalar) and `dH` transforms as a covector. -/
noncomputable def higgsDoubletLorentz (Λ : Matrix STIdx STIdx ℝ)
    (cfg : HiggsDoubletConfig) : HiggsDoubletConfig where
  H := cfg.H
  dH μ := ∑ ν, (Λ μ ν : ℂ) • cfg.dH ν

/-- The Lorentz transform of the SU(2) gauge field coupled to the Higgs
    doublet: each component transforms as a covector. -/
noncomputable def higgsWLorentz (Λ : Matrix STIdx STIdx ℝ)
    (W : Fin 3 → STIdx → ℝ) : Fin 3 → STIdx → ℝ :=
  fun a μ => ∑ ν, Λ μ ν * W a ν

/-- The Lorentz transform of the U(1) gauge field coupled to the Higgs
    doublet: each component transforms as a covector. -/
noncomputable def higgsBLorentz (Λ : Matrix STIdx STIdx ℝ)
    (B : STIdx → ℝ) : STIdx → ℝ :=
  fun μ => ∑ ν, Λ μ ν * B ν

/-- The covariant derivative of the zero configuration vanishes. -/
theorem higgsCovDeriv_zero (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (μ : STIdx) :
    higgsCovDeriv g g' W B HiggsDoubletConfig.zero μ = 0 := by
  unfold higgsCovDeriv HiggsDoubletConfig.zero
  simp

/-- The kinetic term of the zero configuration vanishes. -/
theorem higgsKineticTerm_zero (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ) :
    higgsKineticTerm g g' W B HiggsDoubletConfig.zero = 0 := by
  simp [higgsKineticTerm, higgsCovDeriv_zero]

/-! ### The generators at the vacuum expectation value -/

theorem su2Generator_vev_0 (v : ℝ) :
    su2Generator 0 *ᵥ vevHiggs v = ![((v : ℂ) / (2 * Real.sqrt 2)), 0] := by
  simp [su2Generator, vevHiggs, pauliMatrix]
  ext i; fin_cases i <;> simp <;> ring

theorem su2Generator_vev_1 (v : ℝ) :
    su2Generator 1 *ᵥ vevHiggs v
      = ![-Complex.I * (v : ℂ) / (2 * Real.sqrt 2), 0] := by
  simp [su2Generator, vevHiggs, pauliMatrix]
  ext i; fin_cases i <;> simp <;> ring

theorem su2Generator_vev_2 (v : ℝ) :
    su2Generator 2 *ᵥ vevHiggs v = ![0, -((v : ℂ) / (2 * Real.sqrt 2))] := by
  simp [su2Generator, vevHiggs, pauliMatrix]
  ext i; fin_cases i <;> simp <;> ring

/-! ### The covariant derivative at the vacuum expectation value -/

/-- The covariant derivative at the vev, in components. The first
    component is the charged combination `W¹ - i W²`; the second is the
    neutral combination `-g W³ + g' B`. -/
theorem higgsCovDeriv_vev (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (v : ℝ) (μ : STIdx) :
    higgsCovDeriv g g' W B (vevConfig v) μ
      = ![-Complex.I * (g : ℂ) * ((W 0 μ : ℂ) - Complex.I * (W 1 μ : ℂ))
            * ((v : ℂ) / (2 * Real.sqrt 2)),
          -Complex.I * (-(g : ℂ) * (W 2 μ : ℂ) + (g' : ℂ) * (B μ : ℂ))
            * ((v : ℂ) / (2 * Real.sqrt 2))] := by
  have hB : (g' * B μ : ℂ) • ((1/2 : ℂ) • vevHiggs v)
      = ![0, (g' * B μ : ℂ) * ((v : ℂ) / (2 * Real.sqrt 2))] := by
    ext i
    fin_cases i <;>
      simp only [Pi.smul_apply, vevHiggs, Fin.mk_zero, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  have hGauge : (g : ℂ) • (∑ a, (W a μ : ℂ) • (su2Generator a *ᵥ vevHiggs v))
      + (g' * B μ : ℂ) • ((1/2 : ℂ) • vevHiggs v)
      = ![(g : ℂ) * ((W 0 μ : ℂ) - Complex.I * (W 1 μ : ℂ))
            * ((v : ℂ) / (2 * Real.sqrt 2)),
          (-(g : ℂ) * (W 2 μ : ℂ) + (g' : ℂ) * (B μ : ℂ))
            * ((v : ℂ) / (2 * Real.sqrt 2))] := by
    rw [Fin.sum_univ_three, su2Generator_vev_0, su2Generator_vev_1,
      su2Generator_vev_2, hB]
    ext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, Fin.mk_zero, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  unfold higgsCovDeriv vevConfig
  simp only [Pi.zero_apply, sub_zero]
  rw [hGauge]
  ext i
  fin_cases i <;>
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- The norm `|D_μ H|²` at the vev: the charged fields `W¹, W²` and the
    neutral combination `g W³ - g' B` acquire mass terms. -/
theorem higgsCovDeriv_norm_vev (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (v : ℝ) (μ : STIdx) :
    ∑ i, starRingEnd ℂ (higgsCovDeriv g g' W B (vevConfig v) μ i)
        * (higgsCovDeriv g g' W B (vevConfig v) μ i)
      = ((v : ℂ)^2 / 8) * ((g : ℂ)^2 * ((W 0 μ : ℂ)^2 + (W 1 μ : ℂ)^2)
        + ((g : ℂ) * (W 2 μ : ℂ) - (g' : ℂ) * (B μ : ℂ))^2) := by
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have hsqrt : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = (((Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, h]; norm_num
  rw [higgsCovDeriv_vev]
  simp only [Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_inv₀, map_div₀, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, Complex.I_sq, hI4]
  ring_nf
  rw [Complex.I_sq, hI4]
  simp only [inv_pow, hsqrt]
  ring

/-- The Higgs kinetic term at the vev, as a quadratic form in the gauge
    fields with the Minkowski metric. -/
theorem higgsKineticTerm_vev (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ)
    (v : ℝ) :
    higgsKineticTerm g g' W B (vevConfig v)
      = ((v : ℂ)^2 / 8) * ∑ μ, (minkowskiMatrix μ μ : ℂ)
        * ((g : ℂ)^2 * ((W 0 μ : ℂ)^2 + (W 1 μ : ℂ)^2)
          + ((g : ℂ) * (W 2 μ : ℂ) - (g' : ℂ) * (B μ : ℂ))^2) := by
  unfold higgsKineticTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [higgsCovDeriv_norm_vev]
  ring

/-! ### Gauge-boson masses -/

/-- The `W` boson mass squared, `m_W² = g²v²/4`. -/
noncomputable def wBosonMassSq (g v : ℝ) : ℝ := g^2 * v^2 / 4

/-- The `Z` boson mass squared, `m_Z² = (g² + g'²)v²/4`. -/
noncomputable def zBosonMassSq (g g' v : ℝ) : ℝ := (g^2 + g'^2) * v^2 / 4

/-- The charged part of the kinetic term at the vev is the `W` mass term:
    `(m_W²/2) Σ_μ η^μμ ((W¹_μ)² + (W²_μ)²)`. -/
theorem wBosonMassTerm (g g' : ℝ) (W : Fin 3 → STIdx → ℝ) (B : STIdx → ℝ) (v : ℝ) :
    ((v : ℂ)^2 / 8) * ∑ μ, (minkowskiMatrix μ μ : ℂ)
        * ((g : ℂ)^2 * ((W 0 μ : ℂ)^2 + (W 1 μ : ℂ)^2))
      = ((wBosonMassSq g v : ℝ) : ℂ) / 2
        * ∑ μ, (minkowskiMatrix μ μ : ℂ)
          * ((W 0 μ : ℂ)^2 + (W 1 μ : ℂ)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  simp [wBosonMassSq]
  ring

/-- The neutral mass matrix for `(W³, B)`, in units of `v²/4`. -/
noncomputable def neutralMassMatrix (g g' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g^2, -g * g'; -g * g', g'^2]

/-- The `Z` direction `(g, -g')` is an eigenvector of the neutral mass
    matrix with eigenvalue `g² + g'²`. -/
theorem neutralMassMatrix_zEigenvector (g g' : ℝ) :
    neutralMassMatrix g g' *ᵥ ![g, -g']
      = (g^2 + g'^2) • ![g, -g'] := by
  ext i
  fin_cases i <;>
    simp [neutralMassMatrix, Matrix.mulVec, Fin.sum_univ_two] <;>
    ring

/-- The photon direction `(g', g)` is an eigenvector of the neutral mass
    matrix with eigenvalue `0`: the photon stays massless. -/
theorem neutralMassMatrix_photonEigenvector (g g' : ℝ) :
    neutralMassMatrix g g' *ᵥ ![g', g] = (0 : ℝ) • ![g', g] := by
  ext i
  fin_cases i <;>
    simp [neutralMassMatrix, Matrix.mulVec, Fin.sum_univ_two] <;>
    ring

/-- The `Z` mass squared is the eigenvalue of the neutral mass matrix in
    the `Z` direction, times `v²/4`. -/
theorem zBosonMassSq_eq (g g' v : ℝ) :
    zBosonMassSq g g' v = (g^2 + g'^2) * v^2 / 4 := rfl

/-- The photon is massless: the neutral mass matrix annihilates the
    photon direction. -/
theorem photonMassSq_eq_zero (g g' : ℝ) :
    neutralMassMatrix g g' *ᵥ ![g', g] = 0 := by
  rw [neutralMassMatrix_photonEigenvector]
  simp

/-! ### Axiom audit -/

#print axioms higgsCovDeriv_zero
#print axioms higgsKineticTerm_zero
#print axioms su2Generator_vev_0
#print axioms su2Generator_vev_1
#print axioms su2Generator_vev_2
#print axioms higgsCovDeriv_vev
#print axioms higgsCovDeriv_norm_vev
#print axioms higgsKineticTerm_vev
#print axioms wBosonMassTerm
#print axioms neutralMassMatrix_zEigenvector
#print axioms neutralMassMatrix_photonEigenvector
#print axioms zBosonMassSq_eq
#print axioms photonMassSq_eq_zero

end SMLib
