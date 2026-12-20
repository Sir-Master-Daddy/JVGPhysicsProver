import JVGPhysicsProver.Core.Lemmas

/-!
# JVGPhysicsProver.Models.ScreenedScalar — symmetron-type density-triggered scalar

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

V(φ) = −½μ²φ² + ¼λφ⁴, A(φ) = 1 + φ²/2M², threshold ρ_c = μ²M²,
coupling β ≡ M_Pl φ₀ / M².

CONVENTION (fixed here so it cannot drift): for an UNSCREENED tracer the
fifth-force/Newton ratio is β² · F(r), where F(r) is the solver output at
β = 1 (halo_profile_check.py). A tracer of screening charge Q feels
β² · F(r) · Q. In a fully unscreened region F → 2ψ², so the vacuum two-body
value is 2β².
-/

namespace JVGPhysicsProver.Models.ScreenedScalar
noncomputable section

/-- Threshold from mass and coupling scale. -/
def rhoC (μ M : ℝ) : ℝ := μ ^ 2 * M ^ 2

/-- Mass from threshold: μ = √ρ_c / M recovers ρ_c = μ²M². -/
theorem rhoC_of_mu (ρc M : ℝ) (hρ : 0 ≤ ρc) (hM : 0 < M) :
    rhoC (Real.sqrt ρc / M) M = ρc := by
  unfold rhoC
  rw [div_pow, Real.sq_sqrt hρ]; field_simp

/-- Vacuum value from the coupling definition: φ₀ = β M² / M_Pl. -/
def phi0 (β M MPl : ℝ) : ℝ := β * M ^ 2 / MPl

/-- Field energy scale μ²φ₀² = β² ρ_c (M/M_Pl)² (general identity). -/
theorem field_energy (β μ M MPl : ℝ) (hP : MPl ≠ 0) :
    μ ^ 2 * phi0 β M MPl ^ 2 = β ^ 2 * rhoC μ M * (M / MPl) ^ 2 := by
  unfold phi0 rhoC; field_simp

/-- Excess for a tracer of charge Q at a radius with profile factor F. -/
def tracerExcess (β F Q : ℝ) : ℝ := β ^ 2 * F * Q

/-- Gas (Q = 1) minus stars (Q = Qs): the observable differential. -/
def gasStarDiff (β F Qs : ℝ) : ℝ := tracerExcess β F 1 - tracerExcess β F Qs

theorem gasStarDiff_eq (β F Qs : ℝ) : gasStarDiff β F Qs = β ^ 2 * F * (1 - Qs) := by
  unfold gasStarDiff tracerExcess; ring

/-- Bound on β from a measured cap on the gas–star differential. -/
theorem beta_from_gas_star_cap {β F Qs B : ℝ} (hβ : 0 ≤ β) (hFQ : 0 < F * (1 - Qs))
    (h : gasStarDiff β F Qs ≤ B) : β ≤ Real.sqrt (B / (F * (1 - Qs))) := by
  rw [gasStarDiff_eq] at h
  have h' : β ^ 2 * (F * (1 - Qs)) ≤ B := by
    have e : β ^ 2 * (F * (1 - Qs)) = β ^ 2 * F * (1 - Qs) := by ring
    rw [e]; exact h
  exact JVGPhysicsProver.Core.Lemmas.coupling_bound hβ hFQ h'

/-! ## Effective potential in matter (paper Eq. 1)

V_eff(φ) = ½(ρ/M² − μ²)φ² + ¼λφ⁴. With ρ_c = μ²M² and s ≡ 1 − ρ/ρ_c, the
φ² coefficient is −½μ²s, and the broken-phase minimum is v² = μ²s/λ. -/

/-- Effective potential, written with the paper's own variables. -/
def Veff (ρ μ M lam φ : ℝ) : ℝ := (1/2) * (ρ / M ^ 2 - μ ^ 2) * φ ^ 2 + (1/4) * lam * φ ^ 4

/-- The φ² coefficient vanishes exactly at ρ = μ²M²: ρ_c has no factor of 2. -/
theorem quadratic_coeff_zero_iff (ρ μ M : ℝ) (hM : M ≠ 0) :
    ρ / M ^ 2 - μ ^ 2 = 0 ↔ ρ = rhoC μ M := by
  unfold rhoC
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; field_simp; ring

/-- PERFECT-SQUARE (VEV-SHIFT) THEOREM: with v² = μ²(1 − ρ/ρ_c)/λ,
    V_eff(φ) − V_eff(v) = (λ/4)(φ² − v²)². Hence for λ > 0, ρ < ρ_c the
    global minima are exactly φ = ±v (paper: φ₀ = ±(μ/√λ)[1 − ρ/ρ_c]^½). -/
theorem Veff_perfect_square (ρ μ M lam φ v : ℝ) (hM : M ≠ 0) (hμ : μ ≠ 0) (hl : lam ≠ 0)
    (hv : v ^ 2 = μ ^ 2 * (1 - ρ / rhoC μ M) / lam) :
    Veff ρ μ M lam φ - Veff ρ μ M lam v = (lam / 4) * (φ ^ 2 - v ^ 2) ^ 2 := by
  unfold Veff rhoC at *
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hc : ρ / M ^ 2 - μ ^ 2 = -(lam * v ^ 2) := by
    rw [hv]; field_simp; ring
  have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
  have hφ4 : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
  rw [hc, hv4, hφ4]; ring

/-- Consequence: for λ > 0 the minimum value is attained at φ = ±v and
    nowhere is V_eff lower. -/
theorem Veff_min (ρ μ M lam φ v : ℝ) (hM : M ≠ 0) (hμ : μ ≠ 0) (hl : 0 < lam)
    (hv : v ^ 2 = μ ^ 2 * (1 - ρ / rhoC μ M) / lam) :
    Veff ρ μ M lam v ≤ Veff ρ μ M lam φ := by
  have h := Veff_perfect_square ρ μ M lam φ v hM hμ hl.ne' hv
  have : 0 ≤ (lam / 4) * (φ ^ 2 - v ^ 2) ^ 2 := by positivity
  linarith

/-- Screened region (ρ > ρ_c, λ > 0): φ = 0 is the unique minimum. -/
theorem Veff_screened_min (ρ μ M lam φ : ℝ) (hM : M ≠ 0) (hl : 0 < lam)
    (hρ : rhoC μ M < ρ) : Veff ρ μ M lam 0 ≤ Veff ρ μ M lam φ := by
  unfold Veff rhoC at *
  have hM2 : 0 < M ^ 2 := by positivity
  have hc : 0 < ρ / M ^ 2 - μ ^ 2 := by
    rw [sub_pos, lt_div_iff₀ hM2]; linarith
  have : 0 ≤ (1/2) * (ρ / M ^ 2 - μ ^ 2) * φ ^ 2 + (1/4) * lam * φ ^ 4 := by positivity
  simpa using this

/-- Vacuum minimum depth at ρ = 0: V(φ₀) = −μ⁴/(4λ). With φ₀ = βM²/M_Pl and
    μ² = λφ₀², this is |V_min| = β²μ²M⁴/(4M_Pl²) (paper §V). -/
theorem Vmin_formula (β μ M MPl lam : ℝ) (hP : MPl ≠ 0)
    (hφ : μ ^ 2 = lam * phi0 β M MPl ^ 2) :
    Veff 0 μ M lam (phi0 β M MPl) = -(β ^ 2 * μ ^ 2 * M ^ 4 / (4 * MPl ^ 2)) := by
  unfold Veff phi0 at *
  have h4 : (β * M ^ 2 / MPl) ^ 4 = ((β * M ^ 2 / MPl) ^ 2) ^ 2 := by ring
  rw [h4]
  have : lam * ((β * M ^ 2 / MPl) ^ 2) ^ 2 = μ ^ 2 * (β * M ^ 2 / MPl) ^ 2 := by
    rw [hφ]; ring
  rw [show (1:ℝ)/4 * lam * ((β * M ^ 2 / MPl) ^ 2) ^ 2
      = (1/4) * (lam * ((β * M ^ 2 / MPl) ^ 2) ^ 2) by ring, this]
  field_simp; ring

/-- …and using ρ_c = μ²M²: |V_min| = β² ρ_c (M/M_Pl)² / 4, the form the
    `LegacyPort.Vmin_abs` number instantiates. -/
theorem Vmin_via_rhoC (β μ M MPl : ℝ) (hP : MPl ≠ 0) :
    β ^ 2 * μ ^ 2 * M ^ 4 / (4 * MPl ^ 2) = β ^ 2 * rhoC μ M * (M / MPl) ^ 2 / 4 := by
  unfold rhoC; field_simp

/-! ## Post-SSB evolution (paper §IV)

After symmetry breaking at a_SSB the background density ρ ∝ a⁻³ gives
1 − ρ/ρ_c = 1 − (a_SSB/a)³ ≡ s(a). The vev, coupling and mass follow. -/

/-- Switch-on factor s(a) = 1 − (a_SSB/a)³. -/
def ssbFactor (aSSB a : ℝ) : ℝ := 1 - (aSSB / a) ^ 3

/-- ρ/ρ_c = (a_SSB/a)³ when ρ ∝ a⁻³ and ρ(a_SSB) = ρ_c. -/
theorem ssbFactor_of_scaling (ρc aSSB a : ℝ) (ha : a ≠ 0) (hρc : ρc ≠ 0) :
    1 - (ρc * (aSSB / a) ^ 3) / ρc = ssbFactor aSSB a := by
  unfold ssbFactor; field_simp

/-- s(a) ∈ [0,1) for a ≥ a_SSB > 0: the coupling only grows from zero. -/
theorem ssbFactor_range (aSSB a : ℝ) (h0 : 0 < aSSB) (ha : aSSB ≤ a) :
    0 ≤ ssbFactor aSSB a ∧ ssbFactor aSSB a < 1 := by
  unfold ssbFactor
  have ha0 : 0 < a := lt_of_lt_of_le h0 ha
  have hr0 : 0 < aSSB / a := div_pos h0 ha0
  have hr1 : aSSB / a ≤ 1 := (div_le_one ha0).mpr ha
  constructor
  · have : (aSSB / a) ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1
    linarith
  · have : 0 < (aSSB / a) ^ 3 := by positivity
    linarith

/-- β(a) = β·√s(a) follows from φ₀(a) = (μ/√λ)√s(a) and β ∝ φ₀:
    β(a)² = β² s(a). (Stated on squares to avoid branch choices.) -/
theorem beta_a_sq (β μ lam s : ℝ) (hμ : μ ≠ 0) (hl : 0 < lam) (hs : 0 ≤ s) :
    let φ0 := μ / Real.sqrt lam
    let φa := μ / Real.sqrt lam * Real.sqrt s
    (β * (φa / φ0)) ^ 2 = β ^ 2 * s := by
  intro φ0 φa
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have hφ0 : φ0 ≠ 0 := div_ne_zero hμ hsl.ne'
  have : φa / φ0 = Real.sqrt s := by
    simp only [φa, φ0]; field_simp
  rw [this, mul_pow, Real.sq_sqrt hs]

/-- Scalar mass in the broken phase: m² = V''(v) = 2μ²s. So m(a) = √2 μ √s(a). -/
theorem mass_a_sq (μ lam s v : ℝ) (hl : lam ≠ 0) (hv : v ^ 2 = μ ^ 2 * s / lam) :
    -μ ^ 2 * s + 3 * lam * v ^ 2 = 2 * μ ^ 2 * s := by
  rw [hv]; field_simp; ring

end
end JVGPhysicsProver.Models.ScreenedScalar
