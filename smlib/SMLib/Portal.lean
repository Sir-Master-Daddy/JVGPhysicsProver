/-
  The U(1)_{B-L} neutrino portal and the CEvNS cross-section shift.

  The `U(1)_{B-L}` vector mediator couples coherently to nuclei (charge
  `A = N + Z`) and to neutrinos. The fractional shift in the coherent elastic
  neutrino-nucleus scattering rate is (paper §6)

    δσ / σ_SM ≈ 2√2 · g_B² · (N + Z) / (G_F · (m_B² + q²) · Q_W),

  with `Q_W = N − (1 − 4 sin²θ_W) Z` the Standard Model weak charge and
  `q ≈ 50 MeV` for stopped-pion sources. Only the algebra of this formula is
  formalized here: its factored form, its `g_B²` scaling, positivity, and the
  benchmark evaluations (Cs 3.81%, I 3.83%). The likelihood scan over
  published limits is data analysis, not algebra, and is not claimed.

  The B−L anomaly sums show that gauged B−L needs one right-handed neutrino
  per generation: without it the cubic and gravitational B−L anomalies are
  `−1` per generation, not zero.
-/

import SMLib.Gauge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace SMLib

/-- `B − L` charge of each left-handed Weyl field (right-handed fields counted
    as their conjugates). -/
def blCharge : Fermion → ℚ
  | .quarkDoublet => 1 / 3
  | .upSinglet => -1 / 3
  | .downSinglet => -1 / 3
  | .leptonDoublet => -1
  | .electronSinglet => 1

/-- The `B − L` charge of a nucleus is its nucleon number `A = N + Z`
    (each nucleon carries `B − L = 1`). -/
def nuclearBLCharge (N Z : ℕ) : ℚ := N + Z

theorem nuclearBLCharge_eq (N Z : ℕ) : nuclearBLCharge N Z = N + Z := rfl

/-- Standard Model weak charge of a nucleus: `Q_W = N − (1 − 4 sin²θ_W) Z`. -/
def weakCharge (N Z : ℕ) (sin2θW : ℝ) : ℝ :=
  N - (1 - 4 * sin2θW) * Z

/-- Fractional CEvNS cross-section shift from a `B − L` vector mediator
    (paper §6). `gB` is the `B − L` gauge coupling, `mB` the mediator mass,
    `q` the momentum transfer, `GF` the Fermi constant, `sin2θW` the weak
    mixing angle, `N`/`Z` the neutron/proton numbers. -/
noncomputable def cevensShift (gB mB q GF sin2θW : ℝ) (N Z : ℕ) : ℝ :=
  2 * Real.sqrt 2 * gB ^ 2 * (N + Z) /
    (GF * (mB ^ 2 + q ^ 2) * weakCharge N Z sin2θW)

/-- The shift factors into a mediator part and a nuclear part. -/
theorem cevensShift_eq (gB mB q GF sin2θW : ℝ) (N Z : ℕ)
    (hGF : GF ≠ 0) (hmq : mB ^ 2 + q ^ 2 ≠ 0) (hQW : weakCharge N Z sin2θW ≠ 0) :
    cevensShift gB mB q GF sin2θW N Z =
      (2 * Real.sqrt 2 * gB ^ 2 / (GF * (mB ^ 2 + q ^ 2))) *
        ((N + Z : ℝ) / weakCharge N Z sin2θW) := by
  unfold cevensShift
  field_simp

/-- The shift scales as `g_B²`. -/
theorem cevensShift_scale_gB (t gB mB q GF sin2θW : ℝ) (N Z : ℕ)
    (hGF : GF ≠ 0) (hmq : mB ^ 2 + q ^ 2 ≠ 0) (hQW : weakCharge N Z sin2θW ≠ 0) :
    cevensShift (t * gB) mB q GF sin2θW N Z =
      t ^ 2 * cevensShift gB mB q GF sin2θW N Z := by
  unfold cevensShift
  field_simp

/-- The shift is positive whenever the parameters are physical. -/
theorem cevensShift_pos (gB mB q GF sin2θW : ℝ) (N Z : ℕ)
    (hgB : gB ≠ 0) (hGF : 0 < GF) (hmq : 0 < mB ^ 2 + q ^ 2)
    (hQW : 0 < weakCharge N Z sin2θW) (hA : (0 : ℝ) < N + Z) :
    0 < cevensShift gB mB q GF sin2θW N Z := by
  unfold cevensShift
  have hnum : (0 : ℝ) < 2 * Real.sqrt 2 * gB ^ 2 * (N + Z) := by
    apply mul_pos
    apply mul_pos
    apply mul_pos
    · norm_num
    · exact Real.sqrt_pos.mpr (by norm_num)
    · exact sq_pos_of_ne_zero hgB
    · exact hA
  have hden : (0 : ℝ) < GF * (mB ^ 2 + q ^ 2) * weakCharge N Z sin2θW := by
    apply mul_pos
    apply mul_pos
    · exact hGF
    · exact hmq
    · exact hQW
  exact div_pos hnum hden

/-- Bounds on `√2` used for the benchmark evaluations. -/
lemma sqrt_two_bounds : 1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  have h1 : (1.4142 : ℝ) ^ 2 < 2 := by norm_num
  have h2 : (2 : ℝ) < 1.4143 ^ 2 := by norm_num
  constructor
  · calc (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) h1
  · calc Real.sqrt 2 < Real.sqrt (1.4143 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
      _ = 1.4143 := Real.sqrt_sq (by norm_num)

/-- The paper's benchmark point `(gB, mB) = (3.3 × 10⁻⁵, 100 MeV)` gives a
    3.81% shift for caesium at `q = 50 MeV`. -/
theorem cevensShift_cs_benchmark :
    0.038 < cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 78 55 ∧
      cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 78 55 < 0.039 := by
  have hK : cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 78 55
      = Real.sqrt 2 * (26334 / 978115 : ℝ) := by
    have e1 : (3.3e-5 : ℝ) = 33 / 1000000 := by norm_num
    have e2 : (0.1 : ℝ) = 1 / 10 := by norm_num
    have e3 : (0.05 : ℝ) = 1 / 20 := by norm_num
    have e4 : (1.166e-5 : ℝ) = 583 / 50000000 := by norm_num
    have e5 : (0.231 : ℝ) = 231 / 1000 := by norm_num
    unfold cevensShift weakCharge
    rw [e1, e2, e3, e4, e5]
    field_simp
    ring
  rw [hK]
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hKpos : (0 : ℝ) < 26334 / 978115 := by norm_num
  constructor
  · calc (0.038 : ℝ) < 1.4142 * (26334 / 978115 : ℝ) := by norm_num
      _ < Real.sqrt 2 * (26334 / 978115 : ℝ) :=
        mul_lt_mul_of_pos_right hlo hKpos
  · calc Real.sqrt 2 * (26334 / 978115 : ℝ) < 1.4143 * (26334 / 978115 : ℝ) :=
        mul_lt_mul_of_pos_right hhi hKpos
      _ < 0.039 := by norm_num

/-- The same benchmark point gives a 3.83% shift for iodine at `q = 50 MeV`. -/
theorem cevensShift_i_benchmark :
    0.038 < cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 74 53 ∧
      cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 74 53 < 0.039 := by
  have hK : cevensShift 3.3e-5 0.1 0.05 1.166e-5 0.231 74 53
      = Real.sqrt 2 * (8382 / 309043 : ℝ) := by
    have e1 : (3.3e-5 : ℝ) = 33 / 1000000 := by norm_num
    have e2 : (0.1 : ℝ) = 1 / 10 := by norm_num
    have e3 : (0.05 : ℝ) = 1 / 20 := by norm_num
    have e4 : (1.166e-5 : ℝ) = 583 / 50000000 := by norm_num
    have e5 : (0.231 : ℝ) = 231 / 1000 := by norm_num
    unfold cevensShift weakCharge
    rw [e1, e2, e3, e4, e5]
    field_simp
    ring
  rw [hK]
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hKpos : (0 : ℝ) < 8382 / 309043 := by norm_num
  constructor
  · calc (0.038 : ℝ) < 1.4142 * (8382 / 309043 : ℝ) := by norm_num
      _ < Real.sqrt 2 * (8382 / 309043 : ℝ) :=
        mul_lt_mul_of_pos_right hlo hKpos
  · calc Real.sqrt 2 * (8382 / 309043 : ℝ) < 1.4143 * (8382 / 309043 : ℝ) :=
        mul_lt_mul_of_pos_right hhi hKpos
      _ < 0.039 := by norm_num

/-- Without right-handed neutrinos, the cubic `B − L` anomaly is `−1` per
    generation: gauged `B − L` is not anomaly-free on the Standard Model
    field content alone. -/
theorem bl_anomaly_cubed_without_neutrino :
    ∑ f : Fermion, (repDim f : ℚ) * blCharge f ^ 3 = -1 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu]
  norm_num [blCharge, repDim, colorDim, weakDim]

/-- Without right-handed neutrinos, the mixed gravitational `B − L` anomaly
    is `−1` per generation. -/
theorem bl_anomaly_grav_without_neutrino :
    ∑ f : Fermion, (repDim f : ℚ) * blCharge f = -1 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu]
  norm_num [blCharge, repDim, colorDim, weakDim]

/-- One right-handed neutrino per generation (conjugate `B − L` charge `+1`,
    dimension 1) cancels the cubic `B − L` anomaly. -/
theorem bl_anomaly_cubed_with_neutrino :
    (∑ f : Fermion, (repDim f : ℚ) * blCharge f ^ 3) + 1 = 0 := by
  rw [bl_anomaly_cubed_without_neutrino]
  norm_num

/-- One right-handed neutrino per generation cancels the mixed gravitational
    `B − L` anomaly. -/
theorem bl_anomaly_grav_with_neutrino :
    (∑ f : Fermion, (repDim f : ℚ) * blCharge f) + 1 = 0 := by
  rw [bl_anomaly_grav_without_neutrino]
  norm_num

/-! ### Axiom audit -/

#print axioms cevensShift_eq
#print axioms cevensShift_scale_gB
#print axioms cevensShift_pos
#print axioms cevensShift_cs_benchmark
#print axioms cevensShift_i_benchmark
#print axioms bl_anomaly_cubed_without_neutrino
#print axioms bl_anomaly_grav_without_neutrino
#print axioms bl_anomaly_cubed_with_neutrino
#print axioms bl_anomaly_grav_with_neutrino

end SMLib
