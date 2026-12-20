import SMLib.Portal
import SMLib.RGE
import SMLib.Symmetron.Basic
import JVGPhysicsProver.Theories.NeutrinoData2026
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge to SMLib (my-six-force-project@e4583da), Nov 29 2026

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

SMLib is a separate Lean library by the same author (Standard Model Lagrangian, charges,
anomalies, one-loop running, symmetron basics). Six of its modules build on Mathlib alone
and are vendored verbatim under `smlib/`. This file connects them to JVGPhysicsProver.

1. **Two formalizations agree.** SMLib and this library wrote the symmetron potential, the
   CEνNS shift and the B−L anomaly sums independently. They are proved equal
   (`veff_agree`, `cevns_agree`, `anomaly_agree_linear`, `anomaly_agree_cubic`).
2. **The B−L coupling does not run.** The one-loop coefficient of U(1)_{B−L} from SMLib's
   charge table is b = 32/3 for the fermions (`bl_beta_fermions`). With one charge-2 scalar
   added, b = 12. For every b up to 10⁸ the island coupling g_B = 3.3e-5 has no Landau pole
   below the Planck scale (`bl_no_pole_below_planck`), and for b ≤ 12 the coupling there
   differs from its low-energy value by less than one part in 10⁸ (`bl_coupling_frozen`).
   So the coupling fixed by CEνNS at 100 MeV is the same one that acts in the early universe.
3. **The weak-angle choice is conservative.** The paper uses sin²θ_W = 0.2312 (Z pole). At
   CEνNS momenta the running value is larger, about 0.238 [LIT, PDG]. A larger
   sin²θ_W raises the weak charge and so lowers the island's shift. For every sin²θ_W in
   [0.2312, 0.25] and every q the Ge shift stays below 5.02% (`ge_shift_any_s2w`) and the
   island stays allowed by the 2026 germanium data (`island_allowed_any_s2w`). No new
   number is needed; the low-energy value lies in the interval.

Stated, not derived (as in SMLib): the one-loop formula b = (2/3) Σ_Weyl Q² + (1/3) Σ_scalar Q²
(Machacek & Vaughn 1983) and SMLib's closed-form running.
-/

namespace JVGPhysicsProver.Theories.SMLibBridge
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal
open JVGPhysicsProver.Theories.CEvNSPort JVGPhysicsProver.Theories.NeutrinoData2026
open JVGPhysicsProver.Theories.ProfileLimit
noncomputable section

/-! ## 1. Independent formalizations agree -/

/-- SMLib's V_eff (written with μ²) equals this library's (written with μ). -/
theorem veff_agree (ρ μ M lam φ : ℝ) :
    _root_.Veff ρ M (μ ^ 2) lam φ = Models.ScreenedScalar.Veff ρ μ M lam φ := by
  unfold _root_.Veff Models.ScreenedScalar.Veff; ring

/-- SMLib's CEνNS shift equals this library's for every integer nucleus. -/
theorem cevns_agree (g m q GF s : ℝ) (N Z : ℕ) :
    SMLib.cevensShift g m q GF s N Z = cevnsShift g m q GF s N Z := by
  unfold SMLib.cevensShift SMLib.weakCharge cevnsShift
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- SMLib's gravitational B−L anomaly sum (per field, from its charge table) plus one
    neutrino of conjugate charge x is this library's `anomLinear x`. -/
theorem anomaly_agree_linear (x : ℝ) :
    (((∑ f : SMLib.Fermion, (SMLib.repDim f : ℚ) * SMLib.blCharge f : ℚ)) : ℝ) + x =
      Core.Lemmas.anomLinear x := by
  rw [SMLib.bl_anomaly_grav_without_neutrino]; unfold Core.Lemmas.anomLinear; push_cast; ring

/-- The same for the cubic B−L anomaly and `anomCubic x`. -/
theorem anomaly_agree_cubic (x : ℝ) :
    (((∑ f : SMLib.Fermion, (SMLib.repDim f : ℚ) * SMLib.blCharge f ^ 3 : ℚ)) : ℝ) + x ^ 3 =
      Core.Lemmas.anomCubic x := by
  rw [SMLib.bl_anomaly_cubed_without_neutrino]; unfold Core.Lemmas.anomCubic; push_cast; ring

/-! ## 2. The B−L coupling does not run -/

/-- One-loop U(1)_{B−L} coefficient from SMLib's charges: (2/3) × 3 generations ×
    (Σ dim·Q² over the 15 Weyl fields + 1 for the right-handed neutrino) = 32/3. -/
theorem bl_beta_fermions :
    (2 / 3 : ℚ) * 3 * ((∑ f : SMLib.Fermion, (SMLib.repDim f : ℚ) * SMLib.blCharge f ^ 2) + 1) =
      32 / 3 := by
  have hu : (Finset.univ : Finset SMLib.Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu]
  norm_num [SMLib.blCharge, SMLib.repDim, SMLib.colorDim, SMLib.weakDim]

/-- Adding one complex scalar of B−L charge 2 (the usual breaking field) gives b = 12. -/
theorem bl_beta_with_scalar : (32 / 3 : ℚ) + (1 / 3) * 2 ^ 2 = 12 := by norm_num

/-- [LIT] The largest scale considered: the (non-reduced) Planck mass √(8π) M_Pl,red,
    below 1.23e19 GeV. -/
theorem planck_le : Real.sqrt (8 * Real.pi) * MPl_red_GeV.value ≤ 1.23e19 := by
  unfold MPl_red_GeV
  have hpi := Real.pi_lt_d2
  have hs : Real.sqrt (8 * Real.pi) ≤ 5.0513 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  nlinarith [Real.sqrt_nonneg (8 * Real.pi)]

/-- From the island mass (100 MeV) to 1.23e19 GeV is fewer than 47 e-folds. -/
theorem log_range_le (Λ : ℝ) (h0 : mB.value ≤ Λ) (h : Λ ≤ 1.23e19) :
    0 ≤ Real.log (Λ / mB.value) ∧ Real.log (Λ / mB.value) ≤ 47 := by
  unfold mB at *
  have hpos : (0 : ℝ) < Λ / 0.100 := by apply div_pos <;> linarith
  refine ⟨Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith), ?_⟩
  rw [Real.log_le_iff_le_exp hpos]
  have he : (2.7 : ℝ) ^ 47 ≤ Real.exp 47 := by
    rw [show (47 : ℝ) = ((47 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 47
  have : Λ / 0.100 ≤ 1.23e20 := by rw [div_le_iff₀ (by norm_num)]; linarith
  nlinarith

/-- No Landau pole below the Planck scale for any matter content with 0 ≤ b ≤ 10⁸:
    the radicand of SMLib's running coupling stays positive for 0 ≤ t ≤ 47. -/
theorem bl_no_pole_below_planck (b : ℚ) (hb0 : 0 ≤ (b : ℝ)) (hb : (b : ℝ) ≤ 1e8)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 47) :
    0 < 1 / gB.value ^ 2 - ((b : ℝ) / (8 * Real.pi ^ 2)) * t := by
  unfold gB
  have hpi := Real.pi_gt_three
  have hk : (b : ℝ) / (8 * Real.pi ^ 2) ≤ 1e8 / 72 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk0 : 0 ≤ (b : ℝ) / (8 * Real.pi ^ 2) := by positivity
  have : ((b : ℝ) / (8 * Real.pi ^ 2)) * t ≤ 1e8 / 72 * 47 := mul_le_mul hk ht ht0 (by norm_num)
  norm_num at this ⊢; linarith

/-- For b ≤ 12, 1/g(t)² lies within one part in 10⁸ of 1/g_B² all the way to the Planck
    scale, and the coupling only grows (b ≥ 0). -/
theorem bl_coupling_frozen (b : ℚ) (hb0 : 0 ≤ (b : ℝ)) (hb : (b : ℝ) ≤ 12)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 47) :
    (1 - 1e-8) * (1 / gB.value ^ 2) ≤ 1 / (SMLib.gaugeRunning b gB.value t) ^ 2 ∧
      1 / (SMLib.gaugeRunning b gB.value t) ^ 2 ≤ 1 / gB.value ^ 2 := by
  rw [SMLib.gaugeRunning_inv_sq b gB.value t
    (bl_no_pole_below_planck b hb0 (by linarith) t ht0 ht)]
  have hpi := Real.pi_gt_three
  have hk : (b : ℝ) / (8 * Real.pi ^ 2) ≤ 12 / 72 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk0 : 0 ≤ (b : ℝ) / (8 * Real.pi ^ 2) := by positivity
  have h1 : ((b : ℝ) / (8 * Real.pi ^ 2)) * t ≤ 12 / 72 * 47 := mul_le_mul hk ht ht0 (by norm_num)
  have h2 : 0 ≤ ((b : ℝ) / (8 * Real.pi ^ 2)) * t := mul_nonneg hk0 ht0
  unfold gB; norm_num at h1 h2 ⊢
  constructor <;> linarith

/-! ## 3. The weak-angle choice is conservative -/

/-- Natural Ge (N = 40.63, Z = 32): for every q and every sin²θ_W in [0.2312, 0.25] the
    island shift is at most its value at q = 0 and sin²θ_W = 0.2312, so below 5.02%. -/
theorem ge_shift_any_s2w (q s : ℝ) (h1 : 0.2312 ≤ s) (h2 : s ≤ 0.25) :
    0 ≤ cevnsShift gB.value mB.value q G_F.value s 40.63 32 ∧
      cevnsShift gB.value mB.value q G_F.value s 40.63 32 < 0.0502 := by
  obtain ⟨_, h0⟩ := ge_shift_q0
  have hle := ge_shift_le_q0 q
  unfold cevnsShift at *
  unfold s2w at hle h0
  set K := 2 * Real.sqrt 2 * (gB.value ^ 2 / (G_F.value * (mB.value ^ 2 + q ^ 2))) with hK
  have hK0 : 0 ≤ K := by unfold gB mB G_F at hK; rw [hK]; positivity
  have hQ : (0 : ℝ) < 40.63 - (1 - 4 * 0.2312) * 32 := by norm_num
  have hQs : 40.63 - (1 - 4 * 0.2312) * 32 ≤ 40.63 - (1 - 4 * s) * 32 := by nlinarith
  have hfrac : (40.63 + 32) / (40.63 - (1 - 4 * s) * 32) ≤
      (40.63 + 32) / (40.63 - (1 - 4 * 0.2312) * 32) :=
    div_le_div_of_nonneg_left (by norm_num) hQ hQs
  have hpos : 0 ≤ (40.63 + 32) / (40.63 - (1 - 4 * s) * 32) :=
    div_nonneg (by norm_num) (by linarith)
  exact ⟨mul_nonneg hK0 hpos, lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hfrac hK0) hle) h0⟩

/-- The island stays allowed by the 2026 germanium data whatever sin²θ_W in [0.2312, 0.25]
    is used, at every momentum transfer. -/
theorem island_allowed_any_s2w (q s : ℝ) (h1 : 0.2312 ≤ s) (h2 : s ≤ 0.25) :
    chi2Ge (1 + cevnsShift gB.value mB.value q G_F.value s 40.63 32) < T95.value := by
  obtain ⟨h0, hlt⟩ := ge_shift_any_s2w q s h1 h2
  exact chi2Ge_lt _ (by linarith) (by linarith)

end
end JVGPhysicsProver.Theories.SMLibBridge
