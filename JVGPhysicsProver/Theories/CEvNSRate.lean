import Mathlib
import JVGPhysicsProver.Theories.TiltPort

/-!
# The CsI event rate, not just the cross section at one q (Dec 3, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

The paper quotes δσ/σ at q = 50 MeV (`CEvNSPort`), but COHERENT counts events: the B−L shift
weighted by the Standard-Model recoil spectrum w(T) and summed over recoils above threshold,

    R = ∫ w(T) s(T) dT / ∫ w(T) dT,    s(T) = (1 + x(2MT))² − 1 (exact at tree level).

**The idea.** s falls with recoil energy (a massive mediator), so on any bin [a, b] and for any
w ≥ 0, s(b)·∫w ≤ ∫ w s ≤ s(a)·∫w (`bin_bounds`). Summing over bins brackets R using only each
bin's share of the SM rate (`list_bounds`). Nothing about the shape of w inside a bin is
assumed: not the form factor, not the flux, not the detector response within a bin.

**What comes from outside Lean.** Only the SM bin weights: the integral of w over each bin, up to
one overall normalization, from `solvers/cevns_bins.py` (Helm form factor, SNS prompt + Michel
flux). The weak charge Q_W² and every piece of B−L physics are applied here, so the sin²θ_W
dependence is all in Lean. The data and the numerical theorems are in `CEvNSRateBins.lean`.
-/

namespace JVGPhysicsProver.Theories.CEvNSRate
open MeasureTheory intervalIntegral Set
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal
  JVGPhysicsProver.Theories.CEvNSPort JVGPhysicsProver.Theories.TiltPort
noncomputable section

/-! ## Bins of a recoil spectrum -/

/-- One recoil bin, read with the previous bin's right edge `a` as its left edge: right edge `b`,
SM weight `v` (∫ over the bin of w, up to normalization), and bounds `lo ≤ s(b)`, `s(a) ≤ hi`. -/
structure Bin where
  b : ℝ
  v : ℝ
  lo : ℝ
  hi : ℝ

/-- The right edge of the last bin. -/
def lastEdge : ℝ → List Bin → ℝ
  | a, [] => a
  | _, x :: xs => lastEdge x.b xs

def sumV : List Bin → ℝ
  | [] => 0
  | x :: xs => x.v + sumV xs

def sumLo : List Bin → ℝ
  | [] => 0
  | x :: xs => x.v * x.lo + sumLo xs

def sumHi : List Bin → ℝ
  | [] => 0
  | x :: xs => x.v * x.hi + sumHi xs

/-- The spectrum `w` is integrable on every bin and its bin integrals are `c · v` (reads only
the edges and weights of the bins). -/
def binsMatch (w : ℝ → ℝ) (c : ℝ) : ℝ → List Bin → Prop
  | _, [] => True
  | a, x :: xs => IntervalIntegrable w volume a x.b ∧ (∫ t in a..x.b, w t) = c * x.v ∧ binsMatch w c x.b xs

/-- The edges increase and the bounds hold: `lo ≤ s(b)` and `s(a) ≤ hi` on every bin. -/
def bracketOK (s : ℝ → ℝ) : ℝ → List Bin → Prop
  | _, [] => True
  | a, x :: xs => a ≤ x.b ∧ x.lo ≤ s x.b ∧ s a ≤ x.hi ∧ bracketOK s x.b xs

theorem lastEdge_append (a : ℝ) (L₁ L₂ : List Bin) :
    lastEdge a (L₁ ++ L₂) = lastEdge (lastEdge a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x.b

theorem binsMatch_append {w : ℝ → ℝ} {c : ℝ} (a : ℝ) (L₁ L₂ : List Bin) :
    binsMatch w c a (L₁ ++ L₂) ↔ binsMatch w c a L₁ ∧ binsMatch w c (lastEdge a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => simp [binsMatch, lastEdge]
  | cons x xs ih => simp only [List.cons_append, binsMatch, lastEdge, ih, and_assoc]

theorem bracketOK_append {s : ℝ → ℝ} (a : ℝ) (L₁ L₂ : List Bin) :
    bracketOK s a (L₁ ++ L₂) ↔ bracketOK s a L₁ ∧ bracketOK s (lastEdge a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => simp [bracketOK, lastEdge]
  | cons x xs ih => simp only [List.cons_append, bracketOK, lastEdge, ih, and_assoc]

theorem sumV_append (L₁ L₂ : List Bin) : sumV (L₁ ++ L₂) = sumV L₁ + sumV L₂ := by
  induction L₁ with
  | nil => simp [sumV]
  | cons x xs ih => simp only [List.cons_append, sumV, ih]; ring

theorem sumLo_append (L₁ L₂ : List Bin) : sumLo (L₁ ++ L₂) = sumLo L₁ + sumLo L₂ := by
  induction L₁ with
  | nil => simp [sumLo]
  | cons x xs ih => simp only [List.cons_append, sumLo, ih]; ring

theorem sumHi_append (L₁ L₂ : List Bin) : sumHi (L₁ ++ L₂) = sumHi L₁ + sumHi L₂ := by
  induction L₁ with
  | nil => simp [sumHi]
  | cons x xs ih => simp only [List.cons_append, sumHi, ih]; ring

/-- One bin: for w ≥ 0 and s falling, s(b)·∫w ≤ ∫ w s ≤ s(a)·∫w. -/
theorem bin_bounds {w s : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hw0 : ∀ t, 0 ≤ w t) (hsc : ContinuousOn s (Icc a b)) (hsa : AntitoneOn s (Icc a b)) :
    IntervalIntegrable (fun t => w t * s t) volume a b ∧
    s b * (∫ t in a..b, w t) ≤ (∫ t in a..b, w t * s t) ∧
    (∫ t in a..b, w t * s t) ≤ s a * ∫ t in a..b, w t := by
  have hsc' : ContinuousOn s (uIcc a b) := by rwa [uIcc_of_le hab]
  have hws : IntervalIntegrable (fun t => w t * s t) volume a b := hw.mul_continuousOn hsc'
  refine ⟨hws, ?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hw.const_mul _) hws fun t ht => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hsa ht (right_mem_Icc.2 hab) ht.2) (hw0 t)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hws (hw.const_mul _) fun t ht => ?_
    rw [mul_comm (s a)]
    exact mul_le_mul_of_nonneg_left (hsa (left_mem_Icc.2 hab) ht ht.1) (hw0 t)

/-- All bins: the total SM weight is `c · Σv`, and `c · Σ v·lo ≤ ∫ w s ≤ c · Σ v·hi`, for any
non-negative spectrum `w` with the stated bin integrals and any `s` that is continuous and
non-increasing for T ≥ 0. -/
theorem list_bounds {w s : ℝ → ℝ} {c : ℝ} (hw0 : ∀ t, 0 ≤ w t)
    (hsc : ContinuousOn s (Ici 0)) (hsa : AntitoneOn s (Ici 0)) :
    ∀ (L : List Bin) (a : ℝ), 0 ≤ a → binsMatch w c a L → bracketOK s a L →
      IntervalIntegrable w volume a (lastEdge a L) ∧
      IntervalIntegrable (fun t => w t * s t) volume a (lastEdge a L) ∧
      (∫ t in a..lastEdge a L, w t) = c * sumV L ∧
      c * sumLo L ≤ (∫ t in a..lastEdge a L, w t * s t) ∧
      (∫ t in a..lastEdge a L, w t * s t) ≤ c * sumHi L
  | [], a, _, _, _ => by simp [lastEdge, sumV, sumLo, sumHi]
  | x :: xs, a, ha, ⟨hwi, hint, hm⟩, ⟨hab, hlo, hhi, hb⟩ => by
    obtain ⟨i1, i2, e, l, u⟩ := list_bounds hw0 hsc hsa xs x.b (ha.trans hab) hm hb
    have hsub : Icc a x.b ⊆ Ici 0 := fun t ht => ha.trans ht.1
    obtain ⟨j, bl, bu⟩ := bin_bounds hab hwi hw0 (hsc.mono hsub) (hsa.mono hsub)
    have hv : 0 ≤ c * x.v := hint ▸ intervalIntegral.integral_nonneg hab (fun t _ => hw0 t)
    simp only [lastEdge, sumV, sumLo, sumHi]
    refine ⟨hwi.trans i1, j.trans i2, ?_, ?_, ?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals hwi i1, hint, e]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals j i2]
      have : x.lo * (c * x.v) ≤ s x.b * (c * x.v) := mul_le_mul_of_nonneg_right hlo hv
      rw [hint] at bl
      nlinarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals j i2]
      have : s a * (c * x.v) ≤ x.hi * (c * x.v) := mul_le_mul_of_nonneg_right hhi hv
      rw [hint] at bu
      nlinarith

/-- Two nuclei (Cs and I in CsI): the event-weighted shift
R = (∫ w₁ s₁ + ∫ w₂ s₂) / (∫ w₁ + ∫ w₂) lies between the bracket sums. -/
theorem rate_bounds {w₁ w₂ s₁ s₂ : ℝ → ℝ} {c₁ c₂ a : ℝ} {L₁ L₂ : List Bin} (ha : 0 ≤ a)
    (hw₁ : ∀ t, 0 ≤ w₁ t) (hw₂ : ∀ t, 0 ≤ w₂ t)
    (hc₁ : ContinuousOn s₁ (Ici 0)) (ha₁ : AntitoneOn s₁ (Ici 0))
    (hc₂ : ContinuousOn s₂ (Ici 0)) (ha₂ : AntitoneOn s₂ (Ici 0))
    (hend : lastEdge a L₂ = lastEdge a L₁)
    (hm₁ : binsMatch w₁ c₁ a L₁) (hm₂ : binsMatch w₂ c₂ a L₂)
    (hb₁ : bracketOK s₁ a L₁) (hb₂ : bracketOK s₂ a L₂)
    (hpos : 0 < c₁ * sumV L₁ + c₂ * sumV L₂) :
    let e := lastEdge a L₁
    let R := ((∫ t in a..e, w₁ t * s₁ t) + ∫ t in a..e, w₂ t * s₂ t) /
      ((∫ t in a..e, w₁ t) + ∫ t in a..e, w₂ t)
    (c₁ * sumLo L₁ + c₂ * sumLo L₂) / (c₁ * sumV L₁ + c₂ * sumV L₂) ≤ R ∧
      R ≤ (c₁ * sumHi L₁ + c₂ * sumHi L₂) / (c₁ * sumV L₁ + c₂ * sumV L₂) := by
  intro e R
  obtain ⟨-, -, e₁, l₁, u₁⟩ := list_bounds hw₁ hc₁ ha₁ L₁ a ha hm₁ hb₁
  obtain ⟨-, -, e₂, l₂, u₂⟩ := list_bounds hw₂ hc₂ ha₂ L₂ a ha hm₂ hb₂
  rw [hend] at e₂ l₂ u₂
  simp only [R, e, e₁, e₂]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-! ## The B−L shift as a function of recoil energy -/

/-- Exact tree-level shift from the first-order one: with d = 2x, (1 + x)² − 1 = d + d²/4. -/
def exactShift (d : ℝ) : ℝ := d + d ^ 2 / 4

theorem exactShift_eq (x : ℝ) : exactShift (2 * x) = (1 + x) ^ 2 - 1 := by
  unfold exactShift; ring

/-- Nuclear masses (GeV): A × 0.9314941, the atomic masses of ¹³³Cs and ¹²⁷I as in the script. -/
def mCs : ℝ := 132.905 * 0.9314941
def mI : ℝ := 126.904 * 0.9314941

/-- Exact shift at recoil energy T (GeV) for a nucleus (N, Z, M) at weak angle s2w. -/
def shiftT (s2w N Z M T : ℝ) : ℝ :=
  exactShift (cevnsShiftQ2 gB.value mB.value (q2Recoil M T) G_F.value s2w N Z)

def sCs (s2w : ℝ) (T : ℝ) : ℝ := shiftT s2w 78 55 mCs T
def sI (s2w : ℝ) (T : ℝ) : ℝ := shiftT s2w 74 53 mI T

/-- The rational part: shiftT = √2 r + r²/2 with r = `ratQ2` (TiltPort). -/
def rT (s2w N Z M T : ℝ) : ℝ := ratQ2 gB.value mB.value (q2Recoil M T) G_F.value s2w N Z

theorem shiftT_eq (s2w N Z M T : ℝ) :
    shiftT s2w N Z M T = Real.sqrt 2 * rT s2w N Z M T + rT s2w N Z M T ^ 2 / 2 := by
  unfold shiftT rT exactShift
  rw [shiftQ2_sqrt2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- r = K / (m_B² + 2MT), with K = 2 g² (N+Z) / (G_F Q_W). -/
theorem rT_eq (s2w N Z M T : ℝ) :
    rT s2w N Z M T = (2 * gB.value ^ 2 * (N + Z) / (G_F.value * (N - (1 - 4 * s2w) * Z))) /
      (mB.value ^ 2 + 2 * M * T) := by
  unfold rT ratQ2 q2Recoil
  simp only [G_F]
  field_simp

/-- For a positive weak charge and M ≥ 0, the shift is continuous and non-increasing in T ≥ 0. -/
theorem shiftT_regular {s2w N Z M : ℝ} (hA : 0 ≤ N + Z) (hQ : 0 < N - (1 - 4 * s2w) * Z) (hM : 0 ≤ M) :
    ContinuousOn (shiftT s2w N Z M) (Ici 0) ∧ AntitoneOn (shiftT s2w N Z M) (Ici 0) ∧
      ∀ T, 0 ≤ T → 0 ≤ rT s2w N Z M T := by
  set K := 2 * gB.value ^ 2 * (N + Z) / (G_F.value * (N - (1 - 4 * s2w) * Z)) with hK
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) < G_F.value := by norm_num [G_F]
    positivity
  have hm : (0 : ℝ) < mB.value ^ 2 := by norm_num [mB]
  have hden : ∀ T : ℝ, 0 ≤ T → 0 < mB.value ^ 2 + 2 * M * T := fun T hT => by positivity
  have hr : ∀ T, rT s2w N Z M T = K / (mB.value ^ 2 + 2 * M * T) := fun T => rT_eq s2w N Z M T
  have hfun : shiftT s2w N Z M = fun T => Real.sqrt 2 * (K / (mB.value ^ 2 + 2 * M * T)) +
      (K / (mB.value ^ 2 + 2 * M * T)) ^ 2 / 2 := by
    funext T; rw [shiftT_eq, hr]
  refine ⟨?_, ?_, fun T hT => by rw [hr]; exact div_nonneg hK0 (hden T hT).le⟩
  · rw [hfun]
    have hc : ContinuousOn (fun T : ℝ => K / (mB.value ^ 2 + 2 * M * T)) (Ici 0) :=
      continuousOn_const.div (by fun_prop) fun T hT => (hden T hT).ne'
    exact (continuousOn_const.mul hc).add ((hc.pow 2).div_const 2)
  · rw [hfun]
    intro T₁ h₁ T₂ h₂ h12
    have hd1 := hden T₁ h₁
    have hd2 := hden T₂ h₂
    have hle : K / (mB.value ^ 2 + 2 * M * T₂) ≤ K / (mB.value ^ 2 + 2 * M * T₁) :=
      div_le_div_of_nonneg_left hK0 hd1 (by nlinarith [mul_le_mul_of_nonneg_left h12 hM])
    have h0 : 0 ≤ K / (mB.value ^ 2 + 2 * M * T₂) := div_nonneg hK0 hd2.le
    have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    simp only
    nlinarith [mul_le_mul_of_nonneg_left hle hs]

/-- Rational form of `bracketOK` for a shift √2 r + r²/2, with √2 replaced by its decimal bounds. -/
def bracketR (r : ℝ → ℝ) : ℝ → List Bin → Prop
  | _, [] => True
  | a, x :: xs => a ≤ x.b ∧ x.lo ≤ 1.4142135 * r x.b + r x.b ^ 2 / 2 ∧
      1.4142136 * r a + r a ^ 2 / 2 ≤ x.hi ∧ bracketR r x.b xs

theorem bracketR_append {r : ℝ → ℝ} (a : ℝ) (L₁ L₂ : List Bin) :
    bracketR r a (L₁ ++ L₂) ↔ bracketR r a L₁ ∧ bracketR r (lastEdge a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => simp [bracketR, lastEdge]
  | cons x xs ih => simp only [List.cons_append, bracketR, lastEdge, ih, and_assoc]

theorem bracketOK_of_R {s r : ℝ → ℝ} (hs : ∀ T, s T = Real.sqrt 2 * r T + r T ^ 2 / 2)
    (hr : ∀ T, 0 ≤ T → 0 ≤ r T) : ∀ (L : List Bin) (a : ℝ), 0 ≤ a → bracketR r a L → bracketOK s a L
  | [], _, _, _ => trivial
  | x :: xs, a, ha, ⟨hab, hlo, hhi, hrest⟩ => by
    obtain ⟨h1, h2⟩ := sqrt2_bounds
    have hrb := hr x.b (ha.trans hab)
    have hra := hr a ha
    refine ⟨hab, ?_, ?_, bracketOK_of_R hs hr xs x.b (ha.trans hab) hrest⟩
    · rw [hs]; nlinarith [mul_le_mul_of_nonneg_right h1.le hrb]
    · rw [hs]; nlinarith [mul_le_mul_of_nonneg_right h2.le hra]

/-! ## Single-q values, exact -/

/-- Cs at q = 50 MeV: the exact (1 + x)² − 1 is 3.84% (the paper's first-order value 3.80% is
`CEvNSPort.cesium`). -/
theorem cesium_q50_exact :
    |exactShift (cevnsShiftQ2 gB.value mB.value (qSNS.value ^ 2) G_F.value s2w.value 78 55) - 0.0384| < 0.00005 := by
  simp only [exactShift]
  rw [shiftQ2_sqrt2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  simp only [ratQ2, gB, mB, qSNS, G_F, s2w]
  rw [abs_lt]; constructor <;> nlinarith

/-- The quadratic term is d²/4 on top of the first-order d, i.e. d/4 of the shift: for Cs at
q = 50 MeV that is between 0.9% and 1.0% of the shift ("one percent"). -/
theorem quadratic_fraction (d : ℝ) (hd : d ≠ 0) : (exactShift d - d) / d = d / 4 := by
  unfold exactShift; field_simp; ring

theorem cesium_q50_quadratic :
    0.009 < cevnsShiftQ2 gB.value mB.value (qSNS.value ^ 2) G_F.value s2w.value 78 55 / 4 ∧
    cevnsShiftQ2 gB.value mB.value (qSNS.value ^ 2) G_F.value s2w.value 78 55 / 4 < 0.010 := by
  rw [shiftQ2_sqrt2]
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  simp only [ratQ2, gB, mB, qSNS, G_F, s2w]
  constructor <;> nlinarith

/-- ⁷⁴Ge in the contact limit (reactor momenta, q → 0): exact shift 5.0% (first order 4.94%,
`TiltPort.ge74_contact`). -/
theorem ge74_contact_exact :
    0.0495 ≤ exactShift (contact 42 32) ∧ exactShift (contact 42 32) < 0.0505 := by
  simp only [contact, exactShift]
  rw [shiftQ2_sqrt2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  simp only [ratQ2, gB, mB, G_F, s2w]
  constructor <;> nlinarith

/-! ## The measured quantity -/

/-- Upper end of the recoil integrals: 48 keV, above the SNS kinematic endpoints (`endpoint_Cs`,
`endpoint_I`), so it cuts nothing. -/
def tEnd : ℝ := 48e-6

/-- The SM CsI recoil spectra at weak angle s2w: non-negative, with bin integrals c·Q_W²·v over
the bins of `LCs`, `LI` from 3 keV (the weights of `solvers/cevns_bins.py`, one overall
normalization c). -/
def smSpectrum (LCs LI : List Bin) (s2w : ℝ) (wCs wI : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ (∀ t, 0 ≤ wCs t) ∧ (∀ t, 0 ≤ wI t) ∧
    binsMatch wCs (c * weakCharge s2w 78 55 ^ 2) 3e-6 LCs ∧
    binsMatch wI (c * weakCharge s2w 74 53 ^ 2) 3e-6 LI

/-- The event-weighted fractional rate shift above recoil threshold a:
(B−L + SM events − SM events) / SM events, over Cs and I recoils from a to 48 keV. -/
def rateAbove (s2w : ℝ) (wCs wI : ℝ → ℝ) (a : ℝ) : ℝ :=
  ((∫ t in a..tEnd, wCs t * sCs s2w t) + ∫ t in a..tEnd, wI t * sI s2w t) /
    ((∫ t in a..tEnd, wCs t) + ∫ t in a..tEnd, wI t)

/-- Largest recoil from a neutrino of energy E on mass M: 2E²/(M + 2E). The SNS flux ends at
m_μ/2 < 52.9 MeV, so Cs and I recoils end below 48 keV. -/
theorem endpoint_Cs : 2 * (0.0529 : ℝ) ^ 2 / (mCs + 2 * 0.0529) < tEnd := by norm_num [mCs, tEnd]
theorem endpoint_I : 2 * (0.0529 : ℝ) ^ 2 / (mI + 2 * 0.0529) < tEnd := by norm_num [mI, tEnd]

theorem cancel_c {c A B x y u v : ℝ} (hc : 0 < c) :
    (c * A * x + c * B * y) / (c * A * u + c * B * v) = (A * x + B * y) / (A * u + B * v) := by
  rw [show c * A * x + c * B * y = c * (A * x + B * y) by ring,
    show c * A * u + c * B * v = c * (A * u + B * v) by ring, mul_div_mul_left _ _ hc.ne']

/-- The rate bracket for CsI from any threshold edge a reached from 3 keV through `PCs`/`PI`
(the bins below threshold), given the rational bracket on the remaining bins `LCs`/`LI`. -/
theorem csi_rate_bracket {s2w : ℝ} {PCs PI LCs LI : List Bin} {wCs wI : ℝ → ℝ} {c a : ℝ}
    (hQ₁ : 0 < weakCharge s2w 78 55) (hQ₂ : 0 < weakCharge s2w 74 53)
    (h : smSpectrum (PCs ++ LCs) (PI ++ LI) s2w wCs wI c)
    (ha : lastEdge 3e-6 PCs = a) (ha' : lastEdge 3e-6 PI = a) (ha0 : 0 ≤ a)
    (he₁ : lastEdge a LCs = tEnd) (he₂ : lastEdge a LI = tEnd)
    (hr₁ : bracketR (rT s2w 78 55 mCs) a LCs) (hr₂ : bracketR (rT s2w 74 53 mI) a LI)
    (hpos : 0 < weakCharge s2w 78 55 ^ 2 * sumV LCs + weakCharge s2w 74 53 ^ 2 * sumV LI) :
    (weakCharge s2w 78 55 ^ 2 * sumLo LCs + weakCharge s2w 74 53 ^ 2 * sumLo LI) /
        (weakCharge s2w 78 55 ^ 2 * sumV LCs + weakCharge s2w 74 53 ^ 2 * sumV LI)
      ≤ rateAbove s2w wCs wI a ∧
    rateAbove s2w wCs wI a ≤
      (weakCharge s2w 78 55 ^ 2 * sumHi LCs + weakCharge s2w 74 53 ^ 2 * sumHi LI) /
        (weakCharge s2w 78 55 ^ 2 * sumV LCs + weakCharge s2w 74 53 ^ 2 * sumV LI) := by
  obtain ⟨hc, hw₁, hw₂, hm₁, hm₂⟩ := h
  rw [binsMatch_append, ha] at hm₁
  rw [binsMatch_append, ha'] at hm₂
  have hA : (0 : ℝ) ≤ 78 + 55 := by norm_num
  have hB : (0 : ℝ) ≤ 74 + 53 := by norm_num
  obtain ⟨c₁, a₁, r₁⟩ := shiftT_regular (M := mCs) hA hQ₁ (by norm_num [mCs])
  obtain ⟨c₂, a₂, r₂⟩ := shiftT_regular (M := mI) hB hQ₂ (by norm_num [mI])
  have b₁ := bracketOK_of_R (s := sCs s2w) (fun T => shiftT_eq _ _ _ _ T) r₁ LCs a ha0 hr₁
  have b₂ := bracketOK_of_R (s := sI s2w) (fun T => shiftT_eq _ _ _ _ T) r₂ LI a ha0 hr₂
  have key := rate_bounds (w₁ := wCs) (w₂ := wI) (c₁ := c * weakCharge s2w 78 55 ^ 2)
    (c₂ := c * weakCharge s2w 74 53 ^ 2) ha0 hw₁ hw₂ c₁ a₁ c₂ a₂ (he₂.trans he₁.symm) hm₁.2 hm₂.2 b₁ b₂
    (by rw [show c * weakCharge s2w 78 55 ^ 2 * sumV LCs + c * weakCharge s2w 74 53 ^ 2 * sumV LI
          = c * (weakCharge s2w 78 55 ^ 2 * sumV LCs + weakCharge s2w 74 53 ^ 2 * sumV LI) by ring]
        exact mul_pos hc hpos)
  simp only [he₁] at key
  rw [cancel_c hc, cancel_c hc] at key
  exact key

/-! ## The spectrum hypothesis can be met -/

/-- Edges strictly increase and the weights are non-negative. -/
def goodBins : ℝ → List Bin → Prop
  | _, [] => True
  | a, x :: xs => a < x.b ∧ 0 ≤ x.v ∧ goodBins x.b xs

theorem goodBins_append (a : ℝ) (L₁ L₂ : List Bin) :
    goodBins a (L₁ ++ L₂) ↔ goodBins a L₁ ∧ goodBins (lastEdge a L₁) L₂ := by
  induction L₁ generalizing a with
  | nil => simp [goodBins, lastEdge]
  | cons x xs ih => simp only [List.cons_append, goodBins, lastEdge, ih, and_assoc]

/-- Changing w only at or below the first edge does not change the bin integrals. -/
theorem binsMatch_congr {w w' : ℝ → ℝ} {c : ℝ} : ∀ (L : List Bin) (a : ℝ), goodBins a L →
    (∀ t, a < t → w' t = w t) → binsMatch w c a L → binsMatch w' c a L
  | [], _, _, _, _ => trivial
  | x :: xs, a, ⟨hab, _, hg⟩, heq, ⟨hi, he, hm⟩ => by
    have hEq : EqOn w w' (uIoo a x.b) := fun t ht => by
      rw [uIoo_of_le hab.le] at ht; exact (heq t ht.1).symm
    refine ⟨hi.congr_uIoo hEq, ?_, binsMatch_congr xs x.b hg (fun t ht => heq t (hab.trans ht)) hm⟩
    rw [← he]; exact (intervalIntegral.integral_congr_uIoo hEq).symm

/-- For any increasing edges and non-negative weights there is a non-negative spectrum (a step
function) with exactly those bin integrals: `smSpectrum` is never an empty assumption. -/
theorem exists_spectrum {c : ℝ} (hc : 0 ≤ c) : ∀ (L : List Bin) (a : ℝ), goodBins a L →
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ binsMatch w c a L
  | [], _, _ => ⟨fun _ => 0, fun _ => le_rfl, trivial⟩
  | x :: xs, a, ⟨hab, hv, hg⟩ => by
    obtain ⟨w, hw0, hm⟩ := exists_spectrum hc xs x.b hg
    have hd : 0 < x.b - a := sub_pos.2 hab
    have hk0 : 0 ≤ c * x.v / (x.b - a) := div_nonneg (mul_nonneg hc hv) hd.le
    have hEq : EqOn (fun _ => c * x.v / (x.b - a))
        (fun t => if t ≤ x.b then c * x.v / (x.b - a) else w t) (uIoo a x.b) := fun t ht => by
      rw [uIoo_of_le hab.le] at ht; simp [ht.2.le]
    refine ⟨fun t => if t ≤ x.b then c * x.v / (x.b - a) else w t,
      fun t => by dsimp only; split_ifs; exacts [hk0, hw0 t], ?_, ?_, ?_⟩
    · exact intervalIntegrable_const.congr_uIoo hEq
    · rw [← intervalIntegral.integral_congr_uIoo hEq, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
    · exact binsMatch_congr xs x.b hg (fun t ht => by simp [not_le.2 ht]) hm

theorem exists_smSpectrum {LCs LI : List Bin} (s2w : ℝ) (h₁ : goodBins 3e-6 LCs) (h₂ : goodBins 3e-6 LI) :
    ∃ wCs wI : ℝ → ℝ, ∃ c : ℝ, smSpectrum LCs LI s2w wCs wI c := by
  obtain ⟨w₁, h0₁, m₁⟩ := exists_spectrum (c := 1 * weakCharge s2w 78 55 ^ 2) (by positivity) LCs _ h₁
  obtain ⟨w₂, h0₂, m₂⟩ := exists_spectrum (c := 1 * weakCharge s2w 74 53 ^ 2) (by positivity) LI _ h₂
  exact ⟨w₁, w₂, 1, one_pos, h0₁, h0₂, m₁, m₂⟩

end
end JVGPhysicsProver.Theories.CEvNSRate
