import JVGPhysicsProver.Theories.Screening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Screening charge for any density profile (Nov 30, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

`Screening` derives Q for a uniform sphere. The paper's Sun is a polytrope, denser at the
centre. This file proves the bounds 0 < Q ≤ 1 for any density profile, and with them the
sign of the LLR signal for the paper's actual models (polytropic Sun, uniform Earth and Moon).

Setting (u = r/R ∈ [0, 1]): inside the body ψ obeys (u²ψ')' = u² m²(u) ψ with m² ≥ 0 (zero
nowhere inside), ψ(0) > 0 (regular centre). Write g = u²ψ' (the flux) and I' = u² m², I(0) = 0.
Outside, ψ = ψ_bg − C/u; matching at u = 1 gives C = ψ'(1) = g(1) and ψ_bg = ψ(1) + ψ'(1).
The unscreened charge is ψ_bg I(1) (= ψ_bg κ²/3 for a uniform sphere), and
Q = g(1)/(ψ_bg I(1)).

Proof, each step by "zero at the centre, derivative ≥ 0":
1. w = ψ g has w' = u²ψ'² + u² m² ψ² ≥ 0, so w ≥ 0 (`flux_product_nonneg`).
2. Hence (ψ²)' = 2ψψ' ≥ 0, so ψ² ≥ ψ(0)² > 0, and by the intermediate value theorem ψ > 0
   throughout (`psi_pos`).
3. Hence g ≥ 0 and ψ is nondecreasing, so ψ ≤ ψ(1) ≤ ψ_bg (`psi_le_bg`).
4. g(1) > 0 and ψ_bg I(1) − g(1) ≥ 0, i.e. 0 < Q ≤ 1 (`profile_Q_pos`, `profile_Q_le_one`).
-/

namespace JVGPhysicsProver.Theories.ScreeningProfile
open Real Set
noncomputable section

/-- The hypotheses of a screened body: field ψ with slope dψ, flux g = u² dψ, mass profile m²,
    and I' = u² m² with I(0) = 0, all on [0, 1]. -/
structure Body (m2 ψ dψ g I : ℝ → ℝ) : Prop where
  hψ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (dψ u) u
  hg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (u ^ 2 * m2 u * ψ u) u
  hgdef : ∀ u, g u = u ^ 2 * dψ u
  hI : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt I (u ^ 2 * m2 u) u
  hI0 : I 0 = 0
  hm : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ m2 u
  hmpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < m2 u
  hψ0 : 0 < ψ 0

variable {m2 ψ dψ g I : ℝ → ℝ}

/-- Monotonicity on [0, 1] from a nonnegative derivative inside. -/
private theorem mono_Icc {f f' : ℝ → ℝ} (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' u) u)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f' u) : MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Icc] at hu
    exact (hf u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Icc] at hu
    rw [(hf u (Ioo_subset_Icc_self hu)).deriv]; exact hpos u hu

private theorem strictMono_Icc {f f' : ℝ → ℝ} (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' u) u)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f' u) : StrictMonoOn f (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Icc] at hu
    rw [(hf u (Ioo_subset_Icc_self hu)).deriv]; exact hpos u hu

private theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
private theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem g_zero (B : Body m2 ψ dψ g I) : g 0 = 0 := by rw [B.hgdef]; ring

/-- Step 1: ψ g ≥ 0 on [0, 1]. -/
theorem flux_product_nonneg (B : Body m2 ψ dψ g I) : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ψ u * g u := by
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => ψ x * g x)
      (u ^ 2 * dψ u ^ 2 + u ^ 2 * m2 u * ψ u ^ 2) u := by
    intro u hu
    exact ((B.hψ u hu).mul (B.hg u hu)).congr_deriv (by rw [B.hgdef]; ring)
  have hmono := mono_Icc hw (fun u hu => by
    have := B.hm u (Ioo_subset_Icc_self hu); positivity)
  intro u hu
  have := hmono zero_mem hu hu.1
  simpa [g_zero B] using this

/-- Step 2: ψ² ≥ ψ(0)² on [0, 1]. -/
theorem psi_sq_ge (B : Body m2 ψ dψ g I) : ∀ u ∈ Icc (0 : ℝ) 1, ψ 0 ^ 2 ≤ ψ u ^ 2 := by
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => ψ x ^ 2) (2 * (ψ u * dψ u)) u := by
    intro u hu
    exact ((B.hψ u hu).pow 2).congr_deriv (by push_cast; ring)
  have hmono := mono_Icc hs (fun u hu => by
    have hw := flux_product_nonneg B u (Ioo_subset_Icc_self hu)
    rw [B.hgdef] at hw
    have hu2 : 0 < u ^ 2 := by have := hu.1; positivity
    have h' : ψ u * (u ^ 2 * dψ u) = u ^ 2 * (ψ u * dψ u) := by ring
    rw [h'] at hw
    have : 0 ≤ ψ u * dψ u := (mul_nonneg_iff_of_pos_left hu2).mp hw
    linarith)
  intro u hu
  exact hmono zero_mem hu hu.1

/-- ψ > 0 throughout the body. -/
theorem psi_pos (B : Body m2 ψ dψ g I) : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ψ u := by
  intro u hu
  have hne : ∀ v ∈ Icc (0 : ℝ) 1, ψ v ≠ 0 := by
    intro v hv h0
    have := psi_sq_ge B v hv
    rw [h0] at this
    have : 0 < ψ 0 ^ 2 := by have := B.hψ0; positivity
    linarith
  by_contra hneg
  have hlt : ψ u < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hne u hu)
  have hcont : ContinuousOn ψ (Icc 0 u) := fun v hv =>
    (B.hψ v ⟨hv.1, hv.2.trans hu.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu.1 hcont ⟨hlt.le, B.hψ0.le⟩
  exact hne c ⟨hc.1, hc.2.trans hu.2⟩ hc0

/-- Step 3: the flux is nonnegative and ψ is nondecreasing. -/
theorem g_nonneg (B : Body m2 ψ dψ g I) : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u := by
  intro u hu
  have hw := flux_product_nonneg B u hu
  exact (mul_nonneg_iff_of_pos_left (psi_pos B u hu)).mp hw

theorem psi_mono (B : Body m2 ψ dψ g I) : MonotoneOn ψ (Icc 0 1) :=
  mono_Icc B.hψ (fun u hu => by
    have hg0 := g_nonneg B u (Ioo_subset_Icc_self hu)
    rw [B.hgdef] at hg0
    have hu2 : 0 < u ^ 2 := by have := hu.1; positivity
    exact (mul_nonneg_iff_of_pos_left hu2).mp hg0)

/-- The exterior background value fixed by matching at the surface. -/
def psiBg (ψ dψ : ℝ → ℝ) : ℝ := ψ 1 + dψ 1

theorem psi_le_bg (B : Body m2 ψ dψ g I) : ∀ u ∈ Icc (0 : ℝ) 1, ψ u ≤ psiBg ψ dψ := by
  intro u hu
  have h1 := psi_mono B hu one_mem hu.2
  have hd : 0 ≤ dψ 1 := by have := g_nonneg B 1 one_mem; rw [B.hgdef] at this; simpa using this
  unfold psiBg; linarith

/-- Q = g(1)/(ψ_bg I(1)). -/
def profileCharge (ψ dψ g I : ℝ → ℝ) : ℝ := g 1 / (psiBg ψ dψ * I 1)

theorem g_one_pos (B : Body m2 ψ dψ g I) : 0 < g 1 := by
  have hs := strictMono_Icc B.hg (fun u hu => by
    have := B.hmpos u hu; have := psi_pos B u (Ioo_subset_Icc_self hu)
    have := hu.1; positivity)
  have := hs zero_mem one_mem zero_lt_one
  rwa [g_zero B] at this

theorem I_one_pos (B : Body m2 ψ dψ g I) : 0 < I 1 := by
  have hs := strictMono_Icc B.hI (fun u hu => by
    have := B.hmpos u hu; have := hu.1; positivity)
  have := hs zero_mem one_mem zero_lt_one
  rwa [B.hI0] at this

theorem profile_Q_pos (B : Body m2 ψ dψ g I) : 0 < profileCharge ψ dψ g I := by
  have hbg : 0 < psiBg ψ dψ := lt_of_lt_of_le (psi_pos B 1 one_mem) (psi_le_bg B 1 one_mem)
  unfold profileCharge
  exact div_pos (g_one_pos B) (mul_pos hbg (I_one_pos B))

theorem profile_Q_le_one (B : Body m2 ψ dψ g I) : profileCharge ψ dψ g I ≤ 1 := by
  have hbg : 0 < psiBg ψ dψ := lt_of_lt_of_le (psi_pos B 1 one_mem) (psi_le_bg B 1 one_mem)
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => psiBg ψ dψ * I x - g x)
      (u ^ 2 * m2 u * (psiBg ψ dψ - ψ u)) u := by
    intro u hu
    exact (((B.hI u hu).const_mul (psiBg ψ dψ)).sub (B.hg u hu)).congr_deriv (by ring)
  have hmono := mono_Icc hK (fun u hu => by
    have := B.hm u (Ioo_subset_Icc_self hu)
    have := psi_le_bg B u (Ioo_subset_Icc_self hu)
    have : 0 ≤ psiBg ψ dψ - ψ u := by linarith
    positivity)
  have h := hmono zero_mem one_mem zero_le_one
  simp only [B.hI0, g_zero B, mul_zero, sub_zero] at h
  unfold profileCharge
  rw [div_le_one (mul_pos hbg (I_one_pos B))]
  linarith

/-- The LLR sign for the paper's models: any screened Sun (polytropic or otherwise) and
    uniform Earth and Moon with κ_⊕ > κ_☾. -/
theorem llr_sign_paper_models (B : Body m2 ψ dψ g I) (β ψs κE κM : ℝ) (hβ : β ≠ 0)
    (hψs : ψs ≠ 0) (hM : 0 < κM) (hEM : κM < κE) :
    2 * β ^ 2 * ψs ^ 2 * profileCharge ψ dψ g I *
      (Screening.screenCharge κE - Screening.screenCharge κM) < 0 :=
  Screening.llr_sign_uniform β ψs _ κE κM hβ hψs (profile_Q_pos B) hM hEM

end
end JVGPhysicsProver.Theories.ScreeningProfile
