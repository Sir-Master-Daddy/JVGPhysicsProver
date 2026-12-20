import JVGPhysicsProver.Theories.ProfileRescale
import JVGPhysicsProver.Theories.MapPoints.Map14
import JVGPhysicsProver.Validated.Halo.P365

/-!
# Map row M = 2e-4 (p365) with the PROVED Milky Way field: LLR link, no tolerance (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Rule (user, Dec 18 2026): the LLR link uses the proved interval of `P365.p365_psi8`,
9.493822246e-6 < ψ(8 kpc) < 9.493834047e-6, with no tolerance. The map's stored solver value
`p365.psi` = 9.493809463620e-6 lies below that interval and is used here only as the
reference point of the exact rescaling (`ProfileRescale`): it is never assumed to be the field.

Every theorem below holds for EVERY ψ in the proved interval, with `Ptrue ψ = p365.withPsi ψ`
(all other solver outputs of p365 unchanged; the Sun charge keeps its own ε = 1e-9 rule).

Witness rule: `bWit` is the largest coupling on the map's 1e-6 grid with bWit · psiHi²/ψ_stored² ≤
1.077951 (the stored-point witness `p365_lower`): bWit = 1.077945. The upper limit 1.077954 of
`p365_upper` holds unchanged, because the proved ψ is above the stored value (λ > 1).

Results, same printed digits as `MapHeadline.row_m12_*` (paper v4 Table I row M = 2e-4):
cap 3.277 %, attained ≥ 3.276 %, β² ∈ [1.077945, 1.077954), LLR per unit excess in
(−1.347, −1.346)·10⁻¹², LLR signal at any allowed coupling above −4.413·10⁻¹⁴, dwarf (IC 1613
analogue) offset at the cap in [0.2730, 0.2731).
-/

namespace JVGPhysicsProver.Validated.Halo.P365Link
open JVGPhysicsProver JVGPhysicsProver.Theories.ProfileLimit JVGPhysicsProver.Theories.MapPoints
noncomputable section

/-- Proved bounds on ψ(8 kpc) (`P365.p365_psi8`). -/
def psiLo : ℝ := 9.493822246e-6
def psiHi : ℝ := 9.493834047e-6
/-- The witness coupling (rule in the header). -/
def bWit : ℝ := 1077945e-6

/-- The p365 point with the field value ψ. -/
def Ptrue (ψ : ℝ) : Point := p365.withPsi ψ
/-- Rescaling factor of the ψ-dependent slopes. -/
def psiScale (ψ : ℝ) : ℝ := ψ ^ 2 / p365.psi ^ 2

theorem psi_s_pos : 0 < p365.psi := by norm_num [p365]

theorem lam_bounds {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    1 < psiScale ψ ∧ psiScale ψ < psiHi ^ 2 / p365.psi ^ 2 ∧ psiLo ^ 2 / p365.psi ^ 2 < psiScale ψ := by
  have hs := psi_s_pos
  have hlo : 0 < psiLo := by norm_num [psiLo]
  have hslo : p365.psi < psiLo := by norm_num [psiLo, p365]
  have hψ : 0 < ψ := hlo.trans h.1
  have hs2 : 0 < p365.psi ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [psiScale, one_lt_div hs2]; exact pow_lt_pow_left₀ (hslo.trans h.1) hs.le two_ne_zero
  · exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h.2 hψ.le two_ne_zero) hs2
  · exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h.1 hlo.le two_ne_zero) hs2

theorem kLLR_P (ψ : ℝ) : kLLR (Ptrue ψ) = psiScale ψ * kLLR p365 := kLLR_withPsi p365 ψ psi_s_pos.ne'
theorem kCas_P (ψ : ℝ) : kCas (Ptrue ψ) = psiScale ψ * kCas p365 := kCas_withPsi p365 ψ psi_s_pos.ne'
theorem negkCas_P (ψ : ℝ) : -kCas (Ptrue ψ) = psiScale ψ * -kCas p365 :=
  negkCas_withPsi p365 ψ psi_s_pos.ne'

theorem kLLR_s_neg : kLLR p365 < 0 := by norm_num [kLLR, p365]

/-- Any coupling allowed with the true field, rescaled by λ, is below the stored-point limit
    (EPM21 alone, as in `p365_upper`). -/
theorem scaled_upper {ψ b : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) (hb : allowed (Ptrue ψ) b) :
    psiScale ψ * b < 1077954e-6 := by
  have hl : 0 < psiScale ψ := one_pos.trans (lam_bounds h).1
  have h1 := hb.1
  rw [kLLR_P, dchi2_one_rescale b _ hl kLLR_s_neg.ne (by norm_num [llr_epm21])] at h1
  refine upper_of_dchi2 ?_ ?_ ?_ h1 <;> norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_epm21, p365]

/-- The coupling limit with the true field: unchanged upper bound 1.077954. -/
theorem upper {ψ b : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) (hb : allowed (Ptrue ψ) b) : b < 1077954e-6 := by
  have hu := scaled_upper h hb
  rcases le_or_gt b 0 with h0 | h0
  · linarith
  · nlinarith [(lam_bounds h).1]

/-- The witness bWit is allowed by all twelve tests with the true field. -/
theorem lower {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) : allowed (Ptrue ψ) bWit := by
  have hb := lam_bounds h
  have hl : 0 < psiScale ψ := one_pos.trans hb.1
  have hlb : 0 ≤ psiScale ψ * bWit := mul_nonneg hl.le (by norm_num [bWit])
  have hub : psiScale ψ * bWit ≤ 1077951e-6 := by
    have : psiHi ^ 2 / p365.psi ^ 2 * bWit ≤ 1077951e-6 := by norm_num [psiHi, bWit, p365]
    nlinarith [hb.2.1, show (0:ℝ) < bWit by norm_num [bWit]]
  have lift : ∀ (k : ℝ) (m : ℝ × ℝ), k ≠ 0 → m.2 ≠ 0 → dchi2 (one k m) 0 ≤ T95.value →
      dchi2 (one k m) 1077951e-6 ≤ T95.value → dchi2 (one (psiScale ψ * k) m) bWit ≤ T95.value := by
    intro k m hk hσ h0 h1
    rw [dchi2_one_rescale bWit m hl hk hσ]
    exact dchi2_le_of_between (qa_one_nonneg k m) h0 h1 hlb hub
  have L := p365_lower
  have hC : kCas p365 ≠ 0 := by norm_num [kCas, p365]
  have hC' : -kCas p365 ≠ 0 := neg_ne_zero.mpr hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kLLR_P]; exact lift _ _ kLLR_s_neg.ne (by norm_num [llr_epm21])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_epm21, p365]) L.1
  · rw [kLLR_P]; exact lift _ _ kLLR_s_neg.ne (by norm_num [llr_inpop21])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_inpop21, p365]) L.2.1
  · rw [kLLR_P]; exact lift _ _ kLLR_s_neg.ne (by norm_num [llr_de430])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_de430, p365]) L.2.2.1
  · rw [kLLR_P]; exact lift _ _ kLLR_s_neg.ne (by norm_num [llr_biskupek])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_biskupek, p365]) L.2.2.2.1
  · rw [kLLR_P]; exact lift _ _ kLLR_s_neg.ne (by norm_num [llr_williams])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kLLR, T95, llr_williams, p365]) L.2.2.2.2.1
  · rw [kCas_P]; exact lift _ _ hC (by norm_num [cassini])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kCas, T95, cassini, p365]) L.2.2.2.2.2.1
  · rw [negkCas_P]; exact lift _ _ hC' (by norm_num [cassini])
      (by norm_num [dchi2, one, qa, qc, q, qmin, kCas, T95, cassini, p365]) L.2.2.2.2.2.2.1
  all_goals norm_num [Ptrue, Point.withPsi, dchi2, one, qa, qc, q, qmin, kD, T95, manga_max, d_wlm_rh,
    d_wlm_out, d_wlm_mk_rh, d_wlm_mk_out, d_ic1613, d_eso488, bWit, p365]

/-! ## The row M = 2e-4 results with the true field -/

/-- Row cap: every allowed coupling gives a 150 kpc gas excess below 3.277 %. -/
theorem cap {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) : ∀ b, allowed (Ptrue ψ) b → signal150 (Ptrue ψ) b < 3277e-5 :=
  fun b hb => (signal_lt (by norm_num [Ptrue, Point.withPsi, p365]) (upper h hb)).trans_le
    (by norm_num [Ptrue, Point.withPsi, p365])

/-- The cap is attained to the printed digit: the witness gives at least 3.276 %. -/
theorem attained {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    allowed (Ptrue ψ) bWit ∧ 3276e-5 ≤ signal150 (Ptrue ψ) bWit :=
  ⟨lower h, by norm_num [signal150, Ptrue, Point.withPsi, bWit, p365]⟩

/-- β² at the row maximum lies in [1.077945, 1.077954) (β = 1.038 to the printed digit). -/
theorem bsq {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    allowed (Ptrue ψ) bWit ∧ ∀ b, allowed (Ptrue ψ) b → b < 1.077954 :=
  ⟨lower h, fun _ hb => (upper h hb).trans_eq (by norm_num)⟩

/-- LLR signal per unit outer-halo excess (β-free). -/
theorem llr_link {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    (-1347e-15) < kLLR (Ptrue ψ) / (Ptrue ψ).F150 ∧ kLLR (Ptrue ψ) / (Ptrue ψ).F150 < (-1346e-15) := by
  obtain ⟨-, h2, h3⟩ := lam_bounds h
  have e : kLLR (Ptrue ψ) / (Ptrue ψ).F150 = psiScale ψ * (kLLR p365 / p365.F150) := by
    rw [kLLR_P]; simp only [Ptrue, Point.withPsi]; ring
  have hx : kLLR p365 / p365.F150 < 0 := by norm_num [kLLR, p365]
  rw [e]
  constructor
  · calc (-1347e-15 : ℝ) < psiHi ^ 2 / p365.psi ^ 2 * (kLLR p365 / p365.F150) := by
          norm_num [psiHi, kLLR, p365]
      _ < _ := mul_lt_mul_of_neg_right h2 hx
  · calc psiScale ψ * (kLLR p365 / p365.F150) < psiLo ^ 2 / p365.psi ^ 2 * (kLLR p365 / p365.F150) :=
          mul_lt_mul_of_neg_right h3 hx
      _ < -1346e-15 := by norm_num [psiLo, kLLR, p365]

/-- LLR signal at the witness, and above −4.413e-14 at EVERY allowed coupling. -/
theorem llr_at_cap {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    (-4413e-17) < kLLR (Ptrue ψ) * bWit ∧ kLLR (Ptrue ψ) * bWit < (-4412e-17) ∧
      ∀ b, allowed (Ptrue ψ) b → (-4413e-17) < kLLR (Ptrue ψ) * b := by
  obtain ⟨h1, h2, h3⟩ := lam_bounds h
  have hk := kLLR_s_neg
  have hkb : kLLR p365 * bWit < 0 := by norm_num [kLLR, bWit, p365]
  refine ⟨?_, ?_, fun b hb => ?_⟩
  · rw [kLLR_P, mul_assoc]
    calc (-4413e-17 : ℝ) < psiHi ^ 2 / p365.psi ^ 2 * (kLLR p365 * bWit) := by
          norm_num [psiHi, kLLR, bWit, p365]
      _ < _ := mul_lt_mul_of_neg_right h2 hkb
  · rw [kLLR_P, mul_assoc]
    calc psiScale ψ * (kLLR p365 * bWit) < psiLo ^ 2 / p365.psi ^ 2 * (kLLR p365 * bWit) :=
          mul_lt_mul_of_neg_right h3 hkb
      _ < -4412e-17 := by norm_num [psiLo, kLLR, bWit, p365]
  · have hu := scaled_upper h hb
    rw [kLLR_P, show psiScale ψ * kLLR p365 * b = kLLR p365 * (psiScale ψ * b) by ring]
    calc (-4413e-17 : ℝ) < kLLR p365 * 1077954e-6 := by norm_num [kLLR, p365]
      _ < _ := mul_lt_mul_of_neg_left hu hk

/-- Isolated-dwarf (IC 1613 analogue) gas-star offset at the cap (ψ-free slope, true-field limit). -/
theorem dwarf_at_cap {ψ : ℝ} (h : psiLo < ψ ∧ ψ < psiHi) :
    2730e-4 ≤ kD (Ptrue ψ) (Ptrue ψ).Fic * bWit ∧ ∀ b, allowed (Ptrue ψ) b → kD (Ptrue ψ) (Ptrue ψ).Fic * b < 2731e-4 := by
  have e : kD (Ptrue ψ) (Ptrue ψ).Fic = kD p365 p365.Fic := rfl
  refine ⟨by rw [e]; norm_num [kD, bWit, p365], fun b hb => ?_⟩
  have hb' := upper h hb
  have hk : 0 < kD p365 p365.Fic := by norm_num [kD, p365]
  rw [e]
  calc kD p365 p365.Fic * b < kD p365 p365.Fic * 1077954e-6 := by gcongr
    _ < 2731e-4 := by norm_num [kD, p365]

/-! ## End to end: from the field equation to the row -/

open JVGPhysicsProver.Validated.Halo.P365 Filter Topology in
/-- For every positive solution ψ of the p365 Milky Way field equation with ψ → v, the row
    M = 2e-4 results hold with the field's own value ψ(8 kpc): no tolerance, no stored ψ. -/
theorem row_m12_proved {ψ p : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => (Ksub.μ2 : ℝ) * r ^ 2 * (Atrue r * ψ r + ψ r ^ 3)))
    (hl : Tendsto ψ atTop (𝓝 (√(Ksub.v2 : ℝ)))) :
    (∀ b, allowed (Ptrue (ψ 8)) b → signal150 (Ptrue (ψ 8)) b < 3277e-5) ∧
    (allowed (Ptrue (ψ 8)) bWit ∧ 3276e-5 ≤ signal150 (Ptrue (ψ 8)) bWit) ∧
    (∀ b, allowed (Ptrue (ψ 8)) b → b < 1.077954) ∧
    ((-1347e-15) < kLLR (Ptrue (ψ 8)) / (Ptrue (ψ 8)).F150 ∧ kLLR (Ptrue (ψ 8)) / (Ptrue (ψ 8)).F150 < (-1346e-15)) ∧
    (∀ b, allowed (Ptrue (ψ 8)) b → (-4413e-17) < kLLR (Ptrue (ψ 8)) * b) := by
  have h : psiLo < ψ 8 ∧ ψ 8 < psiHi := by
    obtain ⟨a, b⟩ := p365_psi8 hψ hl; exact ⟨by rw [psiLo]; exact a, by rw [psiHi]; exact b⟩
  exact ⟨cap h, attained h, (bsq h).2, llr_link h, (llr_at_cap h).2.2⟩

end
end JVGPhysicsProver.Validated.Halo.P365Link
