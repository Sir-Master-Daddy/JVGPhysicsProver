import JVGPhysicsProver.Core.Constraints
import JVGPhysicsProver.Theories.CEvNSPort

/-!
# Port: frontier (Bridges / V4 / Brainstorm) verdicts, as pass/fail tests
-/

namespace JVGPhysicsProver.Theories.FrontierPort
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Constraints JVGPhysicsProver.Core.Lemmas
noncomputable section

/-- PASS: the CEνNS island coupling sits above the SN 1987A band. -/
theorem island_passes_SN : passesSN1987A Theories.CEvNSPort.gB.value := by
  unfold passesSN1987A SN1987A_BL_lo SN1987A_BL_hi Theories.CEvNSPort.gB; right; norm_num

/-- FAIL: three light right-handed neutrinos (ΔN_eff ≈ 3). -/
theorem light_RHN_fail : ¬ passesNeff 3 := by
  unfold passesNeff dNeff_max; norm_num

/-! ## Heavy right-handed neutrinos (paper §V) — replaces the old
`heavy_RHN_pass : passesNeff 0`, which asserted ΔN_eff = 0 as its input.

Physics chain, every link explicit:
1. Kinematics: M_N > m_B/2 closes B → NN (theorem `rhn_closes_B_decay`).
2. Lifetime: type-I seesaw mixing U² = m_ν/M_N; the single slowest
   channel gives Γ ≥ G_F² M_N⁵ U²/(96π³) = G_F² M_N⁴ m_ν/(96π³). For
   M_N ≥ 2 GeV and m_ν ≥ 8.6 meV the lifetime is < 0.11 s (`rhn_lifetime`).
3. N_eff: a species that decays to SM states well before t ≈ 1 s adds no
   radiation. That step is standard BBN physics NOT formalized here; it
   enters as the explicit hypothesis `hrule`, so it is visible, not hidden.

[RED] assumption: each heavy N has mixing at least at the solar scale. If the
lightest active neutrino is massless, one N can be much longer-lived; this
theorem does not cover that case. -/

/-- Seesaw decay-width lower bound (one channel), π as a parameter. -/
def gammaN (piv GF M mnu : ℝ) : ℝ := GF ^ 2 * M ^ 4 * mnu / (96 * piv ^ 3)

/-- 1. B → NN is closed when 2 M_N exceeds m_B (here m_B = 0.1 GeV). -/
theorem rhn_closes_B_decay (MN : ℝ) (hM : 2 ≤ MN) : Theories.CEvNSPort.mB.value < 2 * MN := by
  unfold Theories.CEvNSPort.mB; linarith

/-- 2. Lifetime below 0.11 s for M_N ≥ 2 GeV, m_ν ≥ 8.6 meV (= 8.6e-12 GeV),
    for every value of π up to 3.1416. -/
theorem rhn_lifetime (piv MN mnu : ℝ) (hpi0 : 3 < piv) (hpi : piv ≤ 3.1416)
    (hM : 2 ≤ MN) (hm : mnu_solar_eV.value * 1e-9 ≤ mnu) :
    hbar_GeVs.value / gammaN piv G_F.value MN mnu < 0.11 := by
  unfold mnu_solar_eV at hm
  unfold gammaN hbar_GeVs G_F
  have hM4 : (16:ℝ) ≤ MN ^ 4 := by
    have : (2:ℝ) ^ 4 ≤ MN ^ 4 := pow_le_pow_left₀ (by norm_num) hM 4
    norm_num at this; linarith
  have hp3 : piv ^ 3 ≤ (3.1416:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hpi 3
  have hp3pos : 0 < piv ^ 3 := by positivity
  have hmpos : 0 < mnu := by norm_num at hm; linarith
  have hnum : (1.1663787e-5:ℝ) ^ 2 * 16 * 8.6e-12 ≤ (1.1663787e-5:ℝ) ^ 2 * MN ^ 4 * mnu := by
    have hm' : (8.6e-12:ℝ) ≤ mnu := by norm_num at hm ⊢; linarith
    have : (16:ℝ) * 8.6e-12 ≤ MN ^ 4 * mnu := by nlinarith
    nlinarith
  have hG : 0 < (1.1663787e-5:ℝ) ^ 2 * MN ^ 4 * mnu / (96 * piv ^ 3) := by positivity
  rw [div_lt_iff₀ hG]
  have hlow : (1.1663787e-5:ℝ) ^ 2 * 16 * 8.6e-12 / (96 * (3.1416:ℝ) ^ 3)
      ≤ (1.1663787e-5:ℝ) ^ 2 * MN ^ 4 * mnu / (96 * piv ^ 3) := by
    apply div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
  have : (6.582119569e-25:ℝ) < 0.11 * ((1.1663787e-5:ℝ) ^ 2 * 16 * 8.6e-12 / (96 * (3.1416:ℝ) ^ 3)) := by
    norm_num
  nlinarith

/-- 3. PASS (conditional on the stated BBN rule `hrule`): heavy RHNs add no
    radiation. The rule is a hypothesis, so this theorem cannot be read as
    proving ΔN_eff = 0 unconditionally. -/
theorem heavy_RHN_pass (dN : ℝ → ℝ) (hrule : ∀ τ, τ < tau_BBN_s.value → dN τ = 0)
    (piv MN mnu : ℝ) (hpi0 : 3 < piv) (hpi : piv ≤ 3.1416)
    (hM : 2 ≤ MN) (hm : mnu_solar_eV.value * 1e-9 ≤ mnu) :
    passesNeff (dN (hbar_GeVs.value / gammaN piv G_F.value MN mnu)) := by
  have hτ := rhn_lifetime piv MN mnu hpi0 hpi hM hm
  have h1 : hbar_GeVs.value / gammaN piv G_F.value MN mnu < tau_BBN_s.value := by
    unfold tau_BBN_s; linarith
  rw [hrule _ h1]; unfold passesNeff dNeff_max; norm_num

/-- FAIL: active neutrinos as dark matter (m ≤ 0.45 eV ≪ 130 eV). -/
theorem neutrino_DM_fails_TG (m : ℝ) (hm : m ≤ mnu_KATRIN_eV.value) : ¬ passesTremaineGunn m := by
  unfold passesTremaineGunn TG_fermion_min_eV; unfold mnu_KATRIN_eV at hm; intro h; linarith

/-- FAIL: neutrinos cannot supply all dark matter (budget). -/
theorem neutrino_DM_fails_budget (S : ℝ) (hS : S ≤ sum_mnu_max_eV.value) :
    ¬ suppliesAllDM (S / Omega_nu_coeff_eV.value) := by
  unfold suppliesAllDM Omega_c_h2 Omega_nu_coeff_eV; unfold sum_mnu_max_eV at hS
  intro h
  have : S / 93.14 ≤ 0.12 / 93.14 := div_le_div_of_nonneg_right hS (by norm_num)
  norm_num at h this; linarith

/-- FAIL: a graviton as dark matter (LIGO cap ≪ Lyman-α floor). -/
theorem graviton_DM_fails (m : ℝ) (hm : m ≤ graviton_mass_max_eV.value) : ¬ passesULDM m := by
  unfold passesULDM ULDM_all_DM_min_eV; unfold graviton_mass_max_eV at hm; intro h; linarith

/-- FAIL: the symmetron as dark matter (μ = 4.31e-29 eV). -/
theorem symmetron_DM_fails : ¬ passesULDM 4.31e-29 := by
  unfold passesULDM ULDM_all_DM_min_eV; norm_num

/-- FAIL: a kicked species pooling as cold dark matter (any kick > 0). -/
theorem kicked_cannot_pool (K m : ℝ) (hm : 0 < m) (hK : 0 < K) : beta2 K m / 3 ≠ 0 :=
  kicked_not_cold K m hm hK

/-- FAIL: exact mirror matter (Ω_c/Ω_b would be 1; observed 5.36). -/
theorem exact_mirror_fails : Omega_c_h2.value / Omega_b_h2.value ≠ 1 := by
  unfold Omega_c_h2 Omega_b_h2; norm_num

end
end JVGPhysicsProver.Theories.FrontierPort
