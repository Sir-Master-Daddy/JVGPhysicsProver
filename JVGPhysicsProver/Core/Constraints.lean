import JVGPhysicsProver.Core.Lemmas

/-!
# JVGPhysicsProver.Core.Constraints — reusable pass/fail checks against data

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Each constraint is a Prop on a theory's prediction. Proving it = PASS;
proving its negation = FAIL. Limits are `Input`s with sources.
-/

namespace JVGPhysicsProver.Core.Constraints
open JVGPhysicsProver
noncomputable section

def SN1987A_BL_lo : Input := ⟨1.7e-11, .gray, "arXiv:2610.35379: SN1987A excludes g_BL in (1.7e-11, 4.6e-8), m ≲ 145 MeV"⟩
def SN1987A_BL_hi : Input := ⟨4.6e-8, .gray, "arXiv:2610.35379 (upper edge, trapping)"⟩
def TG_fermion_min_eV : Input := ⟨130, .gray, "Alvey+ 2021 MNRAS 501, 1188: fermion DM m ≥ 0.13 keV (95%, model-independent)"⟩
def TG_thermal_min_eV : Input := ⟨410, .gray, "Alvey+ 2021: thermal-relic fermion DM m ≥ 0.41 keV"⟩
def LymanAlpha_WDM_min_keV : Input := ⟨5.7, .gray, "Iršič+ 2024 PRD 109, 043511: thermal WDM m > 5.7 keV"⟩
def ULDM_all_DM_min_eV : Input := ⟨2e-20, .gray, "Rogers & Peiris 2021 PRL 126, 071302: ultralight DM (100%) m > 2e-20 eV"⟩
def graviton_mass_max_eV : Input := ⟨1.27e-23, .gray, "LVK GWTC-3: m_g ≤ 1.27e-23 eV"⟩

/-- B−L coupling outside the SN 1987A excluded band. -/
def passesSN1987A (g : ℝ) : Prop := g ≤ SN1987A_BL_lo.value ∨ SN1987A_BL_hi.value ≤ g

/-- Extra radiation within the CMB bound. -/
def passesNeff (dN : ℝ) : Prop := dN < Constants.dNeff_max.value

/-- Fermionic dark-matter candidate heavier than the phase-space floor. -/
def passesTremaineGunn (m_eV : ℝ) : Prop := TG_fermion_min_eV.value ≤ m_eV

/-- Coupling below a quoted experimental upper limit. -/
def passesLimit (g limit : ℝ) : Prop := g < limit

/-- A particle can be ALL of the dark matter only if it supplies Ω h² = 0.120. -/
def suppliesAllDM (omega_h2 : ℝ) : Prop := omega_h2 = Constants.Omega_c_h2.value

/-- Ultralight boson as all of the DM needs m above the Lyman-α floor. -/
def passesULDM (m_eV : ℝ) : Prop := ULDM_all_DM_min_eV.value ≤ m_eV

/-- General: a candidate that fails any necessary condition is excluded. -/
theorem excluded_of_fail {P Q : Prop} (hfail : ¬ P) : ¬ (P ∧ Q) := fun h => hfail h.1

end
end JVGPhysicsProver.Core.Constraints
