import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# JVGPhysicsProver.Core.Constants — single source of truth for measured inputs

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Every input carries a ledger tag and a source string. Lean proves
implications FROM these inputs; it never certifies the inputs themselves.
Update a value here and every dependent theorem is re-checked.

Ledger: `gray` = measured / literature value; `red` = model assumption;
`computed` = output of a named numerical script (not kernel-checked).
-/

namespace JVGPhysicsProver

inductive Ledger | gray | red | computed
  deriving DecidableEq, Repr

structure Input where
  value  : ℝ
  ledger : Ledger
  source : String

namespace Core.Constants
noncomputable section

/-! ## Fundamental and unit conversions -/
def hbarc_eVm  : Input := ⟨1.973269804e-7, .gray, "CODATA 2018: ħc in eV·m"⟩
def hbarc_eVcm : Input := ⟨1.973269804e-5, .gray, "CODATA 2018: ħc in eV·cm"⟩
def kpc_m      : Input := ⟨3.0856775814913673e19, .gray, "IAU 2015: 1 kpc in m"⟩
def MPl_red_GeV : Input := ⟨2.435e18, .gray, "Reduced Planck mass (GeV)"⟩
def G_F        : Input := ⟨1.1663787e-5, .gray, "PDG: Fermi constant (GeV⁻²)"⟩
def GMsun_c2_kpc : Input := ⟨4.7857e-17, .gray, "GM☉/c² in kpc"⟩

/-! ## Cosmology (Planck 2018 VI, arXiv:1807.06209) -/
def h          : Input := ⟨0.674, .gray, "Planck 2018 h"⟩
def Omega_m    : Input := ⟨0.315, .gray, "Planck 2018 Ω_m"⟩
def Omega_L    : Input := ⟨0.685, .gray, "Planck 2018 Ω_Λ"⟩
def Omega_c_h2 : Input := ⟨0.120, .gray, "Planck 2018 Ω_c h²"⟩
def Omega_b_h2 : Input := ⟨0.0224, .gray, "Planck 2018 Ω_b h²"⟩
def rhoCrit_GeVcm3_per_h2 : Input := ⟨1.05371e-5, .gray, "PDG: ρ_crit,0 / h² in GeV/cm³"⟩
def rhoCrit_Msun_kpc3_per_h2 : Input := ⟨277.5, .gray, "ρ_crit,0 / h² in M☉/kpc³"⟩

/-! ## Neutrinos -/
def sum_mnu_max_eV : Input := ⟨0.12, .gray, "Planck 2018 Σm_ν < 0.12 eV (95%)"⟩
def mnu_KATRIN_eV  : Input := ⟨0.45, .gray, "KATRIN 2025 m_ν < 0.45 eV (90%), Science 388, 180"⟩
def Omega_nu_coeff_eV : Input := ⟨93.14, .gray, "Ω_ν h² = Σm_ν / 93.14 eV (N_eff = 3.044)"⟩
def dNeff_max : Input := ⟨0.17, .gray, "ACT DR6 ΔN_eff < 0.17 (95%)"⟩
def mnu_solar_eV : Input := ⟨8.6e-3, .gray, "√Δm²₂₁ = √7.4e-5 eV² (NuFIT 5): mass scale of the solar splitting"⟩
def hbar_GeVs : Input := ⟨6.582119569e-25, .gray, "CODATA 2018: ħ in GeV·s"⟩
def tau_BBN_s : Input := ⟨1, .gray, "Weak freeze-out / onset of BBN, t ≈ 1 s (T ≈ 1 MeV)"⟩

/-! ## Astrophysical constraints -/
def vesc_MW_c : Input := ⟨1.84e-3, .gray, "Milky Way escape speed ≲ 550 km/s, in units of c"⟩
def MW_mass_frac_unc_100kpc : Input := ⟨0.20, .gray, "Deason+ 2021 MNRAS 501, 5964: M(<100 kpc) ±20% (sys)"⟩
def dG_over_G_gas_star_max : Input := ⟨0.1, .gray, "Landim, Desmond, Koyama, Penny 2024, MNRAS 534, 349 (MaNGA): ΔG/G < 0.1, all ranges"⟩
def wide_binary_cap : Input := ⟨0.05, .gray, "Banik+ 2024 wide binaries, adopted 5% cap on anomalous acceleration"⟩
def rho_DM_local_eVcm3 : Input := ⟨3e8, .gray, "Local dark-matter density ≥ 0.3 GeV/cm³ (lower end of standard range)"⟩
def rhoCrit_Msun_Mpc3_per_h2 : Input := ⟨2.775e11, .gray, "ρ_crit,0 / h² in M☉/Mpc³"⟩
def rho_BH_max_Msun_Mpc3 : Input := ⟨6e5, .gray, "Local black-hole mass density, generous upper end of Sołtan-type estimates"⟩
def BH_leak_factor : Input := ⟨2, .gray, "Sołtan argument: radiated/accreted slack ≤ 2"⟩
def Lambda_SI_m2 : Input := ⟨1.10e-52, .gray, "Cosmological constant Λ in m⁻² (Planck 2018)"⟩

/-! ## Electroweak and leptogenesis -/
def v_EW_eV : Input := ⟨246e9, .gray, "Electroweak vev (eV)"⟩
def m_H_eV  : Input := ⟨125e9, .gray, "Higgs mass (eV)"⟩
def leptogenesis_DI_min_GeV : Input := ⟨1e9, .gray, "Davidson–Ibarra: non-resonant thermal leptogenesis needs M_N ≳ 1e9 GeV"⟩
def perturbative_y2_max : Input := ⟨12.6, .gray, "Perturbativity y² ≤ 4π, rounded up to 12.6 (conservative)"⟩

end
end Core.Constants
end JVGPhysicsProver
