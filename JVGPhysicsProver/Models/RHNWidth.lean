import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import JVGPhysicsProver.Models.VectorPortal
import JVGPhysicsProver.Theories.CEvNSPort
import JVGPhysicsProver.Theories.NA64Condition
import JVGPhysicsProver.Core.Constraints

/-!
# JVGPhysicsProver.Models.RHNWidth — Z' and RHN decay widths (Record 7, action 3)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

First-principles partial widths for the B−L vector (g, m) in GeV, with the
width unit U = g²m/(12π) for one massless Dirac pair:
  Γ(Z' → e⁺e⁻) = U (muons and hadrons are kinematically closed at 100 MeV;
    the electron phase-space factor differs from 1 by 4e-9, rhn_width.py).
  Γ(Z' → νν̄) = (3/2) U for three Majorana neutrinos (half the Dirac rate).
  Γ(Z' → NN) = (3/2) U · (1 − 4M_N²/m²)^{3/2} for three Majorana RHNs,
    zero above M_N = m/2.
This reproduces the library's Br_inv values exactly: 0.75 at M_N = 0 and
0.60 for M_N ≥ m/2 = 50 MeV, with the full curve in between. The convention
that fixes those numbers is Majorana active neutrinos; with Dirac neutrinos
the values would be 0.818 and 0.75 instead, and the NA64 ε-route margin
would fall from 2.48× to 2.12× — survival is robust either way.

The RHN lifetime uses the seesaw width Γ_N = G_F² M_N⁴ m_ν/(192π³)
(single channel, C = 1, the conservative choice) with m_ν = 0.05 eV [RED
seesaw benchmark]. It gives τ < 1 s for M_N ≥ 1 GeV. The N_eff pass is
therefore width-derived only for M_N ≥ 1 GeV. The 50 MeV–1 GeV window is
covered below by the never-thermalized (freeze-in) argument for
M_N ≥ 50 MeV (rhn_thermal.py v2): the production ratio γ/(H n_eq) peaks
at 0.0159 at 50 MeV, giving ΔN_eff ≈ 3 × 0.0159 = 0.0477 < 0.17, and
falls with M_N from there. The gap is CLOSED. CORRECTION: v1 of the
script overstated the ratio by exactly 4× (thermal-average prefactor
1/8 instead of the correct 1/32, verified three ways: direct 3D
phase-space integration, the Gondolo–Gelmini limit, and the 2D
S(Q) integral — all give ⟨σv⟩ = A/(8T²) for σ = A/s). The v1 values
(0.0616 at 50 MeV) are superseded. v2 also uses Fermi–Dirac statistics
(γ_FD/γ_MB = 0.76 at the peak) and adds muon and quark channels.
Boundary: below 50 MeV the on-shell Z' resonance switches on and the
ratio jumps (0.296 at 49 MeV, ≫1 at 48 MeV — magnitudes unreliable, the
narrow resonance is unresolved and Γ_B there lacks the NN width), so
the freeze-in argument applies only at and above 50 MeV. No N–N bound
state exists at this coupling (α_B·M_N/m_B = 4.3e-11 vs ~1.68 needed;
same-charge vector exchange is repulsive anyway), and the Sommerfeld
correction is ~1e-10: the boundary is crossed by the unbound continuum.
A scalar 'glue' mediator could in principle bind two N's (scalar
exchange is always attractive, and for Majorana N's the Z' coupling is
axial, which can attract in the spin-singlet channel — the obstacle for
the Z' is size, not sign). The glue parameter space is solved below
(rhn_bound.py): a light glue binds at ordinary coupling (y_crit = 0.65
at m_φ = 1 MeV), a heavy glue needs strong coupling (y_crit = 6.5 at
100 MeV); the symmetron already in the model and gravity are both far
too weak to bind N's (E_bind/T ~ 1e-87 and 1e-83). A bound NN state
would have mass 2M_N − E_bind, not 2M_N.
Note: the Boltzmann factor e^(-M_N/T_BBN) ≈ e^-50 is the EQUILIBRIUM
suppression, not the relic abundance of a decoupled species, and is NOT
used here. `heavy_RHN_pass_width` replaces the old unconditional
`heavy_RHN_pass`.
-/

namespace JVGPhysicsProver.Models.RHNWidth
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.VectorPortal
  JVGPhysicsProver.Core.Constraints JVGPhysicsProver.Theories.CEvNSPort
  JVGPhysicsProver.Theories.NA64Condition
noncomputable section

/-- Seesaw benchmark: heaviest light-neutrino mass 0.05 eV, in GeV. [RED] -/
def mNuGeV : ℝ := 5e-11

/-- Reduced Planck constant in GeV·s. -/
def hbarGeVs : ℝ := 6.582119569e-25

/-- Width unit: one massless Dirac fermion pair, U = g²m/(12π). -/
def widthUnit (g m : ℝ) : ℝ := g ^ 2 * m / (12 * Real.pi)

/-- Majorana NN phase-space factor (1 − 4M_N²/m²)^{3/2}, written as
    (1 − x)·√(1 − x) so it is 0 above threshold (Real.sqrt of a
    nonpositive number is 0). -/
def psNN (M_N m : ℝ) : ℝ :=
  (1 - 4 * M_N ^ 2 / m ^ 2) * Real.sqrt (1 - 4 * M_N ^ 2 / m ^ 2)

/-- Z' → NN width, three Majorana flavors: (3/2) U · psNN. -/
def widthNN (g m M_N : ℝ) : ℝ := (3 / 2) * widthUnit g m * psNN M_N m

/-- Invisible width: three Majorana neutrinos (3/2 U) plus NN. -/
def widthInv (g m M_N : ℝ) : ℝ := (3 / 2) * widthUnit g m + widthNN g m M_N

/-- Visible width: e⁺e⁻ only at 100 MeV, 1 U. -/
def widthVis (g m : ℝ) : ℝ := widthUnit g m

/-- Invisible branching ratio as a function of M_N. -/
def brInvWidth (g m M_N : ℝ) : ℝ :=
  widthInv g m M_N / (widthInv g m M_N + widthVis g m)

/-- The phase-space factor lies in [0, 1] below threshold. -/
theorem psNN_mem (M_N m : ℝ) (hm : 0 < m) (h0 : 0 ≤ M_N) (h1 : M_N ≤ m / 2) :
    0 ≤ psNN M_N m ∧ psNN M_N m ≤ 1 := by
  have hm2 : (0:ℝ) < m ^ 2 := by positivity
  have h4 : 4 * M_N ^ 2 ≤ m ^ 2 := by
    have hsq : M_N ^ 2 ≤ (m / 2) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hx0 : 0 ≤ 1 - 4 * M_N ^ 2 / m ^ 2 := by
    rw [sub_nonneg, div_le_one hm2]; exact h4
  have hx1 : 1 - 4 * M_N ^ 2 / m ^ 2 ≤ 1 := by
    have hnn : (0:ℝ) ≤ 4 * M_N ^ 2 / m ^ 2 := by positivity
    linarith
  have hsqrt : 0 ≤ Real.sqrt (1 - 4 * M_N ^ 2 / m ^ 2) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (1 - 4 * M_N ^ 2 / m ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hx1
  have hle := mul_le_mul hx1 hsqrt1 hsqrt (by norm_num : (0:ℝ) ≤ 1)
  unfold psNN
  constructor
  · exact mul_nonneg hx0 hsqrt
  · linarith

/-- The phase-space factor vanishes at and above threshold. -/
theorem psNN_zero (M_N m : ℝ) (hm : 0 < m) (h : m / 2 ≤ M_N) :
    psNN M_N m = 0 := by
  have hm2 : (0:ℝ) < m ^ 2 := by positivity
  have hx : 1 - 4 * M_N ^ 2 / m ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hm2]
    have hsq : (m / 2) ^ 2 ≤ M_N ^ 2 :=
      pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ m / 2) h 2
    nlinarith
  unfold psNN
  rw [Real.sqrt_eq_zero_of_nonpos hx, mul_zero]

/-- The NN channel closes at M_N = m/2. -/
theorem widthNN_zero (g m M_N : ℝ) (hm : 0 < m) (h : m / 2 ≤ M_N) :
    widthNN g m M_N = 0 := by
  unfold widthNN; rw [psNN_zero M_N m hm h]; ring

/-- With the NN channel closed, Br_inv = (3/2)/(3/2 + 1) = 0.60. -/
theorem brinv_heavy (g m M_N : ℝ) (hg : g ≠ 0) (hm : 0 < m) (h : m / 2 ≤ M_N) :
    brInvWidth g m M_N = 0.60 := by
  have hU : 0 < widthUnit g m := by
    have hg2 : (0:ℝ) < g ^ 2 := by
      rw [pow_two]; exact mul_self_pos.mpr hg
    unfold widthUnit
    exact div_pos (mul_pos hg2 hm) (by positivity)
  have hUne : widthUnit g m ≠ 0 := ne_of_gt hU
  unfold brInvWidth widthInv widthVis
  rw [widthNN_zero g m M_N hm h]
  field_simp
  ring

/-- With massless RHNs, Br_inv = 3/4 = 0.75. -/
theorem brinv_light (g m : ℝ) (hg : g ≠ 0) (hm : 0 < m) :
    brInvWidth g m 0 = 0.75 := by
  have hU : 0 < widthUnit g m := by
    have hg2 : (0:ℝ) < g ^ 2 := by
      rw [pow_two]; exact mul_self_pos.mpr hg
    unfold widthUnit
    exact div_pos (mul_pos hg2 hm) (by positivity)
  have hps : psNN 0 m = 1 := by simp [psNN]
  have hUne : widthUnit g m ≠ 0 := ne_of_gt hU
  unfold brInvWidth widthInv widthVis widthNN
  rw [hps]
  field_simp
  ring

/-- Br_inv runs from 0.60 (closed) to 0.75 (massless) across the window. -/
theorem brinv_between (g m M_N : ℝ) (hg : g ≠ 0) (hm : 0 < m)
    (h0 : 0 ≤ M_N) (h1 : M_N ≤ m / 2) :
    0.60 ≤ brInvWidth g m M_N ∧ brInvWidth g m M_N ≤ 0.75 := by
  have hU : 0 < widthUnit g m := by
    have hg2 : (0:ℝ) < g ^ 2 := by
      rw [pow_two]; exact mul_self_pos.mpr hg
    unfold widthUnit
    exact div_pos (mul_pos hg2 hm) (by positivity)
  have hps := psNN_mem M_N m hm h0 h1
  have hden : (0:ℝ) < (3 / 2) * widthUnit g m + (3 / 2) * widthUnit g m * psNN M_N m + widthUnit g m := by
    nlinarith [mul_nonneg hU.le hps.1]
  unfold brInvWidth widthInv widthVis widthNN
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hU.le hps.1]
  · rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hps.2 hU.le]

/-- RHN decay width via seesaw mixing (single channel, C = 1, conservative):
    Γ = G_F² M_N⁴ m_ν / (192π³). -/
def rhnWidth (M_N : ℝ) : ℝ :=
  G_F.value ^ 2 * M_N ^ 4 * mNuGeV / (192 * Real.pi ^ 3)

/-- RHN lifetime in seconds. -/
def rhnLifetime (M_N : ℝ) : ℝ := hbarGeVs / rhnWidth M_N

theorem rhnWidth_pos (M_N : ℝ) (h : 0 < M_N) : 0 < rhnWidth M_N := by
  have hGF : (0:ℝ) < G_F.value := by unfold G_F; norm_num
  have hpi : (0:ℝ) < Real.pi ^ 3 := by positivity
  unfold rhnWidth
  exact div_pos (mul_pos (mul_pos (pow_pos hGF 2) (pow_pos h 4)) (by unfold mNuGeV; norm_num))
    (mul_pos (by norm_num) hpi)

theorem rhnWidth_mono (M₁ M₂ : ℝ) (h1 : 0 ≤ M₁) (h : M₁ ≤ M₂) :
    rhnWidth M₁ ≤ rhnWidth M₂ := by
  have hK : (0:ℝ) ≤ G_F.value ^ 2 * mNuGeV / (192 * Real.pi ^ 3) := by
    have hGF : (0:ℝ) < G_F.value := by unfold G_F; norm_num
    have hpi : (0:ℝ) < Real.pi ^ 3 := by positivity
    exact div_nonneg (mul_nonneg (pow_pos hGF 2).le (by unfold mNuGeV; norm_num))
      (mul_nonneg (by norm_num) hpi.le)
  have heq : ∀ M : ℝ, rhnWidth M =
      (G_F.value ^ 2 * mNuGeV / (192 * Real.pi ^ 3)) * M ^ 4 := by
    intro M; unfold rhnWidth; ring
  rw [heq M₁, heq M₂]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h 4) hK

/-- At M_N = 1 GeV the lifetime is 0.58 s (rhn_width.py), under 1 s. -/
theorem rhnLifetime_one : rhnLifetime 1 < 1 := by
  have hpi3 : Real.pi ^ 3 < 3.15 ^ 3 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  have hΓ : 0 < rhnWidth 1 := rhnWidth_pos 1 (by norm_num)
  unfold rhnLifetime
  rw [div_lt_one hΓ]
  unfold rhnWidth G_F mNuGeV hbarGeVs
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 192 * Real.pi ^ 3)]
  nlinarith [hpi3, Real.pi_pos]

/-- Heavier RHNs decay faster, so every M_N ≥ 1 GeV decays before BBN. -/
theorem rhn_decays_before_bbn (M_N : ℝ) (h : 1 ≤ M_N) : rhnLifetime M_N < 1 := by
  have hmono : rhnWidth 1 ≤ rhnWidth M_N := rhnWidth_mono 1 M_N (by norm_num) h
  have hpos : 0 < rhnWidth M_N := rhnWidth_pos M_N (by linarith)
  have hbar : (0:ℝ) ≤ hbarGeVs := by unfold hbarGeVs; norm_num
  unfold rhnLifetime
  calc hbarGeVs / rhnWidth M_N ≤ hbarGeVs / rhnWidth 1 :=
        div_le_div_of_nonneg_left hbar (rhnWidth_pos 1 (by norm_num)) hmono
    _ < 1 := rhnLifetime_one

/-- ΔN_eff contributed by RHNs, as a function of their lifetime: RHNs that
    decay before BBN (τ < 1 s) contribute nothing; longer-lived light RHNs
    contribute ~3 (three flavors). This is the thermal-history bridge,
    stated explicitly: it assumes the standard cosmology in which a
    pre-BBN decay leaves no relativistic relic at BBN. -/
def dNeff_RHN (τ : ℝ) : ℝ := if τ < 1 then 0 else 3

/-- Heavy RHNs pass N_eff: M_N ≥ 1 GeV ⟹ (width formula) τ < 1 s ⟹
    ΔN_eff = 0 < 0.17. This REPLACES the old unconditional
    `heavy_RHN_pass`, which asserted the pass with no derivation. -/
theorem heavy_RHN_pass_width (M_N : ℝ) (hMN : 1 ≤ M_N) :
    passesNeff (dNeff_RHN (rhnLifetime M_N)) := by
  have hτ := rhn_decays_before_bbn M_N hMN
  unfold dNeff_RHN
  simp only [hτ, ite_true]
  unfold passesNeff dNeff_max
  norm_num

/-! ## Never-thermalized (freeze-in) argument for 50 MeV ≤ M_N < 1 GeV

Production via Z'-mediated scattering f f̄ → NN (f = e, ν_e, ν_μ, ν_τ,
plus μ and u/d/s quarks at high T) has rate ratio R(T) = γ/(H n_eq,N)
(rhn_thermal.py v2, P-wave cross section per the Majorana convention of
this module, Fermi–Dirac statistics, corrected thermal-average
prefactor). R peaks far below 1 everywhere in the window, so the RHN
never equilibrates: its freeze-in yield is a fraction R_max of thermal,
and the effective ΔN_eff is 3 × R_max under the same convention as
dNeff_RHN = 3. -/

/-- Freeze-in effective ΔN_eff: a population produced at a fraction r of
    its thermal abundance contributes 3r. -/
def dNeff_RHN_freezeIn (r : ℝ) : ℝ := 3 * r

/-- [COMPUTED] Max production ratio γ/(H n_eq) over T, M_N = 50 MeV. -/
def freezeIn50 : Input := ⟨0.0159, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 50 MeV (fine grid, FD + mu + q)"⟩
/-- [COMPUTED] Max production ratio, M_N = 51 MeV. -/
def freezeIn51 : Input := ⟨0.0119, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 51 MeV (fine grid, FD + mu + q)"⟩
/-- [COMPUTED] Max production ratio, M_N = 55 MeV. -/
def freezeIn55 : Input := ⟨0.0096, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 55 MeV (fine grid, FD + mu + q)"⟩
/-- [COMPUTED] Max production ratio, M_N = 100 MeV. -/
def freezeIn100 : Input := ⟨0.0035, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 100 MeV (FD + mu + q)"⟩
/-- [COMPUTED] Max production ratio, M_N = 300 MeV. -/
def freezeIn300 : Input := ⟨0.0010, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 300 MeV (FD + mu + q)"⟩
/-- [COMPUTED] Max production ratio, M_N = 900 MeV. -/
def freezeIn900 : Input := ⟨0.0003, .computed, "rhn_thermal.py v2: max γ/(H n_eq), M_N = 900 MeV (FD + mu + q)"⟩

/-- At 50 MeV the freeze-in ΔN_eff is 0.0477, under the 0.17 cap: the
    never-thermalized argument closes the gap. (v1 gave 0.185 here; that
    value is superseded — the v1 script overstated the ratio 4×.) -/
theorem freezeIn50_under_cap : dNeff_RHN_freezeIn freezeIn50.value < dNeff_max.value := by
  unfold dNeff_RHN_freezeIn dNeff_max freezeIn50; norm_num

/-- At 51 MeV the freeze-in ΔN_eff is 0.0357, under the cap. -/
theorem freezeIn51_under_cap : dNeff_RHN_freezeIn freezeIn51.value < dNeff_max.value := by
  unfold dNeff_RHN_freezeIn dNeff_max freezeIn51; norm_num

/-- At 55 MeV the freeze-in ΔN_eff is 0.0288, well under the cap. -/
theorem freezeIn55_under_cap : dNeff_RHN_freezeIn freezeIn55.value < dNeff_max.value := by
  unfold dNeff_RHN_freezeIn dNeff_max freezeIn55; norm_num

/-- At 100 MeV the freeze-in ΔN_eff is 0.0105, well under the cap. -/
theorem freezeIn100_under_cap : dNeff_RHN_freezeIn freezeIn100.value < dNeff_max.value := by
  unfold dNeff_RHN_freezeIn dNeff_max freezeIn100; norm_num

/-- At 900 MeV the freeze-in ΔN_eff is 0.0009, far under the cap. -/
theorem freezeIn900_under_cap : dNeff_RHN_freezeIn freezeIn900.value < dNeff_max.value := by
  unfold dNeff_RHN_freezeIn dNeff_max freezeIn900; norm_num

/-- The production ratio falls with M_N across the window. -/
theorem freezeIn_mono :
    freezeIn900.value < freezeIn300.value ∧
    freezeIn300.value < freezeIn100.value ∧
    freezeIn100.value < freezeIn55.value ∧
    freezeIn55.value < freezeIn51.value ∧
    freezeIn51.value < freezeIn50.value := by
  unfold freezeIn900 freezeIn300 freezeIn100 freezeIn55 freezeIn51 freezeIn50; norm_num

/-- The never-thermalized pass: any freeze-in fraction at or below the
    50 MeV value keeps ΔN_eff under the cap. Together with
    `heavy_RHN_pass_width` (M_N ≥ 1 GeV) this covers M_N ≥ 50 MeV;
    the gap is closed. -/
theorem heavy_RHN_pass_never_thermalized (r : ℝ) (hr : r ≤ freezeIn50.value) :
    passesNeff (dNeff_RHN_freezeIn r) := by
  have h50 : freezeIn50.value = 0.0159 := rfl
  have hcap : dNeff_max.value = 0.17 := rfl
  unfold passesNeff dNeff_RHN_freezeIn
  rw [h50] at hr
  rw [hcap]
  linarith [hr]

/-- The NA64 threshold follows from the width: with the NN channel closed
    (M_N ≥ 50 MeV), Br_inv = 0.60, and epsThreshold is exactly
    3.3e-5·√0.60/0.3028. -/
theorem na64_threshold_from_width (M_N : ℝ) (hMN : 0.05 ≤ M_N) :
    epsThreshold = 3.3e-5 * Real.sqrt (brInvWidth gB.value mB.value M_N) / eCharge := by
  have hhalf : mB.value / 2 ≤ M_N := by
    have hmB : mB.value = 0.1 := by unfold mB; norm_num
    linarith
  have hbr := brinv_heavy gB.value mB.value M_N (by unfold gB; norm_num)
    (by unfold mB; norm_num) hhalf
  rw [hbr]
  rfl

/-! ## Scalar 'glue': could two N's bind? (user's question, Nov 9)

The Z' cannot bind two N's: its coupling is ten orders too weak, and
for Majorana N's the vector part vanishes (only the axial part survives,
which can attract in the spin-singlet channel — so the obstacle is size,
not sign). But a scalar mediator φ with Yukawa coupling y to N gives
V(r) = −α e^{−m_φ r}/r with α = y²/(4π), which is always attractive.
The ground state of that Yukawa problem was solved numerically
(rhn_bound.py, finite differences, validated against the Coulomb limit
E_0 = −α²M_N/4 to ~0.1% and against the textbook critical value
α·M_N/m_φ ≈ 1.68 at m_φ = M_N). The critical coupling y_crit(m_φ)
below is what a glue would need; the model's own candidates (the
symmetron, gravity, the Z' axial channel) are recorded underneath, and
all fall short by many orders of magnitude. A bound state, if one
existed, would weigh 2M_N − E_bind, not 2M_N. -/

/-- Scalar-glue fine-structure constant α = y²/(4π). -/
def glueAlpha (y : ℝ) : ℝ := y ^ 2 / (4 * Real.pi)

/-- Bound-state mass: two N's minus the binding energy. -/
def boundMass (M_N E_bind : ℝ) : ℝ := 2 * M_N - E_bind

/-- [COMPUTED] Critical glue coupling for N-N binding, m_φ = 0.1 MeV. -/
def glueYcrit01 : Input := ⟨0.205, .computed, "rhn_bound.py: y_crit for N-N binding, m_phi = 0.1 MeV"⟩
/-- [COMPUTED] Critical glue coupling, m_φ = 1 MeV. -/
def glueYcrit1 : Input := ⟨0.652, .computed, "rhn_bound.py: y_crit for N-N binding, m_phi = 1 MeV"⟩
/-- [COMPUTED] Critical glue coupling, m_φ = 10 MeV. -/
def glueYcrit10 : Input := ⟨2.068, .computed, "rhn_bound.py: y_crit for N-N binding, m_phi = 10 MeV"⟩
/-- [COMPUTED] Critical glue coupling, m_φ = 50 MeV. -/
def glueYcrit50 : Input := ⟨4.616, .computed, "rhn_bound.py: y_crit for N-N binding, m_phi = 50 MeV"⟩
/-- [COMPUTED] Critical glue coupling, m_φ = 100 MeV. -/
def glueYcrit100 : Input := ⟨6.539, .computed, "rhn_bound.py: y_crit for N-N binding, m_phi = 100 MeV"⟩

/-- [COMPUTED] Binding energy (GeV) at the benchmark y = 1, m_φ = 1 MeV
    (0.023 MeV). -/
def glueEBind1 : Input := ⟨2.3e-5, .computed, "rhn_bound.py: E_bind, y = 1, m_phi = 1 MeV"⟩
/-- [COMPUTED] Binding energy (GeV) at y = 2.5, m_φ = 10 MeV (0.270 MeV). -/
def glueEBind10 : Input := ⟨2.7e-4, .computed, "rhn_bound.py: E_bind, y = 2.5, m_phi = 10 MeV"⟩
/-- [COMPUTED] Binding energy (GeV) at y = 5, m_φ = 50 MeV (0.926 MeV). -/
def glueEBind50 : Input := ⟨9.26e-4, .computed, "rhn_bound.py: E_bind, y = 5, m_phi = 50 MeV"⟩
/-- [COMPUTED] Binding energy (GeV) at y = 7, m_φ = 100 MeV (2.465 MeV). -/
def glueEBind100 : Input := ⟨2.465e-3, .computed, "rhn_bound.py: E_bind, y = 7, m_phi = 100 MeV"⟩

/-- [COMPUTED] Symmetron binding energy over formation temperature,
    E_bind/T ~ 2.4e-87 (α = 9.7e-44, m_φ = μ = 4.31e-29 eV). -/
def symmEBindOverT : Input := ⟨2.37e-87, .computed, "rhn_bound.py: symmetron E_bind/T for N-N"⟩
/-- [COMPUTED] Gravitational binding energy over formation temperature,
    E_bind/T ~ 7.1e-83 (α_G = 1.68e-41, massless mediator). -/
def gravEBindOverT : Input := ⟨7.05e-83, .computed, "rhn_bound.py: gravitational E_bind/T for N-N"⟩
/-- [COMPUTED] Z' axial channel: fraction of the way to the critical
    coupling, (α_B·M_N/m_B)/1.68 = 2.58e-11. -/
def zprimeGlueRatio : Input := ⟨2.58e-11, .computed, "rhn_bound.py: Z-prime axial channel vs critical coupling"⟩

/-- Heavier glue needs a stronger coupling to bind. -/
theorem glueYcrit_mono :
    glueYcrit01.value < glueYcrit1.value ∧
    glueYcrit1.value < glueYcrit10.value ∧
    glueYcrit10.value < glueYcrit50.value ∧
    glueYcrit50.value < glueYcrit100.value := by
  unfold glueYcrit01 glueYcrit1 glueYcrit10 glueYcrit50 glueYcrit100; norm_num

/-- A light (1 MeV) glue binds at ordinary coupling: y_crit < 1. -/
theorem glueYcrit1_lt_one : glueYcrit1.value < 1 := by
  unfold glueYcrit1; norm_num

/-- A heavy (100 MeV) glue needs strong coupling: y_crit > 6. -/
theorem glueYcrit100_gt_six : 6 < glueYcrit100.value := by
  unfold glueYcrit100; norm_num

/-- Any bound state is lighter than two free N's, by the binding energy. -/
theorem boundMass_lt (M_N E : ℝ) (hE : 0 < E) :
    boundMass M_N E < 2 * M_N := by
  unfold boundMass; linarith

/-- At the benchmark (y = 1, m_φ = 1 MeV) the bound state weighs
    99.977 MeV, not 100 MeV. -/
theorem boundMass_1MeV : boundMass 0.05 glueEBind1.value = 0.099977 := by
  unfold boundMass glueEBind1; norm_num

/-- The symmetron already in the model cannot bind N's: its binding
    energy is 87 orders below the formation temperature. -/
theorem symm_no_surviving_bound : symmEBindOverT.value < 1 := by
  unfold symmEBindOverT; norm_num

/-- Gravity cannot bind N's either: its binding energy is 83 orders
    below the formation temperature (Bohr radius ~1e26 m). -/
theorem grav_no_surviving_bound : gravEBindOverT.value < 1 := by
  unfold gravEBindOverT; norm_num

/-- The Z' axial channel is 11 orders short of the critical coupling. -/
theorem zprime_no_bind : zprimeGlueRatio.value < 1 := by
  unfold zprimeGlueRatio; norm_num

end
end JVGPhysicsProver.Models.RHNWidth
