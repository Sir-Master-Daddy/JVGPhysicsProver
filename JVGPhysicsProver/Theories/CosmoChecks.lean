import JVGPhysicsProver.Theories.SolarSystemTests

/-!
# Domain walls, the size of λ, and the Solar System margins at every map point (Dec 3, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

Inputs (natural units, GeV): the reduced Planck mass, H₀ = 70 km/s/Mpc, 1 kpc⁻¹, and the solver's
mass scale μ(m, ρ_c) = (1/148.37 kpc) √(ρ_c/300 ρ_crit,0) (10⁻³/m), with m = M/M_Pl.

**Domain walls.** Wall tension σ = 2φ₀²/(3λ₀) with λ₀ = 1/(√2 μ) (Llinares & Pogosian 2014) and
φ₀ = β m² M_Pl (`wall_tension_eq`), so σ = (2√2/3) β² m⁴ M_Pl² μ; horizon-size walls perturb the CMB by
δT/T ~ σ/(4 M_Pl² H₀) (Zel'dovich, Kobzarev & Okun 1975), which is `wallDT` (`wallDT_eq`).

**The quartic.** λ = μ²/φ₀² = μ²/(β² m⁴ M_Pl²) (`lam_eq`).

**Solar System margins.** With Q_p = 1 (over-strict): every b up to F·U passes Mercury's perihelion
test, so its limit is at least F times the map's; `kOrbit` is the satellite-minus-Moon pull
2ψ²Q⊕(1 − Q☾) for the Earth–Moon Kepler bound 10⁻⁸ (Overduin, Mitcham & Warecki 2014, Table 1).

`MapPoints/CosmoNN.lean` (scripts/gen_cosmo.py) applies these at every point.
-/

namespace JVGPhysicsProver.Theories.CosmoChecks
open JVGPhysicsProver JVGPhysicsProver.Theories.ProfileLimit JVGPhysicsProver.Theories.SolarSystemTests
noncomputable section

/-- [GRAY] Reduced Planck mass, GeV. -/
def M_PL : ℝ := 2.435e18
/-- [GRAY] H₀ = 70 km/s/Mpc in GeV (H₀ = h × 2.1332 × 10⁻⁴² GeV). -/
def H0 : ℝ := 0.70 * 2.1332e-42
/-- [GRAY] 1/kpc in GeV (ħc = 1.9733 × 10⁻¹⁶ GeV m, 1 kpc = 3.0857 × 10¹⁹ m). -/
def invKpc : ℝ := 1.9733e-16 / 3.0857e19
/-- [COMPUTED] The solver's μ at (m, ρ_c), GeV (solvers/benchmark_select.py). -/
def muGeV (m rc : ℝ) : ℝ := (1 / 148.37) * Real.sqrt (rc / 300) * (1e-3 / m) * invKpc

/-- σ = 2φ₀²/(3λ₀) with λ₀ = 1/(√2 μ) and φ₀ = β m² M_Pl, written with b = β². -/
def wallTension (b m rc : ℝ) : ℝ := 2 * Real.sqrt 2 / 3 * b * m ^ 4 * M_PL ^ 2 * muGeV m rc
/-- δT/T of a horizon-size wall network. -/
def wallDT (b m rc : ℝ) : ℝ := Real.sqrt 2 / 6 * b * m ^ 4 * muGeV m rc / H0
/-- λ = μ²/φ₀² with φ₀² = b m⁴ M_Pl². -/
def quartic (b m rc : ℝ) : ℝ := muGeV m rc ^ 2 / (b * m ^ 4 * M_PL ^ 2)
/-- Satellite-minus-Moon pull toward the Earth per unit b. -/
def kOrbit (P : Point) : ℝ := 2 * P.psi ^ 2 * P.Qe * (1 - P.Qm)

theorem wall_tension_eq (beta m rc : ℝ) (hm : 0 < m) (hmu : 0 < muGeV m rc) :
    let phi0 := beta * m ^ 2 * M_PL
    let lam0 := 1 / (Real.sqrt 2 * muGeV m rc)
    2 * phi0 ^ 2 / (3 * lam0) = wallTension (beta ^ 2) m rc := by
  simp only [wallTension]
  field_simp

theorem wallDT_eq (b m rc : ℝ) : wallTension b m rc / (4 * M_PL ^ 2 * H0) = wallDT b m rc := by
  simp only [wallTension, wallDT, M_PL, H0]
  field_simp
  ring

theorem lam_eq (beta m rc : ℝ) : muGeV m rc ^ 2 / (beta * m ^ 2 * M_PL) ^ 2 = quartic (beta ^ 2) m rc := by
  simp only [quartic]
  ring

theorem sqrt_le_of_sq {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s ^ 2) : Real.sqrt x ≤ s :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hs)

theorem le_sqrt_of_sq {x s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 ≤ x) : s ≤ Real.sqrt x :=
  (Real.sqrt_sq hs).symm.trans_le (Real.sqrt_le_sqrt h)

/-- Upper bound on δT/T for every b < U, from rational upper bounds s2 ≥ √2 and sr ≥ √(ρ_c/300). -/
theorem wallDT_lt {b U m rc s2 sr cap : ℝ} (hm : 0 < m) (hU0 : 0 < U) (hU : b < U)
    (hs2 : 0 < s2) (h2 : 2 ≤ s2 ^ 2) (hsr : 0 < sr) (hr : rc / 300 ≤ sr ^ 2)
    (hcap : s2 / 6 * U * m ^ 4 * ((1 / 148.37) * sr * (1e-3 / m) * invKpc) / H0 ≤ cap) :
    wallDT b m rc < cap := by
  have a2 := sqrt_le_of_sq hs2.le h2
  have ar := sqrt_le_of_sq hsr.le hr
  set K := Real.sqrt 2 / 6 * m ^ 4 * ((1 / 148.37) * Real.sqrt (rc / 300) * (1e-3 / m) * invKpc) / H0 with hKdef
  set K' := s2 / 6 * m ^ 4 * ((1 / 148.37) * sr * (1e-3 / m) * invKpc) / H0 with hK'def
  have hK : K ≤ K' := by simp only [hKdef, hK'def, invKpc, H0]; gcongr
  have hK0 : 0 ≤ K := by simp only [hKdef, invKpc, H0]; positivity
  have hK'0 : 0 < K' := by simp only [hK'def, invKpc, H0]; positivity
  have e : wallDT b m rc = b * K := by simp only [wallDT, muGeV, hKdef]; ring
  have e2 : s2 / 6 * U * m ^ 4 * ((1 / 148.37) * sr * (1e-3 / m) * invKpc) / H0 = U * K' := by
    simp only [hK'def]; ring
  rw [e]; rw [e2] at hcap
  rcases le_or_gt b 0 with hb | hb
  · calc b * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hK0
      _ < U * K' := by positivity
      _ ≤ cap := hcap
  · calc b * K ≤ b * K' := mul_le_mul_of_nonneg_left hK hb.le
      _ < U * K' := mul_lt_mul_of_pos_right hU hK'0
      _ ≤ cap := hcap

/-- Lower bound on δT/T at a coupling b ≥ L, from rational lower bounds s2 ≤ √2 and sr ≤ √(ρ_c/300). -/
theorem wallDT_gt {b L m rc s2 sr lo : ℝ} (hm : 0 < m) (hL : L ≤ b)
    (hs2 : 0 ≤ s2) (h2 : s2 ^ 2 ≤ 2) (hsr : 0 ≤ sr) (hr : sr ^ 2 ≤ rc / 300) (hL0 : 0 ≤ L)
    (hlo : lo ≤ s2 / 6 * L * m ^ 4 * ((1 / 148.37) * sr * (1e-3 / m) * invKpc) / H0) :
    lo ≤ wallDT b m rc := by
  have a2 := le_sqrt_of_sq hs2 h2
  have ar := le_sqrt_of_sq hsr hr
  have hb : 0 ≤ b := hL0.trans hL
  refine hlo.trans ?_
  simp only [wallDT, muGeV, invKpc, H0]
  gcongr

/-- Bounds on λ for every coupling L ≤ b < U. -/
theorem lam_bounds {b L U m rc lo hi : ℝ} (hm : 0 < m) (hrc : 0 ≤ rc) (hL0 : 0 < L) (hL : L ≤ b) (hU : b < U)
    (hlo0 : 0 < lo)
    (hlo : lo * (U * m ^ 4 * M_PL ^ 2) ≤ (1 / 148.37) ^ 2 * (rc / 300) * (1e-3 / m) ^ 2 * invKpc ^ 2)
    (hhi : (1 / 148.37) ^ 2 * (rc / 300) * (1e-3 / m) ^ 2 * invKpc ^ 2 < hi * (L * m ^ 4 * M_PL ^ 2)) :
    lo < quartic b m rc ∧ quartic b m rc < hi := by
  have hb : 0 < b := lt_of_lt_of_le hL0 hL
  have hmu : muGeV m rc ^ 2 = (1 / 148.37) ^ 2 * (rc / 300) * (1e-3 / m) ^ 2 * invKpc ^ 2 := by
    simp only [muGeV]
    rw [show (1 / 148.37 * Real.sqrt (rc / 300) * (1e-3 / m) * invKpc) ^ 2
        = (1 / 148.37) ^ 2 * (Real.sqrt (rc / 300)) ^ 2 * (1e-3 / m) ^ 2 * invKpc ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
  have hD : 0 < b * m ^ 4 * M_PL ^ 2 := by simp only [M_PL]; positivity
  simp only [quartic, hmu]
  constructor
  · rw [lt_div_iff₀ hD]
    calc lo * (b * m ^ 4 * M_PL ^ 2) < lo * (U * m ^ 4 * M_PL ^ 2) := by
          apply mul_lt_mul_of_pos_left _ hlo0; simp only [M_PL]; gcongr
      _ ≤ _ := hlo
  · rw [div_lt_iff₀ hD]
    calc _ < hi * (L * m ^ 4 * M_PL ^ 2) := hhi
      _ ≤ hi * (b * m ^ 4 * M_PL ^ 2) := by
          have : 0 < hi := by
            by_contra h; push Not at h
            have : hi * (L * m ^ 4 * M_PL ^ 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg h (by simp only [M_PL]; positivity)
            have : 0 ≤ (1 / 148.37) ^ 2 * (rc / 300) * (1e-3 / m) ^ 2 * invKpc ^ 2 := by
              simp only [invKpc]; positivity
            linarith
          apply mul_le_mul_of_nonneg_left _ this.le; simp only [M_PL]; gcongr

/-- Solar System margins at one point, given its proved upper limit U: every b ≤ F U passes the
    perihelion test, the planetary and Earth-orbit pulls at G U and H U stay inside their bounds, and
    β_PPN − 1 stays below c at every coupling below U. -/
theorem margins_of_upper {P : Point} {m U F G H c : ℝ}
    (hk : 0 < kBeta P m) (hF : kBeta P m * (F * U) ≤ 4.2e-5)
    (hG : kPlanet P * (G * U) ≤ deltaEarth) (hH : kOrbit P * (H * U) ≤ 1e-8)
    (hc : kBeta P m * U ≤ c) :
    (∀ b, 0 ≤ b → b ≤ F * U → dchi2 (one (kBeta P m) betaPPN) b ≤ T95.value) ∧
    kPlanet P * (G * U) ≤ deltaEarth ∧ kOrbit P * (H * U) ≤ 1e-8 ∧
    (∀ b, b < U → kBeta P m * b < c) :=
  ⟨fun b hb hbU => perihelion_passes hk hb ((mul_le_mul_of_nonneg_left hbU hk.le).trans hF), hG, hH,
   fun b hb => (mul_lt_mul_of_pos_left hb hk).trans_le hc⟩

/-- [GRAY] Ultra-high vacuum, 10⁻¹⁰ Pa of N₂ at 293 K, in g cm⁻³ (n = p/k_B T times the N₂ mass). -/
def rhoUHV : ℝ := 1e-10 / (1.380649e-23 * 293) * 4.652e-26 * 1e-3
/-- [GRAY] Critical density today, g cm⁻³ (h = 0.70). -/
def rhoCrit : ℝ := 9.204e-30

/-- The densest ρ_c on the map, 1000 ρ_crit,0, is about 9 × 10⁻²⁷ g cm⁻³, and an ultra-high vacuum is
    more than 10⁸ times denser, so the field is pinned at zero inside any laboratory apparatus. -/
theorem lab_blind : 9e-27 < 1000 * rhoCrit ∧ 1000 * rhoCrit < 1e-26 ∧ 1e8 * (1000 * rhoCrit) < rhoUHV := by
  norm_num [rhoUHV, rhoCrit]

end
end JVGPhysicsProver.Theories.CosmoChecks
