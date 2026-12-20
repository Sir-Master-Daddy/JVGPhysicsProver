import JVGPhysicsProver.Validated.SunField
import JVGPhysicsProver.Theories.Comparison

/-!
# From the Sun's log-slope brackets to its true screening charge (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

`Comparison.profile_charge` puts the true (nonlinear) charge C/(ψ_bg I) between
linCharge(L_U) and linCharge(L_u), the charges of the two linear problems (coefficients
μ²R²(A + 1) and μ²R²A). When the Sun's density obeys μ²R²(A(r) + 1) = K θ(ξ₁ r)³, the first is
the problem of `SunField.logslope` with m = 0 and the second with m = μ²R²; one bracket [Zf, Wf]
covers both log slopes, and linCharge increases with L, so

  linCharge(Zf, I) ≤ C/(ψ_bg I) ≤ linCharge(Wf, I).

`charge_of_logslopes` states this for any brackets; the per-mass brackets are
`SunQ.M*.logslope` (with m = 0 and m = μ²R²).
-/

namespace JVGPhysicsProver.Validated.SunCharge
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.SunField JVGPhysicsProver.Theories
open Set

/-- linCharge(L, I) = L/((1 + L) I) increases with L on L > −1. -/
theorem linCharge_mono {L L' I : ℝ} (hI : 0 < I) (hL : -1 < L) (h : L ≤ L') :
    Comparison.linCharge L I ≤ Comparison.linCharge L' I := by
  unfold Comparison.linCharge
  have h1 : 0 < 1 + L := by linarith
  have h2 : 0 < 1 + L' := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h1 h2, hI]

/-- The true charge from two log-slope brackets. -/
theorem charge_of_logslopes {μ2 ψbg C I Zf Wf : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ A r + 1)
    {ψ P Q : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r)
    (hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3))
    (hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r) (hP0 : P 0 = 0) (hψ1 : ψ 1 ≤ 1)
    {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hqe : ∀ r ∈ Ioo (0 : ℝ) 1, q r = μ2 * r ^ 2 * ((A r + 1) * u r))
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0)
    {U P' Q' : ℝ → ℝ} (hUc : ContinuousOn U (Icc 0 1)) (hP'c : ContinuousOn P' (Icc 0 1))
    (hUd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U (P' r / r ^ 2) r)
    (hP'd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P' (Q' r) r)
    (hQe : ∀ r ∈ Ioo (0 : ℝ) 1, Q' r = μ2 * r ^ 2 * (A r * U r))
    (hUp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < U r) (hP'0 : P' 0 = 0)
    (hψd1 : HasDerivAt ψ (P 1) 1) (hud1 : HasDerivAt u (p 1) 1) (hUd1 : HasDerivAt U (P' 1) 1)
    (hbg : 0 < ψbg) (hI : 0 < I) (hval : ψ 1 = ψbg - C) (hslope : P 1 = C)
    (hZ : 0 < Zf) (hu : Zf ≤ p 1 / u 1 ∧ p 1 / u 1 ≤ Wf)
    (hU : Zf ≤ P' 1 / U 1 ∧ P' 1 / U 1 ≤ Wf) :
    Comparison.linCharge Zf I ≤ C / (ψbg * I) ∧ C / (ψbg * I) ≤ Comparison.linCharge Wf I := by
  obtain ⟨hlo, hhi⟩ := Comparison.profile_charge hμ A hA hψc hPc hψd hPd heq hψp hP0 hψ1 huc hpc
    hud hpd hqe hup hp0 hUc hP'c hUd hP'd hQe hUp hP'0 hψd1 hud1 hUd1 hbg hI hval hslope
    (by linarith [hU.1])
  exact ⟨(linCharge_mono hI (by linarith) hU.1).trans hlo,
    hhi.trans (linCharge_mono hI (by linarith [hu.1]) hu.2)⟩

/-! ## The Sun at one mass: the bundles the per-mass theorems take -/

/-- The n = 3 polytrope Sun: a Lane–Emden solution θ on [0, X ⊇ 7] and its surface ξ₁ = x1,
the first zero of θ. -/
structure Polytrope where
  θ : ℝ → ℝ
  θ1 : ℝ → ℝ
  θ2 : ℝ → ℝ
  X : ℝ
  x1 : ℝ
  le : Validated.LE θ θ1 θ2 X
  hX : 7 ≤ X
  hx0 : 0 ≤ x1
  hz : θ x1 = 0
  hpos : ∀ x ∈ Ico 0 x1, 0 < θ x

/-- The density coefficient of the linear problem at k² = 6Φ/M²: K = k² ξ₁/(3(−θ'(ξ₁))), so
that K θ(ξ₁ r)³ = k² ρ(r)/ρ̄ with r = R/R⊙ (the polytrope has ρ/ρ̄ = ξ₁ θ³/(3(−θ'(ξ₁))), so
K(1) θ³ = ρ/ρ̄; this line said k² ρ/(3ρ̄) before Dec 10, 2026, a comment slip). -/
noncomputable def Polytrope.K (S : Polytrope) (k2 : ℚ) : ℝ := (k2 : ℝ) * S.x1 / (3 * -S.θ1 S.x1)

/-- The surface is the certified one: x1 is the ξ₁ of `LEData.surface` (both are first zeros). -/
theorem Polytrope.cert (S : Polytrope) :
    S.x1 ∈ Ioo (LEData.lo : ℝ) LEData.hi ∧ (LEData.slo : ℝ) ≤ S.θ1 S.x1 ∧
      S.θ1 S.x1 ≤ LEData.shi := by
  obtain ⟨ξ, hξ, h0, hs1, hs2, hp⟩ := LEData.surface S.le S.hX
  have hξ0 : 0 ≤ ξ := SunField.lo_pos.le.trans hξ.1.le
  have : S.x1 = ξ := by
    rcases lt_trichotomy S.x1 ξ with h | h | h
    · exact absurd S.hz (hp _ ⟨S.hx0, h⟩).ne'
    · exact h
    · exact absurd h0 (S.hpos _ ⟨hξ0, h⟩).ne'
  subst this
  exact ⟨hξ, hs1, hs2⟩

theorem Polytrope.K_pos (S : Polytrope) {k2 : ℚ} (hk : 0 < k2) : 0 < S.K k2 := by
  obtain ⟨hx, -, hs⟩ := S.cert
  have hshi : (LEData.shi : ℝ) < 0 := by
    have : LEData.shi < 0 := by decide +kernel
    exact_mod_cast this
  have : (0 : ℝ) < LEData.lo := SunField.lo_pos
  unfold Polytrope.K
  have : (0 : ℝ) < k2 := by exact_mod_cast hk
  apply div_pos (mul_pos this (by linarith [hx.1])) (by linarith)

/-- A positive solution (u, p = r²u') of the linear problem (r²u')' = r² g u on [0, 1]. -/
structure LinSol (g : ℝ → ℝ) where
  u : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  huc : ContinuousOn u (Icc 0 1)
  hpc : ContinuousOn p (Icc 0 1)
  hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r
  hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r
  hq : ∀ r ∈ Ioo (0 : ℝ) 1, q r = r ^ 2 * g r * u r
  hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r
  hp0 : p 0 = 0
  hud1 : HasDerivAt u (p 1) 1

/-- The nonlinear field: μ²R²-scaled equation (r²ψ')' = μ2 r² (A ψ + ψ³) with A + 1 = ρ/ρ_c,
positive, regular at the centre, ψ(1) ≤ 1, ψ(1) = ψ_bg − C, r²ψ'(1) = C. -/
structure Field (μ2 : ℝ) (A : ℝ → ℝ) where
  ψ : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  ψbg : ℝ
  C : ℝ
  hψc : ContinuousOn ψ (Icc 0 1)
  hPc : ContinuousOn P (Icc 0 1)
  hψd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (P r / r ^ 2) r
  hPd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (Q r) r
  heq : ∀ r ∈ Ioo (0 : ℝ) 1, Q r = μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3)
  hψp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ψ r
  hP0 : P 0 = 0
  hψ1 : ψ 1 ≤ 1
  hψd1 : HasDerivAt ψ (P 1) 1
  hbg : 0 < ψbg
  hval : ψ 1 = ψbg - C
  hslope : P 1 = C

/-- The log-slope bracket for any 0 ≤ m ≤ m2, from a per-mass certificate. -/
theorem bracket (S : Polytrope) {k2 Klo Khi m2 u0 Wf Zf : ℚ}
    {segs : List (List SCell × ℚ × ℚ × ℚ)} (hhead : headOK k2 Klo Khi m2 u0 = true)
    (hsegs : segsOK Khi Klo m2 Wf Zf u0 (Khi * u0 / 3) 0 segs) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m ≤ m2) {g : ℝ → ℝ} (hg : ∀ r, g r = S.K k2 * S.θ (S.x1 * r) ^ 3 - m)
    (v : LinSol g) : (Zf : ℝ) ≤ v.p 1 / v.u 1 ∧ v.p 1 / v.u 1 ≤ Wf := by
  obtain ⟨hx, hs1, hs2⟩ := S.cert
  exact SunField.logslope S.le S.hX hx S.hz ⟨hs1, hs2⟩ S.hpos hhead hsegs hm0 hm v.huc v.hpc
    v.hud v.hpd (fun r hr => by rw [v.hq r hr, hg]; rfl) v.hup v.hp0

/-- **The charge the solver reports** (`Q_polytrope`: the linear problem with ρ, normalization
I = k²/3) lies in [linCharge(Zf), linCharge(Wf)]. -/
theorem solver_charge (S : Polytrope) {k2 Klo Khi m2 u0 Wf Zf : ℚ}
    {segs : List (List SCell × ℚ × ℚ × ℚ)} (hhead : headOK k2 Klo Khi m2 u0 = true)
    (hsegs : segsOK Khi Klo m2 Wf Zf u0 (Khi * u0 / 3) 0 segs) (hk : 0 < k2) (hZ : 0 < Zf)
    (hm2 : 0 ≤ m2) (u : LinSol fun r => S.K k2 * S.θ (S.x1 * r) ^ 3) :
    Comparison.linCharge Zf ((k2 : ℝ) / 3) ≤ Comparison.linCharge (u.p 1 / u.u 1) ((k2 : ℝ) / 3) ∧
      Comparison.linCharge (u.p 1 / u.u 1) ((k2 : ℝ) / 3) ≤
        Comparison.linCharge Wf ((k2 : ℝ) / 3) := by
  obtain ⟨h1, h2⟩ := bracket S hhead hsegs le_rfl (by exact_mod_cast hm2)
    (fun r => (sub_zero _).symm) u
  have hI : (0 : ℝ) < k2 / 3 := by have : (0 : ℝ) < k2 := by exact_mod_cast hk
                                   positivity
  have hZ' : (0 : ℝ) < Zf := by exact_mod_cast hZ
  exact ⟨linCharge_mono hI (by linarith) h1, linCharge_mono hI (by linarith) h2⟩

/-- **The true charge** of the Sun's nonlinear field lies in [linCharge(Zf), linCharge(Wf)] when
its density obeys μ2 (A + 1) = K θ(ξ₁ r)³ with 0 < μ2 ≤ m2, given positive solutions u, U of the
two linear problems (with ρ and with ρ − ρ_c). -/
theorem true_charge (S : Polytrope) {k2 Klo Khi m2 u0 Wf Zf : ℚ}
    {segs : List (List SCell × ℚ × ℚ × ℚ)} (hhead : headOK k2 Klo Khi m2 u0 = true)
    (hsegs : segsOK Khi Klo m2 Wf Zf u0 (Khi * u0 / 3) 0 segs) (hk : 0 < k2) (hZ : 0 < Zf)
    {μ2 : ℝ} (hμ : 0 < μ2) (hμm : μ2 ≤ m2) {A : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, μ2 * (A r + 1) = S.K k2 * S.θ (S.x1 * r) ^ 3)
    (F : Field μ2 A) (u : LinSol fun r => S.K k2 * S.θ (S.x1 * r) ^ 3)
    (U : LinSol fun r => S.K k2 * S.θ (S.x1 * r) ^ 3 - μ2) :
    Comparison.linCharge Zf ((k2 : ℝ) / 3) ≤ F.C / (F.ψbg * ((k2 : ℝ) / 3)) ∧
      F.C / (F.ψbg * ((k2 : ℝ) / 3)) ≤ Comparison.linCharge Wf ((k2 : ℝ) / 3) := by
  have hu := bracket S hhead hsegs le_rfl (hμ.le.trans hμm) (fun r => (sub_zero _).symm) u
  have hU := bracket S hhead hsegs hμ.le hμm (fun r => rfl) U
  have hK := S.K_pos hk
  have hx1 : 0 < S.x1 := SunField.lo_pos.trans S.cert.1.1
  have hA0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ A r + 1 := by
    intro r hr
    have hθ : 0 < S.θ (S.x1 * r) :=
      S.hpos _ ⟨mul_nonneg S.hx0 hr.1.le, mul_lt_of_lt_one_right hx1 hr.2⟩
    have : 0 ≤ μ2 * (A r + 1) := by rw [hA r hr]; positivity
    by_contra h; push Not at h; nlinarith
  have hI : (0 : ℝ) < k2 / 3 := by have : (0 : ℝ) < k2 := by exact_mod_cast hk
                                   positivity
  exact charge_of_logslopes hμ A hA0 F.hψc F.hPc F.hψd F.hPd F.heq F.hψp F.hP0 F.hψ1
    u.huc u.hpc u.hud u.hpd (fun r hr => by rw [u.hq r hr, ← hA r hr]; ring) u.hup u.hp0
    U.huc U.hpc U.hud U.hpd (fun r hr => by
      rw [U.hq r hr, ← hA r hr]; ring) U.hup U.hp0
    F.hψd1 u.hud1 U.hud1 F.hbg hI F.hval F.hslope (by exact_mod_cast hZ) hu hU

end JVGPhysicsProver.Validated.SunCharge
