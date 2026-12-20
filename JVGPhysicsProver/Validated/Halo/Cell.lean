import JVGPhysicsProver.Validated.Halo.Spline

/-!
# Halo certificates H3d: one cell's inequality as one polynomial (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

On a cell r = a + t the trial field is a polynomial S(t) (with S' and S'' the polynomials
`pd`, `pd ∘ pd`). The certificate's field is u = S · m with the multiplier
m = (1 + σε) + σ ε a_h/(r + b_h)  (σ = −1: floor; σ = +1: ceiling).
The density is A(r) = (C₁/(r (r + r_s)²) + C₂/(r (r + a_b)³))/ρ_c − v².

`cellQ` builds, with list arithmetic only, a polynomial Q in t such that
  Q(t) = D W³ / r · [ r² u'' + 2 r u' − μ² r² (A u + u³) ],
W = r + b_h, D = (r + r_s)²(r + a_b)³ (`pe_cellQ`). So Q ≥ 0 on the cell is exactly the
subsolution inequality there (`sub_of_cellQ`), and −Q ≥ 0 the supersolution one.
`tailQ` does the same for r ≥ R in the variable s = 1/r.
-/

namespace JVGPhysicsProver.Validated.Halo
open JVGPhysicsProver.Validated

/-- Model and certificate constants (all rational). -/
structure Cst where
  μ2 : ℚ
  v2 : ℚ
  rc : ℚ
  C1 : ℚ
  C2 : ℚ
  rs : ℚ
  ab : ℚ
  ε : ℚ
  σ : ℚ
  ah : ℚ
  bh : ℚ

/-- The density term A(r) of the certificate's constants. -/
noncomputable def Cst.A (K : Cst) (r : ℝ) : ℝ :=
  ((K.C1 : ℝ) / (r * (r + K.rs) ^ 2) + (K.C2 : ℝ) / (r * (r + K.ab) ^ 3)) / K.rc - K.v2

/-- The multiplier m and its first two derivatives. -/
noncomputable def Cst.m (K : Cst) (r : ℝ) : ℝ := (1 + K.σ * K.ε) + K.σ * K.ε * K.ah / (r + K.bh)
noncomputable def Cst.m1 (K : Cst) (r : ℝ) : ℝ := -(K.σ * K.ε * K.ah) / (r + K.bh) ^ 2
noncomputable def Cst.m2 (K : Cst) (r : ℝ) : ℝ := 2 * (K.σ * K.ε * K.ah) / (r + K.bh) ^ 3

/-- The inequality residual: r² u'' + 2 r u' − μ² r² (A u + u³) for u = S m. -/
noncomputable def Cst.res (K : Cst) (r S0 S1 S2 : ℝ) : ℝ :=
  let u := S0 * K.m r
  let u1 := S1 * K.m r + S0 * K.m1 r
  let u2 := S2 * K.m r + 2 * S1 * K.m1 r + S0 * K.m2 r
  r ^ 2 * u2 + 2 * r * u1 - K.μ2 * r ^ 2 * (K.A r * u + u ^ 3)

/-- The cell polynomial (in t = r − a) from S, S', S''. -/
def cellQ (K : Cst) (a : ℚ) (c c1 c2 : List ℚ) : List ℚ :=
  let R : List ℚ := [a, 1]
  let W : List ℚ := [a + K.bh, 1]
  let k := 1 + K.σ * K.ε
  let L := padd (psmul k W) [K.σ * K.ε * K.ah]
  let g := pmul c L
  let g1 := padd (pmul c1 L) (psmul k c)
  let g2 := padd (pmul c2 L) (psmul (2 * k) c1)
  let U1 := pmul (padd (pmul g1 W) (psmul (-1) g)) W
  let U2 := padd (padd (pmul g2 (pmul W W)) (psmul (-2) (pmul g1 W))) (psmul 2 g)
  let Rs := [a + K.rs, 1]
  let Ra := [a + K.ab, 1]
  let D := pmul (pmul Rs Rs) (pmul Ra (pmul Ra Ra))
  let rAD := padd (padd (psmul (K.C1 / K.rc) (pmul Ra (pmul Ra Ra))) (psmul (K.C2 / K.rc) (pmul Rs Rs)))
    (psmul (-K.v2) (pmul R D))
  let lhs := pmul D (padd (pmul R U2) (psmul 2 U1))
  let rhs := psmul K.μ2 (padd (pmul rAD (pmul g (pmul W W))) (pmul (pmul R D) (pmul g (pmul g g))))
  padd lhs (psmul (-1) rhs)

theorem pe_cellQ (K : Cst) (a : ℚ) (c c1 c2 : List ℚ) (t : ℝ) (hr : 0 < (a : ℝ) + t)
    (hw : 0 < (a : ℝ) + t + K.bh) (hs : 0 < (a : ℝ) + t + K.rs) (hb : 0 < (a : ℝ) + t + K.ab)
    (hrc : (K.rc : ℝ) ≠ 0) :
    pe (cellQ K a c c1 c2) t = ((a : ℝ) + t + K.rs) ^ 2 * ((a : ℝ) + t + K.ab) ^ 3 *
      ((a : ℝ) + t + K.bh) ^ 3 / ((a : ℝ) + t) *
      K.res ((a : ℝ) + t) (pe c t) (pe c1 t) (pe c2 t) := by
  simp only [cellQ, pe_padd, pe_pmul, pe_psmul, pe, Cst.res, Cst.A, Cst.m, Cst.m1, Cst.m2]
  push_cast
  field_simp
  ring

/-- A nonnegative cell polynomial gives the subsolution inequality at that radius. -/
theorem res_nonneg_of_cellQ (K : Cst) (a : ℚ) (c c1 c2 : List ℚ) {t : ℝ} (hr : 0 < (a : ℝ) + t)
    (hw : 0 < (a : ℝ) + t + K.bh) (hs : 0 < (a : ℝ) + t + K.rs) (hb : 0 < (a : ℝ) + t + K.ab)
    (hrc : (K.rc : ℝ) ≠ 0) (hQ : 0 ≤ pe (cellQ K a c c1 c2) t) :
    0 ≤ K.res ((a : ℝ) + t) (pe c t) (pe c1 t) (pe c2 t) := by
  rw [pe_cellQ K a c c1 c2 t hr hw hs hb hrc] at hQ
  have hpos : 0 < ((a : ℝ) + t + K.rs) ^ 2 * ((a : ℝ) + t + K.ab) ^ 3 *
      ((a : ℝ) + t + K.bh) ^ 3 / ((a : ℝ) + t) := by positivity
  by_contra hneg; push Not at hneg
  have := mul_neg_of_pos_of_neg hpos hneg; linarith

/-- A nonpositive cell polynomial gives the supersolution inequality. -/
theorem res_nonpos_of_cellQ (K : Cst) (a : ℚ) (c c1 c2 : List ℚ) {t : ℝ} (hr : 0 < (a : ℝ) + t)
    (hw : 0 < (a : ℝ) + t + K.bh) (hs : 0 < (a : ℝ) + t + K.rs) (hb : 0 < (a : ℝ) + t + K.ab)
    (hrc : (K.rc : ℝ) ≠ 0) (hQ : pe (cellQ K a c c1 c2) t ≤ 0) :
    K.res ((a : ℝ) + t) (pe c t) (pe c1 t) (pe c2 t) ≤ 0 := by
  rw [pe_cellQ K a c c1 c2 t hr hw hs hb hrc] at hQ
  have hpos : 0 < ((a : ℝ) + t + K.rs) ^ 2 * ((a : ℝ) + t + K.ab) ^ 3 *
      ((a : ℝ) + t + K.bh) ^ 3 / ((a : ℝ) + t) := by positivity
  by_contra hp; push Not at hp
  have := mul_pos hpos hp; linarith

end JVGPhysicsProver.Validated.Halo
