import JVGPhysicsProver.Validated.Halo.Cell

/-!
# Halo certificates H3d: the far tail as one polynomial in s = 1/r (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Beyond the last node the trial field is ψ(r) = T(1/r) for a polynomial T. With s = 1/r,
ψ' = −s² T'(s) and ψ'' = s⁴ T''(s) + 2 s³ T'(s). `tailQ` builds a polynomial Q in s with
  Q(s) = E β³ s² · res(1/s, T, −s² T', s⁴ T'' + 2 s³ T'),
β = 1 + b_h s, E = (1 + r_s s)² (1 + a_b s)³ (`pe_tailQ`), so the sign of Q on (0, 1/R] is
the sign of the same residual `Cst.res` used on the cells.
-/

namespace JVGPhysicsProver.Validated.Halo
open JVGPhysicsProver.Validated

/-- The tail polynomial (in s) from T, T', T''. -/
def tailQ (K : Cst) (T T1 T2 : List ℚ) : List ℚ :=
  let β : List ℚ := [1, K.bh]
  let k := 1 + K.σ * K.ε
  let L := padd (psmul k β) [0, K.σ * K.ε * K.ah]
  let L1 : List ℚ := [k * K.bh + K.σ * K.ε * K.ah]
  let G := pmul T L
  let G1 := padd (pmul T1 L) (pmul T L1)
  let G2 := padd (pmul T2 L) (psmul 2 (pmul T1 L1))
  let Rs : List ℚ := [1, K.rs]
  let Ra : List ℚ := [1, K.ab]
  let E := pmul (pmul Rs Rs) (pmul Ra (pmul Ra Ra))
  let s4 : List ℚ := [0, 0, 0, 0, 1]
  let lap := pmul (pmul E s4) (padd (padd (pmul G2 (pmul β β)) (psmul (-2 * K.bh) (pmul G1 β)))
    (psmul (2 * K.bh ^ 2) G))
  let dens := padd (psmul (K.C1 / K.rc) (pmul [0, 0, 0, 1] (pmul Ra (pmul Ra Ra))))
    (psmul (K.C2 / K.rc) (pmul s4 (pmul Rs Rs)))
  let Gb2 := pmul G (pmul β β)
  let rhs := psmul K.μ2 (padd (padd (pmul dens Gb2) (psmul (-K.v2) (pmul E Gb2))) (pmul E (pmul G (pmul G G))))
  padd lap (psmul (-1) rhs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The algebra behind `pe_tailQ`, over plain reals. -/
theorem tail_alg (μ2 v2 rc C1 C2 rs ab ε σ ah bh s T0 T1 T2 : ℝ) (hs : 0 < s)
    (hw : 0 < 1 + bh * s) (hr : 0 < 1 + rs * s) (hb : 0 < 1 + ab * s) (hrc : rc ≠ 0) :
    (1 + rs * s) ^ 2 * (1 + ab * s) ^ 3 * s ^ 4 *
        ((T2 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s) + 2 * (T1 * ((1 + σ * ε) * bh + σ * ε * ah)))
            * (1 + bh * s) ^ 2
          - 2 * bh * (T1 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s) + T0 * ((1 + σ * ε) * bh + σ * ε * ah))
            * (1 + bh * s)
          + 2 * bh ^ 2 * (T0 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s)))
      - μ2 * ((C1 / rc * s ^ 3 * (1 + ab * s) ^ 3 + C2 / rc * s ^ 4 * (1 + rs * s) ^ 2)
            * (T0 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s)) * (1 + bh * s) ^ 2
          - v2 * ((1 + rs * s) ^ 2 * (1 + ab * s) ^ 3) * (T0 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s))
            * (1 + bh * s) ^ 2
          + (1 + rs * s) ^ 2 * (1 + ab * s) ^ 3 * (T0 * ((1 + σ * ε) * (1 + bh * s) + σ * ε * ah * s)) ^ 3)
    = (1 + rs * s) ^ 2 * (1 + ab * s) ^ 3 * (1 + bh * s) ^ 3 * s ^ 2 *
      (let r := 1 / s
       let m := (1 + σ * ε) + σ * ε * ah / (r + bh)
       let m1 := -(σ * ε * ah) / (r + bh) ^ 2
       let m2 := 2 * (σ * ε * ah) / (r + bh) ^ 3
       let S0 := T0
       let S1 := -(s ^ 2) * T1
       let S2 := s ^ 4 * T2 + 2 * s ^ 3 * T1
       let A := (C1 / (r * (r + rs) ^ 2) + C2 / (r * (r + ab) ^ 3)) / rc - v2
       let u := S0 * m
       let u1 := S1 * m + S0 * m1
       let u2 := S2 * m + 2 * S1 * m1 + S0 * m2
       r ^ 2 * u2 + 2 * r * u1 - μ2 * r ^ 2 * (A * u + u ^ 3)) := by
  have hs0 : s ≠ 0 := hs.ne'
  have e1 : (1 / s + bh : ℝ) = (1 + bh * s) / s := by field_simp
  have e2 : (1 / s + rs : ℝ) = (1 + rs * s) / s := by field_simp
  have e3 : (1 / s + ab : ℝ) = (1 + ab * s) / s := by field_simp
  have h1 := hw.ne'
  have h2 := hr.ne'
  have h3 := hb.ne'
  have h1c : 1 + s * bh ≠ 0 := by rw [mul_comm]; exact h1
  have h2c : 1 + s * rs ≠ 0 := by rw [mul_comm]; exact h2
  have h3c : 1 + s * ab ≠ 0 := by rw [mul_comm]; exact h3
  simp only []
  rw [e1, e2, e3]
  field_simp
  ring

theorem pe_tailQ (K : Cst) (T T1 T2 : List ℚ) (s : ℝ) (hs : 0 < s)
    (hw : 0 < 1 + (K.bh : ℝ) * s) (hr : 0 < 1 + (K.rs : ℝ) * s) (hb : 0 < 1 + (K.ab : ℝ) * s)
    (hrc : (K.rc : ℝ) ≠ 0) :
    pe (tailQ K T T1 T2) s = (1 + (K.rs : ℝ) * s) ^ 2 * (1 + (K.ab : ℝ) * s) ^ 3 *
      (1 + (K.bh : ℝ) * s) ^ 3 * s ^ 2 *
      K.res (1 / s) (pe T s) (-(s ^ 2) * pe T1 s) (s ^ 4 * pe T2 s + 2 * s ^ 3 * pe T1 s) := by
  have e := tail_alg K.μ2 K.v2 K.rc K.C1 K.C2 K.rs K.ab K.ε K.σ K.ah K.bh s (pe T s) (pe T1 s)
    (pe T2 s) hs hw hr hb hrc
  refine Eq.trans ?_ e
  simp only [tailQ, pe_padd, pe_pmul, pe_psmul, pe]
  push_cast
  ring

theorem res_nonneg_of_tailQ (K : Cst) (T T1 T2 : List ℚ) {s : ℝ} (hs : 0 < s)
    (hw : 0 < 1 + (K.bh : ℝ) * s) (hr : 0 < 1 + (K.rs : ℝ) * s) (hb : 0 < 1 + (K.ab : ℝ) * s)
    (hrc : (K.rc : ℝ) ≠ 0) (hQ : 0 ≤ pe (tailQ K T T1 T2) s) :
    0 ≤ K.res (1 / s) (pe T s) (-(s ^ 2) * pe T1 s) (s ^ 4 * pe T2 s + 2 * s ^ 3 * pe T1 s) := by
  rw [pe_tailQ K T T1 T2 s hs hw hr hb hrc] at hQ
  have hpos : 0 < (1 + (K.rs : ℝ) * s) ^ 2 * (1 + (K.ab : ℝ) * s) ^ 3 *
      (1 + (K.bh : ℝ) * s) ^ 3 * s ^ 2 := by positivity
  by_contra hneg; push Not at hneg
  have := mul_neg_of_pos_of_neg hpos hneg; linarith

theorem res_nonpos_of_tailQ (K : Cst) (T T1 T2 : List ℚ) {s : ℝ} (hs : 0 < s)
    (hw : 0 < 1 + (K.bh : ℝ) * s) (hr : 0 < 1 + (K.rs : ℝ) * s) (hb : 0 < 1 + (K.ab : ℝ) * s)
    (hrc : (K.rc : ℝ) ≠ 0) (hQ : pe (tailQ K T T1 T2) s ≤ 0) :
    K.res (1 / s) (pe T s) (-(s ^ 2) * pe T1 s) (s ^ 4 * pe T2 s + 2 * s ^ 3 * pe T1 s) ≤ 0 := by
  rw [pe_tailQ K T T1 T2 s hs hw hr hb hrc] at hQ
  have hpos : 0 < (1 + (K.rs : ℝ) * s) ^ 2 * (1 + (K.ab : ℝ) * s) ^ 3 *
      (1 + (K.bh : ℝ) * s) ^ 3 * s ^ 2 := by positivity
  by_contra hp; push Not at hp
  have := mul_pos hpos hp; linarith

end JVGPhysicsProver.Validated.Halo
