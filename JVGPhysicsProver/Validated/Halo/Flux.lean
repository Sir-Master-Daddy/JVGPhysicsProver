import JVGPhysicsProver.Validated.Halo.Assemble
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Halo certificates H5a: bounds on the flux p = r²ψ' from the trial field (Dec 19, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The force a halo exerts needs ψ' as well as ψ. In flux form p(0) = 0 and p' = g with
g = μ² r² (A ψ + ψ³). Where A ≥ 0, the sandwich u ≤ ψ ≤ U and the density brackets give
  μ² r² (A_lo u + u³) ≤ g ≤ μ² r² (A_hi U + U³)            (`g_between`).
A trial flux P = κ r² S' (S the joined trial field, κ = 1 ∓ δ) with P' below (above) that
bound on (0, R) then lies below (above) p on [0, R] (`le_of_deriv_le`), because both start at 0.

`fluxQ` builds, with list arithmetic only, the polynomial in t whose sign on a cell is the
sign of `Cst.fres` = κ (r² S'' + 2 r S') − μ² r² (A u + u³), u = S · m (`pe_fluxQ`); it is
`Cell.cellQ` with the derivative part replaced. `fluxCellB` checks a cell only if it starts
at or before R (cells past R are skipped: the bound is only claimed on (0, R]), and
`fres_of_cert` turns the per-cell checks into the sign of `fres` at every r in (0, R].
-/

namespace JVGPhysicsProver.Validated.Halo
open JVGPhysicsProver.Validated Set

/-- The flux inequality residual: κ (r² S'' + 2 r S') − μ² r² (A u + u³), u = S · m. -/
noncomputable def Cst.fres (K : Cst) (κ : ℚ) (r S0 S1 S2 : ℝ) : ℝ :=
  κ * (r ^ 2 * S2 + 2 * r * S1) - K.μ2 * r ^ 2 * (K.A r * (S0 * K.m r) + (S0 * K.m r) ^ 3)

/-- The flux cell polynomial (in t = r − a) from S, S', S''. -/
def fluxQ (K : Cst) (κ a : ℚ) (c c1 c2 : List ℚ) : List ℚ :=
  let R : List ℚ := [a, 1]
  let W : List ℚ := [a + K.bh, 1]
  let k := 1 + K.σ * K.ε
  let L := padd (psmul k W) [K.σ * K.ε * K.ah]
  let g := pmul c L
  let Rs := [a + K.rs, 1]
  let Ra := [a + K.ab, 1]
  let D := pmul (pmul Rs Rs) (pmul Ra (pmul Ra Ra))
  let rAD := padd (padd (psmul (K.C1 / K.rc) (pmul Ra (pmul Ra Ra))) (psmul (K.C2 / K.rc) (pmul Rs Rs)))
    (psmul (-K.v2) (pmul R D))
  let lhs := pmul D (pmul (pmul W (pmul W W)) (psmul κ (padd (pmul R c2) (psmul 2 c1))))
  let rhs := psmul K.μ2 (padd (pmul rAD (pmul g (pmul W W))) (pmul (pmul R D) (pmul g (pmul g g))))
  padd lhs (psmul (-1) rhs)

theorem pe_fluxQ (K : Cst) (κ a : ℚ) (c c1 c2 : List ℚ) (t : ℝ) (hr : 0 < (a : ℝ) + t)
    (hw : 0 < (a : ℝ) + t + K.bh) (hs : 0 < (a : ℝ) + t + K.rs) (hb : 0 < (a : ℝ) + t + K.ab)
    (hrc : (K.rc : ℝ) ≠ 0) :
    pe (fluxQ K κ a c c1 c2) t = ((a : ℝ) + t + K.rs) ^ 2 * ((a : ℝ) + t + K.ab) ^ 3 *
      ((a : ℝ) + t + K.bh) ^ 3 / ((a : ℝ) + t) *
      K.fres κ ((a : ℝ) + t) (pe c t) (pe c1 t) (pe c2 t) := by
  simp only [fluxQ, pe_padd, pe_pmul, pe_psmul, pe, Cst.fres, Cst.A, Cst.m]
  push_cast
  field_simp
  ring

/-- One cell passes the flux check: skipped if it starts after R, else `sg · Q > 0` on it. -/
def fluxCellB (K : Cst) (κ sg R : ℚ) (s : Seg) (P : List ℚ) : Bool :=
  !decide (s.a ≤ R) || coverB (psmul sg (fluxQ K κ s.a s.c (pd s.c) (pd (pd s.c)))) (s.b - s.a) P

/-- **Sign of the flux residual on (0, R], from the exact checks.** -/
theorem fres_of_cert (K : Cst) (κ sg R : ℚ)
    (hbh : 0 ≤ K.bh) (hrs : 0 ≤ K.rs) (hab : 0 ≤ K.ab) (hrc : K.rc ≠ 0)
    (L : List Seg) (Tc : List ℚ)
    (hchain : chainB 0 L = true) (hcells : ∀ s ∈ L, ∃ P, fluxCellB K κ sg R s P = true)
    (hRB : R < lastB 0 L) :
    ∀ r : ℝ, 0 < r → r ≤ R → 0 ≤ (sg : ℝ) * K.fres κ r
      (spl L (fun x => pe Tc x⁻¹) r)
      (spl (L.map Seg.d) (fun x => pe (tailD Tc) x⁻¹) r)
      (spl ((L.map Seg.d).map Seg.d) (fun x => pe (tailD (tailD Tc)) x⁻¹) r) := by
  have hbh' : (0 : ℝ) ≤ K.bh := by exact_mod_cast hbh
  have hrs' : (0 : ℝ) ≤ K.rs := by exact_mod_cast hrs
  have hab' : (0 : ℝ) ≤ K.ab := by exact_mod_cast hab
  have hrc' : (K.rc : ℝ) ≠ 0 := by exact_mod_cast hrc
  have key : ∀ X Y W : ℝ, 0 < W → Y = W * X → 0 < (sg : ℝ) * Y → 0 ≤ (sg : ℝ) * X := by
    intro X Y W hW e h
    rw [e] at h
    have : 0 < W * ((sg : ℝ) * X) := by linarith [show (sg : ℝ) * (W * X) = W * ((sg : ℝ) * X) by ring]
    exact le_of_lt (pos_of_mul_pos_right this hW.le)
  intro r hr hrR
  refine spl_forall (fun r S0 S1 S2 => 0 < r → r ≤ R → 0 ≤ (sg : ℝ) * K.fres κ r S0 S1 S2) L 0
    hchain ?_ ?_ r (by exact_mod_cast hr.le) hr hrR
  · intro s hs t ht0 ht1 hpos hle
    obtain ⟨P, hP⟩ := hcells s hs
    simp only [fluxCellB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hP
    rcases hP with hskip | hP
    · exfalso; apply hskip
      have : (s.a : ℝ) ≤ R := by linarith
      exact_mod_cast this
    · have hq := coverB_sound P hP t ht0 (by push_cast; linarith)
      rw [pe_psmul] at hq
      exact key _ _ _ (by positivity) (pe_fluxQ K κ s.a s.c (pd s.c) (pd (pd s.c)) t hpos
        (by linarith) (by linarith) (by linarith) hrc') hq
  · intro x hx _ hle
    have : (R : ℝ) < lastB 0 L := by exact_mod_cast hRB
    linarith

/-- **Flux comparison.** P and p continuous on [0, R], equal at 0, P' ≤ p' inside: P(R) ≤ p(R). -/
theorem le_of_deriv_le {p P p' P' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hp : ContinuousOn p (Icc 0 R)) (hP : ContinuousOn P (Icc 0 R))
    (hdp : ∀ r, 0 < r → r < R → HasDerivAt p (p' r) r)
    (hdP : ∀ r, 0 < r → r < R → HasDerivAt P (P' r) r)
    (hle : ∀ r, 0 < r → r < R → P' r ≤ p' r) (h0 : P 0 = p 0) : P R ≤ p R := by
  have hd : ∀ r ∈ interior (Icc (0 : ℝ) R), HasDerivAt (fun x => p x - P x) (p' r - P' r) r := by
    intro r hr
    rw [interior_Icc] at hr
    exact (hdp r hr.1 hr.2).sub (hdP r hr.1 hr.2)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) R) (hp.sub hP)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => by
      show 0 ≤ deriv (fun x => p x - P x) r
      rw [(hd r hr).deriv]
      rw [interior_Icc] at hr
      linarith [hle r hr.1 hr.2])
  have := hmono (left_mem_Icc.2 hR) (right_mem_Icc.2 hR) hR
  simp only [Pi.sub_apply] at this
  linarith

/-- The flux integrand between its floor and ceiling values where A ≥ 0. -/
theorem g_between {μ2 r A Alo Ahi ψ u U : ℝ} (hμ : 0 ≤ μ2) (hA : 0 ≤ A) (hlo : Alo ≤ A)
    (hhi : A ≤ Ahi) (hu : 0 < u) (hψu : u ≤ ψ) (hψU : ψ ≤ U) :
    μ2 * r ^ 2 * (Alo * u + u ^ 3) ≤ μ2 * r ^ 2 * (A * ψ + ψ ^ 3) ∧
      μ2 * r ^ 2 * (A * ψ + ψ ^ 3) ≤ μ2 * r ^ 2 * (Ahi * U + U ^ 3) := by
  have hc : 0 ≤ μ2 * r ^ 2 := by positivity
  have hψ : 0 < ψ := lt_of_lt_of_le hu hψu
  have h3 : u ^ 3 ≤ ψ ^ 3 := pow_le_pow_left₀ hu.le hψu 3
  have h3' : ψ ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hψ.le hψU 3
  constructor
  · apply mul_le_mul_of_nonneg_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right hlo hu.le, mul_le_mul_of_nonneg_left hψu hA]
  · apply mul_le_mul_of_nonneg_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right hhi (lt_of_lt_of_le hψ hψU).le,
      mul_le_mul_of_nonneg_left hψU hA]

/-- The density term is antitone in r (both profiles fall with radius). -/
theorem Cst.A_anti (K : Cst) (hC1 : 0 ≤ K.C1) (hC2 : 0 ≤ K.C2) (hrs : 0 ≤ K.rs)
    (hab : 0 ≤ K.ab) (hrc : 0 < K.rc) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : K.A R ≤ K.A r := by
  have hC1' : (0 : ℝ) ≤ K.C1 := by exact_mod_cast hC1
  have hC2' : (0 : ℝ) ≤ K.C2 := by exact_mod_cast hC2
  have hrs' : (0 : ℝ) ≤ K.rs := by exact_mod_cast hrs
  have hab' : (0 : ℝ) ≤ K.ab := by exact_mod_cast hab
  have hrc' : (0 : ℝ) < K.rc := by exact_mod_cast hrc
  have hR : 0 ≤ R := by linarith
  unfold Cst.A
  gcongr

end JVGPhysicsProver.Validated.Halo
