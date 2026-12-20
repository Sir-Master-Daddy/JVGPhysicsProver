import JVGPhysicsProver.Validated.Riccati
import JVGPhysicsProver.Validated.LECertData

/-!
# The Sun's linear screening field: checkable log-slope certificates (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The map's solar charge (`cassini_window.Q_polytrope`) integrates, on the scaled radius
r ∈ [0, 1], the linear problem u'' + 2u'/r = g u with g(r) = K θ(ξ₁ r)³,
K = k² ξ₁/(3(−θ'(ξ₁))) (k² = 6Φ/m², θ the n = 3 Lane–Emden profile, ξ₁ its first zero), and
reports the charge from the log slope L = u'(1)/u(1). The comparison sandwich of
`Theories/Comparison.lean` also needs the problem with g − m, m = μ²R² (the ρ − ρ_c problem);
`logslope` covers every m ∈ [0, m₂] at once.

* `pieces`, `pieces_encl`: the Lane–Emden enclosure of `LECertData` as one list of pieces.
* `SCell`, `thetaOK`, `theta_cell`: on a u-cell [a, a + h], |θ(ξ₁ r) − s(r − a)| ≤ σ, from a
  piece re-expanded at ξ̂₁ = (lo + hi)/2 (`pcomp`), plus |ξ₁ − ξ̂₁| ≤ (hi − lo)/2 and |θ'| ≤ 1.
* `fbounds`: hence K_lo(s − σ)³ − m₂ ≤ g − m ≤ K_hi(s + σ)³.
* `chainOK`, `chain_sound`: upper and lower Riccati solutions v̂ ± (d₀ + d₁t) cell by cell.
* `segsOK`, `segs_sound`: segments of cells, one `decide` each (bounds kernel memory).
* `headOK`, `logslope`: everything for one mass; the start uses `ric_start` on [0, u₀].

Existence of u is assumed (hypotheses); the theorem says where its log slope must lie.
-/

namespace JVGPhysicsProver.Validated.SunField
open JVGPhysicsProver.Validated JVGPhysicsProver.Validated.LEData Set

variable {θ θ1 θ2 : ℝ → ℝ} {X : ℝ}

/-! ## Lane–Emden pieces -/

/-- A Lane–Emden piece: [a, a + w], polynomial c in ξ − a, error bound G. -/
structure Piece where
  a : ℚ
  w : ℚ
  c : List ℚ
  G : ℚ

def pieces : List Piece :=
  ⟨0, 1 / 2, centreP, D₀⟩ :: cells.map (fun d => ⟨d.a, d.h, d.c, d.G⟩)

theorem pieces_encl (L : LE θ θ1 θ2 X) (hX : 7 ≤ X) :
    ∀ pc ∈ pieces, ∀ x ∈ Icc (pc.a : ℝ) (pc.a + pc.w), |θ x - pe pc.c (x - pc.a)| ≤ pc.G := by
  obtain ⟨hc, hcells⟩ := enclosure L hX
  intro pc hpc
  simp only [pieces, List.mem_cons, List.mem_map] at hpc
  rcases hpc with rfl | ⟨d, hd, rfl⟩
  · intro x hx
    simp only [Rat.cast_zero, zero_add, sub_zero] at hx ⊢
    exact hc x ⟨hx.1, by simpa using hx.2⟩
  · intro x hx
    exact (hcells d hd x hx).1

/-- θ is 1-Lipschitz on [0, X] (|θ'| ≤ 1 from the energy bound). -/
theorem theta_lip (L : LE θ θ1 θ2 X) {y z : ℝ} (hy : y ∈ Icc 0 X) (hz : z ∈ Icc 0 X) :
    |θ y - θ z| ≤ |y - z| := by
  have := (convex_Icc (0 : ℝ) X).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := θ) (f' := θ1) (C := 1) (fun x hx => (L.hθ x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      have h2 := slope_sq_le L x hx
      by_contra hc; push Not at hc
      have : 1 < |θ1 x| ^ 2 := by nlinarith [abs_nonneg (θ1 x)]
      rw [sq_abs] at this; linarith) hz hy
  simpa [Real.norm_eq_abs] using this

/-! ## u-cells -/

/-- Nominal surface point and its half-width. -/
def xh : ℚ := (lo + hi) / 2
def ex : ℚ := (hi - lo) / 2

/-- One u-cell: [a, a + h], Lane–Emden piece index `pi`, θ(ξ₁ r) ≈ s(r − a) within σ, and the
Riccati centre polynomial v with upper/lower offsets ±(d0 + d1 t). -/
structure SCell where
  a : ℚ
  h : ℚ
  pi : ℕ
  s : List ℚ
  σ : ℚ
  v : List ℚ
  d0 : ℚ
  d1 : ℚ

def SCell.w (c : SCell) : List ℚ := padd c.v [c.d0, c.d1]
def SCell.z (c : SCell) : List ℚ := padd c.v [-c.d0, -c.d1]
def cube (s : List ℚ) : List ℚ := pmul (pmul s s) s
def SCell.fhi (Khi : ℚ) (c : SCell) : List ℚ := psmul Khi (cube (padd c.s [c.σ]))
def SCell.flo (Klo m2 : ℚ) (c : SCell) : List ℚ :=
  padd (psmul Klo (cube (padd c.s [-c.σ]))) [-m2]

theorem pe_cube (s : List ℚ) (t : ℝ) : pe (cube s) t = pe s t ^ 3 := by
  simp only [cube, pe_pmul]; ring

theorem pe_add_const (s : List ℚ) (k : ℚ) (t : ℝ) : pe (padd s [k]) t = pe s t + k := by
  rw [pe_padd]; simp [pe]

def thetaOK (c : SCell) : Bool :=
  match pieces[c.pi]? with
  | some pc =>
    decide (pc.a ≤ xh * c.a) && decide (xh * (c.a + c.h) ≤ pc.a + pc.w) && decide (0 ≤ c.a) &&
    decide (0 ≤ c.h) && decide (c.a + c.h ≤ 1) &&
    decide (pc.G + peQ (pabs (padd (pcomp pc.c [xh * c.a - pc.a, xh]) (psmul (-1) c.s))) c.h
      + ex * (c.a + c.h) ≤ c.σ)
  | none => false

theorem hi_le : (hi : ℝ) ≤ 7 := by
  have : hi ≤ 7 := by decide +kernel
  exact_mod_cast this

theorem lo_pos : (0 : ℝ) < lo := by
  have : 0 < lo := by decide +kernel
  exact_mod_cast this

theorem theta_cell (L : LE θ θ1 θ2 X) (hX : 7 ≤ X) {x1 : ℝ} (hx1 : x1 ∈ Ioo (lo : ℝ) hi)
    (c : SCell) (hok : thetaOK c = true) :
    ∀ x ∈ Icc (c.a : ℝ) (c.a + c.h), |θ (x1 * x) - pe c.s (x - c.a)| ≤ c.σ := by
  unfold thetaOK at hok
  generalize hp : pieces[c.pi]? = P at hok
  rcases P with _ | pc
  · simp at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hpc := pieces_encl L hX pc (List.mem_of_getElem? hp)
  intro x hx
  have hxh : ((xh : ℚ) : ℝ) = (lo + hi) / 2 := by simp [xh]
  have hex : ((ex : ℚ) : ℝ) = (hi - lo) / 2 := by simp [ex]
  have ha0 : (0 : ℝ) ≤ c.a := by exact_mod_cast h3
  have hx0 : 0 ≤ x := ha0.trans hx.1
  have hx1' : x ≤ 1 := hx.2.trans (by exact_mod_cast h5)
  have hlo := lo_pos; have hhi := hi_le
  have hxh0 : (0 : ℝ) ≤ xh := by rw [hxh]; linarith [hx1.1, hx1.2]
  -- ξ̂ = xh x lies in the piece
  have hpa : (pc.a : ℝ) ≤ xh * x := by
    have : ((pc.a : ℚ) : ℝ) ≤ (xh : ℝ) * c.a := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_left hx.1 hxh0]
  have hpb : (xh : ℝ) * x ≤ pc.a + pc.w := by
    have : (xh : ℝ) * (c.a + c.h) ≤ pc.a + pc.w := by exact_mod_cast h2
    linarith [mul_le_mul_of_nonneg_left hx.2 hxh0]
  have e1 := hpc (xh * x) ⟨hpa, hpb⟩
  -- re-expansion
  have ecomp : pe pc.c ((xh : ℝ) * x - pc.a) =
      pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a) := by
    rw [pe_pcomp]; congr 1; simp [pe]; ring
  have e2 := abs_pe_le (padd (pcomp pc.c [xh * c.a - pc.a, xh]) (psmul (-1) c.s))
    (sub_nonneg.2 hx.1) (by linarith [hx.2] : x - c.a ≤ c.h)
  rw [pe_padd, pe_psmul, pe_pabs_cast] at e2
  -- ξ₁ versus ξ̂₁
  have e3 := theta_lip L (y := x1 * x) (z := xh * x)
    ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩ ⟨by positivity, by
      have : (xh : ℝ) ≤ 7 := by rw [hxh]; linarith [hx1.1, hx1.2]
      nlinarith⟩
  have e4 : |x1 * x - xh * x| ≤ ex * (c.a + c.h) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hx0, hex]
    have : |x1 - xh| ≤ (hi - lo) / 2 := by
      rw [hxh, abs_le]; constructor <;> linarith [hx1.1, hx1.2]
    have hexn : (0 : ℝ) ≤ (hi - lo) / 2 := by linarith [hx1.1, hx1.2]
    calc |x1 - ↑xh| * x ≤ (hi - lo) / 2 * x := mul_le_mul_of_nonneg_right this hx0
      _ ≤ (hi - lo) / 2 * (c.a + c.h) := mul_le_mul_of_nonneg_left hx.2 hexn
  have h6' : ((pc.G : ℚ) : ℝ) + ((peQ (pabs (padd (pcomp pc.c [xh * c.a - pc.a, xh])
      (psmul (-1) c.s))) c.h : ℚ) : ℝ) + (ex : ℝ) * (c.a + c.h) ≤ c.σ := by exact_mod_cast h6
  rw [ecomp] at e1
  push_cast at e2
  have t1 : |θ (x1 * x) - pe c.s (x - c.a)| ≤ |θ (x1 * x) - θ (xh * x)| +
      |θ (xh * x) - pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a)| +
      |pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a) + -1 * pe c.s (x - c.a)| := by
    have := abs_sub_le (θ (x1 * x)) (θ (xh * x)) (pe c.s (x - c.a))
    have := abs_sub_le (θ (xh * x)) (pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a))
      (pe c.s (x - c.a))
    have e : pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a) - pe c.s (x - c.a) =
      pe (pcomp pc.c [xh * c.a - pc.a, xh]) (x - c.a) + -1 * pe c.s (x - c.a) := by ring
    rw [e] at this
    linarith
  linarith

/-- Cube is monotone. -/
theorem cube_mono {a b : ℝ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

/-- Coefficient bounds on a cell. -/
theorem fbounds {T K m Klo Khi m2 S σ : ℝ} (hT : 0 ≤ T) (hTS : |T - S| ≤ σ)
    (hK1 : Klo ≤ K) (hK2 : K ≤ Khi) (hKlo : 0 ≤ Klo) (hm0 : 0 ≤ m) (hm : m ≤ m2) :
    Klo * (S - σ) ^ 3 - m2 ≤ K * T ^ 3 - m ∧ K * T ^ 3 - m ≤ Khi * (S + σ) ^ 3 := by
  rw [abs_le] at hTS
  have hT3 : 0 ≤ T ^ 3 := by positivity
  have c1 := cube_mono (show S - σ ≤ T by linarith)
  have c2 := cube_mono (show T ≤ S + σ by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left c1 hKlo, mul_le_mul_of_nonneg_right hK1 hT3]
  · nlinarith [mul_le_mul_of_nonneg_left c2 (hKlo.trans (hK1.trans hK2)),
      mul_le_mul_of_nonneg_right hK2 hT3]

/-! ## Chain of Riccati cells -/

/-- Cells laid end to end from a (with v(a) ∈ [Z, W]) up to e, ending with v(e) ∈ [Zf, Wf]. -/
def chainOK (Khi Klo m2 e Wf Zf : ℚ) : ℚ → ℚ → ℚ → List SCell → Bool
  | a, W, Z, [] => decide (a = e) && decide (W ≤ Wf) && decide (Zf ≤ Z)
  | a, W, Z, c :: cs =>
    decide (c.a = a) && decide (0 < c.a) && thetaOK c && decide (W ≤ peQ c.w 0) &&
    decide (peQ c.z 0 ≤ Z) && decide (0 < plow (ricPoly c.a c.w (c.fhi Khi)) c.h) &&
    decide (0 < plow (psmul (-1) (ricPoly c.a c.z (c.flo Klo m2))) c.h) &&
    chainOK Khi Klo m2 e Wf Zf (c.a + c.h) (peQ c.w c.h) (peQ c.z c.h) cs

theorem chain_sound {v g : ℝ → ℝ} {Khi Klo m2 e Wf Zf : ℚ}
    (hvc : ContinuousOn v (Ioc 0 1))
    (hvd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x)
    (hg : ∀ c : SCell, thetaOK c = true → ∀ x ∈ Icc (c.a : ℝ) (c.a + c.h),
      pe (c.flo Klo m2) (x - c.a) ≤ g x ∧ g x ≤ pe (c.fhi Khi) (x - c.a)) :
    ∀ (cs : List SCell) (a W Z : ℚ), chainOK Khi Klo m2 e Wf Zf a W Z cs = true →
      (Z : ℝ) ≤ v a → v a ≤ W → (Zf : ℝ) ≤ v e ∧ v e ≤ Wf := by
  intro cs
  induction cs with
  | nil =>
    intro a W Z hok hZ hW
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ha, hWf⟩, hZf⟩ := hok
    subst ha
    exact ⟨le_trans (by exact_mod_cast hZf) hZ, hW.trans (by exact_mod_cast hWf)⟩
  | cons c cs ih =>
    intro a W Z hok hZ hW
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hca, hpos⟩, hth⟩, hw0⟩, hz0⟩, hSw⟩, hSz⟩, hrest⟩ := hok
    subst hca
    have hth' := hth
    unfold thetaOK at hth'
    have hb1 : c.a + c.h ≤ 1 := by
      generalize pieces[c.pi]? = P at hth'
      rcases P with _ | pc
      · simp at hth'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hth'
      exact hth'.1.2
    have ha' : (0 : ℝ) < c.a := by exact_mod_cast hpos
    have hb1' : (c.a : ℝ) + c.h ≤ 1 := by exact_mod_cast hb1
    have hsub : Icc (c.a : ℝ) (c.a + c.h) ⊆ Ioc 0 1 := fun x hx =>
      ⟨ha'.trans_le hx.1, hx.2.trans hb1'⟩
    have hvd' : ∀ x ∈ Ico (c.a : ℝ) (c.a + c.h), HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x :=
      fun x hx => hvd x ⟨ha'.trans_le hx.1, lt_of_lt_of_le hx.2 hb1'⟩
    have hgc := hg c hth
    have hw0' : v c.a ≤ pe c.w 0 := by
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, pe_cast]
      exact hW.trans (by exact_mod_cast hw0)
    have hz0' : pe c.z 0 ≤ v c.a := by
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, pe_cast]
      exact le_trans (by exact_mod_cast hz0) hZ
    have up := ric_upper ha' (hvc.mono hsub) hvd'
      (fun x hx => (hgc x (Ico_subset_Icc_self hx)).2) hSw hw0'
    have lw := ric_lower ha' (hvc.mono hsub) hvd'
      (fun x hx => (hgc x (Ico_subset_Icc_self hx)).1) hSz hz0'
    have hh : (0 : ℝ) ≤ c.h := by
      generalize pieces[c.pi]? = P at hth'
      rcases P with _ | pc
      · simp at hth'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hth'
      exact_mod_cast hth'.1.1.2
    have hbI : (c.a : ℝ) + c.h ∈ Icc (c.a : ℝ) (c.a + c.h) := ⟨by linarith, le_rfl⟩
    have e : (c.a : ℝ) + c.h - c.a = ((c.h : ℚ) : ℝ) := by ring
    have u1 := up _ hbI
    have l1 := lw _ hbI
    rw [e, pe_cast] at u1 l1
    exact ih _ _ _ hrest (by push_cast; exact l1) (by push_cast; exact u1)

/-! ## Segments -/

/-- Segments of cells, each checked by its own `decide` (the kernel's memory grows with the
size of one check). Each entry is (cells, end point, upper and lower bound at the end). -/
def segsOK (Khi Klo m2 Wf Zf : ℚ) : ℚ → ℚ → ℚ → List (List SCell × ℚ × ℚ × ℚ) → Prop
  | a, W, Z, [] => a = 1 ∧ W ≤ Wf ∧ Zf ≤ Z
  | a, W, Z, (cs, e, We, Ze) :: rest =>
    chainOK Khi Klo m2 e We Ze a W Z cs = true ∧ segsOK Khi Klo m2 Wf Zf e We Ze rest

theorem segsOK_cons {Khi Klo m2 Wf Zf a W Z e We Ze : ℚ} {cs : List SCell}
    {rest : List (List SCell × ℚ × ℚ × ℚ)} (h1 : chainOK Khi Klo m2 e We Ze a W Z cs = true)
    (h2 : segsOK Khi Klo m2 Wf Zf e We Ze rest) :
    segsOK Khi Klo m2 Wf Zf a W Z ((cs, e, We, Ze) :: rest) := ⟨h1, h2⟩

theorem segsOK_nil {Khi Klo m2 Wf Zf a W Z : ℚ} (h : a = 1 ∧ W ≤ Wf ∧ Zf ≤ Z) :
    segsOK Khi Klo m2 Wf Zf a W Z [] := h

theorem segs_sound {v g : ℝ → ℝ} {Khi Klo m2 Wf Zf : ℚ}
    (hvc : ContinuousOn v (Ioc 0 1))
    (hvd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x)
    (hg : ∀ c : SCell, thetaOK c = true → ∀ x ∈ Icc (c.a : ℝ) (c.a + c.h),
      pe (c.flo Klo m2) (x - c.a) ≤ g x ∧ g x ≤ pe (c.fhi Khi) (x - c.a)) :
    ∀ (segs : List (List SCell × ℚ × ℚ × ℚ)) (a W Z : ℚ), segsOK Khi Klo m2 Wf Zf a W Z segs →
      (Z : ℝ) ≤ v a → v a ≤ W → (Zf : ℝ) ≤ v 1 ∧ v 1 ≤ Wf := by
  intro segs
  induction segs with
  | nil =>
    intro a W Z hok hZ hW
    obtain ⟨ha, hWf, hZf⟩ := hok
    subst ha
    simp only [Rat.cast_one] at hZ hW
    exact ⟨le_trans (by exact_mod_cast hZf) hZ, hW.trans (by exact_mod_cast hWf)⟩
  | cons sg rest ih =>
    intro a W Z hok hZ hW
    obtain ⟨cs, e, We, Ze⟩ := sg
    obtain ⟨h1, h2⟩ := hok
    obtain ⟨l, u⟩ := chain_sound hvc hvd hg cs a W Z h1 hZ hW
    exact ih e We Ze h2 l u

/-! ## One mass -/

/-- Checks for one mass outside the cells: K brackets from (lo, hi, slo, shi) and the start
on [0, u₀]. -/
def headOK (k2 Klo Khi m2 u0 : ℚ) : Bool :=
  decide (0 ≤ Klo) && decide (Klo * (3 * -slo) ≤ k2 * lo) && decide (k2 * hi ≤ Khi * (3 * -shi)) &&
  decide (0 < k2) && decide (shi < 0) && decide (0 < u0) && decide (hi * u0 ≤ 1 / 2) &&
  decide (m2 ≤ Klo / 8) && decide (1 / 2 + D₀ ≤ 1 - ξ₀ * peQ (pabs centreT) ξ₀)

/-- **Log slope of the Sun's linear field.** For the linear problem with coefficient
g(r) = K θ(ξ₁ r)³ − m, K = k² ξ₁/(3(−θ'(ξ₁))), any 0 ≤ m ≤ m₂, and any positive solution
(u, p = r²u'), the log slope p(1)/u(1) = u'(1)/u(1) lies in [Zf, Wf]. -/
theorem logslope (L : LE θ θ1 θ2 X) (hX : 7 ≤ X) {x1 : ℝ} (hx1 : x1 ∈ Ioo (lo : ℝ) hi)
    (hz : θ x1 = 0) (hs : (slo : ℝ) ≤ θ1 x1 ∧ θ1 x1 ≤ shi) (hpos : ∀ x ∈ Ico 0 x1, 0 < θ x)
    {k2 Klo Khi m2 u0 Wf Zf : ℚ} {segs : List (List SCell × ℚ × ℚ × ℚ)}
    (hhead : headOK k2 Klo Khi m2 u0 = true) (hsegs : segsOK Khi Klo m2 Wf Zf u0 (Khi * u0 / 3) 0 segs)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ m2)
    {u p q : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1)) (hpc : ContinuousOn p (Icc 0 1))
    (hud : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r / r ^ 2) r)
    (hpd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (q r) r)
    (hq : ∀ r ∈ Ioo (0 : ℝ) 1,
      q r = r ^ 2 * (k2 * x1 / (3 * -θ1 x1) * θ (x1 * r) ^ 3 - m) * u r)
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, 0 < u r) (hp0 : p 0 = 0) :
    (Zf : ℝ) ≤ p 1 / u 1 ∧ p 1 / u 1 ≤ Wf := by
  simp only [headOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hKlo, hK1⟩, hK2⟩, hk2⟩, hshi⟩, hu0⟩, hu0h⟩, hm2⟩, hcen⟩ := hhead
  have hlo := lo_pos; have hhi := hi_le
  have hx1p : 0 < x1 := hlo.trans hx1.1
  set K := (k2 : ℝ) * x1 / (3 * -θ1 x1) with hKdef
  have hth1 : 0 < -θ1 x1 := by
    have : (shi : ℝ) < 0 := by exact_mod_cast hshi
    linarith [hs.2]
  -- K brackets
  have hKlo' : (0 : ℝ) ≤ Klo := by exact_mod_cast hKlo
  have hKl : (Klo : ℝ) ≤ K := by
    rw [hKdef, le_div_iff₀ (by positivity)]
    have h1 : (Klo : ℝ) * (3 * -slo) ≤ k2 * lo := by exact_mod_cast hK1
    have h2 : (Klo : ℝ) * (3 * -θ1 x1) ≤ Klo * (3 * -slo) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) hKlo'
    have h3 : (k2 : ℝ) * lo ≤ k2 * x1 :=
      mul_le_mul_of_nonneg_left hx1.1.le (by exact_mod_cast hk2.le)
    linarith
  have hKh : K ≤ Khi := by
    rw [hKdef, div_le_iff₀ (by positivity)]
    have h1 : (k2 : ℝ) * hi ≤ Khi * (3 * -shi) := by exact_mod_cast hK2
    have hshi' : (0 : ℝ) < 3 * -shi := by
      have : (shi : ℝ) < 0 := by exact_mod_cast hshi
      linarith
    have hKhi : (0 : ℝ) ≤ Khi := by
      have : (0 : ℝ) ≤ k2 * hi := by
        have hk : (0 : ℝ) < k2 := by exact_mod_cast hk2
        exact mul_nonneg hk.le (hlo.trans hx1.1 |>.trans hx1.2).le
      by_contra hc; push Not at hc; nlinarith
    have h2 : (Khi : ℝ) * (3 * -shi) ≤ Khi * (3 * -θ1 x1) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hKhi
    have h3 : (k2 : ℝ) * x1 ≤ k2 * hi :=
      mul_le_mul_of_nonneg_left hx1.2.le (by exact_mod_cast hk2.le)
    linarith
  -- θ(x1 r) ∈ [0, 1] on [0, 1]
  have hT0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ θ (x1 * r) := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h, mul_one, hz]
    · exact (hpos _ ⟨by nlinarith [hr.1], by nlinarith⟩).le
  have hX1 : x1 ≤ X := by linarith [hx1.2]
  have hT1 : ∀ r ∈ Icc (0 : ℝ) 1, θ (x1 * r) ≤ 1 := fun r hr =>
    (le_abs_self _).trans (abs_le_one L _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)
  set g : ℝ → ℝ := fun r => K * θ (x1 * r) ^ 3 - m with hg
  set v : ℝ → ℝ := fun r => p r / (r ^ 2 * u r) with hv
  have hq' : ∀ r ∈ Ioo (0 : ℝ) 1, q r = r ^ 2 * g r * u r := hq
  -- v is continuous on (0, 1] and obeys the Riccati equation inside
  have hvc : ContinuousOn v (Ioc 0 1) := by
    apply (hpc.mono Ioc_subset_Icc_self).div
    · exact ((continuousOn_pow 2).mono (fun _ _ => trivial)).mul (huc.mono Ioc_subset_Icc_self)
    · intro r hr; exact mul_ne_zero (pow_ne_zero 2 hr.1.ne') (hup r (Ioc_subset_Icc_self hr)).ne'
  have hvd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (g x - v x ^ 2 - 2 * v x / x) x := fun x hx =>
    ric_of_linear hx.1 (hup x (Ioo_subset_Icc_self hx)) (hud x hx) (hpd x hx) (hq' x hx)
  -- coefficient bounds on cells
  have hgc : ∀ c : SCell, thetaOK c = true → ∀ x ∈ Icc (c.a : ℝ) (c.a + c.h),
      pe (c.flo Klo m2) (x - c.a) ≤ g x ∧ g x ≤ pe (c.fhi Khi) (x - c.a) := by
    intro c hc x hx
    have ht := theta_cell L hX hx1 c hc x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      unfold thetaOK at hc
      generalize pieces[c.pi]? = P at hc
      rcases P with _ | pc
      · simp at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h3 : (0 : ℝ) ≤ c.a := by exact_mod_cast hc.1.1.1.2
      have h5 : (c.a : ℝ) + c.h ≤ 1 := by exact_mod_cast hc.1.2
      exact ⟨h3.trans hx.1, hx.2.trans h5⟩
    have fb := fbounds (hT0 x hxI) ht hKl hKh hKlo' hm0 hm
    simp only [SCell.flo, SCell.fhi, pe_padd, pe_psmul, pe_cube]
    simp only [pe, Rat.cast_neg] at fb ⊢
    constructor <;> linarith [fb.1, fb.2]
  -- start on [0, u0]
  have hu0' : (0 : ℝ) < u0 := by exact_mod_cast hu0
  have hu0h' : (hi : ℝ) * u0 ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hu0h; push_cast at this; exact this
  have hu01 : (u0 : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ hi := by
      have : (1 : ℚ) ≤ hi := by decide +kernel
      exact_mod_cast this
    nlinarith
  have hθhalf : ∀ r ∈ Ioo (0 : ℝ) u0, 1 / 2 ≤ θ (x1 * r) := by
    intro r hr
    obtain ⟨hc, -⟩ := enclosure L hX
    have hxr : x1 * r ≤ 1 / 2 := by nlinarith [hx1.2, hr.2, hr.1]
    have hxr0 : 0 ≤ x1 * r := by nlinarith [hr.1]
    have h1 := hc (x1 * r) ⟨hxr0, hxr⟩
    have h2 := pe_ge_low (1 : ℚ) centreT hxr0 (by simpa [ξ₀] using hxr : x1 * r ≤ ((ξ₀ : ℚ) : ℝ))
    rw [pe_pabs_cast] at h2
    have h3 : (1 / 2 : ℝ) + D₀ ≤ 1 - (ξ₀ : ℝ) * ((peQ (pabs centreT) ξ₀ : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hcen; push_cast at this; exact this
    rw [abs_le] at h1
    simp only [centreP] at h1
    push_cast at h2
    linarith [h1.1]
  have hstart := ric_start (q := q) (g := g) (F := Khi) hu0'
    (huc.mono (Icc_subset_Icc le_rfl hu01)) (hpc.mono (Icc_subset_Icc le_rfl hu01))
    (fun r hr => hud r ⟨hr.1, hr.2.trans_le hu01⟩) (fun r hr => hpd r ⟨hr.1, hr.2.trans_le hu01⟩)
    (fun r hr => hq' r ⟨hr.1, hr.2.trans_le hu01⟩)
    (fun r hr => by
      have h1 := hθhalf r hr
      have h2 : (1 / 8 : ℝ) ≤ θ (x1 * r) ^ 3 := by
        have := cube_mono h1; norm_num at this ⊢; linarith
      have hm2' : (m2 : ℝ) ≤ Klo / 8 := by exact_mod_cast hm2
      simp only [hg]
      nlinarith [mul_le_mul_of_nonneg_left h2 (hKlo'.trans hKl)])
    (fun r hr => by
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hu01⟩
      have h1 := hT1 r hrI; have h0 := hT0 r hrI
      have h3 : θ (x1 * r) ^ 3 ≤ 1 := by
        have := cube_mono h1; norm_num at this; exact this
      have hK0 : 0 ≤ K := hKlo'.trans hKl
      simp only [hg]
      nlinarith [mul_le_mul_of_nonneg_left h3 hK0])
    (fun r hr => hup r ⟨hr.1, hr.2.trans hu01⟩) hp0
  have hv1 : v 1 = p 1 / u 1 := by simp [hv]
  rw [← hv1]
  exact segs_sound hvc hvd hgc segs u0 (Khi * u0 / 3) 0 hsegs
    (by simpa [hv] using hstart.1) (by push_cast; simpa [hv] using hstart.2)

end JVGPhysicsProver.Validated.SunField
