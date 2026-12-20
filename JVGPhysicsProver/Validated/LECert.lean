import JVGPhysicsProver.Validated.LaneEmden
import JVGPhysicsProver.Theories.BodyCharges

/-!
# Checkable Lane–Emden certificates (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The enclosure lemmas of `LaneEmden.lean` turned into Boolean checks on rational data, so a
generated certificate is proved by one `decide +kernel` (exact ℚ arithmetic, standard axioms).

* `centreOK` / `centre_sound`: a polynomial `c = 1 :: 0 :: …` on [0, ξ₀] with its defect bound
  ρ gives |θ − c| ≤ D on [0, ξ₀] and |θ'(ξ₀) − c'(ξ₀)| ≤ S.
* `Cell.ok` / `Cell.sound`: one cell [a, a + h] with a polynomial in the local variable
  t = x − a. The incoming enclosure θ(a) ∈ v₀ ± e₀, θ'(a) ∈ v₁ ± e₁ plus the jump to the
  polynomial's own starting values is the Grönwall input δ; the bound uses B = 1 (from
  `abs_le_one`), weight w, K ≥ max(1/w, 3w + 2/a), and the rational upper bound `expUp` on
  exp(Kh) (Mathlib's `Real.exp_bound`, via `BodyCharges.exp_le`).
* `chainOK` / `chain_sound`: cells laid end to end, each started from the previous one's end
  values and bounds.

Nothing here is numeric: the numbers live in the generated `LECertData.lean`.
-/

namespace JVGPhysicsProver.Validated
open Set

variable {θ θ1 θ2 : ℝ → ℝ} {X : ℝ}

/-! ## Rational exponential bound -/

/-- Taylor sum of e^y with n terms, in ℚ. -/
def taylorQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | k + 1, y => taylorQ k y + y ^ k / (k.factorial : ℚ)

theorem taylorQ_cast (n : ℕ) (y : ℚ) :
    ((taylorQ n y : ℚ) : ℝ) = Theories.BodyCharges.taylor n (y : ℝ) := by
  induction n with
  | zero => simp [taylorQ, Theories.BodyCharges.taylor]
  | succ k ih =>
    rw [taylorQ, Theories.BodyCharges.taylor, Finset.sum_range_succ]
    rw [← Theories.BodyCharges.taylor, ← ih]; push_cast; ring

/-- Upper bound on e^x (valid for 0 ≤ x ≤ N, n > 0). -/
def expUp (N n : ℕ) (x : ℚ) : ℚ :=
  (taylorQ n (x / N) + (x / N) ^ n * (n + 1) / (n.factorial * n)) ^ N

theorem exp_le_expUp {N n : ℕ} {x : ℚ} (hN : 0 < N) (hn : 0 < n) (hx : 0 ≤ x)
    (hxN : x ≤ N) : Real.exp (x : ℝ) ≤ ((expUp N n x : ℚ) : ℝ) := by
  have h := Theories.BodyCharges.exp_le (x : ℝ) N n hN hn (by exact_mod_cast hx)
    (by exact_mod_cast hxN)
  have e : ((expUp N n x : ℚ) : ℝ) = (Theories.BodyCharges.taylor n ((x : ℝ) / N) +
      ((x : ℝ) / N) ^ n * (n + 1) / (n.factorial * n)) ^ N := by
    unfold expUp; push_cast; rw [taylorQ_cast]; push_cast; rfl
  rw [e]; exact h

/-! ## Defect polynomial -/

/-- R(t) = (a + t)(p'' + p³) + 2p' for the polynomial p in the local variable t. -/
def defPoly (a : ℚ) (c : List ℚ) : List ℚ :=
  padd (pmul [a, 1] (padd (pd (pd c)) (pmul (pmul c c) c))) (psmul 2 (pd c))

theorem pe_defPoly (a : ℚ) (c : List ℚ) (t : ℝ) :
    pe (defPoly a c) t = (a + t) * (pe (pd (pd c)) t + pe c t ^ 3) + 2 * pe (pd c) t := by
  simp only [defPoly, pe_padd, pe_pmul, pe_psmul, pe]; push_cast; ring

/-- The defect of p(x) = pe c (x − a) is R(x − a)/x. -/
theorem defect_eq (a : ℚ) (c : List ℚ) {x : ℝ} (hx : x ≠ 0) :
    pe (pd (pd c)) (x - a) + 2 / x * pe (pd c) (x - a) + pe c (x - a) ^ 3 =
      pe (defPoly a c) (x - a) / x := by
  rw [pe_defPoly]; field_simp; ring

theorem hasDerivAt_shift (c : List ℚ) (a : ℝ) (x : ℝ) :
    HasDerivAt (fun y => pe c (y - a)) (pe (pd c) (x - a)) x := by
  exact (pe_hasDerivAt c (x - a)).comp_sub_const x a

/-! ## Centre -/

/-- Checks for the centre polynomial c on [0, ξ₀]: c = 1 :: 0 :: c₂ :: s, |p| ≤ 1, and the
defect R/x ≤ ρ where R = x(p'' + p³) + 2p' has zero constant term. -/
def centreOK (ξ₀ ρ D S : ℚ) : List ℚ → Bool
  | c0 :: c1 :: c2 :: s =>
    decide (c0 = 1) && decide (c1 = 0) && decide (0 < ξ₀) && decide (ξ₀ ^ 2 < 2) &&
    decide (c2 + ξ₀ * peQ (pabs s) ξ₀ ≤ 0) &&
    decide (ξ₀ * peQ (pabs (c1 :: c2 :: s)) ξ₀ ≤ 2) &&
    (match defPoly 0 (c0 :: c1 :: c2 :: s) with
      | r0 :: R => decide (r0 = 0) && decide (peQ (pabs R) ξ₀ ≤ ρ)
      | [] => false) &&
    decide (ξ₀ ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2) ≤ D) && decide (ξ₀ * (3 * D + ρ) / 3 ≤ S)
  | _ => false

theorem centre_sound (L : LE θ θ1 θ2 X) {ξ₀ ρ D S : ℚ} {c : List ℚ}
    (hok : centreOK ξ₀ ρ D S c = true) (hX : (ξ₀ : ℝ) ≤ X) :
    (∀ x ∈ Icc 0 (ξ₀ : ℝ), |θ x - pe c x| ≤ D) ∧
      |θ ξ₀ - peQ c ξ₀| ≤ D ∧ |θ1 ξ₀ - peQ (pd c) ξ₀| ≤ S := by
  rcases c with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, s⟩⟩⟩
  · simp [centreOK] at hok
  · simp [centreOK] at hok
  · simp [centreOK] at hok
  simp only [centreOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hξ⟩, hξ2⟩, hup⟩, hlo⟩, hR⟩, hD⟩, hS⟩ := hok
  subst h0; subst h1
  generalize hRR : defPoly 0 (1 :: 0 :: c2 :: s) = RR at hR
  rcases RR with _ | ⟨r0, R'⟩
  · simp at hR
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨hr0, hR'⟩ := hR
  have hξr : (0 : ℝ) < ξ₀ := by exact_mod_cast hξ
  have hξ2r : (ξ₀ : ℝ) ^ 2 < 2 := by exact_mod_cast hξ2
  set cc := (1 : ℚ) :: 0 :: c2 :: s
  have hbnd := centre_bound (p := pe cc) (p1 := pe (pd cc)) (p2 := pe (pd (pd cc)))
    (ρ := ρ) L hξr hX hξ2r (fun x _ => pe_hasDerivAt cc x)
    (fun x _ => (pe_hasDerivAt (pd cc) x).continuousAt.continuousWithinAt)
    (fun x _ => pe_hasDerivAt (pd cc) x) (by simp [cc, pe])
    (by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have e : pe cc x = 1 + x * (x * pe (c2 :: s) x) := by simp [cc, pe]
      have u := pe_le_high c2 s hx0 hx.2
      have l := pe_ge_low (1 : ℚ) (0 :: c2 :: s) hx0 hx.2
      have hup' : (c2 : ℝ) + ξ₀ * pe (pabs s) ξ₀ ≤ 0 := by
        rw [pe_pabs_cast]; exact_mod_cast hup
      have hlo' : (ξ₀ : ℝ) * pe (pabs (0 :: c2 :: s)) ξ₀ ≤ 2 := by
        rw [pe_pabs_cast]; exact_mod_cast hlo
      rw [abs_le]; constructor
      · push_cast at l; linarith
      · rw [e]
        have : pe (c2 :: s) x ≤ 0 := by linarith
        have : x * pe (c2 :: s) x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 this
        nlinarith)
    (by
      intro x hx
      have hx0 : 0 < x := hx.1
      have e := defect_eq 0 cc hx0.ne'
      simp only [Rat.cast_zero, sub_zero] at e
      rw [e, hRR]
      have : pe (r0 :: R') x / x = pe R' x := by
        simp only [pe, hr0, Rat.cast_zero, zero_add]; field_simp
      rw [this]
      have := abs_pe_le R' hx0.le hx.2.le
      rw [pe_pabs_cast] at this
      have hR'r : ((peQ (pabs R') ξ₀ : ℚ) : ℝ) ≤ ρ := by exact_mod_cast hR'
      linarith)
  have hρ : (0 : ℝ) ≤ ρ := by
    have := pe_pabs_nonneg R' hξr.le
    rw [pe_pabs_cast] at this
    have hR'r : ((peQ (pabs R') ξ₀ : ℚ) : ℝ) ≤ ρ := by exact_mod_cast hR'
    linarith
  have hDr : (ξ₀ : ℝ) ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2) ≤ D := by exact_mod_cast hD
  have hSr : (ξ₀ : ℝ) * (3 * D + ρ) / 3 ≤ S := by exact_mod_cast hS
  obtain ⟨hb1, hb2⟩ := hbnd
  refine ⟨fun x hx => (hb1 x hx).trans hDr, ?_, ?_⟩
  · rw [← pe_cast]; exact (hb1 ξ₀ ⟨hξr.le, le_rfl⟩).trans hDr
  · rw [← pe_cast]
    refine hb2.trans (le_trans ?_ hSr)
    have : (ξ₀ : ℝ) ^ 2 * ρ / (6 - 3 * ξ₀ ^ 2) * 3 + ρ ≤ 3 * D + ρ := by linarith
    have := mul_le_mul_of_nonneg_left this hξr.le
    linarith

/-! ## Cells -/

/-- One cell [a, a + h], polynomial `c` in t = x − a, defect bound ρ, weight w, Grönwall
rate K, exp-bound parameters N, n, and the claimed bounds G on |θ − p|, G1 on |θ' − p'|. -/
structure Cell where
  a : ℚ
  h : ℚ
  c : List ℚ
  ρ : ℚ
  w : ℚ
  K : ℚ
  N : ℕ
  n : ℕ
  G : ℚ
  G1 : ℚ

/-- Grönwall input: incoming errors plus the jump to the cell's own starting values. -/
def Cell.δ (d : Cell) (v0 v1 e0 e1 : ℚ) : ℚ :=
  max (e0 + |v0 - peQ d.c 0|) (d.w * (e1 + |v1 - peQ (pd d.c) 0|))

def Cell.ok (d : Cell) (v0 v1 e0 e1 : ℚ) : Bool :=
  decide (0 < d.a) && decide (0 < d.h) && decide (0 < d.w) && decide (0 < d.N) &&
  decide (0 < d.n) && decide (0 ≤ e0) && decide (0 ≤ e1) && decide (0 ≤ d.ρ) &&
  decide (d.K * d.h ≤ d.N) &&
  decide (peQ (pabs (defPoly d.a d.c)) d.h ≤ d.ρ * d.a) &&
  decide (1 / d.w ≤ d.K) && decide (d.w * 3 + 2 / d.a ≤ d.K) &&
  decide (peQ (pabs d.c) d.h ≤ 1) &&
  decide (d.δ v0 v1 e0 e1 * expUp d.N d.n (d.K * d.h) +
    d.w * d.ρ / d.K * (expUp d.N d.n (d.K * d.h) - 1) ≤ d.G) &&
  decide (d.G ≤ d.w * d.G1)

theorem Cell.sound (L : LE θ θ1 θ2 X) (d : Cell) {v0 v1 e0 e1 : ℚ}
    (hok : d.ok v0 v1 e0 e1 = true) (hX : ((d.a + d.h : ℚ) : ℝ) ≤ X)
    (h0 : |θ d.a - v0| ≤ e0) (h1 : |θ1 d.a - v1| ≤ e1) :
    ∀ x ∈ Icc (d.a : ℝ) (d.a + d.h),
      |θ x - pe d.c (x - d.a)| ≤ d.G ∧ |θ1 x - pe (pd d.c) (x - d.a)| ≤ d.G1 := by
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hh⟩, hw⟩, hN⟩, hn⟩, he0⟩, he1⟩, hρ⟩, hKN⟩, hdef⟩, hK1⟩, hK2⟩,
    hpB⟩, hG⟩, hG1⟩ := hok
  have ha' : (0 : ℝ) < d.a := by exact_mod_cast ha
  have hh' : (0 : ℝ) < d.h := by exact_mod_cast hh
  have hw' : (0 : ℝ) < d.w := by exact_mod_cast hw
  have hρ' : (0 : ℝ) ≤ d.ρ := by exact_mod_cast hρ
  have hK1' : 1 / (d.w : ℝ) ≤ d.K := by exact_mod_cast hK1
  have hK2' : (d.w : ℝ) * (3 * 1 ^ 2) + 2 / d.a ≤ d.K := by
    rw [one_pow, mul_one]; exact_mod_cast hK2
  have hK0 : (0 : ℝ) < d.K := lt_of_lt_of_le (by positivity) hK1'
  have hX' : (d.a : ℝ) + d.h ≤ X := by exact_mod_cast hX
  set δ := d.δ v0 v1 e0 e1 with hδ
  set E := expUp d.N d.n (d.K * d.h) with hE
  have hδ0 : |θ d.a - pe d.c (d.a - d.a)| ≤ δ := by
    rw [sub_self, show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, pe_cast]
    have : |θ d.a - ((peQ d.c 0 : ℚ) : ℝ)| ≤ |θ d.a - v0| + |(v0 : ℝ) - peQ d.c 0| :=
      abs_sub_le _ _ _
    have hm : ((e0 + |v0 - peQ d.c 0| : ℚ) : ℝ) ≤ δ := by
      rw [hδ, Cell.δ]; exact_mod_cast le_max_left _ _
    push_cast at hm; linarith
  have hδ1 : (d.w : ℝ) * |θ1 d.a - pe (pd d.c) (d.a - d.a)| ≤ δ := by
    rw [sub_self, show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, pe_cast]
    have : |θ1 d.a - ((peQ (pd d.c) 0 : ℚ) : ℝ)| ≤
        |θ1 d.a - v1| + |(v1 : ℝ) - peQ (pd d.c) 0| := abs_sub_le _ _ _
    have hm : ((d.w * (e1 + |v1 - peQ (pd d.c) 0|) : ℚ) : ℝ) ≤ δ := by
      rw [hδ, Cell.δ]; exact_mod_cast le_max_right _ _
    push_cast at hm
    have := mul_le_mul_of_nonneg_left (by linarith : |θ1 d.a - ((peQ (pd d.c) 0 : ℚ) : ℝ)| ≤
      e1 + |(v1 : ℝ) - peQ (pd d.c) 0|) hw'.le
    linarith
  have step := cell_step L (a := d.a) (b := d.a + d.h) (B := 1) (w := d.w) (ρ := d.ρ)
    (δ := δ) (K := d.K) ha' hX' hw' (p := fun x => pe d.c (x - d.a))
    (p1 := fun x => pe (pd d.c) (x - d.a)) (p2 := fun x => pe (pd (pd d.c)) (x - d.a))
    (fun x _ => hasDerivAt_shift d.c d.a x) (fun x _ => hasDerivAt_shift (pd d.c) d.a x)
    (fun x hx => abs_le_one L x ⟨ha'.le.trans hx.1, hx.2.trans hX'⟩)
    (fun x hx => by
      have := abs_pe_le d.c (sub_nonneg.2 hx.1) (by linarith [hx.2] : x - d.a ≤ d.h)
      rw [pe_pabs_cast] at this
      have hb : ((peQ (pabs d.c) d.h : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hpB
      exact this.trans hb)
    (fun x hx => by
      have hx0 : 0 < x := ha'.trans_le hx.1
      show |pe (pd (pd d.c)) (x - d.a) + 2 / x * pe (pd d.c) (x - d.a) + pe d.c (x - d.a) ^ 3|
        ≤ (d.ρ : ℝ)
      rw [defect_eq d.a d.c hx0.ne', abs_div, abs_of_pos hx0]
      have h1 := abs_pe_le (defPoly d.a d.c) (sub_nonneg.2 hx.1)
        (by linarith [hx.2] : x - d.a ≤ d.h)
      rw [pe_pabs_cast] at h1
      have h2 : ((peQ (pabs (defPoly d.a d.c)) d.h : ℚ) : ℝ) ≤ d.ρ * d.a := by
        exact_mod_cast hdef
      rw [div_le_iff₀ hx0]
      have : (d.ρ : ℝ) * d.a ≤ d.ρ * x := mul_le_mul_of_nonneg_left hx.1 hρ'
      linarith)
    hK1' hK2' hδ0 hδ1
  have hEr : ∀ t : ℝ, 0 ≤ t → t ≤ d.h → Real.exp (d.K * t) ≤ (E : ℝ) := by
    intro t _ ht
    have hx : (0 : ℚ) ≤ d.K * d.h := by
      have : (0 : ℚ) < d.K := by exact_mod_cast hK0
      positivity
    have := exp_le_expUp hN hn hx hKN
    push_cast at this
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hK0.le)).trans this
  have hGr : (δ : ℝ) * E + d.w * d.ρ / d.K * (E - 1) ≤ d.G := by exact_mod_cast hG
  have hG1r : (d.G : ℝ) ≤ d.w * d.G1 := by exact_mod_cast hG1
  have hδnn : (0 : ℝ) ≤ δ := (abs_nonneg _).trans hδ0
  intro x hx
  obtain ⟨s1, s2⟩ := step x hx
  have gb := gronwall_le (t := x - d.a) hK0 hδnn (mul_nonneg hw'.le hρ')
    (hEr _ (sub_nonneg.2 hx.1) (by linarith [hx.2]))
  refine ⟨by linarith, ?_⟩
  have : (d.w : ℝ) * |θ1 x - pe (pd d.c) (x - d.a)| ≤ d.w * d.G1 := by linarith
  exact le_of_mul_le_mul_left this hw'

/-! ## Chains of cells -/

/-- Cells laid end to end, starting at `a` with θ(a) ∈ v0 ± e0, θ'(a) ∈ v1 ± e1, all
inside [0, Xq]. -/
def chainOK (Xq : ℚ) : ℚ → ℚ → ℚ → ℚ → ℚ → List Cell → Bool
  | _, _, _, _, _, [] => true
  | a, v0, v1, e0, e1, d :: ds =>
    decide (d.a = a) && decide (d.a + d.h ≤ Xq) && d.ok v0 v1 e0 e1 &&
      chainOK Xq (d.a + d.h) (peQ d.c d.h) (peQ (pd d.c) d.h) d.G d.G1 ds

theorem chain_sound (L : LE θ θ1 θ2 X) {Xq : ℚ} (hXq : (Xq : ℝ) ≤ X) :
    ∀ (ds : List Cell) (a v0 v1 e0 e1 : ℚ), chainOK Xq a v0 v1 e0 e1 ds = true →
      |θ a - v0| ≤ e0 → |θ1 a - v1| ≤ e1 →
      ∀ d ∈ ds, ∀ x ∈ Icc (d.a : ℝ) (d.a + d.h),
        |θ x - pe d.c (x - d.a)| ≤ d.G ∧ |θ1 x - pe (pd d.c) (x - d.a)| ≤ d.G1 := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ _ _ _ d hd; simp at hd
  | cons d ds ih =>
    intro a v0 v1 e0 e1 hok h0 h1
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hda, hdX⟩, hdok⟩, hrest⟩ := hok
    subst hda
    have hX : ((d.a + d.h : ℚ) : ℝ) ≤ X := le_trans (by exact_mod_cast hdX) hXq
    have hs := d.sound L hdok hX h0 h1
    have hh : (0 : ℝ) ≤ d.h := by
      simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq] at hdok
      exact_mod_cast hdok.1.1.1.1.1.1.1.1.1.1.1.1.1.2.le
    have hb := hs (d.a + d.h) ⟨by linarith, le_rfl⟩
    have e : ((d.a + d.h : ℚ) : ℝ) - d.a = d.h := by push_cast; ring
    have hb0 : |θ ((d.a + d.h : ℚ) : ℝ) - peQ d.c d.h| ≤ d.G := by
      rw [← pe_cast, ← e]; push_cast; exact hb.1
    have hb1 : |θ1 ((d.a + d.h : ℚ) : ℝ) - peQ (pd d.c) d.h| ≤ d.G1 := by
      rw [← pe_cast, ← e]; push_cast; exact hb.2
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hs
    · exact ih _ _ _ _ _ hrest hb0 hb1 d' hd'

/-! ## Sign of θ and the surface -/

/-- The enclosure of one cell, as a proposition. -/
def Encl (θ θ1 : ℝ → ℝ) (d : Cell) : Prop :=
  ∀ x ∈ Icc (d.a : ℝ) (d.a + d.h),
    |θ x - pe d.c (x - d.a)| ≤ d.G ∧ |θ1 x - pe (pd d.c) (x - d.a)| ≤ d.G1

/-- θ' < 0 on the cell: the upper bound of p' plus G1 is negative. -/
def Cell.slopeNeg (d : Cell) : Bool :=
  match pd d.c with
  | s0 :: s => decide (s0 + d.h * peQ (pabs s) d.h + d.G1 < 0)
  | [] => false

theorem Cell.slope_neg (d : Cell) (hE : Encl θ θ1 d) (hs : d.slopeNeg = true) :
    ∀ x ∈ Icc (d.a : ℝ) (d.a + d.h), θ1 x < 0 := by
  intro x hx
  have h1 := (hE x hx).2
  unfold Cell.slopeNeg at hs
  generalize hp : pd d.c = P at hs h1
  rcases P with _ | ⟨s0, s⟩
  · simp at hs
  simp only [decide_eq_true_eq] at hs
  have u := pe_le_high s0 s (sub_nonneg.2 hx.1) (by linarith [hx.2] : x - d.a ≤ d.h)
  rw [pe_pabs_cast] at u
  have hs' : (s0 : ℝ) + d.h * ((peQ (pabs s) d.h : ℚ) : ℝ) + d.G1 < 0 := by exact_mod_cast hs
  rw [abs_le] at h1
  linarith [h1.2]

/-- θ' < 0 on [a, b] makes θ strictly decreasing there. -/
theorem strictAnti_of_slope (L : LE θ θ1 θ2 X) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ X)
    (hneg : ∀ x ∈ Icc a b, θ1 x < 0) : StrictAntiOn θ (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · exact fun x hx => (L.hθ x ⟨ha.trans hx.1, hx.2.trans hb⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(L.hθ x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩).deriv]
    exact hneg x (Ioo_subset_Icc_self hx)

/-- θ > 0 on a cell: θ' < 0 there and θ > 0 at the right end. -/
def Cell.posOK (d : Cell) : Bool :=
  d.slopeNeg && decide (0 ≤ d.a) && decide (0 ≤ d.h) && decide (d.G < peQ d.c d.h)

theorem Cell.pos (L : LE θ θ1 θ2 X) (d : Cell) (hE : Encl θ θ1 d) (hok : d.posOK = true)
    (hX : (d.a : ℝ) + d.h ≤ X) : ∀ x ∈ Icc (d.a : ℝ) (d.a + d.h), 0 < θ x := by
  simp only [Cell.posOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hs, ha⟩, hh⟩, hG⟩ := hok
  have ha' : (0 : ℝ) ≤ d.a := by exact_mod_cast ha
  have hh' : (0 : ℝ) ≤ d.h := by exact_mod_cast hh
  have hanti := strictAnti_of_slope L ha' hX (d.slope_neg hE hs)
  have hbI : (d.a : ℝ) + d.h ∈ Icc (d.a : ℝ) (d.a + d.h) := ⟨by linarith, le_rfl⟩
  have hb := (hE _ hbI).1
  rw [show (d.a : ℝ) + d.h - d.a = (d.h : ℚ) by ring, pe_cast] at hb
  have hG' : (d.G : ℝ) < peQ d.c d.h := by exact_mod_cast hG
  rw [abs_le] at hb
  have hθb : 0 < θ (d.a + d.h) := by linarith [hb.1]
  intro x hx
  exact lt_of_lt_of_le hθb (hanti.antitoneOn hx hbI hx.2)

/-- Right end of a chain of cells starting at a. -/
def chainEnd : ℚ → List Cell → ℚ
  | a, [] => a
  | _, d :: ds => chainEnd (d.a + d.h) ds

/-- Cells laid end to end from a, with nonnegative widths. -/
def adjOK : ℚ → List Cell → Bool
  | _, [] => true
  | a, d :: ds => decide (d.a = a) && decide (0 ≤ d.h) && adjOK (d.a + d.h) ds

theorem chain_cover : ∀ (ds : List Cell) (a : ℚ), adjOK a ds = true →
    ∀ x : ℝ, (a : ℝ) < x → x ≤ chainEnd a ds → ∃ d ∈ ds, x ∈ Icc (d.a : ℝ) (d.a + d.h) := by
  intro ds
  induction ds with
  | nil => intro a _ x h1 h2; simp only [chainEnd] at h2; linarith
  | cons d ds ih =>
    intro a hok x h1 h2
    simp only [adjOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hda, _⟩, hrest⟩ := hok
    simp only [chainEnd] at h2
    by_cases hx : x ≤ (d.a : ℝ) + d.h
    · exact ⟨d, List.mem_cons_self .., ⟨by rw [hda]; exact h1.le, hx⟩⟩
    · obtain ⟨d', hd', hx'⟩ := ih (d.a + d.h) hrest x (by push_cast; linarith) h2
      exact ⟨d', List.mem_cons_of_mem _ hd', hx'⟩

/-- Surface check on the last cell: θ' < 0, θ(lo) > 0 > θ(hi), and the slope bracket at any
point of [lo, hi] (via |p''| ≤ M on the cell). -/
def Cell.surfOK (d : Cell) (lo hi slo shi : ℚ) : Bool :=
  d.slopeNeg && decide (0 ≤ d.a) && decide (d.a ≤ lo) && decide (lo < hi) &&
  decide (hi ≤ d.a + d.h) && decide (d.G < peQ d.c (lo - d.a)) &&
  decide (peQ d.c (hi - d.a) + d.G < 0) &&
  decide (slo ≤ peQ (pd d.c) (lo - d.a) - (hi - lo) * peQ (pabs (pd (pd d.c))) d.h - d.G1) &&
  decide (peQ (pd d.c) (lo - d.a) + (hi - lo) * peQ (pabs (pd (pd d.c))) d.h + d.G1 ≤ shi)

theorem Cell.surface (L : LE θ θ1 θ2 X) (d : Cell) (hE : Encl θ θ1 d) {lo hi slo shi : ℚ}
    (hok : d.surfOK lo hi slo shi = true) (hX : (d.a : ℝ) + d.h ≤ X) :
    ∃ ξ₁ ∈ Ioo (lo : ℝ) hi, θ ξ₁ = 0 ∧ (slo : ℝ) ≤ θ1 ξ₁ ∧ θ1 ξ₁ ≤ shi ∧
      (∀ x ∈ Ico (d.a : ℝ) ξ₁, 0 < θ x) ∧ ∀ x ∈ Ioc ξ₁ (hi : ℝ), θ x < 0 := by
  simp only [Cell.surfOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hal⟩, hlh⟩, hhb⟩, hplo⟩, hphi⟩, hslo⟩, hshi⟩ := hok
  have ha' : (0 : ℝ) ≤ d.a := by exact_mod_cast ha
  have hal' : (d.a : ℝ) ≤ lo := by exact_mod_cast hal
  have hlh' : (lo : ℝ) < hi := by exact_mod_cast hlh
  have hhb' : (hi : ℝ) ≤ d.a + d.h := by exact_mod_cast hhb
  have hanti := strictAnti_of_slope L ha' hX (d.slope_neg hE hs)
  have hloI : (lo : ℝ) ∈ Icc (d.a : ℝ) (d.a + d.h) := ⟨hal', by linarith⟩
  have hhiI : (hi : ℝ) ∈ Icc (d.a : ℝ) (d.a + d.h) := ⟨by linarith, hhb'⟩
  have elo : (lo : ℝ) - d.a = ((lo - d.a : ℚ) : ℝ) := by push_cast; ring
  have ehi : (hi : ℝ) - d.a = ((hi - d.a : ℚ) : ℝ) := by push_cast; ring
  have hθlo : 0 < θ lo := by
    have := (hE _ hloI).1
    rw [elo, pe_cast, abs_le] at this
    have : (d.G : ℝ) < peQ d.c (lo - d.a) := by exact_mod_cast hplo
    linarith
  have hθhi : θ hi < 0 := by
    have := (hE _ hhiI).1
    rw [ehi, pe_cast, abs_le] at this
    have : ((peQ d.c (hi - d.a) : ℚ) : ℝ) + d.G < 0 := by exact_mod_cast hphi
    linarith
  have hsub : Icc (lo : ℝ) hi ⊆ Icc (d.a : ℝ) (d.a + d.h) := Icc_subset_Icc hal' hhb'
  have hcont : ContinuousOn θ (Icc (lo : ℝ) hi) := fun x hx =>
    (L.hθ x ⟨ha'.trans (hsub hx).1, (hsub hx).2.trans hX⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξI, hξ0⟩ := intermediate_value_Icc' hlh'.le hcont ⟨hθhi.le, hθlo.le⟩
  have hξlo : (lo : ℝ) < ξ₁ := lt_of_le_of_ne hξI.1 (fun h => by rw [← h] at hξ0; linarith)
  have hξhi : ξ₁ < hi := lt_of_le_of_ne hξI.2 (fun h => by rw [h] at hξ0; linarith)
  have hξC : ξ₁ ∈ Icc (d.a : ℝ) (d.a + d.h) := hsub hξI
  -- slope at ξ₁
  set M := peQ (pabs (pd (pd d.c))) d.h with hM
  have hh' : (0 : ℝ) ≤ d.h := by linarith [hloI.2, hloI.1]
  have mvt : |pe (pd d.c) (ξ₁ - d.a) - pe (pd d.c) (lo - d.a)| ≤ M * (ξ₁ - lo) := by
    have := (convex_Icc (0 : ℝ) d.h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := pe (pd d.c)) (f' := pe (pd (pd d.c))) (C := (M : ℝ))
      (fun t _ => (pe_hasDerivAt (pd d.c) t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, hM, ← pe_pabs_cast]; exact abs_pe_le _ ht.1 ht.2)
      (x := (lo : ℝ) - d.a) (y := ξ₁ - d.a) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    simp only [Real.norm_eq_abs] at this
    rwa [show ξ₁ - (d.a : ℝ) - (lo - d.a) = ξ₁ - lo by ring, abs_of_pos (sub_pos.2 hξlo)] at this
  have hM0 : (0 : ℝ) ≤ M := by rw [hM, ← pe_pabs_cast]; exact pe_pabs_nonneg _ hh'
  have hMw : (M : ℝ) * (ξ₁ - lo) ≤ M * (hi - lo) := mul_le_mul_of_nonneg_left (by linarith) hM0
  have hθ1 := (hE _ hξC).2
  have hslo' : (slo : ℝ) ≤ peQ (pd d.c) (lo - d.a) - (hi - lo) * M - d.G1 := by
    exact_mod_cast hslo
  have hshi' : ((peQ (pd d.c) (lo - d.a) : ℚ) : ℝ) + (hi - lo) * M + d.G1 ≤ shi := by
    exact_mod_cast hshi
  rw [elo, pe_cast] at mvt
  rw [abs_le] at mvt hθ1
  refine ⟨ξ₁, ⟨hξlo, hξhi⟩, hξ0, by nlinarith, by nlinarith, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ Icc (d.a : ℝ) (d.a + d.h) := ⟨hx.1, by linarith [hx.2, hξC.2]⟩
    rw [← hξ0]; exact hanti hxC hξC hx.2
  · intro x hx
    have hxC : x ∈ Icc (d.a : ℝ) (d.a + d.h) := ⟨by linarith [hx.1, hξC.1], by linarith [hx.2]⟩
    rw [← hξ0]; exact hanti hξC hxC hx.1

end JVGPhysicsProver.Validated
