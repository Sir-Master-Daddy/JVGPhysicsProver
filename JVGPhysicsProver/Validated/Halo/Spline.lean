import JVGPhysicsProver.Validated.Poly
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Halo certificates H3b: piecewise polynomials and exact positivity (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

* `pshift`: Taylor shift of a rational polynomial, `pe_pshift`.
* `lowB`, `posOn`: positivity of a polynomial on [0, w], checked by splitting at rational
  break points and the crude bound of `Poly.pe_ge_low` on each piece (`posOn_sound`).
  `posOn` is a `Bool`, so `decide +kernel` runs it in exact rational arithmetic.
* `spl`: a piecewise function `if r ≤ b₁ then p₁(r − a₁) else if r ≤ b₂ then … else T r`
  with polynomial pieces and an arbitrary tail T. `spl_hasDerivAt`: if the pieces join in
  value and slope (and the tail is differentiable beyond the last break), the function is
  differentiable everywhere, with the piecewise derivative. Applied twice it gives a C²
  field, which is what the comparison principle needs (ψ and the flux r²ψ').
-/

namespace JVGPhysicsProver.Validated.Halo
open Set Filter Topology JVGPhysicsProver.Validated

theorem ite_true_of {p : Prop} [Decidable p] (h : p) {α : Type*} {a b : α} : (if p then a else b) = a := by
  simp [h]
theorem ite_false_of {p : Prop} [Decidable p] (h : ¬ p) {α : Type*} {a b : α} : (if p then a else b) = b := by
  simp [h]

/-! ## Taylor shift -/

def pshift : List ℚ → ℚ → List ℚ
  | [], _ => []
  | a :: t, d => padd [a] (pmul [d, 1] (pshift t d))

theorem pe_pshift (c : List ℚ) (d : ℚ) (t : ℝ) : pe (pshift c d) t = pe c (t + d) := by
  induction c with
  | nil => simp [pshift, pe]
  | cons a s ih => simp only [pshift, pe_padd, pe_pmul, ih, pe]; push_cast; ring

/-! ## Exact positivity on an interval -/

/-- Crude lower bound of `pe c` on [0, s] (`Poly.pe_ge_low`). -/
def lowB : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: t, s => a - s * peQ (pabs t) s

theorem lowB_sound (c : List ℚ) {s : ℚ} {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ((lowB c s : ℚ) : ℝ) ≤ pe c t := by
  cases c with
  | nil => simp [lowB, pe]
  | cons a u =>
    have := pe_ge_low a u ht hts
    simp only [lowB]; push_cast; rw [← pe_pabs_cast]; exact this

/-- `posOn c (b₀ :: b₁ :: …)`: on every [bⱼ, bⱼ₊₁] the shifted polynomial passes the crude
bound with a positive margin. -/
def posOn (c : List ℚ) : List ℚ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && decide (0 < lowB (pshift c x) (y - x)) && posOn c (y :: rest)

/-- One piece: if [x, y] passes, the polynomial is positive there. -/
theorem piece_pos (c : List ℚ) {x y : ℚ} (hlow : 0 < lowB (pshift c x) (y - x)) {t : ℝ}
    (h1 : (x : ℝ) ≤ t) (h2 : t ≤ (y : ℝ)) : 0 < pe c t := by
  have hb := lowB_sound (pshift c x) (s := y - x) (t := t - x) (by linarith) (by push_cast; linarith)
  rw [pe_pshift, sub_add_cancel] at hb
  exact lt_of_lt_of_le (by exact_mod_cast hlow) hb

theorem posOn_sound (c : List ℚ) :
    ∀ (L : List ℚ) (x0 y : ℚ), posOn c (x0 :: y :: L) = true →
      ∀ t : ℝ, (x0 : ℝ) ≤ t → t ≤ ((y :: L).getLast (by simp) : ℚ) → 0 < pe c t := by
  intro L
  induction L with
  | nil =>
    intro x0 y hok t h1 h2
    simp only [posOn, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact piece_pos c hok.1.2 h1 (by simpa using h2)
  | cons z rest ih =>
    intro x0 y hok t h1 h2
    have e : posOn c (x0 :: y :: z :: rest) = (decide (x0 < y) &&
        decide (0 < lowB (pshift c x0) (y - x0)) && posOn c (y :: z :: rest)) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
    have hrest := hok.2
    have hlow := hok.1.2
    by_cases hty : t ≤ (y : ℝ)
    · exact piece_pos c hlow h1 hty
    · push Not at hty
      exact ih y z hrest t hty.le (by simpa [List.getLast_cons] using h2)

/-! ## Piecewise functions -/

/-- If g is differentiable everywhere, h at every point from b on, and the two agree in value
and slope at b, then `if r ≤ b then g else h` is differentiable everywhere. -/
theorem hasDerivAt_join {g h g' h' : ℝ → ℝ} {b : ℝ} (hg : ∀ r, HasDerivAt g (g' r) r)
    (hh : ∀ r, b ≤ r → HasDerivAt h (h' r) r) (hv : g b = h b) (hd : g' b = h' b) (r : ℝ) :
    HasDerivAt (fun x => if x ≤ b then g x else h x) (if r ≤ b then g' r else h' r) r := by
  rcases lt_trichotomy r b with hrb | hrb | hrb
  · rw [ite_true_of hrb.le]
    refine (hg r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hrb] with x hx
    simp [show x ≤ b from le_of_lt hx]
  · subst hrb
    rw [ite_true_of le_rfl]
    have h1 : HasDerivWithinAt (fun x => if x ≤ r then g x else h x) (g' r) (Iic r) r :=
      (hg r).hasDerivWithinAt.congr (fun x hx => ite_true_of hx) (ite_true_of le_rfl)
    have h2 : HasDerivWithinAt (fun x => if x ≤ r then g x else h x) (g' r) (Ici r) r := by
      rw [hd]
      refine (hh r le_rfl).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [hv])
      by_cases hxr : x ≤ r
      · have : x = r := le_antisymm hxr hx
        subst this; simp [hv]
      · simp [hxr]
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [ite_false_of (not_le.mpr hrb)]
    refine (hh r hrb.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hrb] with x hx
    simp [show ¬ x ≤ b from not_le.mpr hx]

/-- A polynomial piece on [a, b] in the local variable t = r − a. -/
structure Seg where
  a : ℚ
  b : ℚ
  c : List ℚ

def Seg.d (s : Seg) : Seg := ⟨s.a, s.b, pd s.c⟩

/-- `if r ≤ b₁ then p₁(r − a₁) else if r ≤ b₂ then p₂(r − a₂) else … else T r`. -/
noncomputable def spl : List Seg → (ℝ → ℝ) → ℝ → ℝ
  | [], T => T
  | s :: rest, T => fun r => if r ≤ (s.b : ℝ) then pe s.c (r - s.a) else spl rest T r

/-- Join conditions: break points increase, and neighbouring pieces (and the last piece and
the tail) agree in value at each break; the last break is at or beyond B. -/
def Joins (T : ℝ → ℝ) (B : ℝ) : List Seg → Prop
  | [] => True
  | [s] => pe s.c ((s.b : ℝ) - s.a) = T s.b ∧ B ≤ (s.b : ℝ)
  | s :: t :: rest => s.b ≤ t.b ∧ pe s.c ((s.b : ℝ) - s.a) = pe t.c ((s.b : ℝ) - t.a) ∧
      Joins T B (t :: rest)

theorem pe_shift_hasDerivAt (c : List ℚ) (a : ℚ) (r : ℝ) :
    HasDerivAt (fun x => pe c (x - a)) (pe (pd c) (r - a)) r := by
  exact (pe_hasDerivAt c (r - a)).comp_sub_const r (a : ℝ)

theorem spl_eval_of_le {s : Seg} {rest : List Seg} {T : ℝ → ℝ} {r : ℝ} (h : r ≤ (s.b : ℝ)) :
    spl (s :: rest) T r = pe s.c (r - s.a) := by
  simp [spl, h]

/-- **Differentiability of a joined piecewise function.** If the pieces join in value
(`Joins T B L`) and their derivatives join in value (`Joins T' B (L.map Seg.d)`), and the
tail is differentiable from B on, the function is differentiable everywhere with the
piecewise derivative. -/
theorem spl_hasDerivAt {T T' : ℝ → ℝ} {B : ℝ} (hT : ∀ r, B ≤ r → HasDerivAt T (T' r) r) :
    ∀ (L : List Seg), L ≠ [] → Joins T B L → Joins T' B (L.map Seg.d) →
      ∀ r, HasDerivAt (spl L T) (spl (L.map Seg.d) T' r) r := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons s rest ih =>
    intro _ hJ hJ' r
    cases rest with
    | nil =>
      obtain ⟨hv, hB⟩ := hJ
      obtain ⟨hd, _⟩ := hJ'
      have := hasDerivAt_join (g := fun x => pe s.c (x - s.a)) (h := T)
        (g' := fun x => pe (pd s.c) (x - s.a)) (h' := T') (b := s.b)
        (pe_shift_hasDerivAt s.c s.a) (fun x hx => hT x (hB.trans hx)) hv hd r
      simpa [spl, Seg.d] using this
    | cons t rest' =>
      obtain ⟨hbt, hv, hJr⟩ := hJ
      obtain ⟨_, hd, hJr'⟩ := hJ'
      have ihr := ih (by simp) hJr hJr'
      have hv' : pe s.c ((s.b : ℝ) - s.a) = spl (t :: rest') T s.b := by
        rw [spl_eval_of_le (by exact_mod_cast hbt)]; exact hv
      have hd' : pe (pd s.c) ((s.b : ℝ) - s.a) = spl ((t :: rest').map Seg.d) T' s.b := by
        rw [List.map_cons, spl_eval_of_le (by simp [Seg.d]; exact_mod_cast hbt)]
        simpa [Seg.d] using hd
      have := hasDerivAt_join (g := fun x => pe s.c (x - s.a)) (h := spl (t :: rest') T)
        (g' := fun x => pe (pd s.c) (x - s.a)) (h' := spl ((t :: rest').map Seg.d) T')
        (b := s.b) (pe_shift_hasDerivAt s.c s.a) (fun x _ => ihr x) hv' hd' r
      simpa [spl, Seg.d] using this

/-! ## Decidable join check and the tail in s = 1/r -/

/-- Rational join check; `tv` is the tail's value at the last break `B`. -/
def joinsB (tv B : ℚ) : List Seg → Bool
  | [] => true
  | [s] => decide (peQ s.c (s.b - s.a) = tv) && decide (s.b = B)
  | s :: t :: rest => decide (s.b ≤ t.b) && decide (peQ s.c (s.b - s.a) = peQ t.c (s.b - t.a)) &&
      joinsB tv B (t :: rest)

theorem joins_of_B {T : ℝ → ℝ} {B tv : ℚ} (hT : T B = tv) :
    ∀ L : List Seg, joinsB tv B L = true → Joins T B L := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons s rest ih =>
    intro h
    cases rest with
    | nil =>
      simp only [joinsB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hv, hb⟩ := h
      refine ⟨?_, by rw [hb]⟩
      rw [hb] at hv ⊢
      have : pe s.c ((B : ℝ) - s.a) = ((peQ s.c (B - s.a) : ℚ) : ℝ) := by
        rw [← pe_cast]; push_cast; rfl
      rw [this, hv, hT]
    | cons t rest' =>
      have e : joinsB tv B (s :: t :: rest') = (decide (s.b ≤ t.b) &&
          decide (peQ s.c (s.b - s.a) = peQ t.c (s.b - t.a)) && joinsB tv B (t :: rest')) := rfl
      rw [e, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hbt, hv⟩, hr⟩ := h
      refine ⟨by exact_mod_cast hbt, ?_, ih hr⟩
      have e1 : pe s.c ((s.b : ℝ) - s.a) = ((peQ s.c (s.b - s.a) : ℚ) : ℝ) := by
        rw [← pe_cast]; push_cast; rfl
      have e2 : pe t.c ((s.b : ℝ) - t.a) = ((peQ t.c (s.b - t.a) : ℚ) : ℝ) := by
        rw [← pe_cast]; push_cast; rfl
      rw [e1, e2, hv]

/-- Coefficients of d/dr p(1/r) as a polynomial in s = 1/r: −s² p'(s). -/
def tailD (c : List ℚ) : List ℚ := pmul [0, 0, -1] (pd c)

theorem tail_hasDerivAt (c : List ℚ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x => pe c x⁻¹) (pe (tailD c) r⁻¹) r := by
  have h := (pe_hasDerivAt c r⁻¹).comp r (hasDerivAt_inv hr)
  refine h.congr_deriv ?_
  simp only [tailD, pe_pmul, pe]; push_cast; field_simp; ring

end JVGPhysicsProver.Validated.Halo
