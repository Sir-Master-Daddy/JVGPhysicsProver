import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Rat.Cast.Order

/-!
# Exact rational polynomials for validated numerics (Dec 5, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The solar certificate (Lane–Emden profile, then the screening field) is built from
polynomial pieces with rational coefficients. A polynomial is a list `[c₀, c₁, …]` of
rationals, evaluated in Horner form. Every operation the certificates need (sum, product,
derivative, bound on an interval) is defined on the lists, so the arithmetic runs exactly in ℚ
and is checked by the kernel (`decide +kernel`, standard axioms only); the lemmas here carry
each result over to the real function.

* `pe c x`: the real value; `peQ c q`: the rational value, `pe_cast`.
* `padd`, `pmul`, `psmul`, `pd` with `pe_padd`, `pe_pmul`, `pe_psmul`, `pe_hasDerivAt`.
* `pabs`: `abs_pe_le` gives |p(t)| ≤ Σ|cₖ| hᵏ for 0 ≤ t ≤ h; `pe_ge_low` the matching lower
  bound c₀ − h·Σ|cₖ₊₁| hᵏ.
-/

namespace JVGPhysicsProver.Validated

/-- Real value of the polynomial with rational coefficients `c` (Horner form). -/
def pe : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: t, x => (a : ℝ) + x * pe t x

/-- Rational value. -/
def peQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: t, x => a + x * peQ t x

theorem pe_cast (c : List ℚ) (q : ℚ) : pe c (q : ℝ) = ((peQ c q : ℚ) : ℝ) := by
  induction c with
  | nil => simp [pe, peQ]
  | cons a t ih => simp [pe, peQ, ih]

def padd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: padd a b

theorem pe_padd (a b : List ℚ) (x : ℝ) : pe (padd a b) x = pe a x + pe b x := by
  induction a generalizing b with
  | nil => simp [padd, pe]
  | cons p a ih =>
    cases b with
    | nil => simp [padd, pe]
    | cons q b => simp only [padd, pe, ih]; push_cast; ring

def psmul (s : ℚ) (a : List ℚ) : List ℚ := a.map (s * ·)

theorem pe_psmul (s : ℚ) (a : List ℚ) (x : ℝ) : pe (psmul s a) x = s * pe a x := by
  induction a with
  | nil => simp [psmul, pe]
  | cons p a ih =>
    simp only [psmul, List.map_cons, pe] at ih ⊢
    rw [ih]; push_cast; ring

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => padd (psmul x b) (0 :: pmul a b)

theorem pe_pmul (a b : List ℚ) (x : ℝ) : pe (pmul a b) x = pe a x * pe b x := by
  induction a with
  | nil => simp [pmul, pe]
  | cons p a ih => simp only [pmul, pe_padd, pe_psmul, pe, ih]; push_cast; ring

/-- Derivative, structurally matching Horner form: d(a + x P) = P + x P'. -/
def pd : List ℚ → List ℚ
  | [] => []
  | _ :: t => padd t (0 :: pd t)

theorem pe_hasDerivAt (c : List ℚ) (x : ℝ) : HasDerivAt (pe c) (pe (pd c) x) x := by
  induction c generalizing x with
  | nil => simpa [pe, pd] using hasDerivAt_const x (0 : ℝ)
  | cons a t ih =>
    have h : HasDerivAt (fun y => (a : ℝ) + y * pe t y) (1 * pe t x + x * pe (pd t) x) x :=
      ((hasDerivAt_id' x).mul (ih x)).const_add (a : ℝ)
    have e : (fun y => (a : ℝ) + y * pe t y) = pe (a :: t) := by funext y; simp [pe]
    rw [e] at h
    refine h.congr_deriv ?_
    simp only [pd, pe_padd, pe]; push_cast; ring

def pabs (c : List ℚ) : List ℚ := c.map (fun a => |a|)

theorem pe_pabs_nonneg (c : List ℚ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ pe (pabs c) h := by
  induction c with
  | nil => simp [pabs, pe]
  | cons a t ih =>
    simp only [pabs, List.map_cons, pe] at ih ⊢
    have : (0 : ℝ) ≤ ((|a| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg a
    positivity

/-- |p(t)| ≤ Σ |cₖ| hᵏ for 0 ≤ t ≤ h. -/
theorem abs_pe_le (c : List ℚ) {t h : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    |pe c t| ≤ pe (pabs c) h := by
  induction c with
  | nil => simp [pabs, pe]
  | cons a s ih =>
    simp only [pabs, List.map_cons, pe] at ih ⊢
    have hn := pe_pabs_nonneg s (ht.trans hth)
    simp only [pabs] at hn
    calc |(a : ℝ) + t * pe s t| ≤ |(a : ℝ)| + |t * pe s t| := abs_add_le _ _
      _ = |(a : ℝ)| + t * |pe s t| := by rw [abs_mul, abs_of_nonneg ht]
      _ ≤ ((|a| : ℚ) : ℝ) + h * pe (List.map (fun a => |a|) s) h := by
        push_cast
        have hh : 0 ≤ h := ht.trans hth
        have k1 : t * |pe s t| ≤ t * pe (List.map (fun a => |a|) s) h :=
          mul_le_mul_of_nonneg_left ih ht
        have k2 : t * pe (List.map (fun a => |a|) s) h ≤ h * pe (List.map (fun a => |a|) s) h :=
          mul_le_mul_of_nonneg_right hth hn
        have k3 : |(a : ℝ)| = ((|a| : ℚ) : ℝ) := by push_cast; rfl
        linarith

/-- Lower bound: p(t) ≥ c₀ − h·Σ|cₖ₊₁| hᵏ for 0 ≤ t ≤ h. -/
theorem pe_ge_low (a : ℚ) (s : List ℚ) {t h : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    (a : ℝ) - h * pe (pabs s) h ≤ pe (a :: s) t := by
  simp only [pe]
  have h1 := abs_pe_le s ht hth
  have h2 : -(t * pe (pabs s) h) ≤ t * pe s t := by
    have := neg_abs_le (pe s t)
    nlinarith [abs_nonneg (pe s t)]
  have h3 : t * pe (pabs s) h ≤ h * pe (pabs s) h :=
    mul_le_mul_of_nonneg_right hth (pe_pabs_nonneg s (ht.trans hth))
  linarith

/-- Upper bound: p(t) ≤ c₀ + h·Σ|cₖ₊₁| hᵏ for 0 ≤ t ≤ h. -/
theorem pe_le_high (a : ℚ) (s : List ℚ) {t h : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    pe (a :: s) t ≤ (a : ℝ) + h * pe (pabs s) h := by
  simp only [pe]
  have h1 := abs_pe_le s ht hth
  have h2 : t * pe s t ≤ t * pe (pabs s) h :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) ht
  have h3 : t * pe (pabs s) h ≤ h * pe (pabs s) h :=
    mul_le_mul_of_nonneg_right hth (pe_pabs_nonneg s (ht.trans hth))
  linarith

/-- The real value of `pabs c` at a rational point is the rational value. -/
theorem pe_pabs_cast (c : List ℚ) (q : ℚ) : pe (pabs c) (q : ℝ) = ((peQ (pabs c) q : ℚ) : ℝ) :=
  pe_cast _ _

end JVGPhysicsProver.Validated
