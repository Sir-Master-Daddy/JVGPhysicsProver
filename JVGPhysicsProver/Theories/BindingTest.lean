import JVGPhysicsProver.Theories.ProfileLimit
import Mathlib.Tactic.FinCases

/-!
# Which test sets the limit at a map point (Dec 3, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

`test P j` is the j-th of the twelve tests of `ProfileLimit.allowed`, in its order:
0–4 the LLR solutions (EPM21, INPOP21, DE430, Biskupek+2020, Williams+2012), 5–6 Cassini (both
signs), 7 MaNGA, 8–9 the dwarfs with WLM's Leaman readings (r_h, outer), 10–11 the same with the
MeerKAT readings. `allowed_iff_tests`: a coupling is allowed exactly when all twelve pass.

`setsLimit P i L U`: every test passes at L, and at U every test passes except test i. With the
map's L < U one part per million apart, test i alone sets the limit at P. `MapPoints/BindNN.lean`
(scripts/gen_binding.py) proves this at every point; Table I's "Binds" column counts those theorems.
-/

namespace JVGPhysicsProver.Theories.BindingTest
open JVGPhysicsProver JVGPhysicsProver.Theories.ProfileLimit
noncomputable section

/-- The twelve tests, in the order of `allowed`. -/
def test (P : Point) : Fin 12 → ℝ → Prop
  | 0, b => dchi2 (one (kLLR P) llr_epm21) b ≤ T95.value
  | 1, b => dchi2 (one (kLLR P) llr_inpop21) b ≤ T95.value
  | 2, b => dchi2 (one (kLLR P) llr_de430) b ≤ T95.value
  | 3, b => dchi2 (one (kLLR P) llr_biskupek) b ≤ T95.value
  | 4, b => dchi2 (one (kLLR P) llr_williams) b ≤ T95.value
  | 5, b => dchi2 (one (kCas P) cassini) b ≤ T95.value
  | 6, b => dchi2 (one (-kCas P) cassini) b ≤ T95.value
  | 7, b => kD P P.Fm5 * b ≤ manga_max
  | 8, b => dchi2 [(kD P P.Fwrh, d_wlm_rh.1, d_wlm_rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
              (kD P P.Feso, d_eso488.1, d_eso488.2)] b ≤ T95.value
  | 9, b => dchi2 [(kD P P.Fwout, d_wlm_out.1, d_wlm_out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
              (kD P P.Feso, d_eso488.1, d_eso488.2)] b ≤ T95.value
  | 10, b => dchi2 [(kD P P.Fwrh, d_wlm_mk_rh.1, d_wlm_mk_rh.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
              (kD P P.Feso, d_eso488.1, d_eso488.2)] b ≤ T95.value
  | 11, b => dchi2 [(kD P P.Fwout, d_wlm_mk_out.1, d_wlm_mk_out.2), (kD P P.Fic, d_ic1613.1, d_ic1613.2),
              (kD P P.Feso, d_eso488.1, d_eso488.2)] b ≤ T95.value

/-- A coupling is allowed exactly when all twelve tests pass. -/
theorem allowed_iff_tests (P : Point) (b : ℝ) : allowed P b ↔ ∀ j, test P j b := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11⟩

/-- At b, every test passes except test i, which fails. -/
def bindsAt (P : Point) (i : Fin 12) (b : ℝ) : Prop := (∀ j, j ≠ i → test P j b) ∧ ¬ test P i b

/-- Test i sets the limit at P: all twelve pass at L, and at U only test i fails. -/
def setsLimit (P : Point) (i : Fin 12) (L U : ℝ) : Prop := allowed P L ∧ bindsAt P i U

/-- A test that sets the limit is the one that excludes U: U is not allowed. -/
theorem not_allowed_of_setsLimit {P : Point} {i : Fin 12} {L U : ℝ} (h : setsLimit P i L U) :
    ¬ allowed P U := fun hU => h.2.2 ((allowed_iff_tests P U).1 hU i)

/-- The binding test is unique: no other test fails at U. -/
theorem setsLimit_unique {P : Point} {i j : Fin 12} {L U L' : ℝ} (hi : setsLimit P i L U)
    (hj : setsLimit P j L' U) : i = j := by
  by_contra hne
  exact hj.2.2 (hi.2.1 j (Ne.symm hne))

end
end JVGPhysicsProver.Theories.BindingTest
