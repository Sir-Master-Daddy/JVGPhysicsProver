import JVGPhysicsProver.Theories.BindingTest

/-!
# What the dwarf tests add (Dec 3, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.

`noDwarf P b`: the eight tests that are not dwarf tests (lunar ranging ×5, Cassini ×2, MaNGA) all
pass at coupling b. At a point where a dwarf test sets the limit U (`setsLimit P i L U`, i ≥ 8),
`MapPoints/TightenNN.lean` proves `noDwarf P (F * U)`: without the dwarfs, a coupling F times beyond
every allowed one would survive. `tightening_gap` states the consequence.
-/

namespace JVGPhysicsProver.Theories.TighteningTest
open JVGPhysicsProver.Theories.ProfileLimit JVGPhysicsProver.Theories.BindingTest
noncomputable section

/-- The eight non-dwarf tests pass at b. -/
def noDwarf (P : Point) (b : ℝ) : Prop := ∀ j : Fin 12, j.val < 8 → test P j b

/-- With the proved upper limit (`pXXX_upper`: allowed ⇒ b < U) and `noDwarf P (F * U)`, every
allowed coupling lies below U while the eight other tests still allow F·U: the dwarfs shrink the
window at least F-fold. -/
theorem tightening_gap {P : Point} {U F : ℝ} (hup : ∀ b, allowed P b → b < U)
    (hn : noDwarf P (F * U)) : ∀ b, allowed P b → b < U ∧ noDwarf P (F * U) :=
  fun b hb => ⟨hup b hb, hn⟩

end
end JVGPhysicsProver.Theories.TighteningTest
