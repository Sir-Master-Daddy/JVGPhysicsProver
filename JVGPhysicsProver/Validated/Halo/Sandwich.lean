import JVGPhysicsProver.Theories.Comparison

/-!
# Halo certificates H3a: the comparison principle on [0, ∞) (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

A galaxy's field lives on the whole half-line: ψ'' + (2/r)ψ' = μ²(A ψ + ψ³), regular at the
centre (flux p = r²ψ' vanishes at r = 0), and ψ → v far away. The comparison principle
`Comparison.comparison_flux` works on a bounded interval [0, b] and needs u ≤ ψ at b.

Here the far-field limits supply that end condition: if a subsolution u tends to a value
strictly below v, then u(b) < ψ(b) for every large b, so u ≤ ψ on [0, b] for every large b,
hence on [0, ∞) (`below_of_limits`). The same for a supersolution tending to a value
strictly above v (`above_of_limits`). Nothing is assumed about the density profile A.
Existence of ψ is assumed (as for the Sun); the theorems say where any such ψ must lie.
-/

namespace JVGPhysicsProver.Validated.Halo
open Set Filter Topology JVGPhysicsProver.Theories.Comparison

/-- A field in flux form on [0, ∞): ψ and its flux p = r²ψ' continuous, ψ' = p/r² and
p' = g for r > 0, and no flux through the centre. -/
structure Flux (ψ p g : ℝ → ℝ) : Prop where
  cont : ContinuousOn ψ (Ici 0)
  pcont : ContinuousOn p (Ici 0)
  deriv : ∀ r, 0 < r → HasDerivAt ψ (p r / r ^ 2) r
  pderiv : ∀ r, 0 < r → HasDerivAt p (g r) r
  centre : p 0 = 0
  pos : ∀ r, 0 ≤ r → 0 < ψ r

/-- Eventually some b beyond r0 has f b < h b, when f → a < c ← h. -/
theorem exists_far {f h : ℝ → ℝ} {a c : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hh : Tendsto h atTop (𝓝 c)) (hac : a < c) (r0 : ℝ) : ∃ b, r0 < b ∧ f b < h b := by
  have hd : Tendsto (fun x => h x - f x) atTop (𝓝 (c - a)) := hh.sub hf
  have hev : ∀ᶠ x in atTop, 0 < h x - f x := hd.eventually (lt_mem_nhds (by linarith))
  obtain ⟨b, hb⟩ := (hev.and (eventually_gt_atTop r0)).exists
  exact ⟨b, hb.2, by linarith [hb.1]⟩

/-- **Lower bound on [0, ∞).** A positive subsolution whose far value is below v lies below
every positive solution that tends to v. -/
theorem below_of_limits {μ2 v vu : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ) {ψ p u P q : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3)))
    (hu : Flux u P q) (hsub : ∀ r, 0 < r → μ2 * r ^ 2 * (A r * u r + u r ^ 3) ≤ q r)
    (hψl : Tendsto ψ atTop (𝓝 v)) (hul : Tendsto u atTop (𝓝 vu)) (hlt : vu < v) :
    ∀ r, 0 ≤ r → u r ≤ ψ r := by
  intro r0 hr0
  obtain ⟨b, hb, hub⟩ := exists_far hul hψl hlt r0
  have hb0 : 0 < b := lt_of_le_of_lt hr0 hb
  have sub : Icc (0 : ℝ) b ⊆ Ici 0 := fun x hx => hx.1
  exact comparison_flux hb0 le_rfl hμ A (hu.cont.mono sub) (hψ.cont.mono sub)
    (hu.pcont.mono sub) (hψ.pcont.mono sub)
    (fun r hr => hu.deriv r hr.1) (fun r hr => hψ.deriv r hr.1)
    (fun r hr => hu.pderiv r hr.1) (fun r hr => hψ.pderiv r hr.1)
    (fun r hr => hu.pos r hr.1) (fun r hr => hψ.pos r hr.1)
    (fun r hr => hsub r hr.1) (fun r _ => le_rfl) hub.le (Or.inr ⟨hu.centre, hψ.centre⟩)
    r0 ⟨hr0, hb.le⟩

/-- **Upper bound on [0, ∞).** A positive supersolution whose far value is above v lies above
every positive solution that tends to v. -/
theorem above_of_limits {μ2 v vU : ℝ} (hμ : 0 < μ2) (A : ℝ → ℝ) {ψ p U P Q : ℝ → ℝ}
    (hψ : Flux ψ p (fun r => μ2 * r ^ 2 * (A r * ψ r + ψ r ^ 3)))
    (hU : Flux U P Q) (hsup : ∀ r, 0 < r → Q r ≤ μ2 * r ^ 2 * (A r * U r + U r ^ 3))
    (hψl : Tendsto ψ atTop (𝓝 v)) (hUl : Tendsto U atTop (𝓝 vU)) (hlt : v < vU) :
    ∀ r, 0 ≤ r → ψ r ≤ U r := by
  intro r0 hr0
  obtain ⟨b, hb, hψU⟩ := exists_far hψl hUl hlt r0
  have hb0 : 0 < b := lt_of_le_of_lt hr0 hb
  have sub : Icc (0 : ℝ) b ⊆ Ici 0 := fun x hx => hx.1
  exact comparison_flux hb0 le_rfl hμ A (hψ.cont.mono sub) (hU.cont.mono sub)
    (hψ.pcont.mono sub) (hU.pcont.mono sub)
    (fun r hr => hψ.deriv r hr.1) (fun r hr => hU.deriv r hr.1)
    (fun r hr => hψ.pderiv r hr.1) (fun r hr => hU.pderiv r hr.1)
    (fun r hr => hψ.pos r hr.1) (fun r hr => hU.pos r hr.1)
    (fun r _ => le_rfl) (fun r hr => hsup r hr.1) hψU.le (Or.inr ⟨hψ.centre, hU.centre⟩)
    r0 ⟨hr0, hb.le⟩

/-- **Density monotonicity.** The comparison is pointwise in A: a subsolution for a larger
density A' ≥ A (with u > 0) is a subsolution for A. So a certificate checked against an upper
bracket of the density bounds the true field from below, and vice versa. -/
theorem sub_of_denser {μ2 : ℝ} (hμ : 0 < μ2) {A A' : ℝ → ℝ} {u q : ℝ → ℝ}
    (hA : ∀ r, 0 < r → A r ≤ A' r) (hpos : ∀ r, 0 ≤ r → 0 < u r)
    (hsub : ∀ r, 0 < r → μ2 * r ^ 2 * (A' r * u r + u r ^ 3) ≤ q r) :
    ∀ r, 0 < r → μ2 * r ^ 2 * (A r * u r + u r ^ 3) ≤ q r := by
  intro r hr
  have h1 : A r * u r ≤ A' r * u r := mul_le_mul_of_nonneg_right (hA r hr) (hpos r hr.le).le
  have h2 : 0 ≤ μ2 * r ^ 2 := by positivity
  nlinarith [hsub r hr, mul_le_mul_of_nonneg_left h1 h2]

theorem sup_of_thinner {μ2 : ℝ} (hμ : 0 < μ2) {A A' : ℝ → ℝ} {U Q : ℝ → ℝ}
    (hA : ∀ r, 0 < r → A' r ≤ A r) (hpos : ∀ r, 0 ≤ r → 0 < U r)
    (hsup : ∀ r, 0 < r → Q r ≤ μ2 * r ^ 2 * (A' r * U r + U r ^ 3)) :
    ∀ r, 0 < r → Q r ≤ μ2 * r ^ 2 * (A r * U r + U r ^ 3) := by
  intro r hr
  have h1 : A' r * U r ≤ A r * U r := mul_le_mul_of_nonneg_right (hA r hr) (hpos r hr.le).le
  have h2 : 0 ≤ μ2 * r ^ 2 := by positivity
  nlinarith [hsup r hr, mul_le_mul_of_nonneg_left h1 h2]

end JVGPhysicsProver.Validated.Halo
