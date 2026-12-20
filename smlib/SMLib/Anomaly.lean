/-
  Anomaly cancellation for one Standard Model generation.

  With the left-handed Weyl field content of `SMLib/Gauge.lean` (right-handed
  fields counted as their conjugates), all gauge and gravitational anomaly
  coefficients vanish. Each identity below is an exact rational-arithmetic
  fact about the hypercharges and representation multiplicities:

  * `[SU(2)]²U(1)`:  `3 · (1/6) + (−1/2) = 0` over the weak doublets.
  * `[SU(3)]²U(1)`:  `2 · (1/6) + (−2/3) + (1/3) = 0` over the colour triplets.
  * `[U(1)]³`:        `Σ dim · Y³ = 0` over all fields.
  * `[grav]²U(1)`:    `Σ dim · Y = 0` over all fields.

  These are the algebraic conditions; the statement that the corresponding
  triangle diagrams vanish is a field-theory result and is not claimed here.
-/

import SMLib.Gauge
import Mathlib.Tactic

namespace SMLib

/-- `[SU(2)]²U(1)` anomaly: the hypercharge sum over weak doublets, weighted
    by colour multiplicity, vanishes. -/
theorem anomaly_su2_sq_u1 :
    ∑ f ∈ Finset.univ.filter (fun f => weakDim f = 2),
      (colorDim f : ℚ) * hypercharge f = 0 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu, Finset.sum_filter]
  norm_num [hypercharge, colorDim, weakDim]

/-- `[SU(3)]²U(1)` anomaly: the hypercharge sum over colour triplets, weighted
    by weak multiplicity, vanishes. -/
theorem anomaly_su3_sq_u1 :
    ∑ f ∈ Finset.univ.filter (fun f => colorDim f = 3),
      (weakDim f : ℚ) * hypercharge f = 0 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu, Finset.sum_filter]
  norm_num [hypercharge, colorDim, weakDim]

/-- `[U(1)]³` anomaly: the cubic hypercharge sum, weighted by representation
    dimension, vanishes. -/
theorem anomaly_u1_cubed :
    ∑ f : Fermion, (repDim f : ℚ) * hypercharge f ^ 3 = 0 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu]
  norm_num [hypercharge, repDim, colorDim, weakDim]

/-- `[grav]²U(1)` (mixed gravitational) anomaly: the linear hypercharge sum,
    weighted by representation dimension, vanishes. -/
theorem anomaly_grav_sq_u1 :
    ∑ f : Fermion, (repDim f : ℚ) * hypercharge f = 0 := by
  have hu : (Finset.univ : Finset Fermion) =
      {.quarkDoublet, .upSinglet, .downSinglet, .leptonDoublet, .electronSinglet} := rfl
  rw [hu]
  norm_num [hypercharge, repDim, colorDim, weakDim]

/-! ### Axiom audit -/

#print axioms anomaly_su2_sq_u1
#print axioms anomaly_su3_sq_u1
#print axioms anomaly_u1_cubed
#print axioms anomaly_grav_sq_u1

end SMLib
