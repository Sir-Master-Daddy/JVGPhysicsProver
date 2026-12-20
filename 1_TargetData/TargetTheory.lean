import JVGPhysicsProver

/-!
# TARGET THEORY — put the theory you want to test here

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

HOW TO USE (full steps in HOW_TO_RUN.md):
1. STEP 1 — Name the theory: change `TargetTheory` below.
2. STEP 2 — Enter its parameters as `.red` Inputs (assumptions under test).
3. STEP 3 — Enter any numbers from Python solvers as `.computed` Inputs,
   naming the script in the source string.
4. STEP 4 — Run the checks. Each `theorem` is one verdict:
   it compiles = PASS. To record a FAIL, prove the negation (`¬ …`).
   Any assumption a verdict needs goes in as a HYPOTHESIS, never as a
   hard-coded input that already equals the conclusion.
5. STEP 5 — `python3 scripts/gen_audit.py && lake build && lake env lean Audit.lean`.
   The audit must show only [propext, Classical.choice, Quot.sound].

The values below are a WORKING EXAMPLE (the 6FM B−L island). Replace them.
Lean proves that verdicts follow from these inputs. It never proves the
inputs are true — only experiment does that.
-/

namespace TargetTheory
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Core.Lemmas
open JVGPhysicsProver.Core.Constraints JVGPhysicsProver.Models.VectorPortal
noncomputable section

/-! ## STEP 2 — Theory parameters [RED = assumption being tested] -/
def coupling : Input := ⟨3.3e-5, .red, "EXAMPLE: B−L coupling g"⟩
def mediatorMass_GeV : Input := ⟨0.100, .red, "EXAMPLE: mediator mass (GeV)"⟩
def threshold_over_crit : Input := ⟨300, .red, "EXAMPLE: screening threshold ρ_c / ρ_crit,0"⟩

/-! ## STEP 3 — Solver outputs [COMPUTED = from a named script] -/
-- def F_example : Input := ⟨1.5518, .computed, "manga_translation.py: …"⟩

/-! ## STEP 4 — Checks against data (each theorem = one verdict) -/

/-- Supernova 1987A: coupling must sit outside the excluded band. -/
theorem check_SN1987A : passesSN1987A coupling.value := by
  unfold passesSN1987A SN1987A_BL_lo SN1987A_BL_hi coupling; right; norm_num

/-- CMB: extra radiation stays under ΔN_eff < 0.17 — IF the theory's extra
    species decay before BBN (the decay rule is a hypothesis; see
    `FrontierPort.heavy_RHN_pass` for how to prove the lifetime). -/
theorem check_Neff (dNeff : ℝ) (hdecayed : dNeff = 0) : passesNeff dNeff := by
  rw [hdecayed]; unfold passesNeff dNeff_max; norm_num

/-- Symmetry-breaking scale v = m / (2g) is above 1 TeV. -/
theorem check_breaking_scale : 1000 < vev coupling.value mediatorMass_GeV.value := by
  unfold vev coupling mediatorMass_GeV; norm_num

/-- Early universe: a density-triggered force is OFF at z = 10. -/
theorem check_off_at_z10 : symmetricPhase Omega_m.value threshold_over_crit.value 10 := by
  unfold symmetricPhase Omega_m threshold_over_crit; norm_num

end
end TargetTheory
