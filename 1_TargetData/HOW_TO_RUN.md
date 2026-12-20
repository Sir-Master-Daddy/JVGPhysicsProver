# How to test a theory (5 steps)

1. **Copy** `TargetTheory.lean` to a new file in this folder (e.g. `MyTheory.lean`). Change `namespace TargetTheory` to the new name.
2. **Parameters** — type the theory's numbers as `.red` Inputs. These are the assumptions being tested.
3. **Solver numbers** — anything a Python script in `solvers/` produced goes in as `.computed`, with the script name in the source text.
4. **Checks** — write one `theorem` per test. Use the ready-made checks in `JVGPhysicsProver/Core/Constraints.lean` (SN 1987A, N_eff, Tremaine–Gunn, Lyman-α, DM budget …) and the general lemmas in `Core/Lemmas.lean`. Compiles = PASS. A proved `¬ check` = FAIL.
   - An assumption the verdict needs is a **hypothesis** of the theorem, never a hard-coded input equal to the conclusion.
   - Every theorem with hypotheses gets a **witness** in `JVGPhysicsProver/Theories/NonVacuity.lean` showing the hypotheses can all hold.
5. **Run**
   ```
   python3 scripts/gen_audit.py
   lake build
   lake env lean Audit.lean > audit-output.txt
   python3 scripts/check_paper.py path/to/paper.tex
   ```
   Every line of the audit must list only `propext, Classical.choice, Quot.sound`. If `sorryAx` appears anywhere, that result is NOT proven.

Rule: no number goes into a paper, pitch, or whitepaper unless a theorem here or a named script produced it — and `check_paper.py` enforces that.
Lean proves the verdict follows from the inputs. It does not prove the inputs are real.
