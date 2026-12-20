# JVGPhysicsProver

Machine-checked testing of physical theories in Lean 4.
Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Lean code and solvers: Apache License 2.0 (LICENSE). Papers: CC BY 4.0 (paper/LICENSE). Verification pipeline: all rights reserved for now (LICENSE-PIPELINE). Details in NOTICE; to cite, see CITATION.cff.

Lean proves that each verdict follows from its declared inputs. It never proves the inputs are true — only experiment does that.

> **Status 2026-12-19 (v4.1):** the full tree builds with `lake build`, and the axiom audit passes: 14421 theorems, standard axioms only (`audit-output.txt`). `check_paper.py` reports 0 findings on `paper/screened-dark-sector-v4.tex`.

## Start here
**`1_TargetData/`** — put the theory you want to test here. Copy `TargetTheory.lean`, enter the parameters, run. Steps in `1_TargetData/HOW_TO_RUN.md`.

## Build and verify
```
lake exe cache get                                   # prebuilt Mathlib (otherwise 1–3 h from source)
python3 scripts/gen_audit.py                         # registers target files, regenerates the audit
lake build                                           # compiles everything
lake env lean Audit.lean > audit-output.txt          # axiom audit: standard axioms only, no sorryAx
python3 scripts/check_paper.py paper/screened-dark-sector-v4.tex   # paper ↔ proofs (v3 is superseded: LLR excludes its benchmark)
python3 scripts/check_patterns.py audit-output.txt   # structural patterns (PATTERNS.md)
```
Toolchain: Lean 4.35.0, Mathlib v4.35.0 (pinned in `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`).
CI (`.github/workflows/verify.yml`) runs all six steps on every push.

## Guards against misformalization
A proof can be correct while proving the wrong statement. Five guards:

| Guard | Where | Catches |
|---|---|---|
| Provenance tag on every paper number (`\lean{}`, `\script{}`, `\cond{}`, `\lit`) | `scripts/check_paper.py` | numbers with no proof behind them; tags naming theorems that don't exist or aren't in the audit |
| Dead-number blacklist | `scripts/dead_numbers.txt` | retired claims creeping back into the paper |
| UNVERIFIED-input rule | `check_paper.py` | a theorem built on an unverified input cited as if unconditional |
| Non-vacuity witnesses | `Theories/NonVacuity.lean` | conditional theorems whose hypotheses can never hold (vacuously true) |
| Definition sanity theorems | e.g. `VectorPortal.shift_zero_coupling`, `shift_pos`, `mixRate2_equal` | a mis-typed `def` behind a correct-looking proof |

What no script catches: a tag pointing at a real theorem that states something *other* than the sentence it's attached to. That needs a human read of the theorem statement next to the sentence (see `FORMALIZATION_RECORD.md`).

## Layout
| Folder | What it is |
|---|---|
| `1_TargetData/` | Theory under test (template + your theories) |
| `JVGPhysicsProver/Core/` | `Constants` (every input with ledger tag + source), `Lemmas` (general theorems for any parameters), `Constraints` (pass/fail checks vs data) |
| `JVGPhysicsProver/Models/` | Reusable physics models: `VectorPortal`, `ScreenedScalar`, `RHNWidth` (Z′/RHN widths, freeze-in) |
| `JVGPhysicsProver/Theories/` | Verified results for the 6FM / screened-dark-sector work, incl. `Prediction2026`, `NA64Condition`, `NonVacuity`, `ParamScan` (parameter-space scanner), `MaNGASample` (β bound at the MaNGA sample floor) |
| `solvers/` | Python scripts whose outputs enter Lean as `.computed` inputs (incl. `digitize_limit.py`, the vector-path digitizers `digitize_fig6.py` / `digitize_curves.py` (need PyMuPDF) and their CSVs, `cassini_window.py` (Solar System + MaNGA window; `--benchmark` prints every paper number, `--map` the window grid) + `cassini_window_output.csv` / `cassini_window_map.csv`, `disk2d.py` (axisymmetric profile with a resolved disk), `independent_cassini_check.py` (code-independent re-run of the Cassini inputs), `puzzles.py` (inputs for `Theories/Puzzles.lean`), `cusp_core.py` (true vs apparent inner slopes, `Theories/CuspCore.lean`), `dwarf_window.py` (Prediction III: isolated vs satellite dwarfs, `--map` the dwarf grid) + `dwarf_window_map.csv`, `dwarf_sweep.py` (offsets vs halo mass over the grid, PATTERNS.md) + `dwarf_sweep_output.csv`, `dwarf_profiles.py` (radial F(r) for isolated and satellite dwarfs, the pre-specified test) + `dwarf_profiles_{isolated,satellite}.csv`, `cepheid_trgb.py` (Cepheid vs TRGB prediction, test 2) + `cepheid_trgb_output.csv`, `cepheid_trgb_ned_cache.json`, `rc3_nearby.txt`, `make_figures.py`, `param_scan.py` + `param_scan_output.csv`) |
| `scripts/` | `gen_audit.py`, `gen_map_lean.py` (writes `JVGPhysicsProver/Theories/MapPoints/` from `solvers/benchmark_map.json`), `check_paper.py`, `check_axioms.py`, `check_patterns.py` (see `PATTERNS.md`), `galaxy_env_check.py` (radio/X-ray check of a test galaxy), `score_cepheid_trgb.py` (pre-specified test 2), `wlm_systematics.py` (WLM anisotropy check, information only), `score_btfr.py` (pre-specified test 3, SPARC BTFR), `dead_numbers.txt` |
| `paper/` | Manuscript source, tagged for `check_paper.py` |
| `scanner-design.md` | Design and honesty rules for the parameter scanner |

Ledger: `gray` = measured value; `red` = model assumption; `computed` = named script output (not kernel-checked).
