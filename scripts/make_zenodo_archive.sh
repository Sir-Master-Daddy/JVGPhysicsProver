#!/usr/bin/env bash
# Build the curated Zenodo archive from a git tag (or HEAD). Only committed files, only the
# paths listed below: internal notes, logs and retired paper versions stay out.
# Usage: scripts/make_zenodo_archive.sh [TAG] [OUTDIR]
set -euo pipefail
ref="${1:-HEAD}"; out="${2:-.}"
cd "$(git rev-parse --show-toplevel)"
include=(
  README.md NOTICE LICENSE LICENSE-PIPELINE CITATION.cff .zenodo.json
  lakefile.lean lake-manifest.json lean-toolchain
  JVGPhysicsProver.lean JVGPhysicsProver 1_TargetData Audit.lean audit-output.txt
  smlib solvers scripts .github
  FORMALIZATION_RECORD.md PATTERNS.md
  paper/LICENSE paper/screened-dark-sector-v4.tex paper/screened-dark-sector-v4.pdf paper/screened-dark-sector-v4.md paper/figures
)
name="JVGPhysicsProver-$(git describe --tags --always "$ref")"
git archive --format=zip --prefix="$name/" -o "$out/$name.zip" "$ref" -- "${include[@]}"
echo "$out/$name.zip"
