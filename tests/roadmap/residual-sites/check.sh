#!/usr/bin/env bash
# P08: the AIR instruction and Zig line of a residual proof goal (docs/counterexamples.md
# §Residual goals, ledger #residual-air-site).
#   Sites.lean                 `fsym` reports of stopped walks: every rebinding rewrite of the
#                              program normal form keeps the generated name or gives none, and
#                              the residuals of committed translations (Proofs/Basic, Proofs/Pointers)
#   test_residual_sites.py     scripts/residual-sites.py on hand-made sidecars, and the reports
#                              Sites.lean prints resolved against a fresh translation's sidecar
#                              (expected.txt: the diagnostic text, AIR instruction and line)
# Needs the translator and the imported modules; run it under scripts/build-guard.py.
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake build air2lean ZigLean.Sep.Fsym.AutoAll Proofs.Basic.Gen Proofs.Pointers.Gen Proofs.Slices.Gen
out=$(mktemp "${TMPDIR:-/tmp}/air2lean-residual-sites.XXXXXX")
trap 'rm -f "$out"' EXIT
lake env lean tests/roadmap/residual-sites/Sites.lean > "$out" 2>&1 || { cat "$out"; exit 1; }
python3 -B tests/roadmap/residual-sites/test_residual_sites.py .lake/build/bin/air2lean "$out"
