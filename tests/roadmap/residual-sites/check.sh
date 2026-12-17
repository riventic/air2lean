#!/usr/bin/env bash
# P08: the AIR instruction and Zig line of a residual proof goal (docs/counterexamples.md
# §Residual goals, ledger #residual-air-site).
#   Sites.lean                 `fsym` reports pinned by #guard_msgs: every rebinding rewrite of
#                              the program normal form keeps the generated name or gives none,
#                              and the reports of committed translations (Proofs/Basic,
#                              Proofs/Pointers)
#   test_residual_sites.py     scripts/residual-sites.py on hand-made sidecars, and the pinned
#                              reports resolved against a fresh translation's sidecar
#                              (expected.txt: the diagnostic text, AIR instruction and line)
# Needs the translator and the imported modules; run it under scripts/build-guard.py.
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake build air2lean ZigLean.Sep.Full.AutoAll Proofs.Basic.Gen Proofs.Pointers.Gen
lake env lean tests/roadmap/residual-sites/Sites.lean
python3 -B tests/roadmap/residual-sites/test_residual_sites.py .lake/build/bin/air2lean
