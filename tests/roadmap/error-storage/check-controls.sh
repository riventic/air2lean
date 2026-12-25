#!/usr/bin/env bash
# Finite symbolic error storage: the model and checker controls (README.md). check.sh is the
# differential gate; these four need no compiler. Each is run (`lean --run`), not only elaborated.
#   tests/roadmap/error-storage/check-controls.sh     writes the pipeline's module below TMPDIR
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-error-storage-controls.XXXXXX")
trap 'rm -rf "$work"' EXIT
lake build ZigLean.Mem.Lemmas Air2Lean
for control in Qualifier GlobalAlias Runtime; do
  lake env lean --run "tests/roadmap/error-storage/$control.lean"
done
lake env lean --run tests/roadmap/error-storage/Pipeline.lean "$work/Synthetic.lean"
lake env lean -R "$work" "$work/Synthetic.lean"
