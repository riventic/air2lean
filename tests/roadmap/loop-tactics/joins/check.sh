#!/usr/bin/env bash
# The P09 states at the joins of a body (docs/invariant-synthesis.md, "states at joins"): retranslate the
# retained AIR of joins.zig (Zig 0.17.1), check the statements (ReserveSpec.lean, JoinsSpec.lean), regenerate
# the loop's invariant (Joins/Inv.lean) and the states at the labels where paths meet (Joins/StatesInv.lean,
# air2lean-invgen `--joins`) from them, kernel-check Proof.lean, which walks each function once with `fsym`,
# and run the seeded mutants (mutants.json). `take` has no common state where its paths meet: the record of
# Joins/StatesInv.lean, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-joins.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/joins Joins joins. "$work" ReserveSpec Joins/Inv JoinsSpec Joins/StatesInv
echo 'joins translation, generated states and full-state proof checks passed'
