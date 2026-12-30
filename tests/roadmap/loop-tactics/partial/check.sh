#!/usr/bin/env bash
# The P09 loops that fold a value by operations that may fail (a checked product, flagged float sums): retranslate the
# retained AIR of partial.zig (Zig 0.17.1), regenerate the loops' invariants, measures and exit posts (air2lean-invgen)
# from the operations' equations and the load of an item of a region (scripts/invgen.py), kernel-check Proof.lean, whose
# `fsym` walks apply each loop's generated invariant, and run the seeded mutants (mutants.json): of the invariants (a
# premise dropped, asked one iteration less, or of another value; another step, another start), and of the translation.
# Each must fail the function's theorem.
# The five loops outside the family have no invariant: Partial/Inv.lean's record, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-partial-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/partial Partial partial. "$work"
echo 'partial translation, generated invariants and full-state proof checks passed'
