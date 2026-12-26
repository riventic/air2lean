#!/usr/bin/env bash
# The P09 sweep (counted loops over the items of an array that handle each item by calls or an
# inner loop): retranslate the retained AIR of sweep.zig (Zig 0.17.1), check the contracts of what
# the loops run (SweepSpec.lean), regenerate the loops' invariants, measures and exit posts from
# them (air2lean-invgen `--contract`), kernel-check Proof.lean, whose `fsym` walks apply each loop's
# generated invariant, and run the seeded mutants (mutants.json): of the invariants (a handled item
# unchanged or half handled, the wrong item, the index bound, the exit's index, the measure, the
# result flag ignored, another item's limit), and of the translation (a program that skips items,
# calls once, stops early, keeps the flag or passes the limit). Each must fail the function's theorem.
# The three loops outside the family have no invariant: Sweep/Inv.lean's record, which is
# regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-sweep-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/sweep Sweep sweep. "$work" SweepSpec
echo 'sweep translation, generated invariants and full-state proof checks passed'
