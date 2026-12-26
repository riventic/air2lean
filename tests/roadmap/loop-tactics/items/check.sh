#!/usr/bin/env bash
# The P09 sweep over the items of a slice of any length (loops that hand each item to a call or an inner
# loop): retranslate the retained AIR of items.zig (Zig 0.17.1), check the contracts of what the loops
# run (ItemsSpec.lean), regenerate the loops' invariants, measures and exit posts from them
# (air2lean-invgen `--contract`), kernel-check Proof.lean, whose `fsym` walks apply each loop's
# generated invariant, and run the seeded mutants (mutants.json): of the invariants (a handled item
# unchanged or half handled, the wrong part of an item, the index, the split of the list, the measure), and of the
# translation (a program that skips items, calls once, stops early). Each must fail the function's theorem.
# The three loops outside the family have no invariant: Items/Inv.lean's record, which is regenerated,
# states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-item-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/items Items items. "$work" ItemsSpec
echo 'items translation, generated invariants and full-state proof checks passed'
