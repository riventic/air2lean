#!/usr/bin/env bash
# The P09 family of loops of a labelled `switch` (state machines): retranslate the retained AIR of
# switch.zig (Zig 0.17.1), regenerate the loops' ranks, invariants, measures and exit posts from the functions that
# say what is left from each state (SwitchSpec.lean, air2lean-invgen `--contract`), kernel-check
# Proof.lean, whose `fsym` walks apply each loop's generated invariant, and run the seeded mutants
# (mutants.json): of the invariants (another state's function, a state's test, the bound or the value at the first
# item left dropped, the outer state forgotten, a local that no longer holds the state, a measure that orders no states)
# and of the translation (another next state, another count or factor, a counting state that misses its end). Each must
# fail the function's theorem.
# The three loops outside the family (spin, halve, bounce) have no invariant: Switch/Inv.lean's record, which is
# regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-switch-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/switch Switch switch. "$work" SwitchSpec
echo 'switch translation, generated invariants and full-state proof checks passed'
