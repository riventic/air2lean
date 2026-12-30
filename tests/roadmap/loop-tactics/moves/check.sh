#!/usr/bin/env bash
# The P09 family of loops that move items in and out of a structure (a stack or a binary heap):
# retranslate the retained AIR of moves.zig (Zig 0.17.1), regenerate the loops' invariants, measures and
# exit posts from the functions that say what is still computed from the contents (MovesSpec.lean,
# air2lean-invgen `--contract`), kernel-check Proof.lean, whose `fsym` walks apply each loop's generated
# invariant, and run the seeded mutants (mutants.json): of the invariants (the heap's order, the written
# items or the room dropped, a heap taken for a stack, another argument of the function, input that is
# not used up, another result, a constant measure) and of the translation (another factor, bracket,
# comparison or exit). Each must fail the function's theorem.
# The four loops outside the family have no invariant: Moves/Inv.lean's record, which is regenerated,
# states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-moves-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/moves Moves moves. "$work" MovesSpec
echo 'moves translation, generated invariants and full-state proof checks passed'
