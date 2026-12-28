#!/usr/bin/env bash
# The P09 loops that fold a value by a call with a given contract, block by block: retranslate the retained AIR of
# blocks.zig (Zig 0.17.1), regenerate the loops' invariants, measures and exit posts (air2lean-invgen) from the contracts
# of BlocksSpec.lean, kernel-check Proof.lean, whose `fsym` walks apply each loop's generated invariant, and run the
# seeded mutants (mutants.json): of the invariants (another block, another start, one block more, an array that is longer
# than it is, the stride, the measure), and of the translation (a program that passes another block, skips one, or takes an old
# value). Each must fail the function's theorem.
# The four loops outside the family have no invariant: Blocks/Inv.lean's record, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-blocks-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/blocks Blocks blocks. "$work" BlocksSpec
echo 'blocks translation, generated invariants and full-state proof checks passed'
