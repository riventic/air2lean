#!/usr/bin/env bash
# The P09 keeping walk (list walks whose locals keep nodes that they passed): retranslate the
# retained AIR of keep.zig (Zig 0.17.1), check the node's assertion (KeepSpec.lean), regenerate the
# loops' invariants and exit posts from it (air2lean-invgen `--contract`), kernel-check Proof.lean,
# whose `fsym` walks apply each loop's generated invariant, and run the seeded mutants
# (mutants.json): a step relation that forgets the predecessor or keeps another node, the nodes
# left at the exit unstated, a null test of a local that may be `undefined`, the key's start value
# dropped, a sum unstated, a bound of it that the entry does not give, the sum of all items for that of
# some. Each must fail the function's theorem. The two loops outside the family have no invariant:
# Keep/Inv.lean's record, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-keep-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/keep Keep keep. "$work" KeepSpec
echo 'keep translation, generated invariants and full-state proof checks passed'
