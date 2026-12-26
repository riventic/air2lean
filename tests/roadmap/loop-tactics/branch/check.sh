#!/usr/bin/env bash
# The P09 branching iterations (loops of pure functions whose iteration branches and calls: each local goes
# up by a sum over the items, the items at which the loop goes on are a prefix, and every exit has its
# post): retranslate the retained AIR of branch.zig (Zig 0.17.1), regenerate the loops' invariants and exit
# posts (air2lean-invgen), kernel-check Proof.lean, whose bare `fsym` walks apply them, and run the seeded
# mutants (mutants.json): another term, a sum tied to nothing, a term of the other branch, another
# exit, an exit past the prefix, a no-overflow fact that the entry does not give, a measure that stays.
# Each must fail the function's theorem. The four loops outside the family have no invariant:
# Branch/Inv.lean's record, which is regenerated, states why. Needs the built translator (lake build
# air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-branch-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/branch Branch branch. "$work"
echo 'branch translation, generated invariants and full-state proof checks passed'
