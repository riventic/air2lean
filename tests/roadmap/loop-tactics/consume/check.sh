#!/usr/bin/env bash
# The P09 consuming walk (list walks that give each node away by a call): retranslate the retained
# AIR of consume.zig (Zig 0.17.1), check the node's assertion and the callees' contracts
# (ConsumeSpec.lean), regenerate the loops' invariants and exit posts from them (air2lean-invgen
# `--contract`), kernel-check Proof.lean, whose `fsym` walks apply each loop's generated invariant,
# and run the seeded mutants of the invariants (mutants.json): the nodes left or the node of the exit
# unstated, a null cursor of a list that was not empty, the callee's frame dropped, a wrong sum,
# the count of the nodes unstated, the nodes passed in the wrong order. Each must fail the function's theorem, and so must
# wrong programs (mutants of the translation, over the invariants of the right one): a walk that stays at the
# node that it gave away, one that gives the last node away too, one that forgets the call. The two loops
# outside the family have no invariant: Consume/Inv.lean's record, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-consume-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/consume Consume consume. "$work" ConsumeSpec
echo 'consume translation, generated invariants and full-state proof checks passed'
