#!/usr/bin/env bash
# P09 fill family (loops that hand the rest of an owned buffer to a call that stores items in it and advance
# an index by the call's result): retranslate the retained AIR of fill.zig (Zig 0.17.1), check the callees'
# contracts (FillSpec.lean), regenerate the loops' invariants and exit posts from them (air2lean-invgen
# `--contract`), kernel-check Proof.lean, whose bare `fsym` walks apply each loop's generated invariant,
# and its seeded mutants (mutants.json): the contract's relation dropped or at another count, the buffer's
# length or its items before the first call not kept, a strict index bound, an exit that does not say how the
# loop ended or what the last call said, an unstated error exit, a measure that does not go down. Each must
# fail its function's theorem. The three loops outside the family have no invariant: Fill/Inv.lean's record,
# which is regenerated, states why.
# Needs a built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-fill-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/fill Fill fill. "$work" FillSpec
echo 'fill translation, generated invariants and full-state proof checks passed'
