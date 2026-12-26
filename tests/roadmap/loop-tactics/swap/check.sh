#!/usr/bin/env bash
# The P09 item swaps (loops that reverse a range of a slice in place, from both ends): retranslate the
# retained AIR of swap.zig (Zig 0.17.1), regenerate the loops' invariants and exit posts (air2lean-invgen,
# over the closed form ZigLean/Sep/Inv/ArrFlip.lean), kernel-check Proof.lean, whose `fsym` walks apply them,
# and run the seeded mutants (mutants.json): no swap done, a swap more, another mirror cell, a range past the
# items, a measure that stays. Each must fail the function's theorem. The four loops outside the family have
# no invariant: Swap/Inv.lean's record, which is regenerated, states why. Needs the built translator (lake
# build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-swap-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/swap Swap swap. "$work"
echo 'swap translation, generated invariants and full-state proof checks passed'
