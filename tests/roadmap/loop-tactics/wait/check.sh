#!/usr/bin/env bash
# The P09 wait (loops that ask until the answer ends them): retranslate the retained
# AIR of wait.zig (Zig 0.17.1), check the functions' statements and the calls' contracts (WaitSpec.lean), regenerate the
# loops' invariants, measures and exit posts from them (air2lean-invgen `--contract`), kernel-check Proof.lean, whose
# `fsym` walks of the functions apply the generated invariants, and run the seeded mutants (mutants.json): the count one
# off, the whole list for its first items, a bound left out, a wrong exit and a program that skips or repeats a count. Each
# must fail the function's theorem. The loops outside the family have no invariant: Wait/Inv.lean's record, which is
# regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-wait-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/wait Wait wait. "$work" WaitSpec
echo 'wait translation, generated invariants and full-state proof checks passed'
