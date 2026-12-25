#!/usr/bin/env bash
# The P09 retry loop (loops that try a compare-exchange until it succeeds): retranslate the
# retained AIR of retry.zig (Zig 0.17.1), check the functions' statements (RetrySpec.lean), regenerate the
# loops' invariants and exit posts from them (air2lean-invgen `--contract`), kernel-check Proof.lean,
# whose `fsym` walks of the functions apply the generated invariants, and run the seeded mutants
# (mutants.json): a local tied to nothing or to another part of the state, a pointer that may be
# `undefined`, an exit that promises the old state, a program that repeats at an answer that its statement of
# total correctness allows. Each must fail the function's theorem. The loops outside the family have no
# invariant: Retry/Inv.lean's record, which is regenerated, states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-retry-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/retry Retry retry. "$work" RetrySpec
echo 'retry translation, generated invariants and full-state proof checks passed'
