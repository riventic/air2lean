#!/usr/bin/env bash
# P09 counted and stride loops: retranslate the retained AIR of counted.zig (Zig 0.17.1), regenerate the
# loops' invariants, measures and exit posts (air2lean-invgen, `@[fsym_inv]`), kernel-check
# counted/Proof.lean, whose bare `fsym` walks apply each loop's generated invariant, and its seeded
# mutants (mutants.json: a wrong cell relation, a dropped bound under `!=`, a dropped `x ≤ b + 1`
# of a `<=` counter, a measure that does not decrease, a dropped read-only cell, a too strong exit
# post, a candidate Houdini pruned put back and one it kept dropped, and of the credit-mode
# invariants a wrong count, a dropped count and a kept plain mode; of the stride loops the overshoot
# bound and the residue dropped, a wrong residue, a strict no-wrap fact and a cap above 1 (which the
# callers do not give at the entry), a measure that does not always decrease, an uncounted last
# chunk, two wrong exits and a step count rounded down, must each fail their function's theorem),
# all through
# ../invgen-fixture.sh. Needs a built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-counted-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/counted Counted counted. "$work"
echo 'counted-loop translation, generated invariants and full-state proof checks passed'
