#!/usr/bin/env bash
# The P09 loops that fold a value over the items they pass (checksums, hashes; by index or from the front of a
# slice): retranslate the retained AIR of digest.zig (Zig 0.17.1), regenerate the loops' invariants, measures
# and exit posts (air2lean-invgen), kernel-check Proof.lean, whose `fsym` walks apply each loop's generated
# invariant, and run the seeded mutants (mutants.json): of the invariants (another step, another item, another
# start, items or a length that are not claimed, the place of the slice, the measure), and of the translation (a
# program that computes another step, reads another item, stops early). Each must fail the function's theorem.
# The four loops outside the family have no invariant: Digest/Inv.lean's record, which is regenerated,
# states why.
# Needs the built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-digest-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/digest Digest digest. "$work"
echo 'digest translation, generated invariants and full-state proof checks passed'
