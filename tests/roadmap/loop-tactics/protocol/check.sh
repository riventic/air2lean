#!/usr/bin/env bash
# The P09 loops over a protocol's shared state (docs/invariant-synthesis.md): regenerate the invariant of the
# loops of a code structure (Waits/Forms.lean) from the steps of the hand-off's protocol
# (Proofs/Shared/Handoff/Ops.lean) and compare, kernel-check Proof.lean, whose `fsym` walk applies it, and run
# the seeded mutants (mutants.json): each must fail the function's theorem. The loops outside the family have no
# invariant: the record of Waits/Inv.lean, which is regenerated, states why.
# There is no translation here, so neither a translator nor a Zig compiler is needed.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/loop-tactics/protocol
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-protocol-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/lean-deps.py --build "$dir"
python3 -B scripts/invgen.py check --offline "$dir/Waits/Inv.lean"
mkdir -p "$work/olean/Waits"
export LEAN_PATH="$work/olean:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for module in Waits/Forms Waits/Inv Proof; do
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/$module.olean" "$dir/$module.lean"
done
python3 -B tests/roadmap/loop-tactics/invgen_mutants.py "$dir" Waits "$work"
echo 'protocol loops: generated invariants, full-state proof and mutants passed'
