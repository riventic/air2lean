#!/usr/bin/env bash
# The P09 loops over a protocol's shared state whose place a local counts (docs/invariant-synthesis.md): regenerate the
# invariants of the loops of a code structure (Counts/Forms.lean) from the steps of the protocol of `mutexCounter`
# (Proofs/Shared/MutexCounter/Protocol.lean) and compare, kernel-check Proof.lean, whose `fsym` walks apply them, and run the
# seeded mutants (mutants.json): each must fail a function's theorem. The loops outside the family have no invariant: the
# record of Counts/Inv.lean, which is regenerated, states why.
# There is no translation here, so neither a translator nor a Zig compiler is needed.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/loop-tactics/counted
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-counted-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/lean-deps.py --build "$dir"
python3 -B scripts/invgen.py check --offline "$dir/Counts/Inv.lean"
mkdir -p "$work/olean/Counts"
export LEAN_PATH="$work/olean:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for module in Counts/Forms Counts/Inv Proof; do
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/$module.olean" "$dir/$module.lean"
done
python3 -B tests/roadmap/loop-tactics/invgen_mutants.py "$dir" Counts "$work"
echo 'counted protocol loops: generated invariants, full-state proofs and mutants passed'
