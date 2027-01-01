#!/usr/bin/env bash
# The P09 loops that a protocol's specification counts (docs/invariant-synthesis.md): regenerate the invariants of the
# loops of a code structure (Promises/Forms.lean) from the statements about its functions and the theorem that starts a
# protocol, and compare, kernel-check Proof.lean, whose `fsym` walks apply them, and run the seeded mutants (mutants.json):
# each must fail the function's theorem. The loops outside the family have no invariant: the record of Promises/Inv.lean, which
# is regenerated, states why. There is no translation here, so neither a translator nor a Zig compiler is needed.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/loop-tactics/promises
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-promise-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/lean-deps.py --build "$dir"
python3 -B scripts/invgen.py check --offline "$dir/Promises/Inv.lean"
mkdir -p "$work/olean/Promises"
export LEAN_PATH="$work/olean:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for module in Promises/Forms Promises/Inv Proof; do
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/$module.olean" "$dir/$module.lean"
done
python3 -B tests/roadmap/loop-tactics/invgen_mutants.py "$dir" Promises "$work"
echo 'promise loops: generated invariants, full-state proof and mutants passed'
