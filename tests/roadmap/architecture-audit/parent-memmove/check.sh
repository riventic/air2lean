#!/usr/bin/env bash
# Soundness audit 2026-12-17 (docs/architecture-audit/2026-12-17-parent-union-memmove-len.md):
# kernel-checked witnesses on the 0.17.1 translations of the illegal-behavior fixture's
# parents.zig, movelen.zig and copylen.zig (their AIR: tests/roadmap/illegal-behavior/
# {parent,move,copylen}-air/0.17.1). Candidates 1 and 2 (fixed): the translation is `.illegal`
# where the emission before the fix (the translation with the new check removed by
# illegal-behavior/mutations.py) returned a value. Candidate 3: with runtime safety off the checker
# rejects the copy (illegal-behavior/check.sh, arraylen.zig); with it on Sema's check panics.
#
# Optional: AIR2LEAN_ZIG=<stock Zig 0.15.2 or later> runs copyparent_native.zig in Debug and
# ReleaseSafe on the host: every unchecked case returns (no safety check catches it), and the
# safe `@memmove` of the same operands panics.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../../.." && pwd)
cd "$repo_root"
ib=tests/roadmap/illegal-behavior
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-audit-pm.XXXXXX")
trap 'rm -rf "$work"' EXIT
lake build ZigLean air2lean

# witness <air dir> <prefix> <namespace> <witness> [<mutant>]: the translation with
# `auditFixed := true`, and with the mutant applied `auditFixed := false`.
witness() {
  local dir=$1 prefix=$2 ns=$3 file=$4 mutant=${5:-}
  lake exe air2lean "$ib/$dir/0.17.1" -o "$work/$ns.lean" --namespace "$ns" --prefix "$prefix."
  { cat "$work/$ns.lean"; printf '\nabbrev auditFixed : Bool := true\n'; cat "$here/$file"; } \
    > "$work/$ns-fixed.lean"
  lake env lean "$work/$ns-fixed.lean"
  [ -n "$mutant" ] || return 0
  python3 -B "$ib/mutations.py" "$work/$ns.lean" "$work/before-$ns" "$mutant"
  { cat "$work/before-$ns/$mutant/Gen.lean"; printf '\nabbrev auditFixed : Bool := false\n'
    cat "$here/$file"; } > "$work/$ns-before.lean"
  lake env lean "$work/$ns-before.lean"
}
witness parent-air parents Parents ParentWitness.lean parent-unchecked
witness move-air movelen MoveLen MoveWitness.lean memmove-length-unchecked
witness copylen-air copylen CopyLen CopyWitness.lean

if [ -n "${AIR2LEAN_ZIG:-}" ]; then
  for mode in Debug ReleaseSafe; do
    "$AIR2LEAN_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -fno-error-tracing \
      "$ib/copyparent_native.zig" -femit-bin="$work/native-$mode" --cache-dir "$work/zig-cache"
    status=0
    "$work/native-$mode" 2> "$work/$mode.txt" || status=$?
    echo "--- native $mode (exit $status)"; cat "$work/$mode.txt"
    for row in bareParent taggedParent structParent copyToArray moveSlices moveToArray; do
      grep -q "^$row " "$work/$mode.txt" || { echo "native $mode: no row $row" >&2; exit 1; }
    done
    [ "$status" != 0 ] && grep -q 'non-equal lengths' "$work/$mode.txt" ||
      { echo "native $mode: the safe @memmove did not panic" >&2; exit 1; }
  done
fi
echo 'parent-memmove audit: candidates 1 and 2 fixed, candidate 3 rejected (interim)'
