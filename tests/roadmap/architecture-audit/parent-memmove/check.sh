#!/usr/bin/env bash
# Soundness audit 2026-12-17 (docs/architecture-audit/2026-12-17-parent-union-memmove-len.md):
# kernel-checked witnesses on the 0.17.1 translations of the illegal-behavior fixture's
# parents.zig, movelen.zig, copylen.zig and slicelen.zig (their AIR: tests/roadmap/illegal-behavior/
# {parent,move,copylen,slicelen}-air/0.17.1). Findings 1 to 4 (fixed): the translation is
# `.illegal` where the model before the fix (the translation with the new check removed by
# illegal-behavior/mutations.py) returned a value.
#
# Optional: AIR2LEAN_ZIG=<stock Zig of a supported version> runs copyparent_native.zig (and
# move_native.zig from 0.15.2) in Debug and ReleaseSafe on the host: every unchecked case returns
# (no safety check catches it), every legal copy writes 2311, the safe copy of unequal operands
# panics, and the rows equal native/copyparent/<version>-<mode>.txt (x86_64-linux).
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
witness copylen-air copylen CopyLen CopyWitness.lean copy-length-unchecked
witness slicelen-air slicelen SliceLen SliceWitness.lean slice-end-fact-unchecked

if [ -n "${AIR2LEAN_ZIG:-}" ]; then
  version=$("$AIR2LEAN_ZIG" version)
  harnesses=copyparent_native
  [ "$version" = 0.14.1 ] || harnesses="$harnesses move_native"
  for mode in Debug ReleaseSafe; do
    : > "$work/$mode.txt"
    for h in $harnesses; do
      "$AIR2LEAN_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -fno-error-tracing \
        "$ib/$h.zig" -femit-bin="$work/$h-$mode" --cache-dir "$work/zig-cache"
      status=0
      "$work/$h-$mode" 2> "$work/$h.out" || status=$?
      # The rows; the panic (the last row's) ends the run.
      [ "$status" != 0 ] && grep -qE 'non-equal lengths|non-matching lengths' "$work/$h.out" ||
        { echo "native $mode $h: the safe copy did not panic (exit $status)" >&2; cat "$work/$h.out" >&2; exit 1; }
      grep -E '^[A-Za-z]+(-unequal)? [0-9]+$' "$work/$h.out" >> "$work/$mode.txt"
    done
    echo "--- native $version $mode"; cat "$work/$mode.txt"
    # The legal copies write bytes 7 9 (2311) as the model does; the unchecked ones only return.
    if grep -vE '^(bare|tagged|struct)Parent |-unequal ' "$work/$mode.txt" | grep -v ' 2311$'; then
      echo "native $mode: a legal copy wrote other bytes than 7 9" >&2; exit 1
    fi
    want=$ib/native/copyparent/$version-$mode.txt
    if [ "$(uname -sm)" = 'Linux x86_64' ] && [ -f "$want" ]; then
      diff "$want" "$work/$mode.txt"
    fi
  done
fi
echo 'parent-memmove audit: findings 1 to 4 fixed'
