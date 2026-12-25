#!/usr/bin/env bash
# Compiler execution must be scheduled by the coordinator's global resource guard.
# README.md: (1) the lists differential's TestAllocator and its translation; (2) the OS-level
# decision over the translated PageAllocator and lists clients (AllocPolicy/)
# against expected-linux.txt, natively with AIR2LEAN_NATIVE_ZIG on Linux, and its designated
# mutant (mutant.sh).
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
here=tests/roadmap/allocation-policy
python3 -B scripts/lean-deps.py --build tests/roadmap/allocation-policy
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-allocation-policy.XXXXXX")
trap 'rm -rf "$work"' EXIT
zig_bin=${AIR2LEAN_ZIG:-zig}
# The lists differential's TestAllocator against the twenty cases' expected outcomes.
"$zig_bin" build-exe -OReleaseSafe -mcpu=baseline -femit-bin="$work/fixture" \
  --dep common -Mroot=tests/roadmap/allocation-policy/fixture.zig -Mcommon=tests/diff/common.zig
"$work/fixture" 2> "$work/zig.jsonl" || { cat "$work/zig.jsonl" >&2; exit 1; }
# Preserve the harness's lines only when explicitly requested, outside compiler caches.
if [ -n "${AIR2LEAN_ALLOCATION_REPORT_DIR:-}" ]; then
  mkdir -p "$AIR2LEAN_ALLOCATION_REPORT_DIR"
  cp "$work/zig.jsonl" "$AIR2LEAN_ALLOCATION_REPORT_DIR/zig.jsonl"
fi

# (2) The OS-level cases. The retained translation is Zig 0.17.1's, byte for byte; the same
# lines are required over the 0.16.0 translation in a check tree.
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
python3 -B scripts/fixture-exports.py check allocation-policy
# The generated lists cases (AllocPolicy/ListsCases.lean, lists_cases.zig) are gen_cases.py's.
python3 -B "$here/gen_cases.py" check
# The allocator that the lists differential links to the model's side (tests/diff/Diff.lean).
"$translator" "$here/air/0.17.1/environment-linux" -o "$work/ListsEnvironment.lean" \
  --namespace DiffTest.ListsEnvironment --prefix environment. --allocator-model translated
cmp "$work/ListsEnvironment.lean" tests/diff/ListsEnvironment.lean
translate() {  # translate VERSION PROG MODULE OUT
  "$translator" "$here/air/$1/$2-linux" -o "$4" --namespace "AllocPolicy.$3" \
    --prefix "$2." --allocator-model translated
}
replace=()
for pm in policy:PolicyLinux lp:LpLinux; do
  prog=${pm%%:*} mod=${pm#*:}
  translate 0.17.1 "$prog" "$mod" "$work/$mod.lean"
  cmp "$work/$mod.lean" "$here/AllocPolicy/$mod.lean"
  translate 0.16.0 "$prog" "$mod" "$work/$mod-0.16.0.lean"
  replace+=(--replace "$here/AllocPolicy/$mod.lean=$work/$mod-0.16.0.lean")
done
lines() {  # lines OUT: build AllocPolicy in the current tree and compare its lines
  python3 -B scripts/fixtures.py build AllocPolicy
  python3 -B scripts/fixtures.py run "$1" AllocPolicy.Os:AllocPolicy.Os.lines \
    AllocPolicy.ListsLines:AllocPolicy.ListsLines.lines
  diff <(grep '^policy ' "$here/expected-linux.txt") "$1/AllocPolicy.Os.lines.txt"
  diff <(grep '^lists ' "$here/expected-linux.txt") "$1/AllocPolicy.ListsLines.lines.txt"
}
lines "$work/lines"
# This script runs once per stock Zig (the CI matrix), at the same time when the units share a
# checkout (scripts/fixture-checks.sh): each run has check trees of its own, named after its Zig.
cell=$("$zig_bin" version)
tree=$repo/.lake/check-tree/allocation-policy-0.16.0-zig-$cell
python3 -B scripts/check-tree.py create "$tree" "${replace[@]}"
(cd "$tree" && lines "$work/lines-0.16.0")
bash "$here/mutant.sh" "$cell"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  # The supervisor needs a Linux kernel with 4 KiB pages (the cases are written in them); under
  # Rosetta its own mapping calls on the main thread would be counted and denied.
  [ "$(uname -s)" = Linux ] || { echo 'allocation-policy: the native run needs Linux' >&2; exit 1; }
  [ "$(getconf PAGESIZE)" = 4096 ] || { echo 'allocation-policy: the native cases need 4 KiB pages' >&2; exit 1; }
  source scripts/rosetta.sh
  if air2lean_under_rosetta; then
    echo 'allocation-policy: the native run needs a Linux kernel, not Rosetta' >&2
    exit 1
  fi
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe -mcpu=baseline --dep lists -Mroot="$here/native.zig" \
    -Mlists=examples/lists/lists.zig \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected-linux.txt" "$work/native.txt"
fi
echo "allocation-policy: ok"
