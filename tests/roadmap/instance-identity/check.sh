#!/usr/bin/env bash
# S1.1 property test (tests/roadmap/instance-identity/README.md): a generic instance has the same
# content-addressed key in every program and source order, and two different instances never
# share one.
#
# Env: AIR2LEAN_ZIG_AIR (required) a patched compiler with this exporter;
#      AIR2LEAN_TRANSLATOR (default .lake/build/bin/air2lean).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
zig_air=${AIR2LEAN_ZIG_AIR:?set AIR2LEAN_ZIG_AIR to a patched compiler with this exporter}
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$zig_air" ] && [ -x "$translator" ] || { echo 'instance identity: missing compiler or translator' >&2; exit 1; }
fixture=tests/roadmap/instance-identity
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-instance-identity.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "instance identity: $*" >&2; exit 1; }

# export_air P FILTER: the AIR of P.zig in $work/P.
export_air() {
  local p=$1
  mkdir -p "$work/$p"
  (cd "$fixture" && ZIG_AIR_JSON_DIR="$work/$p" ZIG_AIR_JSON_FILTER="$2" "$zig_air" \
    build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
    --cache-dir "$work/cache-$p" --global-cache-dir "$work/global-cache" "$p.zig") 2> "$work/$p.log" ||
    { cat "$work/$p.log" >&2; fail "export of $p.zig failed"; }
}
# translate P: $work/P.lean, the messages in $work/P.translate.log.
translate() {
  "$translator" "$work/$1" -o "$work/$1.lean" --namespace "P_$1" --prefix "$1." 2> "$work/$1.translate.log"
}

programs="a a_reordered b"
# std's `mem.Allocator.dupe` with the functions that it calls.
dupe=mem.Allocator.dupe,mem.Allocator.alloc,mem.Allocator.rawAlloc,mem.Alignment.,mem.absorbSentinel
dupe+=,mem.bytesAsSlice,mem.sliceAsBytes,math.isPowerOfTwo,math.mul,math.compare,debug.assert
for p in $programs; do
  export_air "$p" "$p.,lib.,$dupe"
  translate "$p" || { cat "$work/$p.translate.log" >&2; fail "translation of $p.zig failed"; }
done
python3 "$fixture/check_instances.py" "$work" $programs

# exported.zig: a symbol that `@export` defines for the function of a type without a name. With
# an export table (Zig 0.17.1) the record is renumbered with the function and the call through
# the symbol binds to it; without one (older compilers) the call stays unbound.
export_air exported exported.
status=0
translate exported || status=$?
if [ -f "$work/exported/export-table.air2lean" ]; then
  grep -q '"name": "exported\.comptime__struct_[0-9]*\.impl"' "$work/exported/export-table.air2lean" ||
    fail "the export table does not name the function of the unnamed type"
  [ "$status" = 0 ] || { cat "$work/exported.translate.log" >&2; fail "translation of exported.zig failed"; }
  grep -q 'Zig\.call (comptime__struct_1_impl p0)' "$work/exported.lean" ||
    fail "the call through the exported symbol is not bound to the renumbered function"
else
  [ "$status" != 0 ] && grep -q "CALLEE_EXTERN_UNBOUND: extern function 'instance_identity_impl' has no definition" \
    "$work/exported.translate.log" ||
    { cat "$work/exported.translate.log" >&2; fail "without an export table the call must stay unbound"; }
fi
echo "instance identity: exported symbol of an unnamed type passed"
