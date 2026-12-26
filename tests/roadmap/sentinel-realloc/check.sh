#!/usr/bin/env bash
# M04 sentinel reallocation gate. Root's global guard serializes all compiler execution.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
here=tests/roadmap/sentinel-realloc
python3 -B scripts/lean-deps.py --build tests/roadmap/sentinel-realloc
zig_native=${AIR2LEAN_SENTINEL_ZIG_NATIVE:?set shipping Zig 0.16.0 compiler}
translator=${AIR2LEAN_SENTINEL_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ "$("$zig_native" version)" = '0.16.0' ]
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-sentinel-realloc.XXXXXX")
case "${AIR2LEAN_SENTINEL_KEEP_WORK:-0}" in
  0) trap 'rm -rf "$work"' EXIT ;;
  1) trap 'echo "retained sentinel realloc artifacts: $work"' EXIT ;;
  *) rm -rf "$work"; echo 'AIR2LEAN_SENTINEL_KEEP_WORK must be 0 or 1' >&2; exit 2 ;;
esac
lake build air2lean ZigLean
cp "$here"/{source,native}.zig "$work/"
"$zig_native" build-exe -OReleaseSafe -mcpu=baseline -femit-bin="$work/native" --dep common \
  -Mroot="$work/native.zig" -Mcommon=tests/diff/common.zig --cache-dir "$work/native-cache"
"$work/native" > "$work/native.stdout" 2> "$work/native.txt"
[ ! -s "$work/native.stdout" ]
diff -u "$here/expected.txt" "$work/native.txt"
# The same observations over the open translation (every allocator is an environment), with the
# translated TestAllocator, for every Zig version, and the memory after the calls. The sentinel
# proofs and the raw vtable preconditions, for every allocator, run in
# tests/roadmap/interfaces/check.sh (Interfaces/SentinelSpec.lean, RawSpec.lean, RawNeg.lean).
python3 -B scripts/fixture-exports.py check interfaces
source tests/diff/observations.sh
AIR2LEAN_TRANSLATOR=$translator test_allocator_lines "$work" tests/roadmap/interfaces/Interfaces/Sentinel.lean \
  Interfaces.Sentinel source. 'tests/roadmap/interfaces/air/{v}/sentinel' \
  "$here/SentinelRealloc/Observations.lean" "$here/expected.txt"
# Zig 0.16.0 itself rejects `realloc` of a sentinel slice: the absorbed buffer is required.
printf 'const std = @import("std");\nexport fn bad(a: *const std.mem.Allocator, s: [*:0]u8, n: usize) void {\n    _ = a.realloc(s[0..n :0], n + 1) catch {};\n}\n' > "$work/direct.zig"
if "$zig_native" build-obj -fno-emit-bin "$work/direct.zig" --cache-dir "$work/native-cache" 2> "$work/direct.txt"; then
  echo 'direct sentinel realloc unexpectedly compiled' >&2; exit 1
fi
grep -q "destination pointer requires '0' sentinel" "$work/direct.txt"
echo 'sentinel realloc gate: Zig 0.16.0 native64 ReleaseSafe; 9 native observations, the same over the translated TestAllocator (four versions), with 5 checks of the memory there; direct sentinel realloc rejected by Zig'
