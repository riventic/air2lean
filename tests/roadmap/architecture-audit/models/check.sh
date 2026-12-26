#!/usr/bin/env bash
# Architecture audit (models): the probes on which a hand-written allocator or std.Io model
# differed from native code (docs/architecture-audit/models.md). Exports AIR of alloc_probe.zig
# (with the std allocators it runs over, down to the page-mapping primitives) and io_probe.zig
# with the patched 0.16.0 exporter, translates and runs both in Lean, and runs the same functions
# natively. The translated allocators must give exactly the native lines; the native Io results
# must be among the model's outcomes.
#
# CI runs it in the macos/0.16.0 row (ci-macos.yml), so scripts/fixture-checks.py does on a Mac.
#
# Env: AIR2LEAN_ZIG_AIR (patched 0.16.0, default scripts/zig-air.sh 0.16.0)
#      AIR2LEAN_ZIG_NATIVE (stock 0.16.0, default ~/.cache/air2lean/host-0.16.0/zig)
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
patched=${AIR2LEAN_ZIG_AIR:-$("$repo/scripts/zig-air.sh" 0.16.0)}
stock=${AIR2LEAN_ZIG_NATIVE:-$HOME/.cache/air2lean/host-0.16.0/zig}
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-audit-models.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$repo"
# shellcheck source=../../../../scripts/rosetta.sh
source scripts/rosetta.sh
lake build air2lean ZigLean
mkdir "$work/air"
allocators=heap.PageAllocator,heap.FixedBufferAllocator,heap.ArenaAllocator
ZIG_AIR_JSON_DIR="$work/air" ZIG_AIR_JSON_FILTER="alloc_probe.,$allocators,mem.,math.,debug.assert" \
  "$patched" build-exe -fno-emit-bin -OReleaseSafe -fno-error-tracing -mcpu=baseline \
  -target x86_64-linux "$here/native.zig" --cache-dir "$work/air-cache" \
  --global-cache-dir "$work/air-gcache"
python3 -B scripts/fixture-exports.py closure "$work/air" 'alloc_probe.*'
.lake/build/bin/air2lean "$work/air" -o "$work/Gen.lean" --namespace AuditAlloc \
  --prefix 'alloc_probe.'
cp "$work/Gen.lean" "$work/Runtime.lean"
cat "$here/Runner.lean" >> "$work/Runtime.lean"
lake env lean -Dlinter.unusedVariables=false --run "$work/Runtime.lean" > "$work/alloc-model.txt"
"$stock" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -fno-error-tracing -femit-bin="$work/native" \
  "$here/native.zig" --cache-dir "$work/native-cache" --global-cache-dir "$work/native-gcache"
"$work/native" 2> "$work/alloc-native.txt"
echo "--- allocators, model"; cat "$work/alloc-model.txt"
echo "--- allocators, native"; cat "$work/alloc-native.txt"
# The hand-written model excluded 42 (D-ALLOC-ALIAS) and both 1 (D-ALLOC-REMAP).
diff -u - "$work/alloc-native.txt" <<'LINES'
aliasFixedBuffer=42
aliasPage=0
remapFixedBuffer=error.OutOfMemory
remapPage=1
remapArena=1
LINES
diff -u "$work/alloc-native.txt" "$work/alloc-model.txt"
# std.Io: Group.cancel / cancelable futexWait.
mkdir "$work/io-air"
ZIG_AIR_JSON_DIR="$work/io-air" ZIG_AIR_JSON_FILTER='io_probe.' \
  "$patched" build-exe -fno-emit-bin -OReleaseSafe -fno-error-tracing -mcpu=baseline \
  -target x86_64-linux "$here/io_native.zig" --cache-dir "$work/air-cache" \
  --global-cache-dir "$work/air-gcache"
.lake/build/bin/air2lean "$work/io-air" -o "$work/IoGen.lean" --namespace AuditIo \
  --prefix 'io_probe.'
cp "$work/IoGen.lean" "$work/IoRuntime.lean"
cat "$here/IoRunner.lean" >> "$work/IoRuntime.lean"
lake env lean --run "$work/IoRuntime.lean" > "$work/model.txt"
"$stock" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -fno-error-tracing -femit-bin="$work/io-native" \
  "$here/io_native.zig" --cache-dir "$work/native-cache" --global-cache-dir "$work/native-gcache"
"$work/io-native" 2> "$work/native.txt"
# As `timeout 10` (exit status 124), which a macOS runner need not have.
status=0
python3 -I -c '
import subprocess, sys
try:
    sys.exit(subprocess.run(sys.argv[1:], timeout=10).returncode)
except subprocess.TimeoutExpired:
    sys.exit(124)' "$work/io-native" single 2>> "$work/native.txt" || status=$?
echo "handoffProbe(single_threaded)=exit:$status" >> "$work/native.txt"
echo "--- std.Io, model"; cat "$work/model.txt"
echo "--- std.Io, native"; cat "$work/native.txt"
python3 -I -B - "$work" <<'PY'
import sys
from pathlib import Path
w = Path(sys.argv[1])
model = (w / 'model.txt').read_text().split()
native = (w / 'native.txt').read_text().split()
assert native == ['cancelProbe(Threaded)=1', 'handoffProbe(single_threaded)=exit:124'], native
# Group.cancel requests cancellation. A spurious wake can win and inline execution
# can block the caller before it ever requests cancellation.
assert {x for x in model if x.startswith('cancelProbe')} == {
    'cancelProbe=1', 'cancelProbe=2', 'cancelProbe=error:Zig.Error.deadlock'}, model
# D-IO-INLINE fixed: `Group.async` may run the task in the caller, which then deadlocks as the
# native single-threaded run hangs.
handoff = {x for x in model if x.startswith('handoffProbe')}
assert 'handoffProbe=5' in handoff and 'handoffProbe=error:Zig.Error.deadlock' in handoff, model
print('allocator probes equal native (D-ALLOC-ALIAS, D-ALLOC-REMAP); D-IO-CANCEL and D-IO-INLINE covered')
PY
