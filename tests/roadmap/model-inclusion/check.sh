#!/usr/bin/env bash
# W3 model-inclusion gate (docs/std-models.md §Caller-supplied allocator and Io): each native
# result with a REAL std allocator or std.Io implementation must be one of the model's
# outcomes; known divergences are expected failures (expected.json). See inclusion.py.
#
# Needs stock Zig 0.16.0 (native runs) and the patched 0.16.0 exporter (audit probes, exported for
# x86_64-linux as in tests/roadmap/architecture-audit/models/check.sh). The model side is the
# difftest of this tree: scripts/diff.sh builds it (and first runs the differential test of the
# same examples). Run from any directory, under scripts/build-guard.py; about 2 minutes. CI runs it
# in the macos/0.16.0 row (ci-macos.yml), so scripts/fixture-checks.py does on a Mac.
#
# Env: AIR2LEAN_ZIG_NATIVE  stock 0.16.0 (default ~/.cache/air2lean/host-0.16.0/zig)
#      AIR2LEAN_ZIG_AIR     patched 0.16.0 (default scripts/zig-air.sh 0.16.0)
#      AIR2LEAN_INCLUSION_RUNS      native runs per Io function (default 8, at most 20)
#      AIR2LEAN_INCLUSION_EVIDENCE  evidence output (default: the committed evidence.json)
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../.." && pwd)
stock=${AIR2LEAN_ZIG_NATIVE:-$HOME/.cache/air2lean/host-0.16.0/zig}
patched=${AIR2LEAN_ZIG_AIR:-$("$repo/scripts/zig-air.sh" 0.16.0)}
runs=${AIR2LEAN_INCLUSION_RUNS:-8}
evidence=${AIR2LEAN_INCLUSION_EVIDENCE:-$here/evidence.json}
audit=tests/roadmap/architecture-audit/models
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-model-inclusion.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$repo"
# shellcheck source=../../../scripts/rosetta.sh
source scripts/rosetta.sh

echo "== building the translator and the difftest ==" >&2
lake build air2lean
AIR2LEAN_EXAMPLES="lists sync iogroup" AIR2LEAN_ZIG=$stock AIR2LEAN_DIFF_REPORT=$work/diff-report.json \
  scripts/diff.sh
# A copy: a later scripts/diff.sh of this checkout may link the binary again.
difftest=$work/difftest
cp tests/diff/.lake/build/bin/difftest "$difftest"

native() {
  "$stock" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -mcpu=baseline --cache-dir "$work/cache" \
    --global-cache-dir "$work/gcache" "$@"
}
echo "== building native harnesses ==" >&2
native -femit-bin="$work/lists_native" --dep lists --dep common -Mroot="$here/lists_native.zig" \
  -Mlists=examples/lists/lists.zig -Mcommon=tests/diff/common.zig
native -femit-bin="$work/io_native" --dep sync --dep iogroup --dep io_probe \
  -Mroot="$here/io_native.zig" -Msync=examples/sync/sync.zig -Miogroup=examples/iogroup/iogroup.zig \
  -Mio_probe="$audit/io_probe.zig"

echo "== lists: real allocators, model over allocation policies ==" >&2
for kind in page fixed_buffer arena debug; do
  mkdir -p "$work/native-$kind/tests/diff/lists"
  ln -s "$repo/tests/diff/lists/inputs" "$work/native-$kind/tests/diff/lists/inputs"
  (cd "$work/native-$kind" && "$work/lists_native" "$kind")
done
python3 -B "$here/inclusion.py" policy-inputs tests/diff/lists/inputs \
  "$work/model-lists/tests/diff/lists/inputs"
(cd "$work/model-lists" && AIR2LEAN_EXAMPLES=lists "$difftest")

echo "== std.Io: Threaded and global_single_threaded, model by schedule search ==" >&2
for kind in threaded single_threaded; do
  python3 -B "$here/inclusion.py" io-native "$work/io_native" "$kind" "$work/io-$kind" "$runs" 10
  # In both environments: inclusion.py (IOS) takes the implementation's own, and the other shows
  # which rows need it.
  for spawn in available fallible; do
    (cd "$work/io-$kind" && AIR2LEAN_EXAMPLES="sync iogroup" "$difftest" --spawn "$spawn" &&
      mv tests/diff/out/lean "lean-$spawn")
  done
done

echo "== architecture-audit std.Io probes ==" >&2
mkdir "$work/io-air"
ZIG_AIR_JSON_DIR="$work/io-air" ZIG_AIR_JSON_FILTER='io_probe.' \
  "$patched" build-exe -fno-emit-bin -OReleaseSafe -fno-error-tracing -mcpu=baseline \
  -target x86_64-linux "$audit/io_native.zig" --cache-dir "$work/air-cache" --global-cache-dir "$work/air-gcache"
.lake/build/bin/air2lean "$work/io-air" -o "$work/AuditIo.lean" --namespace AuditIo --prefix 'io_probe.'
cat "$work/AuditIo.lean" "$audit/IoRunner.lean" > "$work/AuditIoRuntime.lean"
lake env lean --run "$work/AuditIoRuntime.lean" > "$work/probe-model.txt"

python3 -B "$here/inclusion.py" check "$work" --evidence "$evidence"
