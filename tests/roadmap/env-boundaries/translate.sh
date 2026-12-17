#!/usr/bin/env bash
# E03 std I/O fixtures: committed AIR -> registry template -> ENV-03 registry -> Lean.
# No compiler or Lean runs here; check.sh elaborates the result.
# usage: translate.sh OUTPUT_DIR [--update]
#   OUTPUT_DIR gets <NS>/Gen.lean for every namespace of `namespaces` below; without --update
#   they must equal expected/<NS>.lean and registry/<registry>.json byte for byte; with --update
#   those are rewritten.
#   EnvStd17 is std_io16.zig exported by Zig 0.17.1 (the same `posix.read`/`Io.Threaded.closeFd`
#   API as 0.16.0). EnvIov* is std_iov.zig (`writev`/`readv`). The `A64` namespaces are the same
#   sources exported for aarch64-linux: the same five bindings, the target's own profile.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
here="$repo/tests/roadmap/env-boundaries"
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
[ "$#" -ge 1 ] || { echo 'usage: translate.sh OUTPUT_DIR [--update]' >&2; exit 2; }
out=$1
update=${2:-}
# namespace, AIR directory, source prefix, registry file
namespaces=(
  "EnvStd15 air/0.15.2 std_io15 std15"
  "EnvStd16 air/0.16.0 std_io16 std16"
  "EnvStd17 air/0.17.1 std_io16 std17"
  "EnvStdA64v15 air-a64/0.15.2 std_io15 a64-std15"
  "EnvStdA64v16 air-a64/0.16.0 std_io16 a64-std16"
  "EnvStdA64v17 air-a64/0.17.1 std_io16 a64-std17"
  "EnvIov15 air-iov/0.15.2 std_iov iov15"
  "EnvIov16 air-iov/0.16.0 std_iov iov16"
  "EnvIov17 air-iov/0.17.1 std_iov iov17"
  "EnvIovA64v15 air-iov-a64/0.15.2 std_iov a64-iov15"
  "EnvIovA64v16 air-iov-a64/0.16.0 std_iov a64-iov16"
  "EnvIovA64v17 air-iov-a64/0.17.1 std_iov a64-iov17"
)
for row in "${namespaces[@]}"; do
  read -r ns air src reg <<<"$row"
  mkdir -p "$out/$ns"
  "$translator" "$here/$air" -o "$out/$ns/template.json" --namespace "$ns" --model-registry-template
  python3 -B "$here/fill_registry.py" "$out/$ns/template.json" "$out/$ns/registry.json"
  "$translator" "$here/$air" -o "$out/$ns/Gen.lean" --namespace "$ns" --prefix "$src." \
    --model-registry "$out/$ns/registry.json"
  if [ "$update" = --update ]; then
    cp "$out/$ns/registry.json" "$here/registry/$reg.json"
    cp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
  fi
  cmp "$out/$ns/registry.json" "$here/registry/$reg.json"
  cmp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
done
echo "env-boundaries: ${#namespaces[@]} closures (x86_64-linux, aarch64-linux) translated with the ENV-03 registry; output matches expected/"
