#!/usr/bin/env bash
# E03: the WASM host imports boxhub_log and boxhub_panic under premise ENV-04 (README.md,
# docs/env-boundaries.md §Host imports of a wasm module). The committed wasm32 AIR of host_imports.zig,
# every Zig version, is bound to the models of ZigLean/Env/Boxhub.lean; one proof text (HostProofs.lean,
# Neg.lean) holds over each translation. Every other import and every CPython call is rejected.
# Runs no Zig compiler. Run under scripts/build-guard.py. Build first: lake build air2lean
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
here=tests/roadmap/host-imports
python3 -B scripts/lean-deps.py --build "$here"
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-host-imports.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$repo/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

python3 -B scripts/fixture-exports.py check host-imports
python3 -B "$here/test_cli.py" "$translator"
units=()
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  units+=("$version")
  mkdir -p "$work/$version/HostImports"
  "$translator" "$here/air/$version/wasm32" -o "$work/$version/template.json" \
    --namespace HostImports --model-registry-template
  python3 -B tests/roadmap/models/fill_registry.py "$here/bindings.json" \
    "$work/$version/template.json" "$work/$version/registry.json"
  "$translator" "$here/air/$version/wasm32" -o "$work/$version/HostImports/Gen.lean" \
    --namespace HostImports --prefix host_imports. --model-registry "$work/$version/registry.json"
  "${lean_cmd[@]}" -R "$work/$version" -o "$work/$version/HostImports/Gen.olean" \
    "$work/$version/HostImports/Gen.lean"
  LEAN_PATH="$work/$version:$LEAN_PATH" \
    "${lean_cmd[@]}" -R "$here" -o "$work/$version/HostProofs.olean" "$here/HostProofs.lean" ||
    { echo "host-imports: HostProofs.lean fails for Zig $version" >&2; exit 1; }
  for file in HostProofs Neg; do
    python3 -B scripts/theorem_universe.py gate "$here/$file.lean" --root "$here" \
      --lean-path "$work/$version" --output-dir "$work/universe/$version-$file" \
      --replay-cache "$work/replay.json" ||
      { cat "$work/universe/$version-$file/compile.log" >&2; exit 1; }
  done
done
python3 -B "$here/mutations.py" --self-test
python3 -B "$here/mutations.py" run "$work"
echo "host-imports passed: ${#units[@]} translations of a module that logs and panics, one proof text"
