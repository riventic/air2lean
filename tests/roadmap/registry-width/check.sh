#!/usr/bin/env bash
# E03: registry models at the target's pointer width (README.md, docs/external-models.md §Pointer
# width). The committed AIR of registry_width.zig for wasm32 and x86_64-linux, every Zig version, is
# bound to the same width families (FillModel.lean); one proof text (WidthProofs.lean) holds over each
# translation. host_import.zig, a host import without a contract, is rejected for every version.
# Runs no Zig compiler. Run under scripts/build-guard.py. Build first: lake build air2lean
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
here=tests/roadmap/registry-width
python3 -B scripts/lean-deps.py --build "$here" tests/roadmap/models/Fill.lean
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-registry-width.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work/models:$repo/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

python3 -B scripts/fixture-exports.py check registry-width
python3 -B "$here/test_cli.py" "$translator"
mkdir -p "$work/models/tests/roadmap/models"
"${lean_cmd[@]}" -o "$work/models/tests/roadmap/models/Fill.olean" tests/roadmap/models/Fill.lean
"${lean_cmd[@]}" -R "$here" -o "$work/models/FillModel.olean" "$here/FillModel.lean"
units=()
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  for target in wasm32 x86_64; do
    unit="$version-$target"; units+=("$unit")
    mkdir -p "$work/$unit/RegistryWidth"
    # The model modules beside the translation: the one directory of the gate's --lean-path (copies:
    # the kernel replay follows no link).
    cp -R "$work"/models/. "$work/$unit/"
    "$translator" "$here/air/$version/$target" -o "$work/$unit/template.json" \
      --namespace RegistryWidth --model-registry-template
    python3 -B tests/roadmap/models/fill_registry.py "$here/bindings.json" \
      "$work/$unit/template.json" "$work/$unit/registry.json"
    "$translator" "$here/air/$version/$target" -o "$work/$unit/RegistryWidth/Gen.lean" \
      --namespace RegistryWidth --prefix registry_width. --model-registry "$work/$unit/registry.json"
    "${lean_cmd[@]}" -R "$work/$unit" -o "$work/$unit/RegistryWidth/Gen.olean" \
      "$work/$unit/RegistryWidth/Gen.lean"
    python3 -B scripts/theorem_universe.py gate "$here/WidthProofs.lean" --root "$here" \
      --lean-path "$work/$unit" --output-dir "$work/universe/$unit" \
      --replay-cache "$work/replay.json" ||
      { cat "$work/universe/$unit/compile.log" >&2; exit 1; }
  done
done
python3 -B "$here/mutations.py" --self-test
python3 -B "$here/mutations.py" run "$work"
echo "registry-width passed: ${#units[@]} translations of two bound functions, one proof text"
