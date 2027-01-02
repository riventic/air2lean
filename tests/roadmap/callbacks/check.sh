#!/usr/bin/env bash
# E02: function-pointer call sites bound to registry contracts. Needs a built translator and
# `lake build ZigLean ZigLean.External.Callback ZigLean.Mem.Run Proofs.Asm.Effects`; runs no
# compiler. For each Zig version the committed exports translate under their registries (the
# 0.17.1 ones byte for byte to Callbacks/Gen.lean, Callbacks/Async.lean and Callbacks/Observers.lean)
# and elaborate; the proofs, modules of the fixture library Callbacks (tests/roadmap/lakefile.toml),
# check against the 0.17.1 translations, and those of the observer loops (Proofs.lean,
# ObserverProofs.lean), unchanged, against every version's; test_cli.py covers the rejections. Lake builds every Lean file
# (scripts/fixtures.py): run it under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
python3 -B scripts/lean-deps.py --build tests/roadmap/callbacks
here=tests/roadmap/callbacks
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-callbacks.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check callbacks
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  src=$work/$version
  mkdir -p "$src/Callbacks"
  "$translator" "$here/air/$version" -o "$src/Callbacks/Gen.lean" --namespace Callbacks \
    --prefix callbacks. --profile abi64-le-v1 --model-registry "$here/registry-$version.json"
  "$translator" "$here/air-async/$version" -o "$src/Callbacks/Async.lean" --namespace Callbacks.Async \
    --prefix async_cb. --profile abi64-le-v1 --model-registry "$here/registry-async-$version.json"
  "$translator" "$here/air-observers/$version" -o "$src/Callbacks/Observers.lean" \
    --namespace Callbacks.Observers --prefix observers. --profile abi64-le-v1 \
    --model-registry "$here/registry-$version.json"
  cp "$here/CallbackModel.lean" "$src/"
done
# The proofs are about the 0.17.1 translations; the retained ones are the fresh ones.
cmp "$work/0.17.1/Callbacks/Gen.lean" "$here/Callbacks/Gen.lean"
cmp "$work/0.17.1/Callbacks/Async.lean" "$here/Callbacks/Async.lean"
cmp "$work/0.17.1/Callbacks/Observers.lean" "$here/Callbacks/Observers.lean"
python3 -B scripts/fixtures.py build Callbacks
for version in 0.16.0 0.15.2 0.14.1; do
  cp "$here/Callbacks/Proofs.lean" "$here/Callbacks/ObserverProofs.lean" "$work/$version/Callbacks/"
  python3 -B scripts/fixtures.py workspace "callbacks-${version//./_}" --src "$work/$version"
done
# The AIR interpreter calls the model behind the pointer as the generated code does (Interp.lean), with a
# model that runs.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  src=$work/interp-$version
  mkdir -p "$src/Callbacks"
  sed 's/"CallbackModel\.visit"/"VisitModel.visit"/; s/"import": "CallbackModel"/"import": "VisitModel"/' \
    "$here/registry-$version.json" > "$work/interp-$version.json"
  "$translator" "$here/air/$version" -o "$src/Callbacks/Gen.lean" --namespace Callbacks \
    --prefix callbacks. --profile abi64-le-v1 --model-registry "$work/interp-$version.json"
  grep -q ':= _root_\.VisitModel\.visit ' "$src/Callbacks/Gen.lean"
  cp "$here/CallbackModel.lean" "$here/VisitModel.lean" "$src/"
  cp "$here/Interp.lean" "$src/Callbacks/Interp.lean"
  python3 -B scripts/fixtures.py workspace "callbacks-interp-${version//./_}" --src "$src"
  CALLBACKS_AIR=$repo_root/$here/air/$version CALLBACKS_REGISTRY=$work/interp-$version.json \
    python3 -B scripts/fixtures.py run --workspace "callbacks-interp-${version//./_}" "$work/interp-out-$version" \
    Callbacks.Interp:Callbacks.Interp.main
  cat "$work/interp-out-$version"/*.txt
done
# The assumed foreign callback is the only reported assumption.
LEAN_PATH="$repo_root/tests/roadmap/.lake/build/lib/lean:$repo_root/.lake/build/lib/lean" \
  python3 -B scripts/external-contracts.py --check --expect-assumptions=extern:ext_visit \
  "$here/Callbacks/Gen.lean" > "$work/contracts.json"
# Semantic mutants of the retained translations: the unchanged proofs must reject each one.
python3 -B "$here/mutants.py" --self-test
python3 -B "$here/mutants.py" generate callbacks "$work/mutants" | while IFS=: read -r name module proofs; do
  mroot="$work/mutants/$name"
  for m in CallbackModel.lean Callbacks/Gen.lean Callbacks/Async.lean Callbacks/Observers.lean Callbacks/Proofs.lean; do
    [ -f "$mroot/$m" ] || cp "$here/$m" "$mroot/$m"
  done
  cp "$here/$proofs" "$mroot/$proofs"
  spec=${proofs%.lean}
  python3 -B scripts/fixtures.py mutant "callbacks-$name" --src "$mroot" --fails "${spec//\//.}" \
    --messages "$work/$name.log"
  python3 -B "$here/mutants.py" classify "$name" 1 "$work/$name.log" "$mroot/$proofs"
done
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "callbacks: ok"
