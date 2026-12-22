#!/usr/bin/env bash
# C08 gate: Io.Future model, translation, proofs and runtime schedules (docs/futures.md).
# The AIR exports (Zig 0.17.1 and 0.16.0) are made by scripts/fixture-exports.py from exports.json;
# the retained Futures/Gen.lean is the 0.17.1 translation, byte for byte. The proofs and the runtime
# schedules run over each version's fresh translation.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
case_dir=tests/roadmap/futures
versions=(0.17.1 0.16.0)
case "${1:---check-artifacts}" in
  --native)
    [ "$#" -eq 1 ] || { echo 'usage: check.sh --native' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig 0.17.1 or 0.16.0 binary}"
    native_version=$("$AIR2LEAN_ZIG_NATIVE" version)
    case " ${versions[*]} " in
      *" $native_version "*) ;;
      *) echo "futures need Zig ${versions[*]}, not $native_version" >&2; exit 1 ;;
    esac
    "$AIR2LEAN_ZIG_NATIVE" test -OReleaseSafe --dep futures_source \
      -Mroot=$case_dir/native.zig -Mfutures_source=$case_dir/futures.zig
    exit
    ;;
  --check-artifacts) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check-artifacts]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check-artifacts|--native]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check futures
python3 -B scripts/lean-deps.py --build tests/roadmap/futures
for proof in $case_dir/Futures/Proofs.lean $case_dir/Futures/Strict.lean ZigLean/Conc/FutureLemmas.lean \
    ZigLean/Conc/Future.lean ZigLean/Sep/Thread/Future.lean; do
  if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$proof"; then
    echo "untrusted declaration in $proof" >&2; exit 1
  fi
done
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-futures.XXXXXX")
trap 'rm -rf "$work"' EXIT
lake_path="$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for version in "${versions[@]}"; do
  out=$work/$version
  mkdir -p "$out/Futures" "$out/FuturesFallible"
  "$translator" $case_dir/air/$version -o "$out/Futures/Gen.lean" --namespace Futures --prefix futures.
  "$translator" $case_dir/air/$version -o "$out/FuturesFallible/Gen.lean" \
    --namespace FuturesFallible --prefix futures. --spawn-policy fallible
  if [ "$version" = 0.17.1 ]; then cmp "$out/Futures/Gen.lean" $case_dir/Futures/Gen.lean; fi
  # The same proofs and schedules over this version's translation (its Gen first on LEAN_PATH).
  export LEAN_PATH="$out:$lake_path"
  "${lean_cmd[@]}" -R "$out" -o "$out/Futures/Gen.olean" "$out/Futures/Gen.lean"
  "${lean_cmd[@]}" -R "$out" -o "$out/FuturesFallible/Gen.olean" "$out/FuturesFallible/Gen.lean"
  "${lean_cmd[@]}" -R $case_dir -o "$out/Futures/Proofs.olean" $case_dir/Futures/Proofs.lean
  "${lean_cmd[@]}" -R $case_dir $case_dir/Futures/Strict.lean
  "${lean_cmd[@]}" -R $case_dir --run $case_dir/Futures/Runtime.lean
  "${lean_cmd[@]}" --run $case_dir/FallibleRuntime.lean
  echo "futures: proofs and schedules over the $version translation passed"
done
"${lean_cmd[@]}" --run $case_dir/Pipeline.lean
# Mutants of the retained 0.17.1 translation (mutations.py): each builds and is rejected by the
# runtime schedules or the proofs for the reason named there.
export LEAN_PATH="$work/0.17.1:$lake_path"
python3 -B $case_dir/mutations.py --self-test
python3 -B $case_dir/mutations.py run "$work/0.17.1"
echo 'futures translation, proofs, runtime schedules and boundary gates passed'
