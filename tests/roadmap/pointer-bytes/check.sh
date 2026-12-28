#!/usr/bin/env bash
# A pointer read from integer bytes (MM-11; docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md):
# integer bytes are no pointer value (`.illegal`), which covers the two illegal cases (address 0
# of a non-allowzero type, a misaligned address) and over-approximates the rest (`punned`).
#   check.sh                 the committed exports (exports.lock.json) of every version translate;
#                            Kernel.lean decides the audit note's two counterexamples and the
#                            over-approximation (`.illegal`) by the kernel; the model runs
#                            (Runner.lean, Runner32.lean for wasm32) print expected/<version>.txt;
#                            the designated mutants (mutations.py) are killed
#   check.sh --export [V..]  scripts/fixture-exports.py verify: a fresh export with the patched
#                            compilers of versions V (default all) equals the committed one
#   check.sh --native ZIG [ZIG-ARGS..]  build native.zig with a stock Zig in Debug, ReleaseSafe and
#                            ReleaseFast on this host and compare with expected/native.txt: the
#                            result depends on the build mode (illegal behaviour)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/pointer-bytes
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-pointer-bytes.XXXXXX")
trap 'rm -rf "$work"' EXIT
case "${1:-}" in
  --export)
    shift
    versions=()
    for version in "$@"; do versions+=(--version "$version"); done
    exec python3 -B scripts/fixture-exports.py verify pointer-bytes ${versions[@]+"${versions[@]}"} ;;
  --native)
    zig=${2:?usage: check.sh --native ZIG [ZIG-ARGS...]}
    shift 2
    # shellcheck source=scripts/rosetta.sh
    . scripts/rosetta.sh
    for mode in Debug ReleaseSafe ReleaseFast; do
      # shellcheck disable=SC2086
      "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" "$@" "$here/native.zig" \
        -femit-bin="$work/native-$mode" --cache-dir "$work/cache" --global-cache-dir "$work/global-cache"
      "$work/native-$mode" 2>&1 | sed "s/^/$mode /"
    done > "$work/native.txt"
    diff -u "$here/expected/native.txt" "$work/native.txt"
    echo "pointer-bytes native: Zig $("$zig" version) $(uname -m)-$(uname -s): the result depends on the build mode, as expected/native.txt records"
    exit 0 ;;
esac
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
python3 -B scripts/fixture-exports.py check pointer-bytes
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  "$translator" "$here/air/$version" -o "$work/Gen-$version.lean" --namespace PtrBytes \
    --prefix ptrbytes. --profile abi64-le-v1
  root=$work/$version
  mkdir -p "$root/PtrBytes"
  cp "$work/Gen-$version.lean" "$root/PtrBytes/Gen.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/PtrBytes/Gen.olean" "$root/PtrBytes/Gen.lean"
  LEAN_PATH="$root${LEAN_PATH:+:$LEAN_PATH}" "${lean_cmd[@]}" "$here/Kernel.lean"
  if [ "$version" = 0.17.1 ]; then
    cmp "$root/PtrBytes/Gen.lean" "$here/PtrBytes/Gen.lean"
    # A mutant is an edit of the translation: one file has it and the kernel theorems.
    { cat "$root/PtrBytes/Gen.lean"; grep -vx 'import PtrBytes.Gen' "$here/Kernel.lean"; } > "$work/Kernel-$version.lean"
  fi
  cat "$here/Runner.lean" >> "$work/Gen-$version.lean"
  "${lean_cmd[@]}" --run "$work/Gen-$version.lean" > "$work/lean-$version.txt"
  diff -u "$here/expected/$version.txt" "$work/lean-$version.txt"
done
for version in 0.17.1 0.16.0; do
  "$translator" "$here/air-wasm32/$version" -o "$work/Wasm32-$version.lean" --namespace PtrBytes32 \
    --prefix ptrbytes.
  cat "$here/Runner32.lean" >> "$work/Wasm32-$version.lean"
  "${lean_cmd[@]}" --run "$work/Wasm32-$version.lean" > "$work/wasm32-$version.txt"
  diff -u "$here/expected/wasm32-$version.txt" "$work/wasm32-$version.txt"
done
python3 -B "$here/mutations.py" "$work/Kernel-0.17.1.lean" "$work/mutants"
echo "pointer-bytes gate passed: kernel theorems and model runs on every x86_64-linux export, wasm32 model runs, mutants killed"
