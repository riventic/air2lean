#!/usr/bin/env bash
# macOS `os_unfair_lock_lock`, `os_unfair_lock_unlock` and `os_unfair_lock_trylock` as OS rows
# (premise OSL-01; ZigLean/Os/UnfairLock.lean).
#   check.sh   over the committed aarch64-macos AIR of every version (exports.lock.json; no compiler):
#              direct calls through std.c translate in both allocator models and run in the kernel
#              (Runs.lean); so does std.Thread.Mutex with `tryLock` in 0.15.2 and 0.14.1
#              (RunsMutex.lean). A program's own declaration of the lock with another type is rejected.
#              Needs a built translator; run it under scripts/build-guard.py.
#   check.sh --native VERSION   on an aarch64-macos host: the programs, built by the stock Zig VERSION
#              (AIR2LEAN_ZIG_NATIVE), print native.txt and native-mutex.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/unfair-lock
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-unfair-lock.XXXXXX")
trap 'rm -rf "$work"' EXIT
has_mutex() { [[ $1 = 0.14.1 || $1 = 0.15.2 ]]; }  # std.Thread.Mutex is removed in 0.16.0
if [ "${1:-}" = --native ] && [ "$#" -eq 2 ]; then
  [ "$(uname -sm)" = "Darwin arm64" ] || { echo 'unfair-lock: --native needs an aarch64-macos host' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig $2}
  [ "$("$zig" version)" = "$2" ] || { echo "unfair-lock: $zig is not Zig $2" >&2; exit 2; }
  native() { # native STEM EXPECTED; at macOS 15.0: 0.14.1 and 0.15.2 link no newer SDK
    "$zig" build-exe -OReleaseSafe -fno-error-tracing -target aarch64-macos.15.0 -lc "$here/$1.zig" \
      -femit-bin="$work/$1" --cache-dir "$work/cache" --global-cache-dir "$work/global-cache"
    "$work/$1" 2> "$work/$1.txt"
    diff -u "$here/$2" "$work/$1.txt"
  }
  native unfair_lock native.txt
  if has_mutex "$2"; then native unfair_mutex native-mutex.txt; fi
  echo "unfair-lock: native aarch64-macos ($2) matches"
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
python3 -B scripts/fixture-exports.py check unfair-lock
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
runs() { # runs EXPORT VERSION PREFIX NAMESPACE RUNS MODEL
  local out=$work/$4-$2-$6.lean
  "$translator" "$here/$1/$2" -o "$work/gen.lean" --namespace "$4" --prefix "$3" --allocator-model "$6"
  { echo 'import ZigLean.Conc.RunResult'; cat "$work/gen.lean" "$here/$5"; } > "$out"
  python3 -B scripts/lean-deps.py --build "$out" > "$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
  "${lean_cmd[@]}" "$out"
  echo "unfair-lock: $1/$2 ($6): the runs hold"
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  for model in std translated; do
    runs air "$version" unfair_lock. UnfairLock Runs.lean "$model"
    if has_mutex "$version"; then runs air-mutex "$version" unfair_mutex. UnfairMutex RunsMutex.lean "$model"; fi
  done
  if "$translator" "$here/air-reject/$version" -o "$work/rejected.lean" --namespace Rejected \
      > "$work/reject.log" 2>&1; then
    echo "unfair-lock: $version: another declaration of the lock is accepted" >&2; exit 1
  fi
  grep -qF '*os_unfair_lock' "$work/reject.log" || { cat "$work/reject.log" >&2; exit 1; }
done
echo 'unfair-lock: all checks pass'
