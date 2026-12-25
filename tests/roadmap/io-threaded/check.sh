#!/usr/bin/env bash
# std's `Io.Threaded` behind the futex slots of `std.Io` (README.md; engine-ledger row
# s6-futex-hand-rows, step E2): the committed exports of its slot functions and of its closed clients
# translate under `--io-model translated` for every version and target, elaborate, and the proofs hold
# over each.
# Needs a built translator and the library modules the proofs import (`scripts/lean-deps.py
# --build` builds them); runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-threaded
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
python3 -B scripts/lean-deps.py --build tests/roadmap/io-threaded
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-threaded.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-threaded
root=$work/root
export LEAN_PATH="$root:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$root/IoThreaded"
for version in 0.16.0 0.17.1; do
  for target in linux:Linux macos:Macos; do
    "$translator" "$here/air-${target%%:*}/$version" -o "$root/IoThreaded/Slots.lean" \
      --namespace IoThreaded.Slots --profile abi64-le-v1 --io-model translated \
      --allocator-model translated  # the global `Io.Threaded` holds a constant allocator
    # The proofs import the target's slots as `IoThreaded.Futex` and the version's condition as
    # `IoThreaded.Cond`.
    cond=Cond${version//./_}
    for module in Syscall Client Twice Runs; do
      cp "$here/IoThreaded/$module.lean" "$root/IoThreaded/$module.lean"
    done
    cp "$here/IoThreaded/${target##*:}.lean" "$root/IoThreaded/Futex.lean"
    cp "$here/IoThreaded/$cond.lean" "$root/IoThreaded/Cond.lean"
    # `Runs` states no theorem: its `#guard`s hold when it compiles.
    for module in Slots Runs Syscall Futex Client Twice Cond; do
      "${lean_cmd[@]}" -R "$root" -o "$root/IoThreaded/$module.olean" "$root/IoThreaded/$module.lean" \
        > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
    done
    for module in Syscall "${target##*:}" Cancel Sched Client Twice "$cond" Handoff; do
      # The audit elaborates the file over this translation: axioms, sorry, kernel replay.
      python3 -B scripts/theorem_universe.py gate "$here/IoThreaded/$module.lean" \
        --root "$here/IoThreaded" --lean-path "$root" \
        --output-dir "$work/universe/$version/${target%%:*}/$module" --replay-cache "$work/replay.json"
      echo "io-threaded: $module holds over the $version ${target%%:*} translation"
    done
  done
done
echo 'io-threaded gate passed: 2 versions x 2 targets'
