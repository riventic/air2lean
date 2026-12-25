#!/usr/bin/env bash
# `Io.Event.waitTimeout` and, for 0.17.1, `Io.Condition.waitTimeout` over std's `Io.Threaded`, from its
# vtable down to the OS futex and clock (README.md): one version, over the committed exports of both
# targets. `check.sh` audits the modules that the ones here import. For 0.17.1 each mutant fails, in the
# proof and in a run (timed_mutations.py).
#   check-timed.sh 0.16.0|0.17.1
# Needs a built translator and the library modules the proofs import (`scripts/lean-deps.py
# --build` builds them); runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-threaded
case ${1:-} in
0.16.0) event=Event0_16; cond=();;  # its condition has no wait with a timeout
0.17.1) event=Event0_17; cond=(CondTimed HandoffTimed HandoffTimedRuns);;
*) echo 'usage: check-timed.sh 0.16.0|0.17.1' >&2; exit 2;;
esac
version=$1
python3 -B scripts/lean-deps.py --build tests/roadmap/io-threaded
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-threaded-timed.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-threaded
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}
for target in linux:Linux macos:Macos; do
  root=$work/${target%%:*}
  mkdir -p "$root/IoThreaded"
  export LEAN_PATH="$root:$base_path"
  "$translator" "$here/air-${target%%:*}/$version" -o "$root/IoThreaded/Slots.lean" \
    --namespace IoThreaded.Slots --profile abi64-le-v1 --io-model translated
  # The proofs of both targets import the target's slots as `IoThreaded.Futex`, and those of both
  # versions the version's event as `IoThreaded.TimedEvent` and its condition as `IoThreaded.Cond`.
  cp "$here/IoThreaded/${target##*:}.lean" "$root/IoThreaded/Futex.lean"
  cp "$here/IoThreaded/$event.lean" "$root/IoThreaded/TimedEvent.lean"
  cp "$here/IoThreaded/Cond${version//./_}.lean" "$root/IoThreaded/Cond.lean"
  for module in Syscall Client Twice Clock TwiceTimed TimedBase Handoff ${cond[@]+"${cond[@]}"}; do
    cp "$here/IoThreaded/$module.lean" "$root/IoThreaded/$module.lean"
  done
  modules=(Slots Syscall Futex Client Twice Clock TimedEvent TwiceTimed TimedBase)
  if [ "${#cond[@]}" -gt 0 ]; then modules+=(Cond Handoff CondTimed HandoffTimed); fi
  for module in "${modules[@]}"; do
    "${lean_cmd[@]}" -R "$root" -o "$root/IoThreaded/$module.olean" "$root/IoThreaded/$module.lean" \
      > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
  done
  for module in Clock "$event" TwiceTimed TimedBase TimedRuns ${cond[@]+"${cond[@]}"}; do
    # The audit elaborates the file over this translation: axioms, sorry, kernel replay. The replay of
    # kernel-computed runs takes more than the memory one replay is planned at, so nothing else is
    # replayed next to it.
    alone=(); case $module in *Runs) alone=(AIR2LEAN_REPLAY_JOBS=1);; esac
    env ${alone[@]+"${alone[@]}"} python3 -B scripts/theorem_universe.py gate "$here/IoThreaded/$module.lean" \
      --root "$here/IoThreaded" --lean-path "$root" \
      --output-dir "$work/universe/${target%%:*}/$module" --replay-cache "$work/replay.json"
    echo "io-threaded: $module holds over the $version ${target%%:*} translation"
  done
done
if [ "$version" = 0.17.1 ]; then
  python3 -B "$here/timed_mutations.py" run "$work/linux"
fi
echo "io-threaded timed gate passed: $version x 2 targets"
