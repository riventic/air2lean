#!/usr/bin/env bash
# Native differential runs of one Zig version and backend in one or more optimize modes, on a host
# that is the run's target (x86_64-linux, aarch64-linux, aarch64-macos): no container, no
# emulation (`emulated: false`). The Lean side builds this host's committed translations
# (scripts/check-tree.py --host-goldens) in a check tree, with the run's own translations
# (scripts/run-translations.py) of the examples that the mode translates differently
# (`mode_translations` in assurance/build-modes.json). For stage2_x86_64 every example has its own
# translation, and the examples that the backend rules reject or that the backend cannot compile are
# left out of the run and its record. ReleaseFast and ReleaseSmall use the ReleaseSafe model.
# Each mode's summary goes to <output-dir>/<mode>.json, and its record to
# assurance/build-mode-runs/ (scripts/build-modes.py record; --verify compares instead). A run with
# mismatches is recorded only when FILE (JSON, one entry per function) triages exactly those.
#
# usage: scripts/build-mode-native.sh [--verify | --triage FILE] <version> <llvm|stage2_x86_64> \
#          <output-dir> <Debug|ReleaseSafe|ReleaseFast|ReleaseSmall>...
# Env: AIR2LEAN_EXAMPLES (default: this host's default selection), AIR2LEAN_ZIG (default: the
# stock Zig of <version>, scripts/cas.py host-zig). Run it under scripts/build-guard.py.
set -euo pipefail

record_args=()
case "${1:-}" in
  --verify) record_args=(--verify); shift ;;
  --triage) record_args=(--triage "$(realpath "${2:?--triage needs a file}")"); shift 2 ;;
esac
[ "$#" -ge 4 ] || { sed -n 14,17p "$0" >&2; exit 2; }
version=$1 backend=$2 out=$3
shift 3
# The record derives its target from uname and hashes the compiler below. diff.sh
# can otherwise reuse binaries of a different compiler or override the target.
if [ -n "${AIR2LEAN_DIFF_PREBUILT:-}" ] || [ -n "${AIR2LEAN_DIFF_TARGET:-}" ]; then
  echo "error: native qualification cannot use AIR2LEAN_DIFF_PREBUILT or AIR2LEAN_DIFF_TARGET" >&2
  exit 2
fi
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo"
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) target=x86_64-linux arch=x86_64 ;;
  Linux-aarch64) target=aarch64-linux arch=aarch64 ;;
  Darwin-arm64) target=aarch64-macos arch=aarch64 ;;
  *) echo "error: no build-mode target for $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
# Rosetta can expose an x86 vendor_id. Always check the host, even if a caller
# disabled the Rosetta linker workaround. Use build-mode-docker.sh for emulation.
if [ "$target" = x86_64-linux ]; then
  source scripts/rosetta.sh
  if [ "${AIR2LEAN_ROSETTA:-}" = 1 ] || AIR2LEAN_ROSETTA= air2lean_under_rosetta ||
      ! /usr/bin/grep -q '^vendor_id' /proc/cpuinfo; then
    echo "error: native qualification needs x86_64-linux hardware without emulation" >&2
    exit 1
  fi
fi
if [ "$backend" = stage2_x86_64 ] && [ "$target" != x86_64-linux ]; then
  echo "error: stage2_x86_64 runs on x86_64-linux only" >&2; exit 1
fi
zig=${AIR2LEAN_ZIG:-$(python3 -B scripts/cas.py host-zig "$version")}
[ "$("$zig" version)" = "$version" ] || { echo "error: $zig is not Zig $version" >&2; exit 1; }
mkdir -p "$out"
out=$(cd "$out" && pwd)
source scripts/example-selection.sh
examples=${AIR2LEAN_EXAMPLES:-$(air2lean_default_examples "$repo" "$version" "$arch")}
tree=$out/tree model=
# Make $tree hold the model that a run in mode $1 is compared with, and set `run_examples`, `own` (the
# examples with their own translation) and `excluded`.
model_tree() {
  local model_mode=ReleaseSafe changed replace=() ex spec
  own=''
  if [ "$backend" = stage2_x86_64 ]; then
    own=$examples
  else
    if [ "$1" = Debug ]; then model_mode=Debug; fi
    changed=$(python3 -B scripts/check-tree.py mode-translations "$version" "$model_mode") || return 1
    for ex in $examples; do case " $changed " in *" $ex "*) own="$own $ex" ;; esac; done
  fi
  # A run without its own translations is compared with the committed ones.
  if [ -z "$own" ]; then model_mode=committed; fi
  if [ "$model" = "$model_mode" ]; then own=$model_own; return 0; fi
  run_examples=$examples excluded=()
  if [ -n "$own" ]; then
    local dir=$out/translations-$model_mode
    python3 -B scripts/run-translations.py --version "$version" --backend "$backend" --mode "$model_mode" \
      --target "$target" --examples "$own" --out "$dir" || return 1
    own=$(cat "$dir/examples")
    while IFS= read -r spec; do replace+=(--replace "$spec"); done <"$dir/replacements"
    if [ "$backend" = stage2_x86_64 ]; then
      [ -n "${own//[[:space:]]/}" ] || { echo "error: every selected example is excluded on stage2_x86_64" >&2; return 1; }
      run_examples=$own
      excluded=(--excluded-examples "$dir/excluded-examples.json")
    fi
  fi
  python3 -B scripts/check-tree.py create "$tree" --host-goldens "$version" ${replace[@]+"${replace[@]}"} || return 1
  model=$model_mode model_own=$own
}
status=0
for mode in "$@"; do
  model_tree "$mode" || exit 1
  summary=$out/$mode.json
  echo "== $version $target $mode $backend: $run_examples (own translations: ${own:-none})"
  diff_exit=0
  (cd "$tree" && AIR2LEAN_ZIG=$zig AIR2LEAN_DIFF_OPTIMIZE=$mode AIR2LEAN_DIFF_BACKEND=$backend \
      AIR2LEAN_EXAMPLES=$run_examples AIR2LEAN_DIFF_REPORT=$summary bash scripts/diff.sh) \
      >"$out/diff-$mode.log" 2>&1 || diff_exit=$?
  [ "$diff_exit" -eq 0 ] || echo "scripts/diff.sh exited $diff_exit: $out/diff-$mode.log" >&2
  tail -n 15 "$out/diff-$mode.log"
  # A failed run (an untriaged mismatch, a build error) never replaces or verifies a committed
  # record: `record` accepts a failure only when the triaged mismatches explain it.
  python3 -B scripts/build-modes.py record ${record_args[@]+"${record_args[@]}"} \
    --diff-exit "$diff_exit" --summary "$summary" --zig "$zig" \
    --zig-version "$version" --target "$target" --mode "$mode" --backend "$backend" \
    --explicit-backend --own-translations "$own" ${excluded[@]+"${excluded[@]}"} || status=1
done
exit "$status"
