#!/usr/bin/env bash
# Native differential runs of one Zig version and backend in one or more optimize modes, on a host
# that is the run's target (x86_64-linux, aarch64-linux, aarch64-macos): no container, no
# emulation (`emulated: false`). The Lean side builds this host's committed translations
# (scripts/check-tree.py --host-goldens) in a check tree; for stage2_x86_64 it builds the
# backend's own translations instead (scripts/stage2-translations.py), and the examples that the
# backend rules reject or that the backend cannot compile are left out of the run and its record.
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
[ "$#" -ge 4 ] || { sed -n 12,15p "$0" >&2; exit 2; }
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
replace=() excluded=()
if [ "$backend" = stage2_x86_64 ]; then
  python3 -B scripts/stage2-translations.py --version "$version" --examples "$examples" --out "$out/stage2"
  examples=$(cat "$out/stage2/examples")
  [ -n "${examples//[[:space:]]/}" ] || { echo "error: every selected example is excluded on stage2_x86_64" >&2; exit 1; }
  while IFS= read -r spec; do replace+=(--replace "$spec"); done <"$out/stage2/replacements"
  excluded=(--excluded-examples "$out/stage2/excluded-examples.json")
fi
tree=$out/tree
python3 -B scripts/check-tree.py create "$tree" --host-goldens "$version" ${replace[@]+"${replace[@]}"}
status=0
for mode in "$@"; do
  summary=$out/$mode.json
  echo "== $version $target $mode $backend: $examples"
  diff_exit=0
  (cd "$tree" && AIR2LEAN_ZIG=$zig AIR2LEAN_DIFF_OPTIMIZE=$mode AIR2LEAN_DIFF_BACKEND=$backend \
      AIR2LEAN_EXAMPLES=$examples AIR2LEAN_DIFF_REPORT=$summary bash scripts/diff.sh) \
      >"$out/diff-$mode.log" 2>&1 || diff_exit=$?
  [ "$diff_exit" -eq 0 ] || echo "scripts/diff.sh exited $diff_exit: $out/diff-$mode.log" >&2
  tail -n 15 "$out/diff-$mode.log"
  # A failed run (an untriaged mismatch, a build error) never replaces or verifies a committed
  # record: `record` accepts a failure only when the triaged mismatches explain it.
  python3 -B scripts/build-modes.py record ${record_args[@]+"${record_args[@]}"} \
    --diff-exit "$diff_exit" --summary "$summary" --zig "$zig" \
    --zig-version "$version" --target "$target" --mode "$mode" --backend "$backend" \
    --explicit-backend ${excluded[@]+"${excluded[@]}"} || status=1
done
exit "$status"
