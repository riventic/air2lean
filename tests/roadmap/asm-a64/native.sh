#!/usr/bin/env bash
# The aarch64 asm blocks of limbs.zig, whole and compiled, against their translation (A02): every
# native result must be the one that Limbs/Gen.lean computes, and must refute the mutated blocks.
#
#   native.sh [--native] [ZIG...]   the stock Zigs (default: each supported version,
#                                   `scripts/cas.py host-zig`). CI passes `--native`, the mark of a
#                                   run that needs its host: scripts/fixture-checks.py leaves it out
#                                   elsewhere.
#
# Rows: aarch64-macos on an aarch64 Mac, and aarch64-linux in a `linux/arm64` container (on an aarch64
# Linux host: directly). Needs `lake build ZigLean`. Not part of any proof.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
if [ "${1:-}" = --native ]; then shift; fi
dir=tests/roadmap/asm-a64
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    targets=aarch64-macos
    if docker info > /dev/null 2>&1; then targets+=" aarch64-linux-musl"
    else echo "aarch64-linux row skipped (no Docker)"; fi ;;
  Linux-aarch64) targets="aarch64-linux-musl" ;;
  *) echo "native.sh needs an aarch64 host" >&2; exit 1 ;;
esac
zigs=("$@")
if [ ${#zigs[@]} = 0 ]; then
  for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
    zigs+=("$(python3 -B scripts/cas.py host-zig "$version")")
  done
fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-a64.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Limbs"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"${lean_cmd[@]}" -R "$dir" -o "$work/Limbs/Gen.olean" "$dir/Limbs/Gen.lean"
for target in $targets; do
  checked=
  for zig in "${zigs[@]}"; do
    version=$("$zig" version)
    source=limbs.zig
    if [ "$version" = 0.14.1 ]; then source=limbs_014.zig; fi
    "$zig" build-obj "$dir/$source" -target "$target" -OReleaseSafe -fllvm --cache-dir "$work/cache" \
      -femit-bin="$work/limbs.o"
    "$zig" build-exe "$dir/native.zig" "$work/limbs.o" -target "$target" -OReleaseSafe \
      --cache-dir "$work/cache" -femit-bin="$work/native"
    if [ "$target" = aarch64-linux-musl ] && [ "$(uname -s)" = Darwin ]; then
      docker run --rm --platform linux/arm64 -v "$work":/w:ro alpine:3 /w/native 2> "$work/rows.txt"
    else
      "$work/native" 2> "$work/rows.txt"
    fi
    # The first version's rows are checked against the translation, every other's must be the same.
    if [ -z "$checked" ]; then
      "${lean_cmd[@]}" --run "$dir/Runner.lean" "$work/rows.txt"
      checked=$work/$target.txt
      mv "$work/rows.txt" "$checked"
    else
      cmp "$checked" "$work/rows.txt"
    fi
    echo "$target, Zig $version: the translation's results"
  done
done
python3 -B scripts/mutation_kill_log.py --check "$dir/native.sh" "$dir/Runner.lean" \
  carry-dropped limb-swapped flag-inverted quotient-returned high-half-signed channel-misplaced \
  field-cleared bound-ignored
