#!/usr/bin/env bash
# The functions of sha2.zig, compiled, against their translation (A02): every native digest must be the one
# that StdSha2/Gen.lean computes.
#
#   native.sh [--native] [ZIG...]   the stock Zigs (default: each supported version,
#                                   `scripts/cas.py host-zig`). CI passes `--native`, the mark of a run that
#                                   needs its host: scripts/fixture-checks.py leaves it out elsewhere.
#
# Rows: the host (aarch64-macos on an aarch64 Mac), and x86_64-linux in a `linux/amd64` container (Rosetta on
# a Mac, docs/rosetta.md; on an x86_64 Linux host: directly). The object is built for a CPU without SHA-2
# instructions, so `round` is the software one. Needs `lake build ZigLean`. Not part of any proof.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
if [ "${1:-}" = --native ]; then shift; fi
dir=tests/roadmap/std-sha2
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    targets=aarch64-macos
    if docker info > /dev/null 2>&1; then targets+=" x86_64-linux-musl"
    else echo "x86_64-linux row skipped (no Docker)"; fi
    export AIR2LEAN_ROSETTA=${AIR2LEAN_ROSETTA:-1} ;;
  Linux-x86_64) targets=x86_64-linux-musl ;;
  Linux-aarch64) targets=aarch64-linux-musl ;;
  *) echo "native.sh has no row for this host" >&2; exit 1 ;;
esac
# shellcheck source=../../../scripts/rosetta.sh
source scripts/rosetta.sh
zigs=("$@")
if [ ${#zigs[@]} = 0 ]; then
  for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
    zigs+=("$(python3 -B scripts/cas.py host-zig "$version")")
  done
fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-std-sha2.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/StdSha2"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"${lean_cmd[@]}" -R "$dir" -o "$work/StdSha2/Gen.olean" "$dir/StdSha2/Gen.lean"
checked=
for target in $targets; do
  case "$target" in x86_64-*) cpu=x86_64 flags=${AIR2LEAN_ROSETTA_LINK_FLAGS:-} ;; *) cpu=generic flags= ;; esac
  for zig in "${zigs[@]}"; do
    version=$("$zig" version)
    "$zig" build-obj "$dir/sha2.zig" -target "$target" -mcpu="$cpu" -OReleaseSafe -fllvm \
      --cache-dir "$work/cache" -femit-bin="$work/sha2.o"
    # shellcheck disable=SC2086
    "$zig" build-exe "$dir/native.zig" "$work/sha2.o" -target "$target" -OReleaseSafe $flags \
      --cache-dir "$work/cache" -femit-bin="$work/native"
    if [ "$target" = x86_64-linux-musl ] && [ "$(uname -s)" = Darwin ]; then
      docker run --rm --platform linux/amd64 -v "$work":/w:ro alpine:3 /w/native 2> "$work/rows.txt"
    else
      "$work/native" 2> "$work/rows.txt"
    fi
    # The first rows are checked against the translation, all others must be the same.
    if [ -z "$checked" ]; then
      "${lean_cmd[@]}" --run "$dir/Runner.lean" "$work/rows.txt"
      checked=$work/checked.txt
      mv "$work/rows.txt" "$checked"
    else
      cmp "$checked" "$work/rows.txt"
    fi
    echo "$target, Zig $version: the translation's results"
  done
done
