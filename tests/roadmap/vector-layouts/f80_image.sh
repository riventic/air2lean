#!/usr/bin/env bash
# L09: build and run f80_image.zig natively with a stock Zig and compare its output with the record
# f80/<version>/<target>-<mode>.txt (`--record` writes the record instead). Runs only where the
# target runs natively (aarch64-macos on the host, aarch64-linux and x86_64-linux in containers,
# docs/rosetta.md). Debug and ReleaseSafe only (BM-4). `--container PLATFORM` runs the probe in a
# `docker run --platform PLATFORM` container (alpine) instead: ZIG builds it on this host, as for
# aarch64-linux on the Mac with `--container linux/arm64`.
#
#   f80_image.sh [--record] [--container PLATFORM] ZIG TARGET MODE
set -euo pipefail
record=0 platform=""
while [ "$#" -gt 3 ]; do
  case "$1" in
    --record) record=1; shift ;;
    --container) platform=$2; shift 2 ;;
    *) break ;;
  esac
done
[ "$#" = 3 ] || { echo 'usage: f80_image.sh [--record] [--container PLATFORM] ZIG TARGET MODE' >&2; exit 2; }
zig=$1 target=$2 mode=$3
case "$mode" in Debug|ReleaseSafe) ;; *) echo "f80_image.sh: mode $mode (Debug or ReleaseSafe)" >&2; exit 2 ;; esac
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
version=$("$zig" version)
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-f80-image.XXXXXX")
trap 'rm -rf "$work"' EXIT
# shellcheck source=../../../scripts/rosetta.sh
if [ "$platform" = linux/amd64 ]; then AIR2LEAN_ROSETTA=1; fi
. "$here/../../../scripts/rosetta.sh"
# shellcheck disable=SC2086 # the Rosetta link flags are whitespace-separated
"$zig" build-exe -fllvm -O"$mode" -target "$target" -mcpu=baseline ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} \
  --cache-dir "$work/cache" --global-cache-dir "$work/global" \
  -femit-bin="$work/probe" "$here/f80_image.zig"
if [ -n "$platform" ]; then
  docker run --rm --platform "$platform" -v "$work:/probe:ro" alpine:3 /probe/probe 2> "$work/observed.txt"
else
  "$work/probe" 2> "$work/observed.txt"
fi
expected="$here/f80/$version/$target-$mode.txt"
if [ "$record" = 1 ]; then
  python3 -B "$here/f80_image.py" "$version" "$target" "$mode" "$work/observed.txt"
  mkdir -p "$(dirname "$expected")"
  cp "$work/observed.txt" "$expected"
  echo "f80_image: recorded $expected"
else
  # Undefined padding can vary even across runs of the very same binary.
  python3 -B "$here/f80_image.py" "$version" "$target" "$mode" "$expected" "$work/observed.txt"
  echo "f80_image: $version $target $mode layout and value bytes match $expected"
fi
