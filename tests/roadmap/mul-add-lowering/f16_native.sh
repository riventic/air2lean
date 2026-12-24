#!/usr/bin/env bash
# The native rows of f16_debug.zig on aarch64-linux at `-mcpu=baseline` (no `fullfp16`), LLVM, Debug
# and ReleaseSafe, for the given stock Zigs, compared with expected/f16.txt. A row is
# `<zig> <mode> <a> <b> <c> <plain> <besideShlSat>` (bits of `f16`s). F16Debug.lean checks the model
# against that file.
#
#   f16_native.sh --build DIR ZIG...   cross-build (any host; every version of expected/f16.txt)
#   f16_native.sh --run DIR            run on aarch64-linux and compare; `--write` in place of
#                                      `--run` rewrites expected/f16.txt
#
# On the development Mac: `--build` on the host, `--run` in a `--platform linux/arm64` container.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
step=${1:-} dir=${2:-}
[ -n "$dir" ] || { sed -n 8,10p "$0" >&2; exit 2; }
shift 2
case "$step" in
  --build)
    [ "$#" -gt 0 ] || { echo 'f16_native.sh: --build needs stock Zigs' >&2; exit 2; }
    mkdir -p "$dir"
    dir=$(cd -- "$dir" && pwd)
    : >"$dir/builds"
    for zig in "$@"; do
      version=$("$zig" version)
      for mode in Debug ReleaseSafe; do
        "$zig" build-exe "-O$mode" -fllvm -target aarch64-linux-musl -mcpu=baseline \
          "$here/f16_debug.zig" "-femit-bin=$dir/f16-$version-$mode" \
          --cache-dir "$dir/zig-cache" --global-cache-dir "$dir/zig-global-cache"
        echo "$version $mode" >>"$dir/builds"
      done
    done ;;
  --run | --write)
    [ "$(uname -s)-$(uname -m)" = Linux-aarch64 ] || { echo 'f16_native.sh: run it on aarch64-linux' >&2; exit 1; }
    while read -r version mode; do
      "$dir/f16-$version-$mode" 2>&1 | while read -r row; do echo "$version $mode $row"; done
    done <"$dir/builds" >"$dir/f16.txt"
    if [ "$step" = --write ]; then
      cp "$dir/f16.txt" "$here/expected/f16.txt"
    else
      diff -u "$here/expected/f16.txt" "$dir/f16.txt"
      echo 'mul-add-lowering: the native f16 rows match expected/f16.txt'
    fi ;;
  *) sed -n 8,10p "$0" >&2; exit 2 ;;
esac
