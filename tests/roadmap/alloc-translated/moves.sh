#!/usr/bin/env bash
# M02: moves.zig, built for x86_64-linux by the stock Zig $1, on a kernel interface that moves every
# `mremap` growth: qemu-x86_64's user mode ($AIR2LEAN_X86_64_EMU, a qemu-x86_64 command; where that
# command does not exist, as on the development Mac, a linux/arm64 container). Compared with expected-linux-moves.txt, which
# check.sh compares with the model's line (`Eval.growMoves`).
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
[ "$#" -eq 1 ] || { echo 'usage: moves.sh ZIG' >&2; exit 2; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-moves.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$1" build-exe -OReleaseSafe -target x86_64-linux "$here/moves.zig" --cache-dir "$work/cache" \
  --global-cache-dir "$work/cache" -femit-bin="$work/moves"
if command -v "${AIR2LEAN_X86_64_EMU:-qemu-x86_64}" >/dev/null; then
  "${AIR2LEAN_X86_64_EMU:-qemu-x86_64}" "$work/moves" 2> "$work/moves.txt"
else
  docker run --rm --platform linux/arm64 -v "$work:$work" alpine:3 \
    sh -c 'apk add -q qemu-x86_64 >&2 && qemu-x86_64 "$0" 2> "$0.txt"' "$work/moves"
fi
diff "$here/expected-linux-moves.txt" "$work/moves.txt"
echo "alloc-translated: a move with room in place matches expected-linux-moves.txt"
