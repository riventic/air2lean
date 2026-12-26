#!/usr/bin/env bash
# CRC-32C and CRC-32 with the aarch64 CRC32 instructions against std's table-driven code (A02, premise
# ASM-07/aarch64): the exports of crc32.zig for every version and target, the retained 0.17.1
# translation, the proof that both compute the same checksum of every message, and the CLI
# rejections. Needs a built translator; runs no compiler. `native.sh` has the native rows.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-crc32
python3 -B scripts/lean-deps.py --build "$dir"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-crc32.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check asm-crc32
python3 -B "$dir/test_cli.py" "$translator"
mkdir -p "$work/Crc32"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"${lean_cmd[@]}" -R "$dir" -o "$work/Crc32/Gen.olean" "$dir/Crc32/Gen.lean"
"${lean_cmd[@]}" -R "$dir" "$dir/Crc32/Proofs.lean"
echo "asm-crc32: the accelerated and the table-driven checksum are proved equal"
