#!/usr/bin/env bash
# CRC-32C and CRC-32 with the aarch64 CRC32 instructions against std's table-driven code (A02, premise
# ASM-07/aarch64): the exports of crc32.zig for every version and target, the retained 0.17.1
# translation and the loop invariants generated from it, the proof that both compute the same checksum of
# every message, the same proof text over the 0.16.0 and 0.15.2 translations, and the CLI rejections.
# Needs a built translator; runs no compiler. `native.sh` has the native rows.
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
# The generated invariants of the four loops.
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$dir/Crc32/Inv.lean"
# Kernel-checks the proof over the translation and the invariants below ROOT (with Lake's native fsym).
library=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}
prove() {
  local root=$1 olean=$work/olean/$2
  mkdir -p "$olean/Crc32"
  LEAN_PATH=$olean:$library "${lean_cmd[@]}" -R "$root" -o "$olean/Crc32/Gen.olean" "$root/Crc32/Gen.lean"
  LEAN_PATH=$olean:$library "${lean_cmd[@]}" -R "$root" -o "$olean/Crc32/Inv.olean" "$root/Crc32/Inv.lean"
  LEAN_PATH=$olean:$library python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Crc32/Proofs.lean"
}
prove "$dir" 0.17.1
# The generated functions on the rows that conformance.py runs in the AIR interpreter.
"${lean_cmd[@]}" -R tests/roadmap/asm-semantics -o "$work/Rows.olean" tests/roadmap/asm-semantics/Rows.lean
LEAN_PATH=$work/olean/0.17.1:$work:$library "${lean_cmd[@]}" --run "$dir/RunRows.lean"
# The same proof text over the older translations, with the invariants generated from them.
for version in 0.16.0 0.15.2; do
  AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$dir/Crc32/Inv.lean" "$dir/air/linux/$version" \
    "$work/$version"
  prove "$work/$version" "$version"
done
echo "asm-crc32: the accelerated and the table-driven checksum are proved equal"
