#!/usr/bin/env bash
# aarch64 asm blocks as definitions over the instruction model (A02, premise ASM-07/aarch64): the
# exports of limbs.zig for every version and target, their one retained translation, its proofs and
# the CLI rejections. Needs a built translator; runs no compiler. `native.sh` has the native rows.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-a64
python3 -B scripts/lean-deps.py --build tests/roadmap/asm-a64
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-a64.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check asm-a64
python3 -B "$dir/test_cli.py" "$translator"
mkdir -p "$work/Limbs"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"${lean_cmd[@]}" -R "$dir" -o "$work/Limbs/Gen.olean" "$dir/Limbs/Gen.lean"
"${lean_cmd[@]}" -R "$dir" "$dir/Limbs/Proofs.lean"
