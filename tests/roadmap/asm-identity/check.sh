#!/usr/bin/env bash
# The identity of an assembly definition (`Air2Lean/AsmIdentity.lean`): blocks that differ only in the
# names of their operands, from real Zig source for aarch64 and x86_64, each with its own definition and
# value; the diagnostic for two definitions of one name. Needs a built translator; runs no compiler.
# `mutations.py` has the mutants.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-identity
python3 -B scripts/lean-deps.py --build "$dir"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-identity.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check asm-identity
python3 -B "$dir/test_cli.py" "$translator"
"${lean_cmd[@]}" --run "$dir/Identity.lean"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for unit in Pack Divide; do
  mkdir -p "$work/$unit"
  "${lean_cmd[@]}" -R "$dir" -o "$work/$unit/Gen.olean" "$dir/$unit/Gen.lean"
  "${lean_cmd[@]}" -R "$dir" "$dir/$unit/Proofs.lean"
done
