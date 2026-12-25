#!/usr/bin/env bash
# A program's own allocator (budget.zig: a byte budget over any child allocator) against the allocator contract:
# the retained translation is the fresh one and the child's invariant (Inv.lean) is what the generator writes for
# it; the entries meet the contract over every child, with the count exact (Spec.lean); a client that names no
# allocator is proved for every allocator (Client.lean) and closed from the program's start (Start.lean); the
# program evaluates to the native results (Eval.lean), wrong clients fail in the kernel (Neg.lean), and mutated
# allocators fail the proof (mutant.sh). Every Lean file is a module of the library AllocBudget
# (tests/roadmap/lakefile.toml), built by Lake with what it imports (scripts/fixtures.py; run it under
# scripts/build-guard.py). Needs a built translator; runs no compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig
# 0.17.1), also builds and runs native.zig and compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-budget
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-budget.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-budget
"$translator" "$here/air/0.17.1/budget-linux" -o "$work/Gen.lean" --namespace AllocBudget.Gen --prefix budget. \
  --allocator-model translated --model-registry tests/roadmap/interfaces/registry-alloc.json
cmp "$work/Gen.lean" "$here/AllocBudget/Gen.lean"
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocBudget/Inv.lean"
python3 -B scripts/fixtures.py build AllocBudget
# Axioms of every theorem of the proof modules, from the built environment: only the standard ones.
named=()
for name in alloc_at resize_at remap_at free_at cAllocSpec cAllocSpec_dispatch fallocSpec cAllocSpec.creation \
    fba_spec Client.client_spec Start.client_whole Start.budget_client_spec Start.start Start.client_start; do
  named+=(--declaration "AllocBudget.$name")
done
python3 -B scripts/fixtures.py audit AllocBudget.Admission AllocBudget.Start AllocBudget.Client AllocBudget.Fba \
  AllocBudget.Spec AllocBudget.Neg "${named[@]}"
bash "$here/mutant.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "alloc-budget: ok"
