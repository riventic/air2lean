#!/usr/bin/env bash
# A program's own allocator (budget.zig: a byte budget over any child allocator) against the allocator contract:
# the retained translation is the fresh one and the child's invariant (Inv.lean) is what the generator writes for
# it; the entries meet the contract over every child, with the count exact (Spec.lean); a client that names no
# allocator is proved for every allocator (Client.lean) and closed from the program's start (Start.lean); the
# same with termination (Total.lean, ClientTotal.lean, StartTotal.lean), which an entry that retries for ever does
# not have (Retry.lean); the program evaluates to the native results (Eval.lean), wrong clients fail in the kernel
# (Neg.lean), and mutated allocators fail the proof (check-mutants.sh, a step of its own). The retained translation
# is Zig 0.17.1's; over 0.16.0's, 0.15.2's and 0.14.1's, each in a check tree, the whole library is built and audited
# again (README, "Every Zig version").
# Every Lean file is a module of the library AllocBudget (tests/roadmap/lakefile.toml), built by Lake with what
# it imports (scripts/fixtures.py; run it under scripts/build-guard.py). Needs a built translator; runs no
# compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig of a supported version), also builds and runs native.zig and
# compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-budget
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-budget.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-budget
translate() {  # translate VERSION OUT
  "$translator" "$here/air/$1/budget-linux" -o "$2" --namespace AllocBudget.Gen --prefix budget. \
    --model-registry tests/roadmap/interfaces/registry-alloc.json
}
translate 0.17.1 "$work/Gen.lean"
cmp "$work/Gen.lean" "$here/AllocBudget/Gen.lean"
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocBudget/Inv.lean"
python3 -B scripts/fixtures.py build AllocBudget
# Axioms of every theorem of the proof modules, from the built environment: only the standard ones.
named=()
for name in alloc_at resize_at remap_at free_at cAllocSpec cAllocSpec_dispatch fallocSpec cAllocSpec.creation \
    fba_spec Client.client_spec Start.client_whole Start.budget_client_spec Start.start Start.client_start \
    alloc_total resize_total remap_total free_total cAllocSpec_total cAllocSpec_dispatch_total fallocSpec_total \
    fba_spec_total Client.client_total Client.client_solo_total Start.client_whole_total Start.budget_client_total \
    Start.client_start_own Start.client_start_total Start.room Start.retry_partial Start.retry_not_total; do
  named+=(--declaration "AllocBudget.$name")
done
audit=(AllocBudget.Admission AllocBudget.Start AllocBudget.Client AllocBudget.Fba AllocBudget.Spec AllocBudget.Neg
  AllocBudget.Total AllocBudget.ClientTotal AllocBudget.StartTotal AllocBudget.Retry "${named[@]}")
python3 -B scripts/fixtures.py audit "${audit[@]}"
# The same proof text over each other version's translation, in a check tree with it in place of the retained one
# (scripts/check-tree.py: the tree clones the root build). The child's invariant is generated again from it.
for v in 0.16.0 0.15.2 0.14.1; do
  tree=$repo_root/.lake/check-tree/alloc-budget-$v
  translate "$v" "$work/Gen-$v.lean"
  python3 -B scripts/check-tree.py create "$tree" --replace "$here/AllocBudget/Gen.lean=$work/Gen-$v.lean"
  # AllocBudget.StartTotal, Retry, Neg and Eval import or are every module of the library.
  (cd "$tree" && AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py write "$here/AllocBudget/Inv.lean" &&
    python3 -B scripts/fixtures.py build AllocBudget.StartTotal AllocBudget.Retry AllocBudget.Neg AllocBudget.Eval &&
    python3 -B scripts/fixtures.py audit "${audit[@]}")
  echo "alloc-budget: proved over Zig $v"
done
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "alloc-budget: ok (not run here: its mutants, bash $here/check-mutants.sh)"
