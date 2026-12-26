#!/usr/bin/env bash
# A program's own allocator with no allocator below it (slots.zig: a pool of slots of one size over a buffer of the
# program) against the allocator contract: the retained translation is the fresh one; the entries meet the contract,
# with the state after each exact (Spec.lean); alloc-budget's client, which names no allocator, is proved for every
# allocator of this program (Client.lean) and closed from the program's start (Start.lean); the same with termination
# (ClientTotal.lean, StartTotal.lean); the creation precondition holds in a real state (Admission.lean); the program evaluates to the native results (Eval.lean), wrong clients fail
# in the kernel (Neg.lean), and mutated pools fail the proof (mutant.sh). The retained translation is Zig 0.17.1's;
# over 0.16.0's, 0.15.2's and 0.14.1's, each in a check tree, the whole library is built and audited again.
# Every Lean file is a module of the library AllocSlots (tests/roadmap/lakefile.toml), built by Lake with what it
# imports (scripts/fixtures.py; run it under scripts/build-guard.py). Needs a built translator; runs no compiler.
# With AIR2LEAN_NATIVE_ZIG (a stock Zig of a supported version), also builds and runs native.zig and compares it with
# expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-slots
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-slots.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-slots
translate() {  # translate VERSION OUT
  "$translator" "$here/air/$1/slots-linux" -o "$2" --namespace AllocSlots.Gen --prefix slots. \
    --allocator-model translated --model-registry tests/roadmap/interfaces/registry-alloc.json
}
translate 0.17.1 "$work/Gen.lean"
cmp "$work/Gen.lean" "$here/AllocSlots/Gen.lean"
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocSlots/Inv.lean"
python3 -B scripts/fixtures.py build AllocSlots
# Axioms of every theorem of the proof modules, from the built environment: only the standard ones.
named=()
for name in alloc_at resize_at remap_at free_at cAllocSpec cAllocSpec_dispatch fallocSpec allocator_init \
    cAllocSpec.creation cAllocSpec_total cAllocSpec_dispatch_total fallocSpec_total Client.client_spec \
    Client.client_total Client.client_solo_total Start.slots_client_spec Start.start Start.client_start \
    Start.client_pool_total Start.slots_client_total Start.client_start_own Start.client_start_total Start.room; do
  named+=(--declaration "AllocSlots.$name")
done
audit=(AllocSlots.Admission AllocSlots.Start AllocSlots.Client AllocSlots.Spec AllocSlots.Neg
  AllocSlots.ClientTotal AllocSlots.StartTotal "${named[@]}")
python3 -B scripts/fixtures.py audit "${audit[@]}"
# The same proof text over each other version's translation, in a check tree with it in place of the retained one
# (scripts/check-tree.py: the tree clones the root build).
for v in 0.16.0 0.15.2 0.14.1; do
  tree=$repo_root/.lake/check-tree/alloc-slots-$v
  translate "$v" "$work/Gen-$v.lean"
  python3 -B scripts/check-tree.py create "$tree" --replace "$here/AllocSlots/Gen.lean=$work/Gen-$v.lean"
  # AllocSlots.Admission, StartTotal, Neg and Eval import or are every module of the library.
  (cd "$tree" && AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py write "$here/AllocSlots/Inv.lean" &&
    python3 -B scripts/fixtures.py build AllocSlots.Admission AllocSlots.StartTotal AllocSlots.Neg AllocSlots.Eval &&
    python3 -B scripts/fixtures.py audit "${audit[@]}")
  echo "alloc-slots: proved over Zig $v"
done
bash "$here/mutant.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe --dep budget \
    "-Mroot=$here/native.zig" -Mbudget=tests/roadmap/alloc-budget/budget.zig \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "alloc-slots: ok"
