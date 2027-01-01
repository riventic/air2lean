#!/usr/bin/env bash
# P04/P06: the three queues of queue.zig against the queue contract Zig.QueueImpl
# (ZigLean/Sep/Iface/Queue.lean), over the translations of Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1.
# The retained AIR is its fixture's export (exports.lock.json, one directory per version) and the
# retained translation QueueAdt/Gen.lean is the fresh 0.17.1 one, byte for byte; the ring buffer
# (QueueAdt/Ring.lean) and the shifting array (QueueAdt/Shift.lean, its pop in exactly xs.length
# steps) prove the contract, each operation one fsym walk, and so do operations that push a stack
# block over any ring (QueueAdt/Spill.lean), with the block's charge in their declared stack need;
# the clients rotate, rotateShift, rotateSpill and pushAll are proved, in both stack modes, for
# every contract over the operations they call (QueueAdt/Clients.lean), pushAll with its exact step
# count under the capacity premise (`pushAll_exact`, `pushAll_steps`, tight by `pushAll_not_within`), and for every implementation
# with the declared counts of its pushes on every outcome, a full queue included (QueueAdt/Bounds.lean:
# `pushAll_spec`, tight by `pushAll_spec_not_within`); QueueAdt/Instances.lean
# instantiates them. The same proof text holds over every version's translation (0.17.1 in the
# checkout, the others in a check tree each, with the invariants generated from them), and over a
# queue with permuted fields (permuted/queue.zig, other offsets). Every theorem of the library depends on the standard
# axioms only. Seeded mutants must fail their proofs (mutants.sh). Every Lean file is a module of
# the fixture's library QueueAdt (tests/roadmap/lakefile.toml), built by Lake with what it imports
# (scripts/fixtures.py; run it under scripts/build-guard.py). Needs a built translator; runs no
# patched compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig 0.17.1), also builds and runs
# native.zig and compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/queue-adt
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-queue-adt.XXXXXX")
trap 'rm -rf "$work"' EXIT
# The retained AIR is the export of queue.zig that exports.lock.json pins.
python3 -B scripts/fixture-exports.py check queue-adt
"$translator" "$here/air/0.17.1" -o "$work/Gen.lean" --namespace QueueAdt --prefix queue.
# permuted/queue.zig differs from queue.zig only in the field order of its two structs.
python3 -B tests/roadmap/loop-tactics/invgen_variants.py --same-but "$here/queue.zig" \
  "$here/permuted/queue.zig" 'pub const (?:Ring|Shift) = struct \{.*?\n\n'
# The retained translation is the fresh 0.17.1 one, byte for byte (Lake builds the retained file).
cmp "$work/Gen.lean" "$here/QueueAdt/Gen.lean"
# The generated loop invariants, of the shifting array's pop (QueueAdt/Inv.lean) and of pushAll
# (QueueAdt/PushInv.lean, from its statement in QueueAdt/PushSpec.lean), reproduced byte for byte
# from the retained translation (scripts/invgen.py, its targets for this fixture).
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline \
  "$here/QueueAdt/Inv.lean" "$here/QueueAdt/PushInv.lean"
python3 -B scripts/fixtures.py build QueueAdt ZigLean.Sep.Iface.Queue
# The same proofs over the other translations and the invariants generated from them
# (scripts/invgen.py retranslate), in a check tree each (the tree clones the checkout's build: only
# Gen, Inv and the proofs rebuild there). 0.15.2 and 0.14.1 read a slice's
# length by loading the whole slice where 0.16.0 and later load the length field alone.
for version in 0.16.0 0.15.2 0.14.1 permuted; do
  for inv in Inv PushInv; do
    AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$here/QueueAdt/$inv.lean" \
      "$here/air/$version" "$work/$version"
  done
  tree=$repo_root/.lake/check-tree/queue-adt-$version
  python3 -B scripts/check-tree.py create "$tree" \
    --replace "$here/QueueAdt/Gen.lean=$work/$version/QueueAdt/Gen.lean" \
    --replace "$here/QueueAdt/Inv.lean=$work/$version/QueueAdt/Inv.lean" \
    --replace "$here/QueueAdt/PushInv.lean=$work/$version/QueueAdt/PushInv.lean"
  (cd "$tree" && python3 -B scripts/fixtures.py build QueueAdt)
done
# Axioms of every theorem of the library, from the built environment: only the standard ones.
# Named: the theorems, and `ringQueue`, a definition (a `QueueImpl` whose fields are proofs).
named=()
for name in push_spec pop_spec count_spec ringQueue rotate_spec pushAll_exact pushAll_total \
    pushAll_steps pushAll_not_within ring_rotate ring_pushAll_exact ring_pushAll_not_within \
    pushAll_exact_free pushAll_total_free pushAll_steps_free pushAll_not_within_free \
    Shift.push_spec Shift.pop_spec Shift.count_spec shiftQueue rotateShift_spec \
    shift_rotateSteps shift_rotate pushAll_spec pushAll_spec_steps \
    pushAll_spec_not_within ring_pushAll_spec Spill.push_spec Spill.pop_spec spillQueue \
    rotateSpill_spec spill_rotate_budget spill_rotate_plain; do
  named+=(--declaration "QueueAdt.$name")
done
python3 -B scripts/fixtures.py audit --library QueueAdt "${named[@]}"
bash "$here/mutants.sh"
# A wrong `pop` or `pushAll` gets no checking invariant when the invariant is generated again from it.
AIR2LEAN_TRANSLATOR=$translator python3 -B tests/roadmap/loop-tactics/invgen_program_mutants.py \
  "$here/program-mutants.json" "$here/check.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "queue-adt: ok"
