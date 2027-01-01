#!/usr/bin/env bash
# Negative checks of the queue fixture (Q02: assurance/mutation-map.json, P04 and P06). Each
# seeded mutant changes one place of the translation or of a statement, and the proof that
# covers it, rechecked against the mutant, must fail in its own module:
#
#   "ring-push-no-wrap"                 push writes cell `len` instead of `len - room` when the
#                                       back is around the end of the buffer (Gen.lean): the
#                                       ring is no queue, QueueAdt.Ring's push_spec fails.
#   "ring-pop-no-wrap"                  pop moves `head` to `head + 1` after the last cell
#                                       instead of 0 (Gen.lean): QueueAdt.Ring's pop_spec fails.
#   "pushall-capacity-premise-dropped"  the capacity premise of pushAll's bound is weakened from
#                                       `xs.length + ys.length ≤ C` to `xs.length ≤ C`
#                                       (Bounds.lean): a push may fail, the exact count
#                                       is not provable, QueueAdt.Bounds fails.
#   "shift-pop-no-move"                 the shifting array's pop leaves the cells where they are
#                                       (Gen.lean): QueueAdt.Shift's pop_spec fails.
#   "shift-pop-steps-short"             the shifting array's pop is stated for one credit fewer
#                                       than its items (Shift.lean): its loop is not paid,
#                                       QueueAdt.Shift fails.
#   "pushall-final-test-unpaid"         pushAll is stated for a credit per item pushed and none
#                                       for the loop's last run (Bounds.lean): one short, the
#                                       count of every outcome fails, QueueAdt.Bounds fails.
#   "pushall-failed-push-unpaid"        the push that fails on a full queue is not paid its
#                                       declared count (Bounds.lean): the full-queue run is
#                                       not paid for an implementation whose push runs steps,
#                                       QueueAdt.Bounds fails.
#   "pushall-pushes-past-full"          pushAll is stated to push every item whether or not
#                                       there is room (Bounds.lean): QueueAdt.Bounds fails.
#   "spill-push-room-short"             Spill's push declares the ring's stack need without the
#                                       charge of its own block (Spill.lean): the implementation
#                                       needs more than it declares, QueueAdt.Spill fails.
#   "rotate-room-short"                 a rotation is given room for its pop only (Clients.lean):
#                                       the client has too little room for the push it calls,
#                                       QueueAdt.Clients fails.
#   "pushall-room-short"                pushAll's need is its first push's only (Bounds.lean): a
#                                       later push may declare more, QueueAdt.Bounds fails.
#   "pushall-inv-credit-short"          the generated invariant of pushAll's loop holds one credit
#                                       fewer than the pushes that are left need (PushInv.lean):
#                                       QueueAdt.Bounds fails.
#   "pushall-inv-counts-the-slice"      the generated invariant counts the items left of the slice,
#                                       not those that are pushed (PushInv.lean): the count is not
#                                       exact where the queue fills, QueueAdt.Bounds fails.
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from
# anywhere, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/queue-adt
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-queue-adt-mutants.XXXXXX")
trap 'rm -rf "$work"' EXIT

# mutate FILE FUNCTION OLD NEW DEST: FILE with the one occurrence of OLD after "def FUNCTION "
# (the whole file if FUNCTION is empty: then every occurrence, at least one) replaced by NEW.
mutate() {
  python3 - "$@" <<'EOF'
import sys
src, function, old, new, dst = sys.argv[1:]
text = open(src).read()
if function:
    start = text.index("def " + function + " ")
    end = text.index("\ndef ", start + 1) if "\ndef " in text[start + 1:] else len(text)
    assert text.count(old, start, end) == 1, (function, old, text.count(old, start, end))
    at = text.index(old, start)
    text = text[:at] + new + text[at + len(old):]
else:
    assert old in text, old
    text = text.replace(old, new)
open(dst, "w").write(text)
EOF
}

# 1. push without the wrap-around of the write index
mkdir -p "$work/push/QueueAdt"
mutate "$here/QueueAdt/Gen.lean" Ring_push \
  $'          let i32 ← Zig.sub false i31 i16\n          pure (.br17 i32)))' \
  $'          pure (.br17 i31)))' "$work/push/QueueAdt/Gen.lean"
cp "$here/QueueAdt/Window.lean" "$here/QueueAdt/Ring.lean" "$work/push/QueueAdt/"
python3 -B scripts/fixtures.py mutant "ring-push-no-wrap" --src "$work/push" --fails QueueAdt.Ring
echo "queue-adt mutant: ring-push-no-wrap rejected (the ring's push_spec fails for a push that does not wrap)"

# 2. pop without the wrap-around of the front index
mkdir -p "$work/pop/QueueAdt"
mutate "$here/QueueAdt/Gen.lean" Ring_pop \
  $'            pure (.br25 (0 : BitVec 64)))' \
  $'            pure (.br25 i23))' "$work/pop/QueueAdt/Gen.lean"
cp "$here/QueueAdt/Window.lean" "$here/QueueAdt/Ring.lean" "$work/pop/QueueAdt/"
python3 -B scripts/fixtures.py mutant "ring-pop-no-wrap" --src "$work/pop" --fails QueueAdt.Ring
echo "queue-adt mutant: ring-pop-no-wrap rejected (the ring's pop_spec fails for a pop that does not wrap)"

# 3. the bound of pushAll without its capacity premise
bounds_mutant() {  # NAME OLD NEW: Bounds.lean with every OLD replaced by NEW must fail
  mkdir -p "$work/$1/QueueAdt"
  mutate "$here/QueueAdt/Bounds.lean" "" "$2" "$3" "$work/$1/QueueAdt/Bounds.lean"
  cp "$here"/QueueAdt/{Gen,Clients,PushSpec,PushInv}.lean "$work/$1/QueueAdt/"
  python3 -B scripts/fixtures.py mutant "$1" --src "$work/$1" --fails QueueAdt.Bounds
}
bounds_mutant pushall-capacity-premise-dropped '(hroom : xs.length + ys.length ≤ C)' '(hroom : xs.length ≤ C)'
echo "queue-adt mutant: pushall-capacity-premise-dropped rejected (pushAll's step count needs the capacity premise)"

# 4. pop of the shifting array without its moves
mkdir -p "$work/shift/QueueAdt"
mutate "$here/QueueAdt/Gen.lean" Shift_pop.loop22 \
  $'          let _i54 ← Zig.store (α := BitVec 16) 2 i42 i53\n' '' "$work/shift/QueueAdt/Gen.lean"
cp "$here/QueueAdt/Inv.lean" "$here/QueueAdt/Moved.lean" "$here/QueueAdt/Shift.lean" "$work/shift/QueueAdt/"
python3 -B scripts/fixtures.py mutant "shift-pop-no-move" --src "$work/shift" --fails QueueAdt.Shift
echo "queue-adt mutant: shift-pop-no-move rejected (the shifting array's pop_spec fails for a pop that moves no cell)"

# 5. pop of the shifting array with one step fewer than its loop runs
mkdir -p "$work/steps/QueueAdt"
mutate "$here/QueueAdt/Shift.lean" "" 'credits xs.length)' 'credits (xs.length - 1))' \
  "$work/Shift1.lean"
mutate "$work/Shift1.lean" "" 'spent xs.length)' 'spent (xs.length - 1))' \
  "$work/steps/QueueAdt/Shift.lean"
cp "$here/QueueAdt/Gen.lean" "$here/QueueAdt/Inv.lean" "$here/QueueAdt/Moved.lean" "$work/steps/QueueAdt/"
python3 -B scripts/fixtures.py mutant "shift-pop-steps-short" --src "$work/steps" \
  --fails QueueAdt.Shift
echo "queue-adt mutant: shift-pop-steps-short rejected (the shifting array's pop is not paid by one credit fewer than its items)"
# 6.-8. pushAll's count for every implementation and on every outcome (QueueAdt/Bounds.lean)
bounds_mutant pushall-final-test-unpaid 'pushAllSteps S C xs ys))' \
  'min ys.length (C - xs.length) + ranSteps S C xs ys))'
echo "queue-adt mutant: pushall-final-test-unpaid rejected (pushAll's count must pay the loop's final test)"
bounds_mutant pushall-failed-push-unpaid \
  'pushAllSteps S C xs ys))' \
  'min ys.length (C - xs.length) + 1 + pushesSteps S C xs (ys.take (C - xs.length))))'
echo "queue-adt mutant: pushall-failed-push-unpaid rejected (the push that fails on a full queue is paid its declared count)"
bounds_mutant pushall-pushes-past-full 'r.toNat = min ys.length (C - xs.length)⟫' \
  'r.toNat = ys.length⟫'
echo "queue-adt mutant: pushall-pushes-past-full rejected (on a queue that fills pushAll pushes only as many items as there is room for)"
# 9.-11. The declared stack needs: an implementation above its need, a client below its callees'.
bounds_mutant pushall-room-short '(hneed : pushAllRoom S C xs ys ≤ k)' \
  '(hneed : ∀ y ∈ ys.head?, S.pushRoom C xs y ≤ k)'
echo "queue-adt mutant: pushall-room-short rejected (the first push's stack need does not cover the later ones)"
# 12.-13. The generated invariant of pushAll's loop (QueueAdt/PushInv.lean) is untrusted: a wrong one proves nothing.
inv_mutant() {  # NAME OLD NEW: PushInv.lean with every OLD replaced by NEW: Bounds.lean must fail
  mkdir -p "$work/$1/QueueAdt"
  mutate "$here/QueueAdt/PushInv.lean" "" "$2" "$3" "$work/$1/QueueAdt/PushInv.lean"
  cp "$here"/QueueAdt/{Gen,Clients,PushSpec,Bounds}.lean "$work/$1/QueueAdt/"
  python3 -B scripts/fixtures.py mutant "$1" --src "$work/$1" --fails QueueAdt.Bounds
}
inv_mutant pushall-inv-credit-short ' - (n + 1))' ' - (n + 2))'
echo "queue-adt mutant: pushall-inv-credit-short rejected (the invariant holds the credits of every push that is left)"
inv_mutant pushall-inv-counts-the-slice "n = Min.min ys'.length (C - xs'.length) - s.n.toNat" \
  "n = ys'.length - s.n.toNat"
echo "queue-adt mutant: pushall-inv-counts-the-slice rejected (the count is the exact number of iterations left)"
room_mutant() {  # NAME MODULE OLD NEW: MODULE.lean with every OLD replaced by NEW must fail
  mkdir -p "$work/$1/QueueAdt"
  mutate "$here/QueueAdt/$2.lean" "" "$3" "$4" "$work/$1/QueueAdt/$2.lean"
  cp "$here/QueueAdt/Gen.lean" "$work/$1/QueueAdt/"
  python3 -B scripts/fixtures.py mutant "$1" --src "$work/$1" --fails "QueueAdt.$2"
}
room_mutant spill-push-room-short Spill 'stackCharge 4 4 + S.pushRoom C xs v' 'S.pushRoom C xs v'
echo "queue-adt mutant: spill-push-room-short rejected (a push that needs more stack than it declares is no implementation)"
room_mutant rotate-room-short Clients 'Max.max (S.popRoom C xs) (rotPushRoom S C xs)' 'S.popRoom C xs'
echo "queue-adt mutant: rotate-room-short rejected (a rotation without room for its push calls it below its declared need)"
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/queue-adt/check.sh "$here/mutants.sh" \
  ring-push-no-wrap ring-pop-no-wrap pushall-capacity-premise-dropped shift-pop-no-move \
  shift-pop-steps-short pushall-final-test-unpaid pushall-failed-push-unpaid \
  pushall-pushes-past-full pushall-room-short pushall-inv-credit-short pushall-inv-counts-the-slice \
  spill-push-room-short rotate-room-short
echo "queue-adt mutants: ok"
