#!/usr/bin/env bash
# Negative checks. An ArenaAllocator whose `alloc` reserves nothing (the atomic `end_index += n +
# alignment - 1` of the fast path adds 0, in the translated code) hands out the same bytes twice.
# AllocArena/Eval.lean, rechecked against the mutated translation, must fail at `arena_three`: the
# third allocation gets the second one's bytes (331, not 321). A retaining `reset` that keeps no
# node (arena-retain-node-dropped, below) fails the retained capacity's proof. Each mutant is built
# by Lake apart from the fixture (scripts/fixtures.py mutant); run from anywhere, under
# scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-arena
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-arena-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/AllocArena"
python3 - "$here/AllocArena/ArenaLinux.lean" "$work/AllocArena/ArenaLinux.lean" <<'EOF'
import re, sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()
start = text.index("def heap_ArenaAllocator_alloc.loop")
bump = re.compile(r"(Zig\.atomicRmwC Zig\.RmwOp\.add false Zig\.AtomicOrder\.acquire 8 i\d+) i\d+\n")
hits = list(bump.finditer(text, start))
assert len(hits) == 1, "expected exactly one end_index bump in alloc"
m = hits[0]
open(dst, "w").write(text[:m.start()] + m.group(1) + " 0\n" + text[m.end():])
EOF
# Only the Linux module is mutated: the guard that sees the overlap is a Linux one.
cp "$here/AllocArena/ArenaMacos.lean" "$here/AllocArena/ArenaFixedLinux.lean" "$here/AllocArena/Eval.lean" \
  "$work/AllocArena/"
# A #guard fails in Eval itself (its imports build).
python3 -B scripts/fixtures.py mutant alloc-arena --src "$work" --fails AllocArena.Eval \
  --expect "did not evaluate to" --expect arena_three
echo "alloc-arena mutant: rejected (arena_three: two allocations overlap)"

# arena-retain-node-dropped: `reset`'s retaining modes keep one node too few. In `loop66` the
# test whether a list's new node is just a header (`new_size == @sizeOf(Node)`) is always true, so
# every list's last node goes back to the child too and the arena keeps no capacity. It still
# meets the ownership contract of `free_all`, but not the retained capacity
# (`reset_retain_capacity_spec`): the walk of `loop66` by its generated invariant (ArenaSpec/Loop66.lean) must fail.
retain=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-arena-retain.XXXXXX")
invariant=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-arena-invariant.XXXXXX")
trap 'rm -rf "$work" "$retain" "$invariant"' EXIT
mkdir -p "$retain/AllocArena" "$retain/ArenaSpec"
python3 - "$here/AllocArena/ArenaLinux.lean" "$retain/AllocArena/ArenaLinux.lean" <<'EOF'
import re, sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()
start = text.index("def heap_ArenaAllocator_reset.loop66")
end = text.index("\ndef ", start)
header = re.compile(r"pure \(i\d+ == \(24 : BitVec 64\)\)")
hits = list(header.finditer(text, start, end))
assert len(hits) == 1, "expected exactly one header-size test in reset's loop66"
m = hits[0]
open(dst, "w").write(text[:m.start()] + "pure true" + text[m.end():])
EOF
cp "$here/AllocArena/Inv.lean" "$here/AllocArena/Core.lean" "$here/AllocArena/Code.lean" \
  "$here/AllocArena/Walk.lean" "$retain/AllocArena/"
for module in Tables WalkInv Walk RetainInv Loop66; do cp "$here/ArenaSpec/$module.lean" "$retain/ArenaSpec/"; done
# (the walk's residual: the list is empty, its last node given back, where `ok` asks for a node that
# keeps the list's share)
name="arena-retain-node-dropped"
python3 -B scripts/fixtures.py mutant "$name" --src "$retain" --fails ArenaSpec.Loop66 \
  --expect "aptsE i61[s.local55.toNat] none"
echo "alloc-arena mutant $name: rejected (ArenaSpec.Loop66 fails for it)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "$name"

# Wrong generated invariants (AllocArena/Inv.lean: the generator is untrusted, the proofs over its
# definitions decide). The statements over each must fail:
#   arena-inv-sizes-odd       a node's size may be odd (its lowest bit is the `resizing` flag): `retain_capacity`
#                             keeps a capacity rounded down to even, not the whole one (AllocArena.Code);
#   arena-inv-node-align      a node is aligned to 4 only: the child gets it back with alignment 8 (`free_node`);
#   arena-inv-words-swapped   the node's index word is taken for its size: the walks free a wrong length (`loop19`, `loop78`);
#   arena-inv-lists-swapped   the list heads are exchanged: `free` compares with the free list's head.
invariant_mutant() {  # invariant_mutant NAME BEFORE AFTER MODULE
  local file=${4//.//}.lean
  mkdir -p "$invariant/$1/AllocArena" "$invariant/$1/ArenaSpec"
  python3 - "$here/AllocArena/Inv.lean" "$invariant/$1/AllocArena/Inv.lean" "$2" "$3" <<'EOF'
import sys
src, dst, before, after = sys.argv[1:]
text = open(src).read()
assert text.count(before) == 1, f"the mutated text is not once in Inv.lean: {before}"
open(dst, "w").write(text.replace(before, after))
EOF
  for module in ArenaLinux Core Code Walk; do cp "$here/AllocArena/$module.lean" "$invariant/$1/AllocArena/"; done
  for module in Tables WalkInv; do cp "$here/ArenaSpec/$module.lean" "$invariant/$1/ArenaSpec/"; done
  cp "$here/$file" "$invariant/$1/$file"
  python3 -B scripts/fixtures.py mutant "$1" --src "$invariant/$1" --fails "$4"
  echo "alloc-arena mutant $1: rejected ($4 fails for it)"
}
invariant_mutant "arena-inv-sizes-odd" "unit := 2" "unit := 1" AllocArena.Code
invariant_mutant "arena-inv-node-align" "lg := 3" "lg := 2" AllocArena.Walk
invariant_mutant "arena-inv-words-swapped" "wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i" \
  "wpts N i ⋆ wpts (N.add 8) (BitVec.ofNat 64 sz)" ArenaSpec.Walk
invariant_mutant "arena-inv-lists-swapped" "aptsE (ctx.add 16) u ⋆ aptsE (ctx.add 24) f" \
  "aptsE (ctx.add 24) u ⋆ aptsE (ctx.add 16) f" ArenaSpec.Entries
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" arena-inv-sizes-odd \
  arena-inv-node-align arena-inv-words-swapped arena-inv-lists-swapped

# Wrong `alloc`s of the patched arena: each changes one step of its translation, and the walk of `alloc`'s loop
# (ArenaSpecFixed.Alloc) must fail:
#   arena-alloc-tail-not-reserved   the first node's `end_index` stays as it was (`bumps_alloc`);
#   arena-alloc-grow-not-reserved   so does it after the child grew the first node (`CAllocSpec.resize_head`,
#                                   `bumps_grow_node`);
#   arena-alloc-node-not-reserved   the new node's `end_index` leaves the returned bytes free (`node_push_alloc`);
#   arena-alloc-child-short         the child is asked for 8 bytes, the node's header is stored past them
#                                   (`CAllocSpec.alloc_cown`, `region_storeBytesAll`);
#   arena-alloc-free-node-short     a node of the free list is taken without room for the request.
alloc_mutant() {  # alloc_mutant NAME BEFORE AFTER COUNT
  mkdir -p "$invariant/$1/AllocArena" "$invariant/$1/ArenaSpecFixed"
  python3 - "$here/AllocArena/ArenaFixedLinux.lean" "$invariant/$1/AllocArena/ArenaFixedLinux.lean" "$2" "$3" "$4" <<'EOF2'
import sys
src, dst, before, after, count = sys.argv[1:]
text = open(src).read()
start = text.index("def heap_ArenaAllocator_alloc.loop31")
assert text.count(before, start) == int(count), f"the mutated text is not {count} times in alloc's loop: {before}"
open(dst, "w").write(text[:start] + text[start:].replace(before, after))
EOF2
  cp "$here/AllocArena/ArenaLinux.lean" "$here/AllocArena/Inv.lean" "$here/AllocArena/Core.lean" \
    "$here/AllocArena/Code.lean" "$here/AllocArena/Walk.lean" "$invariant/$1/AllocArena/"
  for module in Tables WalkInv Walk SearchSpec SearchInv AllocInv AllocFree AllocHead Alloc; do
    cp "$here/ArenaSpecFixed/$module.lean" "$invariant/$1/ArenaSpecFixed/"
  done
  python3 -B scripts/fixtures.py mutant "$1" --src "$invariant/$1" --fails ArenaSpecFixed.Alloc \
    --expect "unsolved goals"
  echo "alloc-arena mutant $1: rejected (ArenaSpecFixed.Alloc fails for it)"
}
alloc_mutant "arena-alloc-tail-not-reserved" "8 i69 i68" "8 i69 0" 1
alloc_mutant "arena-alloc-grow-not-reserved" "8 i282 i197 i283" "8 i282 i197 i197" 1
alloc_mutant "arena-alloc-node-not-reserved" "8 i835 i836" "8 i835 i825" 1
alloc_mutant "arena-alloc-child-short" "i757 mem_Alignment.«8» i760" "(8 : BitVec 64) mem_Alignment.«8» i760" 3
alloc_mutant "arena-alloc-free-node-short" "pure (Zig.gt false i505 i506)" "pure false" 1
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" arena-alloc-tail-not-reserved \
  arena-alloc-grow-not-reserved arena-alloc-node-not-reserved arena-alloc-child-short arena-alloc-free-node-short

# The search of the free list (`loop375`, its invariant generated: ArenaSpecFixed/SearchInv.lean). `search_ct`
# (ArenaSpecFixed.AllocFree) must fail for a wrong search and for a wrong generated invariant:
#   arena-search-prev-stale     the search keeps the old predecessor with a new best fit, so the caller would unlink the
#                               wrong node (the translation: the generated step relation does not hold);
#   arena-search-prev-unstated  the step relation does not say which predecessor is kept;
#   arena-search-chosen-unstated  the exit post does not say that a list with a node has a best fit. The generator
#                               states no more than this without the condition `Fits`: a request that wraps around
#                               leaves every node unchosen.
# The invariant of `alloc`'s own loop (`loop31.inv`, generated from `AllocStmt`) says what its locals hold; its step
# (ArenaSpecFixed.Alloc) must fail without either fact:
#   arena-retry-first-untied    the first node's local is not the head of the used nodes;
#   arena-retry-node-unknown    the loop may start with a new node that no part of the state owns.
search_mutant() {  # search_mutant NAME FILE BEFORE AFTER COUNT [MODULE]
  mkdir -p "$invariant/$1/AllocArena" "$invariant/$1/ArenaSpecFixed"
  cp "$here/AllocArena/ArenaLinux.lean" "$here/AllocArena/ArenaFixedLinux.lean" "$here/AllocArena/Inv.lean" \
    "$here/AllocArena/Core.lean" "$here/AllocArena/Code.lean" "$here/AllocArena/Walk.lean" "$invariant/$1/AllocArena/"
  local fails=${6:-AllocFree}
  for module in Tables WalkInv Walk SearchSpec SearchInv AllocInv AllocFree AllocHead Alloc; do
    cp "$here/ArenaSpecFixed/$module.lean" "$invariant/$1/ArenaSpecFixed/"
  done
  python3 - "$invariant/$1/$2" "$3" "$4" "$5" <<'EOF3'
import sys
file, before, after, count = sys.argv[1:]
text = open(file).read()
assert text.count(before) == int(count), f"the mutated text is not {count} times in {file}: {before}"
open(file, "w").write(text.replace(before, after))
EOF3
  python3 -B scripts/fixtures.py mutant "$1" --src "$invariant/$1" --fails "ArenaSpecFixed.$fails"
  echo "alloc-arena mutant $1: rejected (ArenaSpecFixed.$fails fails for it)"
}
search_mutant "arena-search-prev-stale" AllocArena/ArenaFixedLinux.lean "let i422 ← pure ((← get).it_prev)" \
  "let i422 ← pure ((← get).best_fit_prev)" 1
search_mutant "arena-search-prev-unstated" ArenaSpecFixed/SearchInv.lean "(s.best_fit_prev = s'.it_prev ∧" "(True ∧" 1
search_mutant "arena-search-chosen-unstated" ArenaSpecFixed/SearchInv.lean "(r.2.best_fit = none → xs.length = 0)" "True" 2
search_mutant "arena-retry-first-untied" ArenaSpecFixed/SearchInv.lean "s.cur_first_node = u'" "True" 1 Alloc
search_mutant "arena-retry-node-unknown" ArenaSpecFixed/SearchInv.lean "s.cur_new_node = none" "True" 1 Alloc
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" arena-search-prev-stale \
  arena-search-prev-unstated arena-search-chosen-unstated arena-retry-first-untied arena-retry-node-unknown

# The walks that give a list's nodes back (`loop19` of `deinit`, `loop78` of `reset`, their invariants generated:
# ArenaSpec/WalkInv.lean). Their contracts (ArenaSpec.Walk) must fail for a wrong walk and for a wrong generated
# invariant:
#   arena-walk-cursor-stays     `deinit` stays at the node that it gave back (the translation);
#   arena-walk-last-given-back  `reset` gives the last node back too (the translation);
#   arena-walk-kept-unstated    the exit post does not say that the node kept is the list's last;
#   arena-walk-empty-unstated   the invariant does not say that only an empty list ends without a node;
#   arena-count-node-skipped    `countListCapacity` adds nothing for a node (the translation);
#   arena-count-sum-unstated    the exit post of its loop does not say what the sum is.
walk_mutant() {  # walk_mutant NAME FILE DEFINITION BEFORE AFTER
  mkdir -p "$invariant/$1/AllocArena" "$invariant/$1/ArenaSpec"
  for module in ArenaLinux Inv Core Code Walk; do cp "$here/AllocArena/$module.lean" "$invariant/$1/AllocArena/"; done
  for module in Tables WalkInv Walk; do cp "$here/ArenaSpec/$module.lean" "$invariant/$1/ArenaSpec/"; done
  python3 - "$invariant/$1/$2" "$3" "$4" "$5" <<'EOF4'
import sys
file, name, before, after = sys.argv[1:]
text = open(file).read()
start = text.index(f"def {name} ")
end = text.index("\n\n", start)
assert text.count(before, start, end) == 1, f"the mutated text is not once in {name}: {before}"
open(file, "w").write(text[:start] + text[start:end].replace(before, after) + text[end:])
EOF4
  python3 -B scripts/fixtures.py mutant "$1" --src "$invariant/$1" --fails ArenaSpec.Walk
  echo "alloc-arena mutant $1: rejected (ArenaSpec.Walk fails for it)"
}
walk_mutant "arena-walk-cursor-stays" AllocArena/ArenaLinux.lean heap_ArenaAllocator_deinit.loop19 "it := i26" "it := i21"
walk_mutant "arena-walk-last-given-back" AllocArena/ArenaLinux.lean heap_ArenaAllocator_reset.loop78 \
  "Zig.callRC (Zig.optPtrIsNull i88)" "pure false"
walk_mutant "arena-walk-kept-unstated" ArenaSpec/WalkInv.lean heap_ArenaAllocator_reset.loop78.post "[z] <:+ xs" "True"
walk_mutant "arena-walk-empty-unstated" ArenaSpec/WalkInv.lean heap_ArenaAllocator_reset.loop78.inv \
  "(s.it = none → s0.it = none)" "True"
walk_mutant "arena-count-node-skipped" AllocArena/ArenaLinux.lean heap_ArenaAllocator_countListCapacity.loop6 \
  "capacity := i17" "capacity := i12"
walk_mutant "arena-count-sum-unstated" ArenaSpec/WalkInv.lean heap_ArenaAllocator_countListCapacity.loop6.post \
  "r.2.capacity.toNat = s0.capacity.toNat + Core.capacity xs" "True"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" arena-walk-cursor-stays \
  arena-walk-last-given-back arena-walk-kept-unstated arena-walk-empty-unstated arena-count-node-skipped \
  arena-count-sum-unstated

# Wrong sessions: each changes one step of the translated client, and the proof for every allocator
# (Session/*.lean) must fail:
#   session-no-reset       the scope is not reset after a request (`serve_loop`: the next request's epoch);
#   session-no-deinit      the scope is not deinitialized at the end (`serve_spec`: `closed`);
#   session-oom-as-reply   a request that ran out of memory is answered with 0 (`Answers`);
#   session-sum-skips      the checksum leaves out the first byte of a field (`sumBytes_spec`).
session_mutant() {  # session_mutant NAME FUNCTION PATTERN AFTER MODULE...: the last module fails
  local name=$1 function=$2 pattern=$3 after=$4 module
  shift 4
  mkdir -p "$invariant/$name/AllocArena" "$invariant/$name/ArenaSpecFixed" "$invariant/$name/Session"
  python3 - "$here/AllocArena/ArenaFixedLinux.lean" "$invariant/$name/AllocArena/ArenaFixedLinux.lean" \
    "$function" "$pattern" "$after" <<'EOF2'
import re, sys
src, dst, function, pattern, after = sys.argv[1:]
text = open(src).read()
start = text.index(f"def {function} ")
end = text.index("\n\n", start)
body, hits = re.subn(pattern, lambda m: after, text[start:end])
assert hits == 1, f"the mutated text is {hits} times in {function}: {pattern}"
open(dst, "w").write(text[:start] + body + text[end:])
EOF2
  cp "$here/AllocArena/ArenaLinux.lean" "$here/AllocArena/Inv.lean" "$here/AllocArena/Core.lean" \
    "$here/AllocArena/Code.lean" "$here/AllocArena/Walk.lean" "$invariant/$name/AllocArena/"
  for module in Tables WalkInv Walk; do
    cp "$here/ArenaSpecFixed/$module.lean" "$invariant/$name/ArenaSpecFixed/"
  done
  for module in "$@"; do cp "$here/Session/$module.lean" "$invariant/$name/Session/"; done
  python3 -B scripts/fixtures.py mutant "$name" --src "$invariant/$name" --fails "Session.$module" \
    --expect "unsolved goals"
  echo "alloc-arena mutant $name: rejected (Session.$module fails for it)"
}
session_mutant "session-no-reset" session_serve.loop5 '\(if i25 == .*' "pure ()" Wrappers Copies Answer Spec
session_mutant "session-no-deinit" session_serve '\(if i35 == .*' "pure ()" Wrappers Copies Answer Spec
session_mutant "session-oom-as-reply" session_serve.loop5 'pure \(\.br12 none\)' "pure (.br12 (some 0))" \
  Wrappers Copies Answer Spec
session_mutant "session-sum-skips" session_sumBytes 'local3 := \(0 :' "local3 := (1 :" Wrappers Copies
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" session-no-reset \
  session-no-deinit session-oom-as-reply session-sum-skips
