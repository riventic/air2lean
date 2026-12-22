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
# (`reset_retain_capacity_spec`): ArenaSpec/Loop66C0.lean's walk of the first list must fail.
retain=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-arena-retain.XXXXXX")
trap 'rm -rf "$work" "$retain"' EXIT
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
cp "$here/AllocArena/Core.lean" "$here/AllocArena/Reset.lean" "$here/AllocArena/Code.lean" \
  "$retain/AllocArena/"
cp "$here/ArenaSpec/Retain.lean" "$here/ArenaSpec/Loop66C0.lean" "$retain/ArenaSpec/"
# (the walk's residual: the node given back holds no capacity, `24` bytes, where `ok` asks for the
# list's share)
name="arena-retain-node-dropped"
python3 -B scripts/fixtures.py mutant "$name" --src "$retain" --fails ArenaSpec.Loop66C0 \
  --expect "= true → 24 = 24 + "
echo "alloc-arena mutant $name: rejected (ArenaSpec.Loop66C0 fails for it)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "$name"
