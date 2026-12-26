#!/usr/bin/env python3
"""Negative checks of the translated ArenaAllocator: wrong translations and wrong generated
invariants, each of which the named proof module must reject.

    python3 -B tests/roadmap/alloc-arena/mutants.py [--group GROUP]... [--only NAME]... [--jobs N] [--list]

The table's form and the runner: scripts/fixture_mutants.py. Each group is a CI step of its own. The seven
mutants that ArenaSpecFixed.Alloc must reject take 16 to 23 minutes each on a busy host: one in a group.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
import fixture_mutants  # noqa: E402

LINUX, FIXED = 'AllocArena/ArenaLinux.lean', 'AllocArena/ArenaFixedLinux.lean'
INV, SEARCH, WALK = 'AllocArena/Inv.lean', 'ArenaSpecFixed/SearchInv.lean', 'ArenaSpec/WalkInv.lean'
ALLOC_LOOP = 'heap_ArenaAllocator_alloc.loop31'

MUTANTS = {
    # An `alloc` that reserves nothing (the atomic `end_index += n + alignment - 1` of the fast path adds 0) hands
    # out the same bytes twice: the third allocation gets the second one's bytes (331, not 321). Only the Linux
    # module is mutated: the guard that sees the overlap is a Linux one. A `#guard` fails in Eval itself.
    'alloc-arena': {
        'group': 'rest',
        'edits': [(LINUX, 'heap_ArenaAllocator_alloc.loop21', 'Zig.AtomicOrder.acquire 8 i42 i41', 'Zig.AtomicOrder.acquire 8 i42 0')],
        'fails': 'AllocArena.Eval',
        'expect': ['did not evaluate to', 'arena_three'],
    },
    # `reset`'s retaining modes keep one node too few. In `loop66` the test whether a list's new node is just a header
    # (`new_size == @sizeOf(Node)`) is always true, so every list's last node goes back to the child too and the arena
    # keeps no capacity. It still meets the ownership contract of `free_all`, but not the retained capacity
    # (`reset_retain_capacity_spec`): the walk of `loop66` by its generated invariant must fail. Its residual: the list
    # is empty, its last node given back, where `ok` asks for a node that keeps the list's share.
    'arena-retain-node-dropped': {
        'group': 'rest',
        'edits': [(LINUX, 'heap_ArenaAllocator_reset.loop66', 'pure (i113 == (24 : BitVec 64))', 'pure true')],
        'fails': 'ArenaSpec.Loop66',
        'expect': ['aptsE i61[s.local55.toNat] none'],
    },
    # Wrong generated invariants (AllocArena/Inv.lean: the generator is untrusted, the proofs over its definitions
    # decide).
    # A node's size may be odd (its lowest bit is the `resizing` flag): `retain_capacity` keeps a capacity rounded
    # down to even, not the whole one.
    'arena-inv-sizes-odd': {
        'group': 'rest',
        'edits': [(INV, None, 'unit := 2', 'unit := 1')],
        'fails': 'AllocArena.Code',
    },
    # A node is aligned to 4 only: the child gets it back with alignment 8 (`free_node`).
    'arena-inv-node-align': {
        'group': 'rest',
        'edits': [(INV, None, 'lg := 3', 'lg := 2')],
        'fails': 'AllocArena.Walk',
    },
    # The node's index word is taken for its size: the walks free a wrong length (`loop19`, `loop78`).
    'arena-inv-words-swapped': {
        'group': 'rest',
        'edits': [(INV, None, 'wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i', 'wpts N i ⋆ wpts (N.add 8) (BitVec.ofNat 64 sz)')],
        'fails': 'ArenaSpec.Walk',
    },
    # The list heads are exchanged: `free` compares with the free list's head.
    'arena-inv-lists-swapped': {
        'group': 'rest',
        'edits': [(INV, None, 'aptsE (ctx.add 16) u ⋆ aptsE (ctx.add 24) f', 'aptsE (ctx.add 24) u ⋆ aptsE (ctx.add 16) f')],
        'fails': 'ArenaSpec.Entries',
    },
    # Wrong `alloc`s of the patched arena: each changes one step of its translation, and the walk of `alloc`'s loop
    # must fail.
    # The first node's `end_index` stays as it was (`bumps_alloc`).
    'arena-alloc-tail-not-reserved': {
        'group': 'alloc-4',
        'edits': [(FIXED, ALLOC_LOOP, '8 i69 i68', '8 i69 0')],
        'fails': 'ArenaSpecFixed.Alloc',
        'expect': ['unsolved goals'],
    },
    # So does it after the child grew the first node (`CAllocSpec.resize_head`, `bumps_grow_node`).
    'arena-alloc-grow-not-reserved': {
        'group': 'alloc-1',
        'edits': [(FIXED, ALLOC_LOOP, '8 i282 i197 i283', '8 i282 i197 i197')],
        'fails': 'ArenaSpecFixed.Alloc',
        'expect': ['unsolved goals'],
    },
    # The new node's `end_index` leaves the returned bytes free (`node_push_alloc`).
    'arena-alloc-node-not-reserved': {
        'group': 'alloc-2',
        'edits': [(FIXED, ALLOC_LOOP, '8 i835 i836', '8 i835 i825')],
        'fails': 'ArenaSpecFixed.Alloc',
        'expect': ['unsolved goals'],
    },
    # The child is asked for 8 bytes, the node's header is stored past them (`CAllocSpec.alloc_cown`,
    # `region_storeBytesAll`).
    'arena-alloc-child-short': {
        'group': 'alloc-5',
        'edits': [(FIXED, ALLOC_LOOP, 'i757 mem_Alignment.«8» i760', '(8 : BitVec 64) mem_Alignment.«8» i760', 3)],
        'fails': 'ArenaSpecFixed.Alloc',
        'expect': ['unsolved goals'],
    },
    # A node of the free list is taken without room for the request.
    'arena-alloc-free-node-short': {
        'group': 'alloc-3',
        'edits': [(FIXED, ALLOC_LOOP, 'pure (Zig.gt false i505 i506)', 'pure false')],
        'fails': 'ArenaSpecFixed.Alloc',
        'expect': ['unsolved goals'],
    },
    # The search of the free list (`loop375`, its invariant generated: ArenaSpecFixed/SearchInv.lean). `search_ct`
    # must fail for a wrong search and for a wrong generated invariant.
    # The search keeps the old predecessor with a new best fit, so the caller would unlink the wrong node (the
    # translation: the generated step relation does not hold).
    'arena-search-prev-stale': {
        'group': 'rest',
        'edits': [(FIXED, None, 'let i422 ← pure ((← get).it_prev)', 'let i422 ← pure ((← get).best_fit_prev)')],
        'fails': 'ArenaSpecFixed.AllocFree',
    },
    # The step relation does not say which predecessor is kept.
    'arena-search-prev-unstated': {
        'group': 'rest',
        'edits': [(SEARCH, None, "(s.best_fit_prev = s'.it_prev ∧", '(True ∧')],
        'fails': 'ArenaSpecFixed.AllocFree',
    },
    # The exit post does not say that a list with a node has a best fit. The generator states no more than this
    # without the condition `Fits`: a request that wraps around leaves every node unchosen.
    'arena-search-chosen-unstated': {
        'group': 'rest',
        'edits': [(SEARCH, None, '(r.2.best_fit = none → xs.length = 0)', 'True', 2)],
        'fails': 'ArenaSpecFixed.AllocFree',
    },
    # The invariant of `alloc`'s own loop (`loop31.inv`, generated from `AllocStmt`) says what its locals hold; its
    # step must fail without either fact.
    # The first node's local is not the head of the used nodes.
    'arena-retry-first-untied': {
        'group': 'alloc-6',
        'edits': [(SEARCH, None, "s.cur_first_node = u'", 'True')],
        'fails': 'ArenaSpecFixed.Alloc',
    },
    # The loop may start with a new node that no part of the state owns.
    'arena-retry-node-unknown': {
        'group': 'alloc-7',
        'edits': [(SEARCH, None, 's.cur_new_node = none', 'True')],
        'fails': 'ArenaSpecFixed.Alloc',
    },
    # The walks that give a list's nodes back (`loop19` of `deinit`, `loop78` of `reset`, their invariants generated:
    # ArenaSpec/WalkInv.lean). Their contracts must fail for a wrong walk and for a wrong generated invariant.
    # `deinit` stays at the node that it gave back (the translation).
    'arena-walk-cursor-stays': {
        'group': 'rest',
        'edits': [(LINUX, 'heap_ArenaAllocator_deinit.loop19', 'it := i26', 'it := i21')],
        'fails': 'ArenaSpec.Walk',
    },
    # `reset` gives the last node back too (the translation).
    'arena-walk-last-given-back': {
        'group': 'rest',
        'edits': [(LINUX, 'heap_ArenaAllocator_reset.loop78', 'Zig.callRC (Zig.optPtrIsNull i88)', 'pure false')],
        'fails': 'ArenaSpec.Walk',
    },
    # The exit post does not say that the node kept is the list's last.
    'arena-walk-kept-unstated': {
        'group': 'rest',
        'edits': [(WALK, 'heap_ArenaAllocator_reset.loop78.post', '[z] <:+ xs', 'True')],
        'fails': 'ArenaSpec.Walk',
    },
    # The invariant does not say that only an empty list ends without a node.
    'arena-walk-empty-unstated': {
        'group': 'rest',
        'edits': [(WALK, 'heap_ArenaAllocator_reset.loop78.inv', '(s.it = none → s0.it = none)', 'True')],
        'fails': 'ArenaSpec.Walk',
    },
    # `countListCapacity` adds nothing for a node (the translation).
    'arena-count-node-skipped': {
        'group': 'rest',
        'edits': [(LINUX, 'heap_ArenaAllocator_countListCapacity.loop6', 'capacity := i17', 'capacity := i12')],
        'fails': 'ArenaSpec.Walk',
    },
    # The exit post of its loop does not say what the sum is.
    'arena-count-sum-unstated': {
        'group': 'rest',
        'edits': [(WALK, 'heap_ArenaAllocator_countListCapacity.loop6.post',
                   'r.2.capacity.toNat = s0.capacity.toNat + Core.capacity xs', 'True')],
        'fails': 'ArenaSpec.Walk',
    },
    # Wrong sessions (M01): each changes one step of the translated client, and the proof for every allocator
    # (Session/*.lean) must fail.
    # The scope is not reset after a request (`serve_loop`: the next request's epoch).
    'session-no-reset': {
        'group': 'rest',
        'edits': [(FIXED, 'session_serve.loop5', 'let _i28 ← (if i25 ==', 'let _i28 ← (if true then pure () else if i25 ==')],
        'fails': 'Session.Spec',
        'expect': ['unsolved goals'],
    },
    # The scope is not deinitialized at the end (`serve_spec`: `closed`).
    'session-no-deinit': {
        'group': 'rest',
        'edits': [(FIXED, 'session_serve', 'let _i38 ← (if i35 ==', 'let _i38 ← (if true then pure () else if i35 ==')],
        'fails': 'Session.Spec',
        'expect': ['unsolved goals'],
    },
    # A request that ran out of memory is answered with 0 (`Answers`).
    'session-oom-as-reply': {
        'group': 'rest',
        'edits': [(FIXED, 'session_serve.loop5', 'pure (.br12 none)', 'pure (.br12 (some 0))')],
        'fails': 'Session.Spec',
        'expect': ['unsolved goals'],
    },
    # The checksum leaves out the first byte of a field (`sumBytes_spec`).
    'session-sum-skips': {
        'group': 'rest',
        'edits': [(FIXED, 'session_sumBytes', 'local3 := (0 :', 'local3 := (1 :')],
        'fails': 'Session.Copies',
        'expect': ['unsolved goals'],
    },
    # The log's block is not given back (`arena_session_spec`: `logDone`, no block is left).
    'session-log-leaks': {
        'group': 'rest',
        'edits': [(FIXED, 'session_arena_session', 'let _i39 ← Zig.callC (mem_Allocator_destroy__anon_d74a2d8a982d i38 v5)',
                   'let _i39 ← pure ()')],
        'fails': 'Session.Arena',
        'expect': ['unsolved goals'],
    },
}

if __name__ == '__main__':
    sys.exit(fixture_mutants.main(__file__, MUTANTS))
