#!/usr/bin/env python3
"""Negative checks: mutants of the translated FixedBufferAllocator (AllocFba/Gen.lean, the retained Zig 0.17.1
translation) must not satisfy the full-state specification. Each mutant is well-typed and runs without an
error of its own, so the specification is what rejects it: the named proof module fails.

    python3 -B tests/roadmap/alloc-fba/mutants.py [--group GROUP]... [--only NAME]... [--jobs N] [--list]

The table's form and the runner: scripts/fixture_mutants.py. Each group is a CI step of its own.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
import fixture_mutants  # noqa: E402

GEN, INV, WASM32 = 'AllocFba/Gen.lean', 'AllocFba/Inv.lean', 'AllocFba/Wasm32/V0_17_1/Gen.lean'

MUTANTS = {
    # `alloc` does not advance `end_index` (its store is deleted): two allocations would grant the same bytes
    # (`FBA.fallocSpec`'s `alloc`). M01.
    'fba-alloc-end-index-kept': {
        'group': 'all',
        'edits': [(GEN, 'heap_FixedBufferAllocator_alloc', '          let _i42 ← Zig.store (α := BitVec 64) 8 i41 i30\n', '')],
        'fails': 'AllocFba.Full',
    },
    # A `resize` that fails (the growth does not fit the buffer) still stores the grown end index: a failed resize
    # changes the capacity (`resize`'s failure case keeps the allocator's state and the grant). M02.
    'fba-resize-failure-moves-end-index': {
        'group': 'all',
        'edits': [(GEN, 'heap_FixedBufferAllocator_resize',
                   '            if i55 then (do\n              pure (.ret false))\n',
                   '            if i55 then (do\n              Zig.store (α := BitVec 64) 8 i47 i49\n              pure (.ret false))\n')],
        'fails': 'AllocFba.Full',
    },
    # A `resize` that grows the last allocation in place returns `true` without storing the new end index: the grown
    # bytes stay free for the next allocation (`resize`'s success case). M02.
    'fba-resize-grow-keeps-end-index': {
        'group': 'all',
        'edits': [(GEN, 'heap_FixedBufferAllocator_resize', '            let _i62 ← Zig.store (α := BitVec 64) 8 i59 i61\n', '')],
        'fails': 'AllocFba.Full',
    },
    # `remap` returns the old pointer when its `resize` fails: a "moved" grant of the old length (`remap`'s success
    # case needs `n` bytes). M02.
    'fba-remap-failure-returns-pointer': {
        'group': 'all',
        'edits': [(GEN, 'heap_FixedBufferAllocator_remap', 'pure (.br8 none)', 'pure (.br8 (some ((← get).local5).ptr))')],
        'fails': 'AllocFba.Full',
    },
    # `Allocator.reallocAdvanced` copies to the new grant but does not free the old one: the old block stays live and
    # the second fee does not come back (`reallocAdvanced_spec`, `realloc_spec`). M02.
    'fba-realloc-moved-keeps-old': {
        'group': 'all',
        'edits': [(GEN, 'mem_Allocator_reallocAdvanced', 'Zig.callM (heap_FixedBufferAllocator_free i124 i34 i119 p3)', 'pure ()')],
        'fails': 'AllocFba.Wrappers',
    },
    # Wrong generated invariants (AllocFba/Inv.lean: the generator is untrusted, the proofs over its output decide). P09.
    # Every request is accepted: the padded end of a large one overflows, which panics in a safe build.
    'fba-inv-fits-any': {
        'group': 'all',
        'edits': [(INV, None, '(bumpFits 64 N)', '(fun _ _ => True)')],
        'fails': 'AllocFba.Full',
    },
    # No request is accepted: the creation post needs one.
    'fba-inv-fits-none': {
        'group': 'all',
        'edits': [(INV, None, '(bumpFits 64 N)', '(fun _ _ => False)')],
        'fails': 'AllocFba.Full',
    },
    # The slice in the struct is one byte longer than the region: `alloc` grants a byte that the allocator does not own.
    'fba-inv-buffer-short': {
        'group': 'all',
        'edits': [(INV, None, 'BitVec.ofNat 64 N.cap', 'BitVec.ofNat 64 (N.cap + 1)')],
        'fails': 'AllocFba.Full',
    },
    # The invariant at `e` holds the ledger at `e + 1`: a grant of the epoch `e` has no token for it.
    'fba-inv-next-epoch': {
        'group': 'all',
        'edits': [(INV, None, '(bumpFits 64 N) N γ e', '(bumpFits 64 N) N γ (e + 1)')],
        'fails': 'AllocFba.Full',
    },
    # The first mutation in the wasm32 translation (the 4-byte `end_index` store): its evaluation no longer gives the
    # native results (`#guard`s). T02.
    'fba-wasm32-alloc-end-index-kept': {
        'group': 'all',
        'edits': [(WASM32, 'heap_FixedBufferAllocator_alloc', '          let _i42 ← Zig.store (α := BitVec 32) 4 i41 i30\n', '')],
        'fails': 'AllocFba.Wasm32.V0_17_1.Eval',
    },
}

if __name__ == '__main__':
    sys.exit(fixture_mutants.main(__file__, MUTANTS))
