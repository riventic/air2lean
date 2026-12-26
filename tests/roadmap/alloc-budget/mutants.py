#!/usr/bin/env python3
"""Negative checks: mutants of the program's own allocator (AllocBudget/Gen.lean, the retained translation of
budget.zig) must not satisfy its specification. Each mutant is well-typed; the walk of its entries
(AllocBudget.Spec) fails for it. M01.

    python3 -B tests/roadmap/alloc-budget/mutants.py [--group GROUP]... [--only NAME]... [--jobs N] [--list]

The table's form and the runner: scripts/fixture_mutants.py. Each group is a CI step of its own.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
import fixture_mutants  # noqa: E402

GEN = 'AllocBudget/Gen.lean'

MUTANTS = {
    # `free` does not count the bytes off: the budget is never given back.
    'budget-free-keeps-count': {
        'group': 'all',
        'edits': [(GEN, 'Budget_free', '        let _i26 ← Zig.store (α := BitVec 64) 8 i22 i25\n', '')],
        'fails': 'AllocBudget.Spec',
    },
    # A request one byte above what is left is admitted: the bytes that are out pass the limit.
    'budget-limit-off-by-one': {
        'group': 'all',
        'edits': [(GEN, 'Budget_admits', 'Zig.le false i15 i16', 'Zig.le false i15 (i16 + 1)')],
        'fails': 'AllocBudget.Spec',
    },
    # `alloc` keeps the charge when the child has no room: a refusal changes the count.
    'budget-no-rollback': {
        'group': 'all',
        'edits': [(GEN, 'Budget_alloc', '              let _i42 ← Zig.store (α := BitVec 64) 8 i39 i41\n', '')],
        'fails': 'AllocBudget.Spec',
    },
    # A `resize` that succeeds does not move the count.
    'budget-resize-keeps-count': {
        'group': 'all',
        'edits': [(GEN, 'Budget_resize', '          let _i42 ← Zig.store (α := BitVec 64) 8 i36 i41\n', '')],
        'fails': 'AllocBudget.Spec',
    },
}

if __name__ == '__main__':
    sys.exit(fixture_mutants.main(__file__, MUTANTS))
