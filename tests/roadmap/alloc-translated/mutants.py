#!/usr/bin/env python3
"""Negative checks: mutants of the translated PageAllocator's `realloc` (AllocTranslated/SeqLinux.lean) must
not satisfy the full-state specification: PageSpec.lean, rechecked against each mutated translation, fails
(PageTok and PageAlign build). Each mutant runs without an error of its own, so the specification is what
rejects it. M01, M02.

    python3 -B tests/roadmap/alloc-translated/mutants.py [--group GROUP]... [--only NAME]... [--jobs N] [--list]

The table's form and the runner: scripts/fixture_mutants.py. Each group is a CI step of its own.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
import fixture_mutants  # noqa: E402

GEN, REALLOC = 'AllocTranslated/SeqLinux.lean', 'heap_PageAllocator_realloc'

MUTANTS = {
    # A shrink of the page count does not unmap the cut pages (the tail `munmap` is deleted). The token that holds
    # the mapping's extent authority (`PageTok.ptok`) rejects it: the shrunk grant's token needs the mapping's
    # extent at the new page end, which only the tail `munmap` gives (`resize_spec`).
    'page-shrink-tail-kept-mapped': {
        'group': 'all',
        'edits': [(GEN, REALLOC, '                    let _i90 ← Zig.callM (Zig.Os.munmap Zig.Os.Target.linux i89)\n', '')],
        'fails': 'PageSpec',
    },
    # A `mremap` that fails unmaps the old mapping before `realloc` returns `null`: `remapPost`'s failure case keeps
    # the grant (`remap_spec`).
    'page-remap-failure-unmaps-old': {
        'group': 'all',
        'edits': [(GEN, REALLOC,
                   '                    let _i55 ← Zig.callR (Zig.unwrapErr i50)\n                    pure (.ret none)',
                   '                    let _i55 ← Zig.callR (Zig.unwrapErr i50)\n'
                   '                    let _ ← Zig.callM (Zig.Os.munmap Zig.Os.Target.linux ⟨i47, i32⟩)\n'
                   '                    pure (.ret none)')],
        'fails': 'PageSpec',
    },
    # `mremap` is asked for the old page count: the returned block does not have the new length (`remap_spec`).
    'page-remap-keeps-old-length': {
        'group': 'all',
        'edits': [(GEN, REALLOC, '(Zig.Os.mremap Zig.Os.Target.linux i48 i32 i29 ', '(Zig.Os.mremap Zig.Os.Target.linux i48 i32 i32 ')],
        'fails': 'PageSpec',
    },
}

if __name__ == '__main__':
    sys.exit(fixture_mutants.main(__file__, MUTANTS))
