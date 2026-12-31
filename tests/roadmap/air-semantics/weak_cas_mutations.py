#!/usr/bin/env python3
"""Mutant of the interpreter's weak compare-exchange (V01); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/weak_cas_mutations.py [--list] [--only NAME]... [--jobs N]

The mutant changes the body of `cmpxchgInt` (`Air2Lean/Sem.lean`), whose equation `Air2Lean/Renumber.lean` also
holds. A certificate imports that module, so it is built again too: with its unmutated output, Lean refuses the two
different equations of one name before any proof runs. The runner is mutations.py's.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

RENUMBER = 'Air2Lean/Renumber.lean'
build_module = mutations.build


def build(tree, name, source):
    """mutations.build, and after the last module below a certificate, Renumber.lean."""
    build_module(tree, name, source)
    if source == mutations.SCHED:
        build_module(tree, name, RENUMBER)


# mutations.py's runner over this mutant alone.
mutations.SELF = 'tests/roadmap/air-semantics/weak_cas_mutations.py'
mutations.build = build
mutations.GROUPS = {'sem': mutations.GROUPS['sem']}
mutations.COMPILED = ['Air2Lean/Sem.lean', mutations.VIEW, mutations.CONC, mutations.SCHED, RENUMBER]
mutations.MUTANTS = {'atomic-cas-weak-as-strong': ('sem', one(
    'if weak then Zig.cmpxchgWeakCOf o s l a p x y else', 'if false then Zig.cmpxchgWeakCOf o s l a p x y else',
    'atomic.cas.weak.spurious', ('Atomics', ['push_loop12_body'])))}


if __name__ == '__main__':
    sys.exit(mutations.main())
