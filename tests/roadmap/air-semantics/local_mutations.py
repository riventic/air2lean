#!/usr/bin/env python3
"""Mutants of the walk that follows the open register locals of a function for its certificate (V02):
`Certificate.LocalFlow` (`Air2Lean/CertLocals.lean`); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/local_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of the walk. The runner is mutations.py's: the mutated module must build in
a check tree, and then `LocalReasons.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/CertLocals.lean, and the LocalReasons checks that must fail.
LOCALS = {
    # What sets a local.
    'asm-readwrite-sets': one('if out.isReadWrite then out.ref else none', 'none', 'asm.readwrite asm.readwrite.undef'),
    'asm-output-sets-nothing': one('match out.ref.bind (part? c) with', 'match (none : Option (InstId × List Nat)) with',
                                   'asm undef.asm fields.asm'),
    'undef-keeps-set': one('if b == a then set.filter (!path.isPrefixOf ·) else set', 'set',
                           'fields.undef.one fields.undef.whole'),
    'undef-after-set': one('| none => throw s!"inst {i}: `undefined` stored to a register local that is set"', '| none => pure o',
                           'undef.after undef.after.nested fields.undef.after loop.undef'),
    # Two branches that join.
    'open-join-parts': one('some set\' => set.filter set\'.contains', 'some _ => set', 'branches.fields.other'),
    'open-join-one-side': one('ys.filter fun (a, _) => (xs.lookup a).isNone', '([] : OpenLocals)', 'branches.other'),
    # A loop is entered, repeated and left with every local set.
    'open-loop-entry': one('closed o "set after a loop"', 'pure ()', 'loop.before loop.sets'),
    'open-loop-repeat': one('| .«repeat» _ => do closed o left; pure none', '| .«repeat» _ => pure none', 'loop.repeats'),
    'open-loop-exit': one('if s.inLoop && !s.blocks.contains t then closed o left', 'if false then closed o left', 'loop.leaves'),
    'open-loop-inner-exit': one('if s.inLoop && !s.blocks.contains t then closed o left', 'if s.inLoop then closed o left',
                                'loop.inner'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/local_mutations.py'
mutations.GROUPS = {'locals': ('Air2Lean/CertLocals.lean', 'tests/roadmap/air-semantics/LocalReasons.lean')}
mutations.COMPILED = ['Air2Lean/CertLocals.lean']
mutations.MUTANTS = {name: ('locals', mutant) for name, mutant in LOCALS.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
