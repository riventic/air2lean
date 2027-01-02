#!/usr/bin/env python3
"""Mutants of the read-only copies that a certificate has a rule for (V02): `Certificate.localsReason`
(`Air2Lean/Certificate.lean`); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/copy_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of the condition. The runner is mutations.py's: the mutated module must build in
a check tree, and then `CopyReasons.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/Certificate.lean, and the CopyReasons checks that must fail.
COPIES = {
    'copy-certificate-in-loop': one('  if hasLoop then if let some a := copies[0]? then', '  if false then if let some a := copies[0]? then',
                                    'copy.loop'),
    'copy-certificate-as-block': one('if (regs.contains a || copies.contains a) == sh.escaping.contains a then',
                                     'if regs.contains a == sh.escaping.contains a then', 'copy.whole copy.items copy.parts copy.escaping'),
}

# The same for the locals beside a loop, and the LocalReasons checks.
LOCALS = {
    'loop-after-loop-escaping': one('(isLoop ·.op))[1]? then', '(isLoop ·.op))[2]? then', 'loop.twice.escaping'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/copy_mutations.py'
mutations.GROUPS = {'copies': ('Air2Lean/Certificate.lean', 'tests/roadmap/air-semantics/CopyReasons.lean'),
                    'locals': ('Air2Lean/Certificate.lean', 'tests/roadmap/air-semantics/LocalReasons.lean')}
mutations.COMPILED = ['Air2Lean/Certificate.lean']
mutations.MUTANTS = {name: ('copies', mutant) for name, mutant in COPIES.items()} | {name: ('locals', mutant) for name, mutant in LOCALS.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
