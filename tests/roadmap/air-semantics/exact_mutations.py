#!/usr/bin/env python3
"""Mutants of the reading of a float `@divExact` with safety (`Air2Lean/Air/ExactDiv.lean`, V01); Q02,
docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/exact_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of which `div_trunc` is such a division (`markExactDivs`). The runner is
mutations.py's: the mutated module must build in a check tree, and then `SemArms.lean` must fail every check that the
mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

SOURCE = 'Air2Lean/Air/ExactDiv.lean'
# name -> the edit of Air2Lean/Air/ExactDiv.lean, and the SemArms checks that must fail.
EXACT = {
    'float-div-exact-check-ignored': one('  if ids.isEmpty then body else withExactDivs ids body',
                                         '  if ids.isEmpty then body else body',
                                         'float.div.exact.checked.inexact vec.float.div.exact.checked.inexact'),
    'float-div-exact-check-any-cmp': one('if isFloorOf f r then .float r else .compare a',
                                         'if isFloorOf f r || true then .float r else .compare a',
                                         'float.div.trunc.ceil.check.inexact'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/exact_mutations.py'
mutations.GROUPS = {'exact': (SOURCE, 'tests/roadmap/air-semantics/SemArms.lean')}
mutations.COMPILED = [SOURCE]
mutations.MUTANTS = {name: ('exact', mutant) for name, mutant in EXACT.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
