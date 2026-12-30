#!/usr/bin/env python3
"""Mutants of the identity of an assembly definition (`Air2Lean/AsmIdentity.lean`); Q02,
docs/mutation-map.md.

    python3 -B tests/roadmap/asm-identity/mutations.py [--list] [--only NAME]... [--jobs N]

Needs `lake build Air2Lean.AsmIdentity` first. The runner is that of
`tests/roadmap/air-semantics/mutations.py`: each mutant is one well-typed change of the module in a
check tree; the module must build, and `Identity.lean` must fail the checks that the mutant names.

- `names-dropped`: the key without the names of the operands, the defect of 2026-12-30.
- `clobbers-dropped`: the key without the clobbers.
- `lengths-dropped`: a text without its length, so characters can move between two fields.
- `collision-merged`: a block whose generated name exists already is dropped, whatever its identity.
- `collision-ignored`: two definitions of one name are not reported.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'air-semantics'))
import mutations as runner  # noqa: E402

VERSIONS = ('0.17.1', '0.16.0', '0.15.2')
COLLISIONS = ' '.join(f'collision.{v}' for v in VERSIONS)
PAIRS = ' '.join(f'{source}.{v}' for source in ('pack', 'divide') for v in VERSIONS)
SOURCE = 'Air2Lean/AsmIdentity.lean'

runner.SELF = 'tests/roadmap/asm-identity/mutations.py'
runner.GROUPS = {'identity': (SOURCE, 'tests/roadmap/asm-identity/Identity.lean')}
runner.COMPILED = [SOURCE]
runner.MUTANTS = {name: ('identity', mutant) for name, mutant in {
    'names-dropped': runner.one('{strKey o.name}{strKey o.constraint}', '{strKey o.constraint}',
                                f'key.names key.output-name opaque.pair {PAIRS}'),
    'clobbers-dropped': runner.one('{listKey strKey d.clobbers}', '', 'key.clobbers'),
    'lengths-dropped': runner.one('s!"{s.length}:{s}"', 's', 'key.boundary'),
    'collision-merged': runner.one('defs.any (·.identity == d)', 'defs.any (·.name == d.name)', COLLISIONS),
    'collision-ignored': runner.one('.find? (·.name == d.name)', '.find? (·.identity == d.identity)', COLLISIONS),
}.items()}

if __name__ == '__main__':
    sys.exit(runner.main())
