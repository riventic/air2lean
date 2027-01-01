#!/usr/bin/env python3
"""Certificates of casts of constants, of slicings with a computed length and of `==` of optionals
(docs/air-semantics.md, V02).

    python3 -B tests/roadmap/air-semantics/operand_certificates.py BINARY

The functions of a row of `CHECKED` certify in every export of it. Lean checks the certificates of its last export, and
each mutant of that generated module must fail at its function's step theorem. The functions of `REFUSED` have no
certificate, with the reason. The runner is test_lean.py's.
"""
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = ['0.14.1', '0.15.2', '0.16.0', '0.17.1']
# (fixture, exports, name prefix, functions) and name -> (function, text of the generated module, its replacement).
CHECKED = [
    # A constant address cast to another pointer type and to an integer.
    (('global-init', [*(f'air-parts/{v}/s390x-linux' for v in ('0.14.1', '0.17.1')),
                      *(f'air-parts/{v}/x86_64-linux' for v in VERSIONS)], 'parts', ['maybeWordSet']), {}),
    (('../golden', [f'{v}/layout/air' for v in VERSIONS], 'layout', ['asVolatile']), {}),
    (('air-semantics', [f'fixtures/optionals/{v}/x86_64-linux' for v in ('0.14.1', '0.17.1')], 'optionals',
      ['isFive', 'otherKind', 'sameError', 'sameFlag', 'sameNested', 'sameWord']), {
        'optional-eq-of-itself': ('otherKind', '(p0 != p1)', '(p0 != p0)'),
        'optional-eq-other-constant': ('isFive', '(some (5 : BitVec 24))', '(some (4 : BitVec 24))')}),
    (('null-pointers', [f'air/{v}' for v in VERSIONS], 'nullpointers', ['optEq']), {}),
]
# (fixture, export, function, its reason).
REFUSED = [
    ('array-values', 'air/0.17.1', 'array_values.trusting', 'a slicing whose bounds the code does not check'),
    ('packed-casts', 'air/0.17.1/packed_casts', 'packed_casts.setUnion', 'a constant of a packed type without a rule'),
]
# (export, file): functions with a number in the name, which the translator replaces.
NUMBERED = [
    # A length that is a product, and one that is a quotient.
    ('lang-long-tail/air/vector_casts/0.17.1', 'mem.sliceAsBytes__func_355'),
    ('alloc-translated/air/0.15.2/page-linux', 'mem.bytesAsSlice__anon_13792'),
]

test_lean.SELF = 'tests/roadmap/air-semantics/operand_certificates.py'


def check_refused(binary, tmp):
    """Each function of `REFUSED` has no certificate, next to one that has."""
    for fixture, export, name, reason in REFUSED:
        here = tmp / name
        (here / 'air').mkdir(parents=True)
        shutil.copy(test_lean.ROOT / 'tests/roadmap' / fixture / export / f'{name}.json', here / 'air')
        shutil.copy(test_lean.ROOT / 'tests/roadmap/illegal-behavior/shift-air/0.17.1/shiftguard.safe.json', here / 'air')
        _, cert, certified = test_lean.certify(binary, here / 'air', here, 'Refused', '')
        assert certified == ['shiftguard.safe'], certified
        assert re.search(rf'^\* `{re.escape(name)}`: .*{re.escape(reason)}', cert.read_text(), re.M), (name, reason)
    print(f'operands without a rule: {len(REFUSED)} functions refused')


def check_numbered(binary, tmp):
    """Each function of `NUMBERED` certifies and its certificate checks."""
    for export, name in NUMBERED:
        here = tmp / name
        (here / 'air').mkdir(parents=True)
        shutil.copy(test_lean.ROOT / 'tests/roadmap' / export / f'{name}.json', here / 'air')
        gen, cert, certified = test_lean.certify(binary, here / 'air', here, 'Numbered', '')
        assert len(certified) == 1, (name, cert.read_text())
        test_lean.check_module(gen, cert, here)
        print(f'{export}: the certificate of {name} checks')


if __name__ == '__main__':
    binary = Path(sys.argv[1]).resolve()
    for check in (check_refused, check_numbered):
        with tempfile.TemporaryDirectory() as directory:
            check(binary, Path(directory))
    for row, mutants in CHECKED:
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(binary, Path(directory), [row], 'operands', mutants)
    print('certificates of casts of constants, slicings and optionals: passed')
