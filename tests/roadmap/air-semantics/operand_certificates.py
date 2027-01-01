#!/usr/bin/env python3
"""Certificates of shifts, of casts of constants, of slicings with a computed length and of `==` of optionals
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
    # Shifts that Sema checks before them (`safe`), elsewhere in the function, or not at all.
    (('illegal-behavior', [f'shift-air/{v}' for v in VERSIONS], 'shiftguard',
      ['checkedFirst', 'otherCount', 'safe', 'vecUnsafe']), {
        'shift-other-count-unchecked': ('otherCount', 'Zig.shlChk i9 p2', 'pure (Zig.shl i9 p2)'),
        'shift-other-direction': ('safe', '(Zig.shr false i8 p1)', '(Zig.shl i8 p1)')}),
    # A constant address cast to another pointer type and to an integer.
    (('global-init', [*(f'air-parts/{v}/s390x-linux' for v in ('0.14.1', '0.17.1')),
                      *(f'air-parts/{v}/x86_64-linux' for v in VERSIONS)], 'parts', ['maybeWordSet']), {}),
    (('../golden', [f'{v}/layout/air' for v in VERSIONS], 'layout', ['asVolatile']), {}),
    (('air-semantics', [f'fixtures/optionals/{v}/x86_64-linux' for v in ('0.14.1', '0.17.1')], 'optionals',
      ['isFive', 'otherKind', 'sameError', 'sameFlag', 'sameNested', 'sameWord']), {
        'optional-eq-of-itself': ('sameWord', '(p0 == p1)', '(p0 == p0)'),
        'optional-eq-other-constant': ('isFive', '(some 5#24)', '(some 4#24)')}),
    (('null-pointers', [f'air/{v}' for v in VERSIONS], 'nullpointers', ['optEq']), {}),
]
# (fixture, export, function, its reason).
REFUSED = [
    ('illegal-behavior', 'shift-air/0.17.1', 'shiftguard.mixedShr', 'a shift before the check of its count'),
    ('array-values', 'air/0.17.1', 'array_values.trusting', 'a slicing whose bounds the code does not check'),
    ('packed-casts', 'air/0.17.1/packed_casts', 'packed_casts.setUnion', 'a constant of a packed type without a rule'),
]
# (export, files, flags): functions with a number in the name, which the translator replaces.
NUMBERED = [
    # A length that is a product, and one that is a quotient.
    ('lang-long-tail/air/vector_casts/0.17.1', ['mem.sliceAsBytes__func_355']),
    ('alloc-translated/air/0.15.2/page-linux', ['mem.bytesAsSlice__anon_13792']),
    # A guarded shift in a function that calls: its completeness proof needs the bound, too.
    ('extern-abi/air-order/0.17.1', ['math.ceilPowerOfTwoPromote__func_218', 'debug.assert'], '--assume-weak-exports'),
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
    """Each export of `NUMBERED` certifies as a whole and its certificate checks."""
    for export, files, *flags in NUMBERED:
        here = tmp / files[0]
        (here / 'air').mkdir(parents=True)
        for name in files:
            shutil.copy(test_lean.ROOT / 'tests/roadmap' / export / f'{name}.json', here / 'air')
        gen, cert, certified = test_lean.certify(binary, here / 'air', here, 'Numbered', '', *flags)
        assert len(certified) == len(files), (export, certified)
        test_lean.check_module(gen, cert, here)
        print(f'{export}: the certificate of {files[0]} checks')


if __name__ == '__main__':
    binary = Path(sys.argv[1]).resolve()
    for check in (check_refused, check_numbered):
        with tempfile.TemporaryDirectory() as directory:
            check(binary, Path(directory))
    for row, mutants in CHECKED:
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(binary, Path(directory), [row], 'operands', mutants)
    print('certificates of shifts, casts of constants, slicings and optionals: passed')
