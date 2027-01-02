#!/usr/bin/env python3
"""Certificates of pointer arithmetic, item loads, bounds checks, slices and `@memcpy` at 32-bit pointers
(docs/air-semantics.md §Pointer width, V02).

    python3 -B tests/roadmap/air-semantics/width_certificates.py BINARY

The functions of `CHECKED` certify in every export of their row, and those of `BOUNDED` in every version; Lean checks
the certificate of the last one. It checks those of narrow/narrow.zig (`NARROW_TABLES`) in every version. Each mutant
of the generated module must fail it at the step theorem of the mutated function. The runner is test_lean.py's.
"""
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = test_lean.VERSIONS
CHECKED = [
    ('pointer-width', [f'air/{v}/cptrs/wasm32-wasi' for v in VERSIONS], 'cptrs',
     ['azManyItem', 'cAddDiff', 'cDeref', 'cSubDiff']),
    ('pointer-width', [f'air/{v}/names/wasm32-wasi' for v in VERSIONS], 'names',
     ['colorName', 'levelName', 'nameByte']),
    # The translator rejects `@errorName` at 0.14.1.
    ('pointer-width', [f'air/{v}/names/wasm32-wasi' for v in VERSIONS[1:]], 'names', ['faultName']),
]
# Slices as parameters, results and in memory, their parts, `@memset` and `@memcpy` of them, and a function that gets
# the items: per version, as the check of the counts of a copy is Sema's.
NARROW_FUNCTIONS = ['clear', 'copy', 'copyArray', 'copyArrays', 'copyPart', 'grow', 'item', 'lastOr', 'maybe', 'middle',
                    'ofArray', 'orElse', 'put', 'store', 'storePart', 'sum', 'tail']
NARROW_TABLES = [[('air-semantics', [f'fixtures/narrow/{v}/wasm32-freestanding'], 'narrow', NARROW_FUNCTIONS)]
                 for v in VERSIONS]
# Of the last version: the check of the counts of a copy dropped, another count, length or value.
NARROW_MUTANTS = {
    'narrow-copy-length-unchecked': ('copy', 'let i4 ← pure (i2 == i3)', 'let i4 ← pure (i2 == i2)'),
    'narrow-copy-other-count': ('copyPart', 'i13.len i24.len)', 'i13.len p1.len)'),
    'narrow-clear-other-count': ('clear', '2 p0.ptr p0.len', '2 p0.ptr (1 : BitVec 32)'),
    'narrow-array-other-length': ('ofArray', '⟨p0, (6 : BitVec 32)⟩', '⟨p0, (5 : BitVec 32)⟩'),
    'narrow-slice-other-length': ('middle', '⟨i4, i11⟩', '⟨i4, i12⟩'),
    'narrow-other-stored-slice': ('maybe', 'Option (Zig.Slice32)) 4 p0 i4', 'Option (Zig.Slice32)) 4 p0 i2'),
}

# An index without its sign, the other direction, another item size, another item.
MUTANTS = {
    'width-index-unsigned': ('cAddDiff', '(·.elemSigned 2 p0)', '(·.elemOf 2 p0)'),
    'width-index-added': ('cSubDiff', '(·.elemSubSigned 4 p0)', '(·.elemSigned 4 p0)'),
    'width-other-size': ('azManyItem', '(·.elemOf 1 p0)', '(·.elemOf 2 p0)'),
    'width-other-item': ('cDeref', '(i10.elemOf 4 (2 : BitVec 32))', '(i10.elemOf 4 (3 : BitVec 32))'),
}
# A pointer to an item of an array whose index is checked: `fnptr.pick`.
BOUNDED = [test_lean.ROOT / f'tests/roadmap/extern-abi/air-fnptr/{v}/wasm32-wasi/fnptr.pick.json' for v in VERSIONS]
BOUNDED_MUTANTS = {'width-other-count': ('pick', '(Zig.checkIndex (8 : BitVec 32) ', '(Zig.checkIndex (9 : BitVec 32) ')}

test_lean.SELF = 'tests/roadmap/air-semantics/width_certificates.py'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), CHECKED, '32-bit pointers', MUTANTS)
        for version, table in zip(VERSIONS, NARROW_TABLES):
            here = Path(directory) / f'narrow-{version}'
            here.mkdir()
            test_lean.check_functions(Path(sys.argv[1]).resolve(), here, table, 'slices of a 32-bit target',
                                      NARROW_MUTANTS if version == VERSIONS[-1] else {})
        for source in BOUNDED:
            here = Path(directory) / source.parent.parent.name
            (here / 'air').mkdir(parents=True)
            shutil.copy(source, here / 'air')
            gen, cert, certified = test_lean.certify(Path(sys.argv[1]).resolve(), here / 'air', here, 'Bounded', 'fnptr.')
            assert certified == ['fnptr.pick'], (source, certified)
        test_lean.check_module(gen, cert, here)
        test_lean.reject_together(BOUNDED_MUTANTS, gen, cert, here)
    print('certificates at 32-bit pointers: passed')
