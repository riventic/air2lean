#!/usr/bin/env python3
"""Certificates of pointer arithmetic, item loads, bounds checks, slices and `@memcpy` at 32-bit pointers
(docs/air-semantics.md §Pointer width, V02).

    python3 -B tests/roadmap/air-semantics/width_certificates.py BINARY

The functions of `CHECKED` certify in every export of their row, and those of `BOUNDED` in every version; Lean checks
the certificate of the last one, and of every version those of narrow/narrow.zig (`NARROW`). Each mutant of the generated module must fail it at the step theorem of the mutated
function. The runner is test_lean.py's.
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
     ['colorName', 'faultName', 'levelName', 'nameByte']),
]
# Slices as parameters, results and in memory, their parts, `@memset` and `@memcpy` of them, and a function that gets
# the items: per version, as the check of the counts of a copy is Sema's.
NARROW_FUNCTIONS = ['clear', 'copy', 'copyArray', 'copyArrays', 'copyPart', 'grow', 'item', 'lastOr', 'maybe', 'middle',
                    'ofArray', 'orElse', 'put', 'store', 'sum', 'tail']
NARROW = {v: [('air-semantics', [f'fixtures/narrow/{v}/wasm32-freestanding'], 'narrow', NARROW_FUNCTIONS)] for v in VERSIONS}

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
        for source in BOUNDED:
            here = Path(directory) / source.parent.parent.name
            (here / 'air').mkdir(parents=True)
            shutil.copy(source, here / 'air')
            gen, cert, certified = test_lean.certify(Path(sys.argv[1]).resolve(), here / 'air', here, 'Bounded', 'fnptr.')
            assert certified == ['fnptr.pick'], (source, certified)
        test_lean.check_module(gen, cert, here)
        test_lean.reject_together(BOUNDED_MUTANTS, gen, cert, here)
    print('certificates at 32-bit pointers: passed')
