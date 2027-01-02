#!/usr/bin/env python3
"""Certificates of vector operations with a constant operand, of `@reduce` of floats, of stores to a lane at a runtime
index and of flagged float operations (docs/air-semantics.md, V02).

    python3 -B tests/roadmap/air-semantics/vector_certificates.py BINARY

The functions of a row of `CHECKED` certify in every export of it, little- and big-endian and 32-bit. Lean checks the
certificates of its last export, and each mutant of that generated module must fail at its function's step theorem. The
runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = ['0.14.1', '0.15.2', '0.16.0', '0.17.1']
X86, BIG, ARM, NARROW = 'x86_64-linux', 's390x-linux', 'aarch64-linux', 'wasm32-freestanding'
OPS = ['addOdd', 'choose', 'greatest64', 'interleaved', 'least16', 'negate', 'product64', 'quotient', 'scaled', 'sum32']
STORES = ['clear', 'setBool', 'setFloat', 'setU9']
FAST = ['arith', 'compares', 'floored', 'lanes', 'modulus', 'remainder', 'rounded', 'unchecked']
FIXTURES = 'fixtures'
# A lane in its own cell, `@sizeOf` bytes after the one before: the self-hosted backend of Zig 0.15.2.
STRIDED = 'tests/roadmap/vector-layouts/air-strided-runtime/0.15.2'
STRIDED_MUTANTS = {
    'lane-store-cell-stride': ('i24At', 'Zig.storeCellAt (α := BitVec 24) 3 4 4', 'Zig.storeCellAt (α := BitVec 24) 3 8 4'),
    'lane-store-cell-alignment': ('f80At', 'Zig.storeCellAt (α := Zig.F80) 2 16 16', 'Zig.storeCellAt (α := Zig.F80) 2 16 8'),
}
# (fixture, exports, name prefix, functions) and name -> (function, text of the generated module, its replacement).
CHECKED = [
    (('air-semantics', [f'{FIXTURES}/laneops/{e}' for e in (
        f'0.14.1/{BIG}', f'0.17.1/{BIG}', f'0.17.1/{NARROW}', *(f'{v}/{X86}' for v in VERSIONS))], 'laneops', OPS), {
        'vector-select-swapped': ('choose', 'Zig.Vec.select p0 p1 (', 'Zig.Vec.select (Zig.Vec.map (!·) p0) p1 ('),
        'vector-constant-lane': ('addOdd', '#v[(1 : BitVec 16), (3 : BitVec 16), (5 : BitVec 16)]',
                                 '#v[(1 : BitVec 16), (5 : BitVec 16), (3 : BitVec 16)]'),
        'reduce-float-other': ('sum32', 'Zig.Vec.reduce Zig.Float.add p0', 'Zig.Vec.reduce Zig.Float.mul p0'),
        'reduce-float-reversed': ('product64', 'reduce Zig.Float.mul p0', 'reduce Zig.Float.mul ⟨p0.lanes.reverse⟩'),
        'reduce-float-max-min': ('greatest64', 'Zig.Float.maxChk p0', 'Zig.Float.minChk p0')}),
    (('air-semantics', [f'{FIXTURES}/lanes80/{v}/{t}' for v in ('0.14.1', '0.17.1') for t in (X86, ARM)], 'lanes80',
      ['product80', 'sum80']), {'reduce-f80-other': ('sum80', 'Zig.Float.add p0', 'Zig.Float.mul p0')}),
    (('air-semantics', [f'{FIXTURES}/lanestores/{e}' for e in (
        f'0.14.1/{X86}', f'0.14.1/{BIG}', f'0.15.2/{BIG}', f'0.15.2/{NARROW}', f'0.15.2/{X86}')], 'lanestores', STORES), {
        'lane-store-other-width': ('setU9', 'Zig.storeLaneAt (α := BitVec 9) 4 5 8 p0 p1 p2',
                                   'Zig.storeLaneAt (α := BitVec 8) 4 5 8 p0 p1 (p2.setWidth 8)'),
        'lane-store-other-lane': ('clear', 'p0 p1 (-(2 : BitVec 24))', 'p0 (p1 ^^^ 1) (-(2 : BitVec 24))'),
        'lane-store-other-stride': ('setFloat', '.elem 4 p1', '.elem 8 p1')}),
    (('fast-math', [f'air/ops/{v}' for v in VERSIONS], 'regions.ops', FAST), {
        'fast-operands-swapped': ('remainder', 'Zig.Float.fastRem i14 i15', 'Zig.Float.fastRem i15 i14'),
        'fast-not-observed': ('rounded', 'fastDivTrunc i14 i15)\n      let i16 ← Zig.callM (Zig.Float.fastObserve i8)',
                              'fastDivTrunc i14 i15)\n      let i16 ← pure default'),
        'fast-quotient-exact': ('unchecked', 'Zig.Float.fastDivExact i8 i9', 'Zig.Float.fastDivTrunc i8 i9'),
        'fast-lanes-other-reduce': ('lanes', 'Zig.Float.fastReduceAdd i22', 'Zig.Float.fastReduceMul i22')}),
]

test_lean.SELF = 'tests/roadmap/air-semantics/vector_certificates.py'


def check_strided(binary, tmp):
    gen, cert, certified = test_lean.certify(binary, test_lean.ROOT / STRIDED, tmp, 'Strided', 'strided_runtime.',
                                             '--allow-unqualified-build-mode')
    named = [name.removeprefix('strided_runtime.') for name in certified]
    assert [name for name in named if not name.startswith('word__')] == ['f80At', 'i24At', 'u9At'], certified
    test_lean.check_module(gen, cert, tmp)
    print(f'strided lanes: {len(certified)} certificates check')
    test_lean.reject_together(STRIDED_MUTANTS, gen, cert, tmp)


if __name__ == '__main__':
    for row, mutants in CHECKED:
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), [row], 'vectors', mutants)
    with tempfile.TemporaryDirectory() as directory:
        check_strided(Path(sys.argv[1]).resolve(), Path(directory))
    print('certificates of vector operations, lane stores and flagged floats: passed')
