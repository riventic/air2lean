#!/usr/bin/env python3
"""Certificates of `@bitCast`s of arrays, vectors and `extern` structs, and of casts of a slice to a stricter alignment
(docs/air-semantics.md, V02).

    python3 -B tests/roadmap/air-semantics/cast_certificates.py BINARY

Up to Zig 0.16 such a `@bitCast` reads the value's bytes in memory (`Sem.reprCast`), from Zig 0.17 on its logical bits
(`Sem.packedBitCast`). The functions of a row of `CHECKED` certify in every export of it, little- and big-endian and
32-bit. Lean checks the certificates of its last export, and each mutant of that generated module must fail at its
function's step theorem. The runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

MEMORY = ['0.14.1', '0.15.2', '0.16.0']  # `@bitCast` through the bytes in memory
VERSIONS = [*MEMORY, '0.17.1']
TARGETS = ['x86_64-linux', 's390x-linux', 'wasm32-freestanding']
AGGREGATES = ['bytesToPadded', 'bytesToU32', 'paddedToBytes', 'pairToU64', 'u24x2ToU56', 'u32ToBytes', 'u56ToU24x2',
              'u64ToPair']
WORDS = ['bytesToU32', 'f32ToBytes', 'u32ToBytes', 'u64ToHalves']
# (fixture, exports, name prefix, functions) and name -> (function, text of the generated module, its replacement).
CHECKED = [
    (('aggregate-casts', [f'air/{v}' for v in MEMORY], 'aggregate_casts', AGGREGATES), {
        'repr-cast-swapped-items': (
            'bytesToU32', 'Zig.reprCast (BitVec 32) (p0 : Vector (BitVec 8) 4)',
            'Zig.reprCast (BitVec 32) (p0.reverse : Vector (BitVec 8) 4)'),
        'repr-cast-padding-defined': (
            'paddedToBytes', 'Zig.reprCast (Vector (BitVec 8) 8) (p0 : Padded)',
            'Zig.reprCast (Vector (BitVec 8) 8) (((p0.b ++ (0 : BitVec 24)) ++ p0.a) : BitVec 64)')}),
    (('big-endian', [f'air/{v}/{t}' for v in MEMORY for t in ('mips64-linux', 's390x-linux')], 'big_endian', WORDS), {
        'repr-cast-little-endian': (
            'u32ToBytes', 'Zig.reprCast (Vector (BitVec 8) 4) (p0 : BitVec 32)',
            'pure (Zig.BitCast.toLanes (n := 4) (w := 8) p0)')}),
    (('big-endian', [f'air/0.17.1/{t}' for t in ('mips64-linux', 's390x-linux')], 'big_endian', WORDS), {
        'logical-cast-reversed': ('bytesToU32', 'Zig.BitCast.ofLanes (p0)', 'Zig.BitCast.ofLanes (p0.reverse)'),
        'logical-cast-nan-bits': (
            'f32ToBytes', '(Zig.Float.toBits? (p0) : Zig.Result (BitVec 32))',
            '(pure (0 : BitVec 32) : Zig.Result (BitVec 32))')}),
    *((('air-semantics', [f'fixtures/casts/{v}/{t}' for v in versions for t in TARGETS], 'casts', ['toBytes']), {})
      for versions in (MEMORY, ['0.17.1'])),
    (('illegal-behavior', [f'align-air/{v}' for v in VERSIONS], 'aligncast', ['sliceAlign']), {
        'slice-align-unchecked': ('sliceAlign', 'Zig.checkAlign 8', 'Zig.checkAlign 1')}),
]

test_lean.SELF = 'tests/roadmap/air-semantics/cast_certificates.py'


if __name__ == '__main__':
    for row, mutants in CHECKED:
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), [row], 'casts', mutants)
    print('certificates of casts of arrays, vectors and slices: passed')
