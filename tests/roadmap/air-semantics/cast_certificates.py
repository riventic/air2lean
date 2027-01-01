#!/usr/bin/env python3
"""Certificates of `@bitCast`s of arrays, vectors and `extern` structs, of casts of a slice to a stricter alignment
and of coercions of an error union into a larger error set (docs/air-semantics.md, V02).

    python3 -B tests/roadmap/air-semantics/cast_certificates.py BINARY

Up to Zig 0.16 such a `@bitCast` reads the value's bytes in memory (`Sem.reprCast`), from Zig 0.17 on its logical bits
(`Sem.packedBitCast`). The functions of a row of `CHECKED` certify in every export of it, little- and big-endian and
32-bit. Lean checks the certificates of its last export, and each mutant of that generated module must fail at its
function's step theorem. The runner is test_lean.py's.
"""
from pathlib import Path
import re
import shutil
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
    # `widen` returns its callee's error union with a larger error set.
    (('tuple-memory', [f'air/{v}/tuple_fields' for v in VERSIONS], 'tuple_fields', ['check', 'widen']), {
        'coercion-drops-error': (
            # It calls `check`, so its `_complete` theorem opens the generated definition too.
            'widen', 'let i2 ← pure (i1)', 'let i2 ← pure (match i1 with | .error _ => .ok 0 | v => v)',
            'step', 'complete')}),
]

# Casts without a rule, and the types of the reason: the dictionary of an error or an optional is another one in a cast.
REFUSED = {
    'highIsFirst': 'an integer to an array (an error)',
    'highNull': 'an integer to an array (an optional (an error))',
    'unionHigh': 'an array (an error union (an integer)) to an integer',
}

test_lean.SELF = 'tests/roadmap/air-semantics/cast_certificates.py'


def check_refused(binary, tmp):
    """The functions of `REFUSED` have no certificate, next to one that has."""
    air = test_lean.ROOT / 'tests/roadmap/big-endian/air/0.15.2'
    (tmp / 'air').mkdir()
    shutil.copy(air / 's390x-linux/big_endian.u32ToBytes.json', tmp / 'air')
    for file in ('error-table.air2lean', *(f'err_casts.{name}.json' for name in REFUSED)):
        shutil.copy(air / 'err_casts/s390x-linux' / file, tmp / 'air')
    _, cert, certified = test_lean.certify(binary, tmp / 'air', tmp, 'Refused', '')
    assert certified == ['big_endian.u32ToBytes'], certified
    for name, types in REFUSED.items():
        reason = rf'^\* `err_casts\.{name}`: .*a bitcast of {re.escape(types)}'
        assert re.search(reason, cert.read_text(), re.M), (name, types)
    print(f'casts of errors: {len(REFUSED)} functions refused')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        check_refused(Path(sys.argv[1]).resolve(), Path(directory))
    for row, mutants in CHECKED:
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), [row], 'casts', mutants)
    print('certificates of casts of arrays, vectors, slices and error unions: passed')
