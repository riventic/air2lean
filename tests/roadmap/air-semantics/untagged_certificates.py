#!/usr/bin/env python3
"""Certificates of values of `extern` and `packed` unions (V02, `Air2Lean/CertUntagged.lean`).

    python3 -B tests/roadmap/air-semantics/untagged_certificates.py BINARY [--jobs N]

Lean checks the certificate of each export of the fixture `untagged`: a 64-bit little-endian, a big-endian and a 32-bit
target. Every function has one but those in `EXCLUDED`, for the reason there. Each mutant of the generated module must
fail the certificate, first at the theorem it names. The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

UNTAGGED = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/untagged'
NATIVE, BIG, SMALL = 'x86_64-linux', 's390x-linux', 'wasm32-freestanding'
EXPORTS = [f'{version}/{target}' for version in ('0.14.1', '0.17.1') for target in (NATIVE, BIG, SMALL)]
# The functions without a certificate, and the reason.
EXCLUDED = {
    'setBits': 'a local that the translator and the semantics place differently',
    'viewed': 'a slice parameter whose items hold a pointer or have a type outside the fragment',
}
# The export whose generated module is changed in functions. name -> (function, text, its replacement): a changed
# constant, bytes after a field that are defined, a read of undefined bits, another alignment, comparison or bits.
MUTATED = f'0.17.1/{NATIVE}'
MUTANTS = {
    'untagged-init-other-value': ('makeParts', '{ lo := p0, hi := p1 : Parts }', '{ lo := p1, hi := p0 : Parts }'),
    'untagged-init-defined-rest': ('makeSmall', 'Zig.Raw.init 8 (p0 : BitVec 8)', 'Zig.Raw.init 8 (p0.setWidth 64 : BitVec 64)'),
    'untagged-constant-other-field': ('constWord', 'lo := (5 : BitVec 16)', 'lo := (4 : BitVec 16)'),
    'untagged-constant-other-bits': ('constBits', '(1069547520 : BitVec 32)', '(1069547521 : BitVec 32)'),
    'untagged-compare-inverted': ('differ', '(do pure (!(← Zig.Packed.eq? p0 i2)))', 'Zig.Packed.eq? p0 i2'),
    'untagged-compare-other': ('equal', 'Zig.Packed.eq? p0 p1', 'Zig.Packed.eq? p0 p0'),
    'untagged-cast-undefined-read': ('intOfBits', 'Zig.Packed.toBits? p0\n    pure (.ret i1)) : Zig.M intOfBitsLocals',
                                     'pure (Zig.Packed.toBits p0)\n    pure (.ret i1)) : Zig.M intOfBitsLocals'),
    'untagged-cast-other-bits': ('bitsOfInt', 'Zig.PackedU.init 4 (p0 : BitVec 32)', 'Zig.PackedU.init 4 (~~~p0 : BitVec 32)'),
    'untagged-load-other-alignment': ('loadWord', 'Zig.load (Word) 4 p0', 'Zig.load (Word) 2 p0'),
    'untagged-store-other-alignment': ('storeOdd', 'Zig.store (α := Odd) 4 p0 p1', 'Zig.store (α := Odd) 2 p0 p1'),
    'untagged-place-other-bit': ('boxLoad', 'Zig.loadBits (Bits) 8 8 32 i1', 'Zig.loadBits (Bits) 8 8 31 i1'),
}
# Changes of the generated types, in a module of a few functions. export -> (the functions, name -> (text, its
# replacement, the theorem that fails first)): a field's byte order, the padding bits in memory, the undefined bits.
TYPE_MUTANTS = {
    f'0.17.1/{BIG}': (['oddSigned', 'storeOdd', 'wordInt'], {
        'untagged-field-other-order': ('Zig.intEncExt .big true 24; Zig.PackedU.getOf .big 32 (BitVec 24) u.bytes)',
                                       'Zig.intEncExt .big true 24; Zig.PackedU.getOf .little 32 (BitVec 24) u.bytes)',
                                       'air_oddSigned_rawField0_1'),
        'untagged-field-other-bytes': ('Zig.Raw.get (BitVec 32) u.bytes', 'Zig.Raw.get (BitVec 32) u.bytes.reverse',
                                       'air_wordInt_rawField0_0'),
        'untagged-padding-kept': ('encode v := Zig.Packed.encodeExt .big v', 'encode v := v.bytes.toArray',
                                  'air_storeOdd_stored1'),
        'untagged-undefined-determined': ('mask u := Zig.PackedU.maskOf 24 (Zig.PackedU.leBytes .big 32 u.bytes.toArray)',
                                          'mask _ := BitVec.allOnes 24', 'air_oddSigned_packed0'),
    }),
}

test_lean.SELF = 'tests/roadmap/air-semantics/untagged_certificates.py'


def check_export(binary, export, tmp):
    air = UNTAGGED / export
    names = {path.stem.removeprefix('untagged.') for path in air.glob('untagged.*.json')}
    excluded = {name: why for name, why in EXCLUDED.items() if name in names}
    gen, cert, certified = test_lean.certify(binary, air, tmp, 'Untagged', 'untagged.')
    text = cert.read_text()
    assert {name.removeprefix('untagged.') for name in certified} == names - excluded.keys(), (export, certified)
    for name, why in excluded.items():
        assert re.search(rf'^\* `untagged\.{name}`: .*{re.escape(why)}', text, re.M), (export, name)
    test_lean.check_module(gen, cert, tmp)
    print(f'untagged unions {export}: {len(certified)} certificates check, {len(excluded)} functions have none')
    if export == MUTATED:
        test_lean.reject_together(MUTANTS, gen, cert, tmp)


def check_types(binary, export, functions, mutants, tmp):
    module = test_lean.certify_some(binary, UNTAGGED / export, 'untagged.', functions, tmp, 'UntaggedTypes')
    test_lean.together([(test_lean.reject_generated_first, name, *module, *mutation, tmp)
                        for name, mutation in mutants.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        def fresh():
            return Path(tempfile.mkdtemp(dir=tmp))
        test_lean.together([(check_export, args.binary, export, fresh()) for export in EXPORTS] +
                           [(check_types, args.binary, export, *row, fresh()) for export, row in TYPE_MUTANTS.items()])
    print('certificates of untagged unions: passed')


if __name__ == '__main__':
    main()
