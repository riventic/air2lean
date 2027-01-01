#!/usr/bin/env python3
"""Certificates of constant operands with undefined parts and NaNs (docs/air-semantics.md §Constant operands, V02).

    python3 -B tests/roadmap/air-semantics/const_certificates.py BINARY

Each row of `PROGRAMS` has the words of `undefined` pointers in operands (undef-operands/words.zig), the constants
carried as bytes (there and in undef-values/values.zig), or the stores of constants by their bytes, with undefined
parts (global-init/parts.zig) and with NaNs (nan-bits, big-endian/f80.zig). In every export of a
row its functions certify, and those of `excluded` do not. Lean checks the certificate of the row's last export, and
each mutant of that export's generated module fails it at the step theorem of its function. The runner is test_lean.py's.
"""
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = test_lean.VERSIONS
WORD = '(← Zig.callM Zig.undefPtr)'
# (exports, prefix, certified functions, functions without a certificate, mutants: name -> (function, text of the
# generated module, its replacement)). `argUnread` passes an `undefined` struct (`Zig.undefArg`), and `argIndirect`
# calls through a pointer (it needs `ops`' targets `both` and `swapped`).
PROGRAMS = [
    (['undef-operands/air-words-wasm32/0.17.1', *(f'undef-operands/air-words/{v}' for v in VERSIONS)], 'words.',
     ['after', 'argAfter', 'argBefore', 'argCarried', 'argMade', 'argUnion', 'args', 'argsSwapped', 'before',
      'blockStruct', 'blockValue', 'both', 'held', 'number', 'result', 'resultStruct', 'swapped', 'unread'],
     ['argIndirect', 'argUnread'], {
         'made-const-defined-part': ('argCarried', '8 (Array.replicate 4 .undef)', '8 (Array.replicate 4 (.int 0))'),
         'made-const-other-value': ('argCarried', 'n := (7 : BitVec 32)', 'n := (6 : BitVec 32)'),
         'undef-pointer-no-word': ('argUnion', f'(held (Choice.p {WORD}))', '(held (Choice.p Zig.Ptr.null))'),
         'undef-pointers-swapped': (
             'argMade', f'pure {{ a := {WORD}, n := p0, b := {WORD} : Three }}',
             'do let b ← Zig.callM Zig.undefPtr; let a ← Zig.callM Zig.undefPtr; pure { a := a, n := p0, b := b : Three }'),
     }),
    # Constants that a function returns as bytes, and callers that read them.
    ([f'undef-values/air/{v}' for v in VERSIONS], 'values.',
     ['badScalar', 'badWhole', 'okResult', 'optional', 'result', 'scalar', 'whole'], [], {
         'made-const-short-undef': ('whole', '(Array.replicate 16 .undef)', '(Array.replicate 15 .undef)'),
         'made-const-other-error': ('result', '(.error "Big" :', '(.error "Small" :'),
     }),
    # At Zig 0.14.1 the pointers of these stores are outside the fragment.
    ([*(f'global-init/air-parts/{v}/x86_64-linux' for v in VERSIONS[1:]), 'global-init/air-parts/0.17.1/wasm32-freestanding',
      'global-init/air-parts/0.17.1/s390x-linux'], 'parts.',
     ['choiceA', 'choiceBytes', 'maybeA', 'resultB', 'storeChoice', 'storeChoiceBytes', 'storeMaybe', 'storeResult',
      'storeResultBytes', 'storeWords', 'uStoreMaybe', 'wordsLane'], [], {
         'const-store-defined-part': (
             'storeMaybe', '(30 : BitVec 32), b := (0#8) } : Pair)) : Option (Pair))) 4 (Array.replicate 1 .undef)',
             '(30 : BitVec 32), b := (0#8) } : Pair)) : Option (Pair))) 4 (Array.replicate 1 (.int 0))'),
         'const-store-short-undef': (
             'uStoreMaybe', '(1 : BitVec 8) } : Pair)) : Option (Pair))) 0 (Array.replicate 4 .undef)',
             '(1 : BitVec 8) } : Pair)) : Option (Pair))) 0 (Array.replicate 3 .undef)'),
         'const-store-other-value': ('storeResult', 'b := (31 : BitVec 8)', 'b := (30 : BitVec 8)'),
         'const-store-other-lane': (
             'storeWords', '#v[(0#16), (0#16), (34 : BitVec 16), (0#16)]', '#v[(0#16), (34 : BitVec 16), (0#16), (0#16)]'),
     }),
    ([f'nan-bits/air/{v}/nan_bits' for v in VERSIONS], 'nan_bits.', ['constStore'], [], {
        'const-store-canonical-nan': ('constStore', '(2141192194 : BitVec 32)', '(2143289344 : BitVec 32)'),
    }),
    ([f'big-endian/air/{v}/f80/s390x-linux' for v in VERSIONS], 'f80.', ['nanMemset', 'nanStore'], [], {
        'const-memset-canonical-nan': (
            'nanMemset', '(some (604458298121296160031235 : BitVec 80))', '(some (604458298121296159965184 : BitVec 80))'),
    }),
]

test_lean.SELF = 'tests/roadmap/air-semantics/const_certificates.py'


def main(binary):
    for exports, prefix, functions, excluded, mutants in PROGRAMS:
        for export in exports:
            with tempfile.TemporaryDirectory() as directory:
                here = Path(directory)
                (here / 'air').mkdir()
                for name in functions + excluded:
                    shutil.copy(test_lean.ROOT / 'tests/roadmap' / export / f'{prefix}{name}.json', here / 'air')
                gen, cert, certified = test_lean.certify(binary, here / 'air', here, 'Consts', prefix)
                assert certified == [prefix + name for name in sorted(functions)], (export, certified)
                if export == exports[-1]:
                    test_lean.check_module(gen, cert, here)
                    print(f'{export}: the certificates of {len(certified)} functions check')
                    test_lean.reject_together(mutants, gen, cert, here)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
    print('certificates of constant operands: passed')
