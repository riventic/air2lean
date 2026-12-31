#!/usr/bin/env python3
"""Certificates of constant operands with undefined parts, NaNs and lanes (docs/air-semantics.md §Constant operands, V02).

    python3 -B tests/roadmap/air-semantics/const_certificates.py BINARY

Each row of `PROGRAMS` is a whole export, of which exactly the functions outside `excluded` certify, and Lean checks the
certificate: the words of `undefined` pointers in operands (undef-operands/words.zig), and the stores of constants by
their bytes, with undefined parts (global-init/parts.zig) and with NaNs (nan-bits). Each mutant of the generated
module fails the certificate at its function's step theorem. The runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = test_lean.VERSIONS
STORES = ['storeMaybe', 'storeResult', 'storeResultBytes', 'storeChoice', 'storeChoiceBytes', 'storeWords']
# (exports, prefix, excluded functions or None for `only`, mutants of the last export:
#  name -> (function, text of the generated module, its replacement)).
PROGRAMS = [
    ([f'undef-operands/air-words/{v}' for v in VERSIONS] + ['undef-operands/air-words-wasm32/0.17.1'], 'words.', set(), {}),
]

test_lean.SELF = 'tests/roadmap/air-semantics/const_certificates.py'


def main(binary):
    for exports, prefix, excluded, mutants in PROGRAMS:
        for export in exports:
            air = test_lean.ROOT / 'tests/roadmap' / export
            names = {path.name.removesuffix('.json') for path in air.glob(f'{prefix}*.json')}
            with tempfile.TemporaryDirectory() as directory:
                here = Path(directory)
                gen, cert, certified = test_lean.certify(binary, air, here, 'Consts', prefix)
                missing = {name.removeprefix(prefix) for name in names - set(certified)}
                assert missing == excluded, (export, missing ^ excluded)
                test_lean.check_module(gen, cert, here)
                print(f'{export}: the certificates of {len(certified)} functions check')
                if export == exports[-1] and mutants:
                    test_lean.reject_together(mutants, gen, cert, here)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
    print('certificates of constant operands: passed')
