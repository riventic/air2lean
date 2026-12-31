#!/usr/bin/env python3
"""Certificates of pointer arithmetic, item loads and bounds checks at 32-bit pointers (docs/air-semantics.md
§Pointer width, V02).

    python3 -B tests/roadmap/air-semantics/width_certificates.py BINARY

The functions of `CHECKED` certify in every export of their row, and Lean checks the certificate of the last one. Each
mutant of the generated module must fail it at the step theorem of the mutated function. The runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

VERSIONS = test_lean.VERSIONS
CHECKED = [
    ('pointer-width', [f'air/{v}/cptrs/wasm32-wasi' for v in VERSIONS], 'cptrs',
     ['azManyItem', 'cAddDiff', 'cDeref', 'cSubDiff']),
]
MUTANTS = {}

test_lean.SELF = 'tests/roadmap/air-semantics/width_certificates.py'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), CHECKED, '32-bit pointers', MUTANTS)
    print('certificates at 32-bit pointers: passed')
