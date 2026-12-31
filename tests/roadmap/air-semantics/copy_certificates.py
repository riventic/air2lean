#!/usr/bin/env python3
"""Certificates of functions that read a slice through a copy (`Sem.copyAlloc`, docs/air-semantics.md §Locals, V02).

    python3 -B tests/roadmap/air-semantics/copy_certificates.py BINARY

`std.heap.FixedBufferAllocator.sliceContainsSlice` reads the lengths and the item pointers of its two slices through
copies: a value in the semantics and a field of `Locals` in the generated code. Lean checks its certificate for the
exports of `CHECKED`, and each mutant of the generated module must fail it at the function's step theorem. The runner
is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FUNCTION = 'sliceContainsSlice'
# The export -> name -> (function, text of the generated module, its replacement).
CHECKED = {
    '0.16.0/heap_word_run/x86_64-linux': {
        'copied-slice-other-length': (FUNCTION, 'local2 := p0 }', 'local2 := ⟨p0.ptr, 0⟩ }')},
    '0.17.1/heap_word_run/s390x-linux': {
        'copied-slice-other-slice': (FUNCTION, 'local5 := p1 }', 'local5 := p0 }')},
}

test_lean.SELF = 'tests/roadmap/air-semantics/copy_certificates.py'


if __name__ == '__main__':
    for export, mutants in CHECKED.items():
        row = ('big-endian', [f'air/{export}'], 'heap.FixedBufferAllocator', [FUNCTION])
        with tempfile.TemporaryDirectory() as directory:
            test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), [row], 'a copied slice', mutants)
    print('certificates of copied slices: passed')
