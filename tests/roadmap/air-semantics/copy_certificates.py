#!/usr/bin/env python3
"""Certificates of functions that read a slice through a copy (`Sem.copyAlloc`, docs/air-semantics.md §Locals, V02).

    python3 -B tests/roadmap/air-semantics/copy_certificates.py BINARY

`std.mem.absorbSentinel` reads the length and the item pointer of its slice through `&s`: the copy is a value in the
semantics and a field of `Locals` in the generated code. Lean checks its certificate for both forms of its AIR, and
each mutant of the generated module must fail it at the function's step theorem. The runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FUNCTIONS = [
    ('byte-sentinel', ['air/0.16.0'], 'mem', ['absorbSentinel__anon_632']),
    ('byte-sentinel', ['air/0.17.1'], 'mem', ['absorbSentinel__func_3']),
]
# name -> (function, text of the generated module, its replacement).
MUTANTS = {
    'copied-slice-other-length': ('absorbSentinel__func_3', 'local1 := p0 }', 'local1 := ⟨p0.ptr, 0⟩ }'),
    'copied-slice-other-items': ('absorbSentinel__anon_632', '((← get).local1).ptr', '(((← get).local1).ptr.add 1)'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/copy_certificates.py'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        test_lean.check_functions(Path(sys.argv[1]).resolve(), Path(directory), FUNCTIONS, 'a copied slice', MUTANTS)
    print('certificates of copied slices: passed')
