#!/usr/bin/env python3
"""Certificates of calls through a function pointer (`Air2Lean/CertIndirect.lean`, V02).

    python3 -B tests/roadmap/air-semantics/indirect_certificates.py BINARY [--jobs N]

tests/roadmap/indirect-calls at every exported Zig version: the functions of `PARTS` have a certificate and
those of `EXCLUDED` are refused with their reason; at the last version the certificates check. Then each
mutant of the generated module (a call of another function, of a function at another address, at an address
that is no function) must fail the certificate, first at the function's step theorem. The runner is
test_lean.py's.
"""
import argparse
from pathlib import Path
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

# The functions of tests/roadmap/indirect-calls without a certificate, and why: a word of the reason.
EXCLUDED = {'applyOp': 'an operand outside the fragment'}  # a constant array of function pointers
# The certified ones in parts, each with every function that its calls can reach.
PARTS = [
    ['addPlain', 'addTwice', 'bump', 'bumpKind', 'getPlain', 'isOdd', 'oddPointer', 'testWith'],
    ['apply', 'applyOr', 'applyTwice', 'callCurrent', 'compose', 'composeAt', 'countdown', 'double', 'down', 'pick',
     'pickAndCall', 'pred', 'repeat', 'setCurrent', 'square', 'step'],
]
# name -> (text of the first part's generated module, its replacement, the theorem that fails first).
MUTANTS = {
    'fnptr-other-function': ('then Zig.callM (addTwice i5 p1)', 'then Zig.callM (addPlain i5 p1)', 'bump_step'),
    'fnptr-arm-dropped': ('else if i4 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (addPlain i5 p1) ', '', 'bump_step'),
    'fnptr-other-address': ('if p0 == (⟨some 5, 0⟩ : Zig.Ptr)', 'if p0 == (⟨some 2, 0⟩ : Zig.Ptr)', 'testWith_step'),
    'fnptr-inner-address': ('if p0 == (⟨some 5, 0⟩ : Zig.Ptr)', 'if p0 == (⟨some 5, 1⟩ : Zig.Ptr)', 'testWith_step'),
    'fnptr-no-function-called': ('Zig.callR (isOdd p1) else throw .illegal', 'Zig.callR (isOdd p1) else Zig.callR (isOdd p1)',
                                 'testWith_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/indirect_certificates.py'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        modules, here = test_lean.check_values(args.binary, Path(tmp), 'indirect_calls', PARTS, EXCLUDED)
        test_lean.together([(test_lean.reject_generated_first, name, *modules[0], *mutation, here)
                            for name, mutation in MUTANTS.items()])
    print('certificates of indirect calls: passed')


if __name__ == '__main__':
    main()
