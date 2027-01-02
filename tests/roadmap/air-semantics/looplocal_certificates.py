#!/usr/bin/env python3
"""Certificates of loops beside read-only copies and stack blocks (`Certificate.LoopLocals`, `Air2Lean/SemLoop.lean`,
docs/air-semantics.md §Loops, V02).

    python3 -B tests/roadmap/air-semantics/looplocal_certificates.py BINARY

The functions of `FUNCTIONS` (looplocals/looplocals.zig) certify in every export. Lean checks the certificates of the
exports of `CHECKED`, and each mutant of the generated module of 0.17.1 must fail first at the theorem that it names.
`descend` has no certificate, with the reason. The runner is test_lean.py's.
"""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FIXTURE = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/looplocals'
FUNCTIONS = ['blockAfter', 'blockInside', 'blockNested', 'blockSwitch', 'blockTwice', 'bump', 'copyAlone', 'copyBefore',
             'copyInside', 'copyItems']
EXPORTS = ['0.14.1/x86_64-linux', '0.17.1/s390x-linux', '0.17.1/wasm32-freestanding', '0.17.1/x86_64-linux']
CHECKED = {'0.17.1/wasm32-freestanding': ['blockNested', 'bump', 'copyItems'], '0.17.1/x86_64-linux': FUNCTIONS}
# name -> (text of the generated module, its replacement, the theorem that fails first).
MUTANTS = {
    # A round that changes a field which the interpreter keeps.
    'loop-sets-copy': ('s with k := i50 }', 's with k := i50, local5 := i45 }', 'copyItems_loop31_kept'),
    'loop-sets-outer-block': ('s with k := i36 }', 's with k := i36, outer := i12 }', 'blockNested_loop19_kept'),
    # Another block: the outer one in the inner loop, and the inner one after it.
    'loop-stores-outer-block': ('let _i28 ← Zig.store (α := BitVec 32) 4 i26 i27',
                                'let _i28 ← Zig.store (α := BitVec 32) 4 i12 i27', 'blockNested_loop19_body'),
    'loop-reads-inner-block': ('let i42 ← Zig.load (BitVec 32) 4 i12', 'let i42 ← Zig.load (BitVec 32) 4 (← get).inner',
                               'blockNested_loop6_body'),
    # The wrong register before the second loop.
    'second-loop-other-start': ('let _i20 ← modify (fun s => { s with k := (0 : BitVec 32) })',
                                'let _i20 ← modify (fun s => { s with i := (0 : BitVec 32) })', 'blockTwice_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/looplocal_certificates.py'


def main():
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for export in EXPORTS:
            here = tmp / export.replace('/', '-')
            here.mkdir()
            gen, cert, certified = test_lean.certify(binary, FIXTURE / export, here, 'All', 'looplocals.')
            assert certified == [f'looplocals.{name}' for name in FUNCTIONS], (export, certified)
            assert '* `looplocals.descend`: ' in cert.read_text() and 'in a function with a completeness proof' in cert.read_text()
            if export in CHECKED:
                gen, cert = test_lean.certify_some(binary, FIXTURE / export, 'looplocals.', CHECKED[export], here, 'LoopLocals')
                test_lean.check_module(gen, cert, here)
                print(f'{export}: the certificates of {", ".join(CHECKED[export])} check')
        # The last export's, each on its own function.
        for name, (old, new, theorem) in MUTANTS.items():
            function = theorem.split('_')[0]
            part = tmp / name
            part.mkdir()
            names = [function] + ['bump'] * function.startswith('block')
            gen, cert = test_lean.certify_some(binary, FIXTURE / EXPORTS[-1], 'looplocals.', names, part, 'LoopLocals')
            test_lean.reject_generated_first(name, gen, cert, old, new, theorem, part)
    print('certificates of loops beside copies and stack blocks: passed')


if __name__ == '__main__':
    main()
