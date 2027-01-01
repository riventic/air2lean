#!/usr/bin/env python3
"""Certificates of locals that are values (`Sem.regAlloc`, docs/air-semantics.md §Locals, V02): a written local that is
read through a const pointer, a `packed` struct that is set and read by field, and a slice whose length is read in place.

    python3 -B tests/roadmap/air-semantics/local_certificates.py BINARY

Of each export of locals/locals.zig, the functions of `VALUES` certify, and no other local is placed differently by the
translator and the semantics than `REFUSED` says. Lean checks the certificates of `ELABORATED`, and each mutant of the
last one's generated module must fail at its function's step theorem. The runner is test_lean.py's.
"""
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FIXTURES = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/locals'
VALUES = ['constField', 'constOptional', 'constPart', 'constThenWrite', 'constWhole', 'lenChosen', 'lenConst', 'packedConst',
          'packedGet', 'packedKind', 'packedNested', 'packedOdd', 'packedSet']
# The functions without a certificate, and a word of the reason.
REFUSED = {name: 'a local that the translator and the semantics place differently' for name in ('constWritten', 'itemsTaken', 'lenWritten')}
# A big-endian target of Zig 0.17 accesses the three bytes of `Odd` as four: a block on both sides.
ELABORATED = ['0.14.1/wasm32-freestanding', '0.17.1/s390x-linux', '0.17.1/x86_64-linux']
# name -> (function, text of the generated module, its replacement).
MUTANTS = {
    'local-const-other-field': ('constPart', 'let i18 ← pure ((((← get).v).half).lo)\n    let i19 ← pure (Zig.addWrap i16 i18)',
                                'let i18 ← pure ((((← get).v).half).hi)\n    let i19 ← pure (Zig.addWrap i16 i18)'),
    'local-const-old-value': ('constThenWrite', 'let i8 ← pure (i5 ^^^ i7)', 'let i8 ← pure (i5 ^^^ i5)'),
    'local-packed-set-dropped': ('packedGet', 'delta := p1 } })\n    match', 'delta := (p0).delta } })\n    match'),
    'local-packed-nested-dropped': ('packedNested', '{ (s.b).head with count := p1 }', '(s.b).head'),
    'local-len-first-slice': ('lenConst', 'let i12 ← pure (((← get).s).len)', 'let i12 ← pure ((p0).len)'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/local_certificates.py'


if __name__ == '__main__':
    binary = Path(sys.argv[1]).resolve()
    for air in sorted(FIXTURES.glob('*/*')):
        export = f'{air.parent.name}/{air.name}'
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            gen, cert, certified = test_lean.certify(binary, air, tmp, 'Locals', 'locals.')
            text = cert.read_text()
            missing = {f'locals.{name}' for name in VALUES} - set(certified)
            assert not missing, (export, missing, text[:text.index('-/')])
            for name, reason in REFUSED.items():
                assert re.search(rf'^\* `locals\.{name}`: .*{reason}', text, re.M), (export, name, reason)
            if export in ELABORATED:
                test_lean.check_module(gen, cert, tmp)
                if export == ELABORATED[-1]:
                    for name, mutant in MUTANTS.items():
                        test_lean.reject_generated_first(name, gen, cert, *mutant[1:], f'{mutant[0]}_step', tmp)
            print(f'locals {export}: {len(certified)} certificates' + (' check' if export in ELABORATED else ''), flush=True)
    print('certificates of locals that are values: passed')
