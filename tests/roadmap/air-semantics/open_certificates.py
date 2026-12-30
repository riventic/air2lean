#!/usr/bin/env python3
"""Certificates of calls of open function types with every kind of value (`Air2Lean/CertOpen.lean`, V02).

    python3 -B tests/roadmap/air-semantics/open_certificates.py BINARY [--jobs N]

fixtures/opencalls, a vtable whose functions the environment answers (opencalls/opencalls.zig): at every exported Zig
version and target, each function but those of `EXCLUDED` has a certificate, for every environment. Lean checks those
of `CHECKED`: 64-bit little and big-endian, and 32-bit little-endian (the translator has no 32-bit big-endian target). Each mutant of a generated module must fail the certificate at
the step theorem of its function, and nowhere else. The runner is test_lean.py's.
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

HERE = test_lean.ROOT / 'tests/roadmap/air-semantics'
OPENCALLS = HERE / 'fixtures/opencalls'
REGISTRY = HERE / 'opencalls/registry.json'
# The functions without a certificate, and why: a word of the reason.
EXCLUDED = {}
CHECKED = ['0.17.1/x86_64-linux', '0.17.1/s390x-linux', '0.17.1/wasm32-freestanding', '0.14.1/x86_64-linux']
# name -> (function, text of the generated module, its replacement), of the export in the dictionary's name.
MUTANTS = {'0.17.1/x86_64-linux': {}}

test_lean.SELF = 'tests/roadmap/air-semantics/open_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'open calls {export}: the certificates check')
    if export in MUTANTS:
        test_lean.reject_together(MUTANTS[export], gen, cert, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for air in sorted(p for p in OPENCALLS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            names = {p.stem for p in air.glob('*.json')}
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'OpenCalls', 'opencalls.',
                                                     '--model-registry', str(REGISTRY))
            text = cert.read_text()
            assert 'variable [OpenCalls.Ext]' in text, export
            assert set(certified) == names - set(EXCLUDED), (export, certified)
            for name in names & set(EXCLUDED):
                assert re.search(rf'^\* `{re.escape(name)}`: .*{EXCLUDED[name]}', text, re.M), (export, name)
            print(f'open calls {export}: {len(certified)} functions have a certificate')
            if export in CHECKED:
                checks.append((check, gen, cert, here, export))
        assert len(checks) == len(CHECKED), 'an export of CHECKED is gone'
        test_lean.together(checks)
    print('certificates of calls of open function types: passed')


if __name__ == '__main__':
    main()
