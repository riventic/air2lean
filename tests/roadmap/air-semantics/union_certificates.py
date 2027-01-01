#!/usr/bin/env python3
"""Certificates of tagged unions from a call, a payload or a slice (`Air2Lean/SemDefined.lean`, V02).

    python3 -B tests/roadmap/air-semantics/union_certificates.py BINARY [--jobs N]

fixtures/union_results (union_results/union_results.zig): at every exported Zig version and target each function but
those of `EXCLUDED` (and of `SLICES`, at wasm32) has a certificate, and Lean checks them all. Each mutant of the
generated module of `MUTATED` must fail the certificate at the theorems it names, and nowhere else. The runner is
test_lean.py's.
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

UNIONS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/union_results'
EXPORTS = 12  # 4 Zig versions, 3 targets
# The functions without a certificate, and the reason.
FOR_UNION = 'calls `union_results.%s` for a tagged union, which %s'
EXCLUDED = {
    'placed': 'a local that the translator and the semantics place differently',
    'turned': 'a tagged union in the state of a loop, or in its result',
    'useFound': FOR_UNION % ('found', 'has a loop'),
    'useSized': FOR_UNION % ('sized', 'has a slice parameter'),
    'useDown': FOR_UNION % ('down', 'calls itself for one'),
    'down': FOR_UNION % ('down', 'calls itself for one'),
}
# No function with a slice parameter has a certificate at a 32-bit target.
SLICES = ('from', 'itemOf', 'search', 'sized', 'summed', 'total', 'twice', 'useSized')
NO_SLICE = 'a parameter that is not an integer'
# name -> (function or theorems, text of the generated module of the export `MUTATED`, its replacement).
MUTATED = '0.17.1/x86_64-linux'
MUTANTS = {
    # The result is no defined value, so a caller may not use that it is one.
    'union-result-undefined': (('stored_defined', 'stored_step'), 'pure (Side.right p1)', 'pure (Side.undef_right p1 [])'),
    'union-results-swapped': ('again', 'pick i2 i3 i4', 'pick i3 i2 i4'),
    'union-result-other-field': (('useMaybe_step', 'useMaybe_complete'), '(Side.get_right v1)', '(Side.get_left v1)'),
    'union-payload-other-error': (('useTried_step', 'useTried_complete'), '(.error i3)', '(.error "Other")'),
    'union-item-other-place': ('itemAt', '(p0.elem 8 p1)', '(p0.elem 4 p1)'),
    'union-result-concurrent': ('useShared', 'callRC (Side.get_left i1)', 'callRC (Side.get_right i1)'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/union_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'results with a tagged union {export}: the certificates check')
    if export == MUTATED:
        test_lean.reject_together(MUTANTS, gen, cert, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for air in sorted(p for p in UNIONS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'UnionResults', 'union_results.')
            names = {p.stem.removeprefix('union_results.') for p in air.glob('*.json')}
            text = cert.read_text()
            excluded = EXCLUDED | (dict.fromkeys(SLICES, NO_SLICE) if 'wasm32' in export else {})
            assert {n.removeprefix('union_results.') for n in certified} == names - excluded.keys(), (export, certified)
            for name, reason in excluded.items():
                assert re.search(rf'^\* `union_results\.{name}`: .*{re.escape(reason)}', text, re.M), (export, name)
            checks.append((check, gen, cert, here, export))
        assert len(checks) == EXPORTS, 'an export is gone'
        test_lean.together(checks)
    print('certificates of functions that take a tagged union from a call, a payload or a slice: passed')


if __name__ == '__main__':
    main()
