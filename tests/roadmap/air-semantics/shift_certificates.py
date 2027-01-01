#!/usr/bin/env python3
"""Certificates of shifts whose count needs a check, and of the tag of a union without one (`Air2Lean/SemShift.lean`, V02).

    python3 -B tests/roadmap/air-semantics/shift_certificates.py BINARY [--jobs N]

fixtures/shift_counts (shift_counts/shift_counts.zig): at every exported Zig version and target each function but
`EXCLUDED` (and `NO_SLICE`, at wasm32) has a certificate, and Lean checks them all. Each mutant of the generated module of `MUTATED` must fail the
certificate at the theorem it names, and nowhere else. The runner is test_lean.py's.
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

SHIFTS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/shift_counts'
EXPORTS = 12  # 4 Zig versions, 3 targets
# The function without a certificate, and the reason.
EXCLUDED = {'right': 'a shift before the check of its count, illegal in the semantics and a panic in the generated code'}
# No function with a slice parameter has a certificate at a 32-bit target.
NO_SLICE = {'leftItems': 'a parameter that is not an integer'}
# name -> (function, text of the generated module of the export `MUTATED`, its replacement).
MUTATED = '0.17.1/x86_64-linux'
MUTANTS = {
    # The check is on the other path, or of the other count.
    'shift-unchecked-path': ('mixed', 'Zig.shlChk p0 p1\n        pure (.ret i5)', 'pure (Zig.shl p0 p1)\n        pure (.ret i5)'),
    'shift-unchecked-count': ('otherCount', 'Zig.shlChk i9 p2', 'pure (Zig.shl i9 p2)'),
    # The check admits the width itself.
    'shift-check-other-width': ('leftSigned', 'Zig.lt false p1 (40 : BitVec 6)', 'Zig.lt false p1 (41 : BitVec 6)'),
    'shift-other-way': ('leftTwice', 'Zig.shl p0 p2', 'Zig.shr false p0 p2'),
    'shift-other-sign': ('rightUnsafe', 'Zig.shrChk true p0 p1', 'Zig.shrChk false p0 p1'),
    # A tag is written where the union has none.
    'untagged-union-tag-stored': ('setExtern', 'Zig.store (α := BitVec 16) 4 i2 p1',
                                  '(do Zig.store (α := BitVec 16) 4 i2 p1; Zig.store (α := BitVec 8) 1 i2 0)'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/shift_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'shift counts {export}: the certificates check')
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
        for air in sorted(p for p in SHIFTS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'ShiftCounts', 'shift_counts.')
            names = {p.stem.removeprefix('shift_counts.') for p in air.glob('*.json')}
            text = cert.read_text()
            excluded = EXCLUDED | (NO_SLICE if 'wasm32' in export else {})
            assert {n.removeprefix('shift_counts.') for n in certified} == names - excluded.keys(), (export, certified)
            for name, reason in excluded.items():
                assert re.search(rf'^\* `shift_counts\.{name}`: .*{re.escape(reason)}', text, re.M), (export, name)
            checks.append((check, gen, cert, here, export))
        assert len(checks) == EXPORTS, 'an export is gone'
        test_lean.together(checks)
    print('certificates of shift counts and of the tag of a union without one: passed')


if __name__ == '__main__':
    main()
