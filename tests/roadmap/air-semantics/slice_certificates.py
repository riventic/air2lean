#!/usr/bin/env python3
"""Certificates of functions of slices whose items have a dictionary of their own, and of their callers
(`Air2Lean/SemReadErrs.lean`, V02).

    python3 -B tests/roadmap/air-semantics/slice_certificates.py BINARY [--jobs N]

fixtures/slice_items (slice_items/slice_items.zig): at every exported Zig version and target each function but
`excluded` has a certificate, and Lean checks them all. Each mutant of the generated module of `MUTATED` must fail the
certificate at the theorem it names, and nowhere else. `ALONE` are functions of other fixtures whose certificate must
check without another function's, whose imports would hide a missing one. The runner is test_lean.py's.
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

ITEMS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/slice_items'
# 4 Zig versions, 3 targets, without wasm32 at 0.14.1: there the compiler aligns an integer above 64 bits to 8, which the
# translator rejects.
EXPORTS = 11
# The function without a certificate, and the reason.
LANES = 'an item, through its pointer, of a vector whose lanes have no byte of their own'
# The AIR of the versions before 0.16 loads the whole item, whose lane has a certificate at the 64-bit targets.
LOADED = {'0.15.2/wasm32-freestanding': 'an item of a value that is no array or vector of the fragment'}


def excluded(export):
    """The functions of `export` without a certificate, each with the reason."""
    reason = LOADED.get(export) if export < '0.16' else LANES
    return {'lanesAt': reason} if reason else {}


# A cast to a pointer to a function, which reads its alignment (`fnAlignFacts`).
ALONE = [(test_lean.ROOT / 'tests/roadmap/pointer-bytes' / air, 'ptrbytes.', 'fnPtr')
         for air in ('air/0.14.1', 'air/0.15.2', 'air/0.16.0', 'air/0.17.1', 'air-wasm32/0.16.0', 'air-wasm32/0.17.1')]
# name -> (function, text of the generated module of the export `MUTATED`, its replacement).
MUTATED = '0.17.1/x86_64-linux'
READ = '(letI : Zig.Enc (BitVec {0}) := Zig.intEncExt .little {1} {0}; Zig.readSlice (BitVec {0}) {2} p1)'
MUTANTS = {
    # The caller reads the items through the registered dictionary, with the other padding, or at another alignment.
    'slice-items-registered-dictionary': ('storeXor', 'xorItems (← Zig.callM (' + READ.format(24, 'false', 4),
                                          'xorItems (← Zig.callM (Zig.readSlice (BitVec 24) 4 p1'),
    'slice-items-other-padding': ('storeSigned', 'xorSigned (← Zig.callM (' + READ.format(24, 'true', 4),
                                  'xorSigned (← Zig.callM (' + READ.format(24, 'false', 4)),
    'slice-items-other-alignment': ('storeWide', 'xorWide (← Zig.callM (' + READ.format(65, 'false', 16),
                                    'xorWide (← Zig.callM (' + READ.format(65, 'false', 8)),
    # A function of slices does another operation, or reads another item.
    'slice-items-other-operation': ('pick', 'i24 ^^^ i33', 'i24 ||| i33', 'view'),
    'slice-items-other-item': ('first', 'Zig.index p0 (0 : BitVec 64)', 'Zig.index p0 (1 : BitVec 64)', 'view'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/slice_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'slice items {export}: the certificates check')
    if export == MUTATED:
        test_lean.reject_together(MUTANTS, gen, cert, here)


def check_alone(gen, cert, here, name):
    test_lean.check_module(gen, cert, here)
    print(f'{name}: the certificate checks alone')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for air in sorted(p for p in ITEMS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'SliceItems', 'slice_items.')
            names = {p.stem.removeprefix('slice_items.') for p in air.glob('*.json')}
            text = cert.read_text()
            missing = names - {n.removeprefix('slice_items.') for n in certified}
            assert missing == excluded(export).keys(), (export, missing)
            for name, reason in excluded(export).items():
                assert re.search(rf'^\* `slice_items\.{name}`: .*{re.escape(reason)}', text, re.M), (export, name)
            checks.append((check, gen, cert, here, export))
        assert len(checks) == EXPORTS, 'an export is gone'
        for i, (air, prefix, name) in enumerate(ALONE):
            here = Path(tmp) / f'alone{i}'
            here.mkdir()
            gen, cert = test_lean.certify_some(args.binary, air, prefix, [name], here, 'Alone')
            checks.append((check_alone, gen, cert, here, f'{air.relative_to(test_lean.ROOT)} {name}'))
        test_lean.together(checks)
    print('certificates of functions of slices whose items have a dictionary of their own: passed')


if __name__ == '__main__':
    main()
