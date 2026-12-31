#!/usr/bin/env python3
"""Certificates of loads that nothing reads (`Air2Lean/SemDiscard.lean`, V02).

    python3 -B tests/roadmap/air-semantics/discard_certificates.py BINARY [--jobs N]

fixtures/discards (discards/discards.zig): at every exported Zig version and target each function has a certificate, and
Lean checks them all. Each mutant of the generated module of `MUTATED` must fail the certificate at the step theorem of
its function, and nowhere else. The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

DISCARDS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/discards'
EXPORTS = 12  # 4 Zig versions, 3 targets
# name -> (function, text of the generated module of the export `MUTATED`, its replacement). A load has an effect
# without its value: it checks the pointer, its alignment and every byte of the place, and it is a read in a race.
MUTATED = '0.17.1/x86_64-linux'
MUTANTS = {
    'discard-dropped': ('between', '_i3 ← Zig.loadDiscardBytes 16 8 p1', '_i3 ← pure ()'),
    'discard-other-size': ('items_air2lean1', 'Zig.loadDiscardBytes 10 2 p0', 'Zig.loadDiscardBytes 8 2 p0'),
    'discard-other-align': ('unaligned', 'Zig.loadDiscardBytes 8 1 p0', 'Zig.loadDiscardBytes 8 8 p0'),
    'discard-other-pointer': ('branch', '_i5 ← Zig.loadDiscardBytes 16 8 p1', '_i5 ← Zig.loadDiscardBytes 16 8 p0'),
    # Its bytes are undefined, so a load of the value is illegal.
    'discard-decoded': ('cleared', '_i2 ← Zig.loadDiscardBytes 4 4 p0', '_i2 ← Zig.load (BitVec 32) 4 p0'),
    'discard-dropped-concurrent': ('published', '_i2 ← Zig.loadDiscardBytes 16 8 p0', '_i2 ← pure ()'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/discard_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'discarded loads {export}: the certificates check')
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
        for air in sorted(p for p in DISCARDS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'Discards', 'discards.')
            names = {p.stem for p in air.glob('*.json')}
            assert set(certified) == names, (export, names - set(certified))
            assert 'Zig.loadDiscardBytes' in gen.read_text(), export
            checks.append((check, gen, cert, here, export))
        assert len(checks) == EXPORTS, 'an export is gone'
        test_lean.together(checks)
    print('certificates of loads that nothing reads: passed')


if __name__ == '__main__':
    main()
