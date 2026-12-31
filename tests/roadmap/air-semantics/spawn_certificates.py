#!/usr/bin/env python3
"""Certificates of spawns that capture values with parts (`Air2Lean/CertSpawn.lean`, V02).

    python3 -B tests/roadmap/air-semantics/spawn_certificates.py BINARY [--jobs N] [--only NAME...]

Two fixtures, each function of them with a certificate that Lean checks, children included (`whole_sound`), at every
version: fixtures/spawnargs (spawnargs/spawnargs.zig), one function per shape of a captured value (structs as a
whole and made at the spawn, nested, with pointers, optionals, error unions, slices, arrays, enums, packed structs and
tagged unions; threads, tasks of an `Io.Group` and of `Io.async`), and fixtures/spawntls, the same beside a `threadlocal` global (from 0.15.2: the
translator refuses the constant address that 0.14.1 gives one).
Each mutant of a certificate or of the generated module must fail first at the theorem named with it. The runner is
test_lean.py's.
"""
import argparse
import json
from pathlib import Path
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

HERE = Path(__file__).resolve().parent
ROADMAP = test_lean.ROOT / 'tests/roadmap'
ALL = ['0.14.1', '0.15.2', '0.16.0', '0.17.1']
FALLIBLE = ['--spawn-policy', 'fallible']
# name -> (exports, prefix, flags of the translator, the functions that must have a certificate, or `None`: every one).
FIXTURES = {
    **{f'spawnargs {v}': (HERE / f'fixtures/spawnargs/{v}/x86_64-linux', 'spawnargs.', [], None) for v in ALL},
    'spawnargs 0.17.1 fallible': (HERE / 'fixtures/spawnargs/0.17.1/x86_64-linux', 'spawnargs.', FALLIBLE, None),
    **{f'spawntls {v}': (HERE / f'fixtures/spawntls/{v}/x86_64-linux', 'spawntls.', [], None) for v in ALL[1:]},
    'spawnargs 0.17.1 aarch64': (HERE / 'fixtures/spawnargs/0.17.1/aarch64-linux', 'spawnargs.', [], None),
}
MUTATED = 'spawnargs 0.17.1'
SHAPE = "union_spawnargs'Shape"
DRAWN = '("spawnargs.draw", [(%s.enc c0), (Value.ptr c1)])' % SHAPE
# name -> (text of the certificate of `MUTATED`, its replacement, the theorem that must break first).
CERT_MUTANTS = {
    # A target for a union with an undefined payload too, and a target of another worker.
    'captured-union-undefined': (f'| (.draw (c0, c1)) => definedTask (({SHAPE}.dec ({SHAPE}.enc c0)) = c0) {DRAWN}',
                                 f'| (.draw (c0, c1)) => some {DRAWN}', 'target_draw'),
    'captured-other-worker': ('| (.mark c0) => some ("spawnargs.mark"', '| (.mark c0) => some ("spawnargs.give"', 'target_mark'),
}
# name -> (definition of the generated module, text, mutated text, the theorem that must break first).
MUTANTS = {
    'captured-other-field': ('made', 'weight := i2', 'weight := p1', 'made_step'),
    'captured-nested-field': ('nestedMade', 'mode := Mode.add', 'mode := Mode.set', 'nestedMade_step'),
    'captured-optional-dropped': ('optional', 'pure (p0, p1, p2)', 'pure (p0, none, p2)', 'optional_step'),
    'captured-union-other': ('shapeMade', '(Shape.size p0)', '(Shape.none)', 'shapeMade_step'),
    'captured-struct-other-run': ('dispatch', 'discard (relay a)', 'discard (relay { a with weight := 0 })', 'dispatch_relay'),
    'captured-union-other-run': ('dispatch', '(drawIn a)', '(drawIn { a with shape := Shape.none })', 'dispatch_drawIn'),
    'captured-future-other-run': ('dispatch', '(sizeOf capture0 capture1)', '(sizeOf Shape.none capture1)',
                                  'dispatch_sizeOf_future'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/spawn_certificates.py'


def check(gen, cert, here, name):
    test_lean.check_module(gen, cert, here)
    print(f'{name}: the certificates check')
    if name != MUTATED:
        return
    text = cert.read_text()
    for mutant, (old, new, theorem) in CERT_MUTANTS.items():
        assert text.count(old) == 1, (mutant, old)
        test_lean.reject_first(mutant, text.replace(old, new), theorem, here)
    test_lean.reject_definitions(gen, cert, MUTANTS, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    parser.add_argument('--only', nargs='*', choices=list(FIXTURES), default=list(FIXTURES))
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for index, name in enumerate(args.only):
            air, prefix, flags, wanted = FIXTURES[name]
            here = Path(tmp) / str(index)
            here.mkdir()
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'Captured', prefix, *flags)
            names = {json.loads(p.read_text())['name'] for p in air.glob('*.json')}
            assert names if wanted is None else wanted <= set(certified), (name, certified)
            # The translator renames a function of std, so all of them by their number.
            assert wanted is not None or len(certified) == len(names), (name, names - set(certified))
            # The statement about whole runs, children included.
            assert cert.read_text().count('theorem whole_sound ') == 1, name
            print(f'{name}: {len(certified)} of {len(names)} functions have a certificate')
            checks.append((check, gen, cert, here, name))
        test_lean.together(checks)
    print('certificates of spawns with captured values: passed')


if __name__ == '__main__':
    main()
