#!/usr/bin/env python3
"""Certificates of the types of the fragment (V02): tuples (`Air2Lean/SemTuple.lean`,
`Air2Lean/SemTupleStored.lean`), lanes of vectors (`Air2Lean/SemVecLane.lean`), handles of the model
(`Air2Lean/SemHandle.lean`), and `==` of errors and `bool`s (`Air2Lean/SemCompare.lean`).

    python3 -B tests/roadmap/air-semantics/type_certificates.py BINARY [--jobs N]

Lean checks the certificates of the fixtures `PARTS`, for a 64-bit little-endian target at every Zig version, and for
a big-endian and a 32-bit one (`ONLY`: where Zig has the feature): every function has one but those listed, whose
reason holds the word named there. Each mutant of the generated module must fail the certificate, first at the theorem
it names. The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import re
import shutil
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FIXTURES = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures'
NATIVE, BIG, SMALL = 'x86_64-linux', 's390x-linux', 'wasm32-freestanding'
TARGETS = [f'0.17.1/{NATIVE}', f'0.17.1/{BIG}', f'0.17.1/{SMALL}']
EXPORTS = [f'{version}/{NATIVE}' for version in ('0.14.1', '0.15.2', '0.16.0')] + TARGETS
# fixture -> its exports, where not all: Zig has a lane by an index of the run up to 0.15, and `std.Io` from 0.16 on.
ONLY = {
    'lane_index': [f'0.14.1/{NATIVE}'] + [f'0.15.2/{target}' for target in (NATIVE, BIG)],
    'handles': [f'0.16.0/{NATIVE}', f'0.17.1/{NATIVE}', f'0.17.1/{BIG}'],
}
# fixture -> the functions without a certificate, each with a word of the reason: at every export, at a target, at one export.
PARTS = {
    'tuples': {None: {'chosenValue': 'parameter', 'lanes': 'whose size has no rule'},
               SMALL: {'text': 'parameter'}, '0.14.1/x86_64-linux': {'looped': 'register local set late'}},
    'lanes': {None: {'reduced': 'reduction'}, SMALL: {'castBack': 'an item of a value'}},
    'lane_index': {None: {}},
    'equal': {None: {}},
    'handles': {None: {}},
}
# name -> (its fixture, at its last native export, text of the generated module, its replacement, the theorem that fails first).
MUTANTS = {
    'tuple-other-item': ('tuples', 'let i5 ← pure ((p0).2.2)', 'let i5 ← pure ((p0).1)', 'param_step'),
    'tuple-other-offset': ('tuples', 'Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8)))); Zig.load',
                           'Zig.Enc.tupleLast 12 4 9 (inferInstance : Zig.Enc (BitVec 8)))); Zig.load', 'whole_step'),
    'lane-add-as-sub': ('lanes', 'Zig.Vec.map2 Zig.Float.add p0 p1', 'Zig.Vec.map2 Zig.Float.sub p0 p1', 'add_step'),
    'handle-other-alignment': ('handles', 'Zig.load (Held) 8 p0', 'Zig.load (Held) 4 p0', 'loadHeld_step'),
    'error-ne-as-eq': ('equal', '"Bad" != p0', '"Bad" == p0', 'notBad_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/type_certificates.py'


def check_export(binary, part, export, tmp):
    air, prefix = FIXTURES / part / export, f'{part}.'
    excluded = {**PARTS[part][None], **PARTS[part].get(export.split('/')[1], {}), **PARTS[part].get(export, {})}
    namespace = part.title() + ''.join(c for c in export.title() if c.isalnum())
    gen, cert, certified = test_lean.certify(binary, air, tmp, namespace, prefix)
    names = sorted(path.stem.removeprefix(prefix) for path in air.glob(f'{prefix}*.json'))
    text = cert.read_text()
    assert certified == [prefix + name for name in names if name not in excluded], (part, export, certified)
    for name, word in excluded.items():
        assert re.search(rf'^\* `{prefix}{name}`: .*{word}', text, re.M), (part, export, name, word)
    test_lean.check_module(gen, cert, tmp)
    print(f'{part} {export}: {len(certified)} certificates check, {len(excluded)} functions have none')
    last = export == [e for e in ONLY.get(part, EXPORTS) if e.endswith(NATIVE)][-1]
    if mutants := [(name, mutation) for name, (of, *mutation) in MUTANTS.items() if last and of == part]:
        test_lean.together([(test_lean.reject_generated_first, name, gen, cert, *mutation, tmp)
                            for name, mutation in mutants])


def check_constant_arguments(binary, tmp):
    """An open call whose argument is a constant of an enum or struct that nothing else in the program has."""
    opencalls = test_lean.ROOT / 'tests/roadmap/air-semantics/opencalls'
    for name in ('checked', 'field'):
        air = tmp / f'{name}-air'
        air.mkdir()
        shutil.copy(FIXTURES / f'opencalls/0.17.1/{NATIVE}/opencalls.{name}.json', air)
        gen, cert, certified = test_lean.certify(binary, air, tmp, name.title(), 'opencalls.',
                                                 '--model-registry', str(opencalls / 'registry.json'))
        assert certified == [f'opencalls.{name}'], certified
        test_lean.check_module(gen, cert, tmp)
        print(f'constant argument of an open call, {name}: certificate checks')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        check_constant_arguments(args.binary, Path(tempfile.mkdtemp(dir=tmp)))
        test_lean.together([(check_export, args.binary, part, export, Path(tempfile.mkdtemp(dir=tmp)))
                            for part in PARTS for export in ONLY.get(part, EXPORTS)])
    print('certificates of types: passed')


if __name__ == '__main__':
    main()
