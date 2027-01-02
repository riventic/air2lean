#!/usr/bin/env python3
"""Certificates of tagged unions from a call, a payload or a slice, in loops and in values of other types (V02).

    python3 -B tests/roadmap/air-semantics/union_certificates.py BINARY [--jobs N] [--exports GLOB] [FIXTURE...]

`FIXTURES`: union_results (a union from a call, a payload or a slice: `Air2Lean/SemDefined.lean`, `Air2Lean/SemHeld.lean`)
and union_places (a union in every place that holds a value: `Air2Lean/SemUndo.lean`, `Air2Lean/SemErrStore.lean`). At
every exported Zig version and target, of 64-bit and of 32-bit pointers, each function but those of `excluded` has a
certificate, and Lean checks them all. Each mutant of the generated module of `MUTATED` must fail the certificate at the
theorems it names, and nowhere else. The runner is test_lean.py's.
"""
import argparse
from fnmatch import fnmatch
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

EXPORTS = 12  # 4 Zig versions, 3 targets
PLACED = 'a local that the translator and the semantics place differently'
MUTATED = '0.17.1/x86_64-linux'
PART_BYTES = 75_000  # one certificate of a whole fixture takes more than 6 GB
# fixture -> (module, functions without a certificate and the reason, mutants); a mutant: name -> (function or theorems,
# text of the generated module of the export `MUTATED`, its replacement).
FIXTURES = {
    'union_results': ('UnionResults', {'placed': PLACED, 'turned': 'a register local set late in a function with a loop'}, {
        # The result is no defined value, so a caller may not use that it is one.
        'union-result-undefined': (('stored_defined', 'stored_step'), 'pure (Side.right p1)', 'pure (Side.undef_right p1 [])'),
        'union-results-swapped': ('again', 'pick i2 i3 i4', 'pick i3 i2 i4'),
        'union-result-other-field': (('useMaybe_step', 'useMaybe_complete'), '(Side.get_right v1)', '(Side.get_left v1)'),
        'union-payload-other-error': (('useTried_step', 'useTried_complete'), '(.error i3)', '(.error "Other")'),
        'union-item-other-place': ('itemAt', '(p0.elem 8 p1)', '(p0.elem 4 p1)'),
        'union-result-concurrent': ('useShared', 'callRC (Side.get_left i1)', 'callRC (Side.get_right i1)'),
    }),
    'union_places': ('UnionPlaces', {'storePair': PLACED, 'turned': PLACED}, {
        # The state of a loop is no defined value, so the next round may not use that it is one.
        'union-loop-state-undefined': (('found_loop8_keep', 'found_loop8_body'), '{ s with r := i15 }', '{ s with r := Side.undef_right (1 : BitVec 32) [] }'),
        'union-loop-other-item': (('summedRow_loop7_body',), '(Zig.vindex i5 i8)', '(Zig.vindex i5 (0 : BitVec 64))'),
        'union-array-other-item': ('putNested', '(i13.elem 8 (0 : BitVec 64))', '(i13.elem 8 (1 : BitVec 64))'),
        'union-nested-other-field': ('outerValue', '(Outer.get_side p0)', '(pure (Side.left (0 : BitVec 32)))'),
        'union-other-declared-error': ('failing', '(.error "Other" : Except Zig.ErrName (BitVec 32))', '(.error "Bad" : Except Zig.ErrName (BitVec 32))'),
    }),
}

test_lean.SELF = 'tests/roadmap/air-semantics/union_certificates.py'


def proved(mutant, cert):
    """Has the certificate `cert` all the theorems that a mutant of `FIXTURES` names?"""
    theorems = [f'{mutant[0]}_step'] if isinstance(mutant[0], str) else mutant[0]
    text = cert.read_text()
    return all(re.search(rf'^theorem {t}\b', text, re.M) for t in theorems)


def parts(air, prefix, names):
    """`names` in parts of at most `PART_BYTES` of AIR, each with the functions that it calls."""
    files = {name: (air / f'{prefix}{name}.json').read_text() for name in names}

    def reach(name):
        seen, todo = set(), [name]
        while todo:
            if (name := todo.pop()) in files and name not in seen:
                seen.add(name)
                todo += re.findall(rf'"{re.escape(prefix)}(\w+)"', files[name])
        return seen

    out = []
    for name in sorted(files):
        part = reach(name)
        if out and sum(len(files[n]) for n in out[-1] | part) <= PART_BYTES:
            out[-1] |= part
        else:
            out.append(part)
    return [sorted(part) for part in out]


def check(export, names, mutants, gen, cert, here):
    test_lean.check_module(gen, cert, here)
    print(f'tagged unions {export}: the certificates check: {", ".join(names)}')
    if mutants:
        test_lean.reject_together(mutants, gen, cert, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('fixtures', nargs='*', metavar='FIXTURE', help='default: all')
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    parser.add_argument('--exports', default='*', metavar='GLOB', help='of VERSION/TARGET; default: all')
    args = parser.parse_args()
    if unknown := set(args.fixtures) - FIXTURES.keys():
        parser.error(f'no such fixture: {", ".join(sorted(unknown))}')
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for fixture in args.fixtures or FIXTURES:
            module, excluded, mutants = FIXTURES[fixture]
            airs = sorted(p for p in (test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures' / fixture).glob('*/*') if p.is_dir())
            assert len(airs) == EXPORTS, f'an export of {fixture} is gone'
            airs = [p for p in airs if fnmatch(f'{p.parent.name}/{p.name}', args.exports)]
            for air in airs:
                export = f'{air.parent.name}/{air.name}'
                here = Path(tmp) / fixture / export
                here.mkdir(parents=True)
                _, cert, certified = test_lean.certify(args.binary, air, here, module, f'{fixture}.')
                names = {p.stem.removeprefix(f'{fixture}.') for p in air.glob('*.json')} - excluded.keys()
                text = cert.read_text()
                assert {n.removeprefix(f'{fixture}.') for n in certified} == names, (fixture, export, certified)
                for name, reason in excluded.items():
                    assert re.search(rf'^\* `{fixture}\.{name}`: .*{re.escape(reason)}', text, re.M), (fixture, export, name)
                left = mutants if export == MUTATED else {}
                for i, part in enumerate(parts(air, f'{fixture}.', names)):
                    gen, cert = test_lean.certify_some(args.binary, air, f'{fixture}.', part, here, f'{module}{i}')
                    of = {m: change for m, change in left.items() if proved(change, cert)}
                    left = {m: change for m, change in left.items() if m not in of}
                    checks.append((check, f'{fixture} {export}', part, of, gen, cert, here))
                assert not left, left.keys()
        test_lean.together(checks)
    print('certificates of functions with tagged unions in calls, loops, payloads, slices and other values: passed')


if __name__ == '__main__':
    main()
