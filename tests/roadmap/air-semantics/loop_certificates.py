#!/usr/bin/env python3
"""Certificates that need several rules of a step at once (`Air2Lean/Certificate.lean`, V02).

    python3 -B tests/roadmap/air-semantics/loop_certificates.py BINARY [--jobs N]

Lean checks the certificates of `PARTS`: a loop over a slice of arrays, whose items are no pointers
(`noPtrSet`); loops with a bound that the AIR does not check, around a `try` (`boundsStep`, `closeAlts`); a
call through a pointer that no function of the program fits (`FCtx.lowerCall` names its result type); and
labelled switches (`Air2Lean/SemDispatch.lean`, `Air2Lean/SemSelector.lean`), of switches.zig and switches016.zig
one function per kind of selector and per place of a dispatch, and of recursive.zig one per kind of recursion. Those of
`fs.File.readAll` and `writeAll` are such loops beside model calls (`FILES`). Each mutant of a generated module
must fail the certificate, first at the theorem it names. The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FIXTURES = test_lean.ROOT / 'tests/roadmap'
# namespace -> (the export, its prefix, functions with everything that they call).
PARTS = {
    'ArrayItems': ('array-values/air/0.14.1', 'array_values.', ['diagonal']),
    'Offers': ('loop-tactics/offer/variants/0.16.0/air', 'offer.', ['spend', 'spendAll', 'spendAllE']),
    'NoTarget': ('extern-abi/air-fnptr-reject/0.15.2', 'fnptr_reject.', ['nest']),
    'Dispatch': ('loop-tactics/switch/air', 'switch.', ['accepts', 'strings']),
    'Switches': ('air-semantics/fixtures/switches/0.17.1', 'switches.',
                 ['bump', 'bumped', 'called', 'drain', 'fault', 'flag', 'kind', 'nest', 'next', 'rows', 'stored',
                  'twice', 'wait']),
    'Packed': ('air-semantics/fixtures/switches016/0.17.1', 'switches016.', ['flags', 'real']),
    'Recursive': ('air-semantics/fixtures/switches-recursive/0.17.1', 'recursive.', ['depth', 'fib', 'walk']),
}
FILES = 'env-boundaries/air/0.15.2', 'env-boundaries/registry/std15.json'
# name -> (its part, text of the generated module, its replacement, the theorem that fails first).
MUTANTS = {
    'loop-array-other-item': ('ArrayItems', 'Zig.vindex i14 (1 : BitVec 64)', 'Zig.vindex i14 (0 : BitVec 64)',
                              'diagonal_loop7_body'),
    'loop-bound-other-end': ('Offers', 'Zig.checkSliceEnd p1.len i14 i24 0', 'Zig.checkSliceEnd p1.len i14 i17 0',
                             'spendAllE_loop5_body'),
    'loop-try-other-sum': ('Offers', 'Zig.add false i13 v34', 'Zig.add false i13 i24', 'spendAllE_loop5_body'),
    # Of nested switches: the selector that an exit to the outer switch, the switch's own dispatch, its entry and the
    # outer switch's round write, and which exits repeat the inner switch.
    'dispatch-outer-other-selector': (
        'Dispatch', 'count := i74 })\n              pure (.dispatch10 Text.text)',
        'count := i74 })\n              pure (.dispatch10 Text.«end»)', 'strings_loop39_body'),
    'dispatch-own-other-selector': ('Dispatch', 'dispatchValue39 := dispatchValue }',
                                    'dispatchValue39 := Str.body }', 'strings_loop39_body'),
    'dispatch-inner-other-entry': ('Dispatch', 'dispatchValue39 := Str.body }',
                                   'dispatchValue39 := Str.escape }', 'strings_loop10_body'),
    'dispatch-outer-not-written': ('Dispatch', '{ s with dispatchValue10 := dispatchValue }', 's',
                                   'strings_loop10_body'),
    'dispatch-outer-repeats-inner': ('Dispatch', '| .dispatch39 _ => true', '| .dispatch39 _ | .dispatch10 _ => true',
                                     'strings_loop39_comm'),
    'dispatch-other-range': ('Dispatch', 'Zig.le false dispatchValue (2 : BitVec 8)',
                             'Zig.le false dispatchValue (1 : BitVec 8)', 'accepts_loop7_body'),
    'dispatch-other-start': ('Dispatch', 'dispatchValue7 := (0 : BitVec 8) }', 'dispatchValue7 := (1 : BitVec 8) }',
                             'accepts_step'),
    'fnptr-no-target-returns': ('NoTarget', '(throw (α := BitVec 8) .illegal)', '(pure (0 : BitVec 8))', 'nest_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/loop_certificates.py'


def certify_files(binary, tmp):
    air, registry = (FIXTURES / path for path in FILES)
    gen, cert, certified = test_lean.certify(binary, air, tmp, 'Files', 'std_io16.', '--model-registry', str(registry))
    assert {'fs.File.readAll', 'fs.File.writeAll'} <= set(certified), certified
    return gen, cert, certified


def check_files(gen, cert, certified):
    test_lean.check_module(gen, cert, gen.parent)
    print(f'{FILES[0]}: {len(certified)} certificates check')


def check_part(namespace, gen, cert):
    export, _, names = PARTS[namespace]
    tmp = gen.parent
    test_lean.check_module(gen, cert, tmp)
    print(f'{export}: the certificates of {", ".join(names)} check')
    mutants = [(test_lean.reject_generated_first, name, gen, cert, *mutation, tmp)
               for name, (part, *mutation) in MUTANTS.items() if part == namespace]
    if mutants:
        test_lean.together(mutants)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        def directory():
            return Path(tempfile.mkdtemp(dir=tmp))

        # Before any check: the generator compiles a recursive module and rejects a library that a build changes meanwhile.
        parts = []
        for namespace, (export, prefix, names) in PARTS.items():
            air = FIXTURES / export
            parts.append((namespace, *test_lean.certify_some(args.binary, air, prefix, names, directory(), namespace)))
        files = certify_files(args.binary, directory())
        test_lean.together([(check_part, *part) for part in parts] + [(check_files, *files)])
    print('certificates of loops: passed')


if __name__ == '__main__':
    main()
