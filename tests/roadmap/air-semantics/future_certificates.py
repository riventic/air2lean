#!/usr/bin/env python3
"""Certificates of `Io.async` and `Io.Future` (`Air2Lean/CertFuture.lean`, V02).

    python3 -B tests/roadmap/air-semantics/future_certificates.py BINARY [--jobs N]

The futures of tests/roadmap/futures (both spawn policies, and one whose task reads through the OS model) and of
tests/roadmap/opaque-pointers, at every version with `Io.async`: each function has a certificate that Lean checks, with
the child of each task. `Io.async` stores the result of a task that the caller ran itself, so a result with an error of a
declared set needs a theorem that the set has it (`errs_<fn>`). fixtures/futureerrors has tasks that give their error in
each way, and those of `REFUSED`, whose errors nothing names: from a loop, from memory, from a parameter. The model has futures at 64-bit pointers only
(docs/futures.md). fixtures/futureresults has the other refusals: a result with a tagged union, and one with an error of a
declared set inside a struct or an optional. A worker whose result type is not the future's does not translate
(`Check.checkThreadSpawn`), so no export has it. Each mutant of a certificate or of the generated module must fail first at the theorem named with
it. The runner is test_lean.py's.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

ROADMAP = test_lean.ROOT / 'tests/roadmap'
VERSIONS = ['0.16.0', '0.17.1']
# name -> (exports of a version, prefix, flags of the translator).
FIXTURES = {
    'available': (lambda v: ROADMAP / 'futures/air' / v, 'futures.', lambda v: []),
    'fallible': (lambda v: ROADMAP / 'futures/air' / v, 'futures.', lambda v: ['--spawn-policy', 'fallible']),
    'env': (lambda v: ROADMAP / 'futures/air-env' / v, 'futures_env.',
            lambda v: ['--model-registry', str(ROADMAP / f'futures/registry-env-{v}.json')]),
    'handles': (lambda v: ROADMAP / 'opaque-pointers/air-future' / v, 'future_handles.', lambda v: []),
    'errors': (lambda v: ROADMAP / f'air-semantics/fixtures/futureerrors/{v}/x86_64-linux', 'futureerrors.', lambda v: []),
    'std': (lambda v: ROADMAP / 'opaque-pointers/air-std' / v, 'std_handles.', lambda v: []),
}
STORED = r'inst \d+: a store of a type outside the fragment: an error of a declared set'
# The functions of the fixtures without a certificate, each with why.
REFUSED = {
    'futureerrors.awaitLooped': STORED,
    'futureerrors.awaitLoaded': STORED,
    'futureerrors.awaitSame': 'a parameter that holds an error of a declared set',
    'futureerrors.same': 'a parameter that holds an error of a declared set',
}
# The functions of futureresults, each with why it has no certificate.
AWAIT = 'calls `{}` on a future whose result has no rule in memory'
DIFFERENT = 'calls `futureresults.anyOf` by `Io.async`, whose result has no rule or another one at the call'
RESULTS = {
    'awaitUnion': AWAIT.format('Io.Future(futureresults.Shape).await'),
    'cancelUnion': AWAIT.format('Io.Future(futureresults.Shape).cancel'),
    'awaitRow': AWAIT.format('Io.Future(futureresults.Row).await'),
    'cancelMaybe': AWAIT.format('Io.Future(?error{Zero}!u32).cancel'),
    'dropAny': DIFFERENT,
}
MUTATED = ('available', '0.17.1')
# name -> (text of the certificate of `MUTATED`, its replacement, the theorem that must break first).
CERT_MUTANTS = {
    'future-worker-other-type': ('| "futures.square" => some (Func.resultTy air_square)',
                                 '| "futures.square" => some (Func.resultTy air_fill)', 'worker_square'),
    # The theorem about the errors of a task, with another set.
    'future-error-outside': ('(p0 : BitVec 32) :\n    Returns (fun r => (okExcept (fun e => List.contains ["Zero"] e)',
                             '(p0 : BitVec 32) :\n    Returns (fun r => (okExcept (fun e => List.contains ["One"] e)', 'errs_checked'),
    'future-record-lost': ('| .square_future g _ => some g', '| .square_future _ _ => none', 'target_square_future'),
}
SQUARE = 'square_future futureSlot a => do\n      let futureResult ← Zig.ConcM.liftMem (StateT.lift (square a))\n      '
# name -> (definition of the generated module, text, mutated text, the theorem that must break first).
MUTANTS = {
    'future-other-argument': ('awaitValue', 'Tgt.square_future futureSlot i3', 'Tgt.square_future futureSlot (i3 + 1)',
                              'awaitValue_step'),
    'future-caller-other-argument': ('awaitValue', '(square a)', '(square (a + 1))', 'awaitValue_step'),
    'future-cancel-for-await': ('awaitTwice', 'let i6 ← Zig.awaitC', 'let i6 ← Zig.cancelC', 'awaitTwice_step'),
    'future-awaits-other': ('awaitPair', 'p0 i7', 'p0 i3', 'awaitPair_step'),
    'future-other-worker': ('dispatch', '(square a)', '(square (a + 1))', 'dispatch_square_future'),
    'future-result-dropped': ('dispatch', SQUARE + 'Zig.ConcM.liftMem (Zig.Future.complete futureSlot futureResult)',
                              SQUARE + 'pure ()', 'dispatch_square_future'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/future_certificates.py'


def check(gen, cert, here, what):
    test_lean.check_module(gen, cert, here)
    print(f'futures {what}: the certificates check')


def check_mutated(gen, cert, here, what):
    check(gen, cert, here, what)
    text = cert.read_text()
    for name, (old, new, theorem) in CERT_MUTANTS.items():
        assert text.count(old) == 1, (name, old)
        test_lean.reject_first(name, text.replace(old, new), theorem, here)
    test_lean.reject_definitions(gen, cert, MUTANTS, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for name, (exports, prefix, flags) in FIXTURES.items():
            for version in VERSIONS:
                air, here = exports(version), Path(tmp) / name / version
                here.mkdir(parents=True)
                gen, cert, certified = test_lean.certify(args.binary, air, here, 'Future', prefix, *flags(version))
                names = {json.loads(p.read_text())['name'] for p in air.glob('*.json')}
                text = cert.read_text()
                # The translator renames a function of std (`os.linux.errno__func_5`), so the others by their number.
                assert not set(certified) & set(REFUSED) and len(certified) == len(names - set(REFUSED)), (name, version, certified)
                for refused in sorted(names & set(REFUSED)):
                    assert re.search(rf'^\* `{re.escape(refused)}`: {REFUSED[refused]}$', text, re.M), refused
                # The statement about whole runs, children included.
                assert text.count('theorem whole_sound ') == 1, (name, version)
                print(f'futures {name} {version}: {len(certified)} of {len(names)} functions have a certificate')
                checks.append((check_mutated if (name, version) == MUTATED else check, gen, cert, here, f'{name} {version}'))
        for version in VERSIONS:
            here = Path(tmp) / f'results-{version}'
            here.mkdir()
            air = ROADMAP / f'air-semantics/fixtures/futureresults/{version}/x86_64-linux'
            _, cert, certified = test_lean.certify(args.binary, air, here, 'FutureResults', 'futureresults.')
            for name, reason in RESULTS.items():
                assert f'futureresults.{name}' not in certified, (version, name)
                assert re.search(rf'^\* `futureresults\.{name}`: {re.escape(reason)}$', cert.read_text(), re.M), (version, name)
            print(f'futures {version}: {len(RESULTS)} refusals by the type of the result')
        test_lean.together(checks)
    print('certificates of Io.async and Io.Future: passed')


if __name__ == '__main__':
    main()
