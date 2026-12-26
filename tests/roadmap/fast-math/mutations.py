#!/usr/bin/env python3
"""Designated mutants of the flagged region analysis (F03, docs/mutation-map.md).

    mutations.py [--only NAME]...   run under scripts/build-guard.py, after `lake build air2lean`
    mutations.py --self-test        check every anchor

Each mutant drops one way in which a computed float reaches a region, or another rejection
(Air2Lean/FastMath.lean). The changed
module is built alone in front of the built library (scripts/lean_mutant.py `shadow`), and the interpreted
translator must then report other regions for the named functions of regions.zig.
"""
import argparse
import os
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / 'scripts'), str(HERE)]
import test_regions  # noqa: E402
from lean_mutant import build_gen, edit, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF, CHECK = 'tests/roadmap/fast-math/mutations.py', 'tests/roadmap/fast-math/check.sh'
MODULE = Path('Air2Lean/FastMath.lean')
VERSION = '0.17.1'
# name -> (old, new, the functions whose regions change)
MUTANTS = {
    'regions-strict-result-is-leaf': (
        'then return .crossing (some (.strict i.id))\n', 'then return {}\n',
        {'strict.product', 'strict.root', 'strict.local', 'elsewhere.read', 'indirect.scale'}),
    'regions-local-forgets': (
        '    | some a => { s with slots := grow s.slots a o }\n', '    | some _ => s\n', {'strict.local'}),
    'regions-block-forgets': (
        'if let some b := c.byId[target]? then s := setVal s target b.ty (o v)', 'pure ()', {'strict.branch'}),
    'regions-store-ignored': ('s.facts.memory <|> (o.site? c.name).map', 's.facts.memory <|> (none : Option Site).map',
                              {'axpy.run', 'elsewhere.read'}),
    'regions-result-ignored': ('    if (o.site? c.name).isSome && ', '    if false && ', {'result.run'}),
    'regions-argument-ignored': ('        if computed v && ', '        if false && ', {'argument.scale'}),
    'regions-unknown-callee-ignored': ('        if args.any computed then\n', '        if false then\n',
                                       {'indirect.scale'}),
    'regions-changed-value-kept': (
        '    if o.region.isEmpty then o else .crossing (some (.changed i.id))\n', '    o\n', {'changed.run'}),
    'regions-shared-result-kept': ('    if rounded i.op && ', '    if false && ', {'shared.square', 'shared.scale'}),
    'regions-loop-is-one-use': ('    if repeats i.id id then return 2\n', '', {'shared.scale'}),
    'regions-format-uncovered': ('if [16, 32, 64].contains bits', 'if [16, 32, 64, 128].contains bits', {'wide.product'}),
}


def mutated(name):
    old, new, _ = MUTANTS[name]
    return edit((ROOT / MODULE).read_text(encoding='utf-8'), [(old, new)], name)


def check(name):
    with tempfile.TemporaryDirectory(prefix='air2lean-regions-mutant-') as tmp:
        target = Path(tmp) / 'lib'
        text = mutated(name)
        shadow(ROOT / '.lake/build/lib/lean', MODULE, target)
        build_gen(name, target, MODULE, text, target)
        test_regions.command = ['lake', 'env', 'sh', '-c', 'LEAN_PATH="$0:$LEAN_PATH" exec lean --run "$@"',
                                target, ROOT / 'Air2Lean/Main.lean']
        expected = MUTANTS[name][2]
        wrong = test_regions.differences(VERSION, sorted({function.split('.')[0] for function in expected}))
    missing = expected - set(wrong)
    if missing:
        raise SystemExit(f'{name}: SURVIVED: the rejections in {sorted(missing)} did not change')
    print(f'{name}: other rejections in {sorted(wrong)}', flush=True)
    killed(SELF, name, CHECK)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--only', action='append', default=[], choices=sorted(MUTANTS))
    args = parser.parse_args(argv)
    os.chdir(ROOT)
    if args.self_test:
        print(f'fast-math mutant self-test: {len([mutated(name) for name in MUTANTS])}')
        return
    for name in args.only or MUTANTS:
        check(name)


if __name__ == '__main__':
    main()
