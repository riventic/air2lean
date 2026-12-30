#!/usr/bin/env python3
"""Designated mutants of the flagged region analysis, of the model and of a translation (F03, docs/mutation-map.md).

    mutations.py [--only NAME]...   run under scripts/build-guard.py, after `lake build air2lean`
    mutations.py --self-test        check every anchor

Each mutant drops one way in which a computed float reaches a region, or another rejection
(Air2Lean/FastMath.lean). The changed module is built alone in front of the built library
(scripts/lean_mutant.py `shadow`), and the interpreted translator must then report other regions for the
named functions of regions.zig.

A mutant of MODEL changes the model or a rule, one of GENERATED the generated dot product; the named theorem
of the file, or of the proofs over the translation, no longer elaborates.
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
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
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
OPS, RULES = Path('ZigLean/Float/FastOps.lean'), Path('ZigLean/Sep/Fsym/FastFloat.lean')
OPS_PROOFS = ROOT / 'ZigLean/Float/FastOpsLemmas.lean'
# name -> (file, old, new, the theorems that must fail: of OPS_PROOFS for a change of OPS, else of the file)
MODEL = {
    # An operand that is NaN or infinite is no longer `.illegal`.
    'model-guard-dropped': (OPS, 'if e.Fits then pure e else throw .illegal', 'pure e', ['Float.fastFit_of_not_finite']),
    # Every use sees the strict result.
    'model-observe-strict': (OPS, 'if w ≠ 0 ∧ e.Permitted r then r else e.eval', 'if False then r else e.eval',
                             ['exists_pick', 'pick_permitted']),
    # The rule names the strict result.
    'rule-observe-strict': (RULES, '(Float.fastObserve e) (fun r => ⟪e.Permitted r⟫ ⋆ P)',
                            '(Float.fastObserve e) (fun r => ⟪r = e.eval⟫ ⋆ P)', ['fastObserve']),
    # The rule of a vector sum asks nothing of its lanes.
    'rule-lanes-unguarded': (RULES, 'vecFastAdd (h : ∀ i (hi : i < n), (FExpr.add a.lanes[i] b.lanes[i]).Fits)',
                             'vecFastAdd (h : ∀ i (hi : i < n), (FExpr.add a.lanes[i] b.lanes[i]).Fits ∨ True)',
                             ['vecFastAdd']),
}
GEN = Path('FastMath/V0_17_1/Gen.lean')
PROOFS = HERE / 'FastMath/V0_17_1/Proofs.lean'
# name -> (old, new, the declarations of PROOFS that must fail) over the generated dot product.
GENERATED = {
    # The use of the sum is its strict result: the strict statement, a negative example, becomes provable.
    'generated-observe-strict': ('Zig.callM (Zig.Float.fastObserve i40)', 'pure (Zig.FExpr.eval i40)', ['strict_unprovable']),
    # The product is rounded before it enters the sum.
    'generated-strict-product': ('Zig.Float.fastMul i56 i57', 'pure (Zig.FExpr.leaf (Zig.Float.mul i29 i30))', ['dot_total']),
}


ALL = [*MUTANTS, *MODEL, *GENERATED]


def mutated(name):
    if name in MODEL:
        file, old, new, _ = MODEL[name]
        file = ROOT / file
    elif name in GENERATED:
        (old, new, _), file = GENERATED[name], HERE / GEN
    else:
        (old, new, _), file = MUTANTS[name], ROOT / MODULE
    return edit(file.read_text(encoding='utf-8'), [(old, new)], name)


def check_elaboration(name, tmp):
    """A mutant of MODEL or GENERATED."""
    if name in MODEL and MODEL[name][0] == OPS:
        source, dirs, broken = OPS_PROOFS, [Path(tmp) / 'lib'], MODEL[name][3]
        shadow(ROOT / '.lake/build/lib/lean', OPS, dirs[0])
        build_gen(name, dirs[0], OPS, mutated(name), dirs[0])
    elif name in MODEL:
        source, dirs = Path(tmp) / f'{name}.lean', []
        source.write_text(mutated(name), encoding='utf-8')
        broken = MODEL[name][3]
    else:
        source, dirs, broken = PROOFS, [Path(tmp) / 'lib'], GENERATED[name][2]
        shadow(ROOT / 'tests/roadmap/.lake/build/lib/lean', GEN, dirs[0])
        build_gen(name, dirs[0], GEN, mutated(name), dirs[0])
    reject(name, *run([source], *dirs), source, broken)


def check(name):
    with tempfile.TemporaryDirectory(prefix='air2lean-regions-mutant-') as tmp:
        if name not in MUTANTS:
            check_elaboration(name, tmp)
            killed(SELF, name, CHECK)
            return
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
    parser.add_argument('--only', action='append', default=[], choices=sorted(ALL))
    args = parser.parse_args(argv)
    os.chdir(ROOT)
    if args.self_test:
        print(f'fast-math mutant self-test: {len([mutated(name) for name in ALL])}')
        return
    for name in args.only or ALL:
        check(name)


if __name__ == '__main__':
    main()
