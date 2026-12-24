#!/usr/bin/env python3
"""Designated mutants of the routes of the float operations (F02, docs/mutation-map.md).

    mutations.py [--jobs N] [--only NAME]...   run under scripts/build-guard.py, after `lake build
                                               ZigLean.Float Air2Lean.Air.FloatRoutes`; N mutants at a time
                                               (default 4, about 1.5 GiB each)
    mutations.py --self-test                   check every anchor

Each mutant gives an operation one route where a build may have several, in the translator's table
(Air2Lean/Air/FloatRoutes.lean) or in the library. The changed module is built alone in front of the
built library (scripts/lean_mutant.py `shadow`), then Routes.lean must fail: every error lies in
Routes.lean and one in each named check.

Not here, because no operand is known on which the route has a value of its own: the helper with
exchanged factors, a division's multiplication by the reciprocal, and the `f16` routes of
`Dialect.mulAddRoutes?` with one operation folded. aarch64-abi/test_mul_add.py and the generated
code of examples/floatops check that the translator emits them.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = 'tests/roadmap/float-routes/mutations.py'
CHECK = 'tests/roadmap/float-routes/check.sh'
FIXTURE = HERE / 'Routes.lean'
TABLE = Path('Air2Lean/Air/FloatRoutes.lean')
OPS, ROUTES = Path('ZigLean/Float/Ops.lean'), Path('ZigLean/Float/Routes.lean')
TARGET_OPS = Path('ZigLean/Float/TargetOps.lean')
# name -> (module, old, new, the checks of Routes.lean that fail)
MUTANTS = {
    # The default of the table: an operation without a row has one route.
    'routes-default-one': (TABLE, 'r.bits.contains bits && r.ops.contains op\n',
                           'r.bits.contains bits && r.ops.contains op || true\n',
                           ['tableIsRecord', 'failsClosed', 'unrecordedHasRoutes']),
    # The same only for a build that has no row at all.
    'routes-unrecorded-build-one': (
        TABLE, 'r.bits.contains bits && r.ops.contains op\n',
        'r.bits.contains bits && r.ops.contains op ||\n    !HelperRow.all.any fun r => '
        'r.backend == d.backendKind && r.targets.contains (d.arch, d.os)\n',
        ['failsClosed', 'unrecordedHasRoutes']),
    # A row counts for every version, backend, target, format or operation.
    'routes-any-version': (TABLE, 'r.versions.contains d.version && ', '', ['tableIsRecord', 'failsClosed']),
    'routes-any-backend': (TABLE, 'r.backend == d.backendKind && ', '', ['tableIsRecord', 'failsClosed']),
    'routes-any-target': (TABLE, 'r.targets.contains (d.arch, d.os) &&\n', 'true &&\n',
                          ['tableIsRecord', 'failsClosed']),
    'routes-any-format': (TABLE, 'r.bits.contains bits && ', '', ['tableIsRecord', 'failsClosed']),
    'routes-any-operation': (TABLE, ' && r.ops.contains op\n', '\n', ['tableIsRecord', 'failsClosed']),
    # A row without the generated code: LLVM folds the aarch64-linux `f128` `*`.
    'routes-row-without-evidence': (
        TABLE, '{ targets := [linux "aarch64"] ++ wasm, bits := [128], ops := [.sqrt], source',
        '{ targets := [linux "aarch64"] ++ wasm, bits := [128], ops := [.sqrt, .mul], source',
        ['tableIsRecord', 'failsClosed']),
    # An operation whose helper is not IEEE is left out.
    'routes-operation-left-out': (TABLE, '.conv16, 80 | .conv16, 128 => rt\n', '.conv16, 80 => rt\n',
                                  ['noRouteLeftOut']),
    'routes-mul-left-out': (TABLE, '    | .mul, 128 | .div, 128', '    | .div, 128',
                            ['unrecordedHasRoutes', 'noRouteLeftOut']),
    # Two routes with different values give the first one's.
    'routes-first-value': (OPS, '  then pure v else throw .unspecified\n', '  then pure v else pure v\n',
                           ['routesOfF80MulAdd']),
    # The exact result of a folded operation is no route.
    'routes-muladd-exact-dropped': (TARGET_OPS, 'pure (Float.fmaExact a b c) :: others.map', 'others.map',
                                    ['routesOfF80MulAdd']),
    'routes-mul-exact-dropped': (ROUTES, '[pure (Float.mulRt b a), pure (Float.mul a b)]',
                                 '[pure (Float.mulRt b a)]', ['routesOfMul']),
    'routes-rem-exact-dropped': (ROUTES, '  Float.agree (Float.remRtChk a b) [Float.remChk a b]\n',
                                 '  Float.agree (Float.remRtChk a b) []\n', ['routesOfRem']),
    # `f80` to `f128` to `f16` is one conversion only at run time.
    'routes-conv-merge-dropped': (ROUTES, 'then [Float.convRtChk fmt2 narrow] else []', 'then [] else []',
                                  ['routesOfConv']),
}


def mutated(name):
    module, old, new, _ = MUTANTS[name]
    return module, edit((ROOT / module).read_text(encoding='utf-8'), [(old, new)], name)


def check(name):
    with tempfile.TemporaryDirectory(prefix='air2lean-routes-mutant-') as tmp:
        target = Path(tmp) / 'lib'
        module, text = mutated(name)
        shadow(ROOT / '.lake/build/lib/lean', module, target)
        build_gen(name, target, module, text, target)
        rc, out = run([FIXTURE], target)
    reject(name, rc, out, FIXTURE, MUTANTS[name][3])
    killed(SELF, name, CHECK)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--only', action='append', default=[], choices=sorted(MUTANTS))
    args = parser.parse_args(argv)
    if args.self_test:
        print(f'float-routes mutant self-test: {len([mutated(name) for name in MUTANTS])}')
        return
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, args.only or MUTANTS))


if __name__ == '__main__':
    main()
