#!/usr/bin/env python3
"""Mutants of the interpreter's flagged float operations (V01); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/fast_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of what a flagged operation computes (`Air2Lean/SemFast.lean`), or of its values,
types, lanes and coverage (`Air2Lean/Sem.lean`). The runner is mutations.py's: the mutated module must build in a check
tree, and then `SemFastArms.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/SemFast.lean, and the SemFastArms checks that must fail.
OPS = {
    'fast-sub-swapped': one('Zig.Float.fastSub a b', 'Zig.Float.fastSub b a', 'fast.sub', 'fast.region.exact'),
    'fast-floor-is-trunc': one('Zig.Float.fastDivFloor a b', 'Zig.Float.fastDivTrunc a b', 'fast.div.floor'),
    'fast-exact-is-quotient': one('Zig.Float.fastDivExact a b', 'Zig.Float.fastDiv a b', 'fast.div.exact.inexact'),
    'fast-mod-is-rem': one('Zig.Float.fastMod a b', 'Zig.Float.fastRem a b', 'fast.mod'),
    'fast-cmp-swapped': one('Zig.Float.fastCmp (cmp op) a b', 'Zig.Float.fastCmp (cmp op) b a', 'fast.cmp.lt.lt'),
    # A strict comparison of the strict values: no poison, no tie of zeros.
    'fast-cmp-strict': one('(← Zig.Float.fastCmp (cmp op) a b)', '(cmp op a.eval b.eval)', 'fast.cmp.zeros', 'fast.cmp.nan'),
    'fast-reduce-min-is-max': one('Zig.Float.fastReduceMin e es', 'Zig.Float.fastReduceMax e es', 'fast.reduce.min'),
    'fast-reduce-drops-lanes': one('Zig.Float.fastReduceAdd e es', 'let _ := es; Zig.Float.fastReduceAdd e []', 'fast.reduce.add'),
}

# The same for Air2Lean/Sem.lean.
ARMS = {
    # A use sees the strict result, whatever the words are.
    'fast-observe-strict': one('(← Zig.Float.fastObserve (← StateT.lift (v.asExpr fmt)))',
                               '(← StateT.lift (v.asExpr fmt)).eval', 'fast.pick', 'fast.pick.two.uses',
                               'fast.region.exact'),
    'fast-neg-dropped': one('(← Zig.Float.fastNeg (← StateT.lift (v.asExpr fmt)))', '(← StateT.lift (v.asExpr fmt))',
                            'fast.neg', 'fast.neg.nan'),
    'fast-int-unchecked': one('if safe then Zig.Float.fastToIntSafe s w e else', 'if false && safe then Zig.Float.fastToIntSafe s w e else',
                              'fast.to.int.safe.range'),
    # The lanes of the second operand in the place of the first's.
    'fast-lanes-swapped': one('(xs.zip ys).mapM fun p => k p.1 p.2', '(xs.zip ys).mapM fun p => k p.2 p.1',
                              'fast.lanes.rem', 'fast.lanes.cmp'),
    'fast-bin-any-result': one('          | _ => exprTy? f d == some fmt)\n', '          | _ => true)\n',
                               'fast.stuck.result.float', 'fast.stuck.result.format'),
    'fast-bin-any-lanes': one('exprTy? f c\' == some fmt && m == n &&', 'exprTy? f c\' == some fmt &&',
                              'fast.stuck.result.lanes'),
    'fast-neg-any-format': one('  | .neg => ok (exprTy? f c) fun fmt => m == n && exprTy? f d == some fmt\n',
                               '  | .neg => ok (exprTy? f c) fun _ => m == n && (exprTy? f d).isSome\n',
                               'fast.stuck.neg.format'),
    'fast-observe-any-format': one('  | .observe => ok (exprTy? f c) fun fmt => m == n && floatTy? f d == some fmt\n',
                                   '  | .observe => ok (exprTy? f c) fun _ => m == n && (floatTy? f d).isSome\n',
                                   'fast.stuck.observe.format'),
    # An undefined local of a region is stuck, where Zig has an unspecified value.
    'fast-undef-no-bits': one('(exprTy? f (lanedTy? f t).2).isSome || (layoutOf f t).any', '(layoutOf f t).any',
                              'fast.local.undefined', 'fast.local.lanes.undefined'),
    # The coverage: an expression with an instruction that has no meaning on it.
    'fast-coverage-types': one('      fastBinTys? f op ta tb i.ty).isSome) types\n',
                               '      fastBinTys? f op ta tb i.ty).isSome || true) types\n',
                               'fast.stuck.floats.coverage', 'fast.stuck.operands.format.coverage'),
    'fast-coverage-block-local': one('|| isCell i.id || copyAlloc f i.id i.ty) inBlock', '|| isCell i.id || true) inBlock',
                                     'fast.stuck.local.block.coverage'),
    'fast-coverage-strict-op': one('  | op => need (!(isExpr i.ty ||', '  | op => need (true || !(isExpr i.ty ||',
                                   'fast.stuck.strict.add.coverage', 'fast.stuck.strict.reduce.coverage'),
}

CHECKS = 'tests/roadmap/air-semantics/SemFastArms.lean'
# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/fast_mutations.py'
mutations.GROUPS = {'fast-ops': ('Air2Lean/SemFast.lean', CHECKS), 'fast-arms': ('Air2Lean/Sem.lean', CHECKS)}
mutations.COMPILED = ['Air2Lean/SemFast.lean', 'Air2Lean/Sem.lean']
mutations.MUTANTS = {name: (group, mutant) for group, family in (('fast-ops', OPS), ('fast-arms', ARMS))
                     for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
