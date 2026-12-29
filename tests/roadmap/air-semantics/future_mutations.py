#!/usr/bin/env python3
"""Mutants of the interpreter's `Io.async` and `Io.Future` (V01); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/future_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of the value of a future or of its calls (`Air2Lean/Sem.lean`), or of its task
in the interpreter's dispatcher (`Air2Lean/SemTree.lean`). The runner is mutations.py's: the mutated module must
build in a check tree, and then `SemArms.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/Sem.lean, and the SemArms checks that must fail.
FUTURES = {
    'future-async-policy-ignored': one('    if choice = 1 then pure none\n', '    if choice = 7 then pure none\n',
                                       'bound.future.unawaited'),
    'future-async-eager-result-dropped': one('pure (futureVal { task := none, result := some r })',
                                             'let _ := r; pure (futureVal { task := none, result := none })',
                                             'bound.future.await'),
    'future-async-id-unwritten': one('        Zig.callMC (Zig.store 8 slot tid)\n', '        let _ := tid\n', 'bound.future.await'),
    'future-await-cancels': one('do @Zig.awaitC Tgt Frame Value e', 'do @Zig.cancelC Tgt Frame Value e',
                                'bound.future.await.no.cancel'),
    'future-cancel-awaits': one('do @Zig.cancelC Tgt Frame Value e', 'do @Zig.awaitC Tgt Frame Value e', 'bound.future.cancel'),
    'future-mem-any-width': one('  if f.dialect.ptrBytes == 8 then\n    (e.map futureEnc)', '  if true then\n    (e.map futureEnc)',
                                'handle.mem.future.w32'),
    'valok-future-result-unchecked': one('      | .aggCons _ (.aggCons (.optSome x) _) => valOkIn f n c x\n',
                                         '      | .aggCons _ (.aggCons (.optSome x) _) => let _ := (n, c, x); true\n',
                                         'bound.arg.future.result.wrong'),
    'valok-future-any-handle': one('  | .future _, .aggCons (.handle (.future _)) (.aggCons .optNone .aggNil) => true\n',
                                   '  | .future _, .aggCons (.handle _) (.aggCons .optNone .aggNil) => true\n',
                                   'bound.arg.future.task.wrong'),
}

# The same for Air2Lean/SemTree.lean: the task's head against the program, and its last step.
TASKS = {
    'future-task-head-unchecked': one('  | some w, some f => instBEqFunc.beq w f.noBody\n', '  | some _, some _ => true\n',
                                      'bound.future.head.other'),
    'future-task-result-dropped': one('then @Zig.Future.complete Value e slot r\n',
                                      'then let _ := (e, slot); pure ()\n', 'bound.future.await'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/future_mutations.py'
mutations.GROUPS = {'futures': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'tasks': ('Air2Lean/SemTree.lean', 'tests/roadmap/air-semantics/SemArms.lean')}
mutations.COMPILED = ['Air2Lean/Sem.lean', 'Air2Lean/SemTree.lean']
mutations.MUTANTS = {name: (group, mutant) for group, family in (('futures', FUTURES), ('tasks', TASKS))
                     for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
