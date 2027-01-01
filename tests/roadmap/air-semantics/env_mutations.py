#!/usr/bin/env python3
"""Mutants of the interpreter's steps on a program's environment (V01); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/env_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of the declared device or of the blocks that are its events
(`Air2Lean/ProgramEnv.lean`), or of a step on the device or on the answers of the operating system, its lift into a body
and its coverage (`Air2Lean/Sem.lean`). The runner is mutations.py's: the mutated module must build in a check tree, and
then `SemEnvArms.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/ProgramEnv.lean, and the SemEnvArms checks that must fail.
ENV = {
    'env-device-write-readable': one('  | .write => .write\n', '  | .write => .readWrite\n', 'env.device env.load.direction'),
    'env-asm-any-declared': one('op.isDeclaredAsm device && isVolatile &&', 'device.isSome && isVolatile &&',
                                'env.asm.constraint env.asm.clobbers'),
    'env-asm-pure-event': one('op.isDeclaredAsm device && isVolatile &&', 'op.isDeclaredAsm device && (isVolatile || true) &&',
                              'env.asm.pure env.asm.pure.coverage'),
    'env-asm-memory-event': one('!clobbers.contains "memory" &&', '(!clobbers.contains "memory" || true) &&',
                                'env.asm.memory env.asm.memory.coverage'),
}

# The same for Air2Lean/Sem.lean.
STEPS = {
    # An access of a device does not stop a concurrent thread first.
    'env-load-not-shared': one('| .load p => deviceStep? w f env p .event fun', '| .load p => deviceStep? w f env p .address fun',
                               'env.shared.load'),
    'env-asm-not-shared': one('        some (.event (deviceAsm c.toDevice', '        some (.address (deviceAsm c.toDevice',
                              'env.shared.asm'),
    # The alignment and the width of an access.
    'env-load-align-one': one('.int s b <$> Zig.vload d b align q', '.int s b <$> (let _ := align; Zig.vload d b 1 q)',
                              'env.load.misaligned'),
    'env-store-align-one': one('Zig.vstore d b a q (←', 'Zig.vstore d b (let _ := a; 1) q (←', 'env.store.misaligned'),
    'env-any-width': one('[8, 16, 32, 64].contains r.2', '([8, 16, 32, 64].contains r.2 || true)', 'env.load.u24.coverage'),
    'env-store-dropped': one('        Zig.vstore d b a q (← StateT.lift (do (← operand f env v).asInt b))\n',
                             '        let _ := (d, b, a, q); let _ ← StateT.lift (do (← operand f env v).asInt b)\n',
                             'env.store env.store.then.load env.store.direction'),
    'env-item-count-unchecked': one('        checkCount g t k\n        deviceLoad', '        deviceLoad', 'env.item.array.past'),
    'env-item-first': one('deviceLoad d g i.ty align (itemPtr g t false size k q)',
                          'deviceLoad d g i.ty align (itemPtr g t false size (k &&& 0) q)', 'env.item env.item.array'),
    # The address of a field or an item.
    'env-field-offset-dropped': one('deviceProject d q (·.add off)', 'deviceProject d q (·.add (0 * off))', 'env.field'),
    'env-add-is-sub': one('deviceProject d q (itemPtr g t sub size k)', 'deviceProject d q (itemPtr g t (!sub) size k)',
                          'env.add env.sub'),
    'env-elem-count-unchecked': one('      let k ← StateT.lift (indexOperand f env idx)\n      checkCount g t k\n      match',
                                    '      let k ← StateT.lift (indexOperand f env idx)\n      match', 'env.elem.array.past'),
    'env-window-ignored': one('.ptr <$> Zig.ptrProjectDevice d q project', '(let _ := d; .ptr <$> Zig.ptrProject q project)',
                              'env.field env.add env.elem'),
    # A plain pointer into the registers: an access through it would be one of the memory.
    'env-field-any-result': one('match fieldPtrOffset? g t idx i.ty, f.volatileTy i.ty with',
                                'match fieldPtrOffset? g t idx i.ty, f.volatileTy i.ty || true with', 'env.field.plain'),
    # Blocks: the inputs, the result, and a block without one.
    'env-asm-inputs-dropped': one('Zig.vasm d source ins b', 'Zig.vasm d source (ins.take 0) b', 'env.asm.input'),
    'env-asm-effect-dropped': one('do Zig.vasmEffect d source ins; pure .void', 'pure .void', 'env.asm.effect'),
    # Without a contract, a step that is stuck; with one, only through `volatile` pointers.
    'env-coverage-closed': one('    if w.device.isNone then\n      ["`volatile` pointers', '    if false then\n      ["`volatile` pointers',
                               'env.load.closed.coverage env.field.closed.coverage'),
    'env-coverage-any-shape': one('    else if deviceShape f (valTy tyOf) i then []', '    else if deviceShape f (valTy tyOf) i || true then []',
                                  'env.load.bool.coverage env.field.plain.coverage'),
    'env-coverage-any-asm': one('    if asmEventShape f (valTy tyOf) i then []', '    if asmEventShape f (valTy tyOf) i || true then []',
                                'env.asm.result.bool.coverage env.asm.input.bool.coverage'),
    # The answers of the operating system.
    'env-affinity-other-size': one('Zig.Os.Linux.sched_getaffinity os pid size set', 'Zig.Os.Linux.sched_getaffinity os pid (size + 8) set',
                                   'env.affinity.size'),
    'env-affinity-any-pid': one('Zig.Os.Linux.sched_getaffinity os pid size set', 'Zig.Os.Linux.sched_getaffinity os (pid &&& 0) size set',
                                'env.affinity.pid'),
    'env-affinity-default': one('let osEnv : Option Zig.Os.Env := w.os.or', 'let osEnv : Option Zig.Os.Env := (w.os.map fun _ => default).or',
                                'env.affinity.mask env.affinity.mask.second'),
}

CHECKS = 'tests/roadmap/air-semantics/SemEnvArms.lean'
# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/env_mutations.py'
mutations.GROUPS = {'env': ('Air2Lean/ProgramEnv.lean', CHECKS), 'env-steps': ('Air2Lean/Sem.lean', CHECKS)}
mutations.COMPILED = ['Air2Lean/ProgramEnv.lean', 'Air2Lean/Sem.lean']
mutations.MUTANTS = {name: (group, mutant) for group, family in (('env', ENV), ('env-steps', STEPS))
                     for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
