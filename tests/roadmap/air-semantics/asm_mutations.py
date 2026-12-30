#!/usr/bin/env python3
"""Mutants of the assembly blocks of the interpreter (`Air2Lean/SemAsm.lean`, `Air2Lean/SemAsmIsa.lean`,
`Sem.asmOps`, `Sem.asmStep`; V01) and of the certificates' rule for a local that a block writes
(`Air2Lean/Certificate.lean`; V02);
Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/asm_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change: a step of the wrapper of a block (an output, a memory operand, a region,
the aliasing guard, an environment read), or what the instruction model is asked (the operands' order, the fault,
the clobbers). The runner is mutations.py's: the mutated module must build in a check tree, and then
`SemArms.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/SemAsm.lean, and the SemArms checks that must fail.
WRAPPER = {
    # The parameters of the block: the inputs, then the old values of the read-write outputs.
    'asm-old-values-first': one('let params := (ins.map fun i => (i.ty, i.value)) ++ (outs.zip olds).map fun (o, v) => (o.ty, v)',
                                'let params := ((outs.zip olds).map fun (o, v) => (o.ty, v)) ++ ins.map fun i => (i.ty, i.value)',
                                'asm.a64.readwrite'),
    # An output that is not stored.
    'asm-output-not-stored': one('asmStore O (outs.zip news)', 'asmStore O []',
                                 'asm.mem.output asm.mem.readwrite asm.local.memory.low'),
    # Without the locations behind pointers, two memory operands may be one place.
    'asm-alias-unchecked': one('asmGuard entry.regions.isEmpty locs', 'asmGuard entry.regions.isEmpty []', 'asm.mem.alias'),
    'asm-region-alias-unchecked': one('(locs ++ writes ++ reads)', '(locs ++ writes)', 'asm.region.overlap'),
    'asm-region-not-written': one('asmWriteRegions (writes.zip r.written)', 'asmWriteRegions []',
                                  'asm.region.write asm.region.read asm.region.outside'),
    # A pointer output that stays where it was.
    'asm-pointer-not-moved': one('Zig.Asm.movePtr p (x.setWidth 64)', 'Zig.Asm.movePtr p 0', 'asm.region.pointer'),
    'asm-env-words-swapped': one('({ outs := · }) <$> asmEnv outBits', '({ outs := ·.reverse }) <$> asmEnv outBits.reverse',
                                 'asm.env.first asm.env.second'),
    'asm-env-any-system': one('entry.os.isEmpty || entry.os.contains dialect.os', 'true', 'asm.env.a64.os'),
}

# The same of Air2Lean/SemAsmIsa.lean.
BLOCK = {
    'asm-operands-reversed': one('.map (b.out vals) }', '.map (b.out vals.reverse) }', 'asm.a64.order asm.a64.readwrite'),
    # Without the rule of the backends (premise ASM-08) a block runs that the translator refuses.
    'asm-backend-unchecked': one('  | .ok b => match checkAsmIsaBackend (some s.dialect) s.source s.outputs s.inputs b with\n    | .ok _',
                                 '  | .ok b => match (.ok () : Except String Unit) with\n    | .ok _', 'asm.backend'),
    'asm-fault-dropped': one('Zig.Asm.isaFault (b.fault vals)', 'Zig.Asm.isaFault none', 'asm.fault'),
    # The translator refuses a block that writes a register which it does not name.
    'asm-clobber-unchecked': one('s.inBits s.clobbers s.regions', 's.inBits (s.clobbers.push "x17") s.regions',
                                 'asm.a64.clobber.missing'),
}

# The interpreter's values as operands (`Sem.asmOps`).
VALUES = {
    # The translator has no register for an integer of more than 64 bits.
    'asm-wide-integer': one(' || asmTyBits f.types t > 64 && (asmVecLanes? f.types t).isNone', '', 'asm.wide'),
}

# Outputs that are locals without an address (`Sem.asmStep`), and which locals those are.
LOCALS = {
    'asm-local-not-written': one('    modify (·.setCell k w)\n    asmWrites f rest', '    asmWrites f rest',
                                 'asm.local asm.outputs.stored asm.region.count'),
    'asm-local-write-whole': one('cellWrite f pt ((← get).cells k) (some v) path)', 'cellWrite f pt ((← get).cells k) (some v) [])',
                                 'asm.local.field asm.local.fields'),
    'asm-local-read-whole': one('.cell (cellRead f t (cells c.1) c.2.2)', '.cell (cellRead f t (cells c.1) [])',
                                'asm.local.field.readwrite'),
    'asm-local-outputs-swapped': one('((asmCells f env i.op).zip r.2)', '((asmCells f env i.op).zip r.2.reverse)',
                                     'asm.local.fields asm.a64.outputs.high asm.local.memory.high'),
    # The order of two writes of a block to one place is not fixed.
    'asm-local-alias-unchecked': one('if asmApart ((asmCells f env i.op).filterMap id) then', 'if true then', 'asm.local.alias'),
    # A written local that becomes a block, and one whose address the block gets that does not.
    'asm-local-block': one('outs.toList.all (fun o => o.ref.all (placeUse a))', 'outs.toList.all (fun o => o.ref.all (clearOf a))',
                           'reg.class.asm.out reg.class.asm.out.field asm.local'),
    'asm-local-input-ignored': one('(placeUse a)) && ins.toList.all fun o => o.ref.all (clearOf a)', '(placeUse a))',
                                   'reg.class.asm.in reg.class.asm.out.in'),
    # A read-only copy that a block writes.
    'asm-copy-written': one('  | .asm _ _ _ outs ins => (outs.toList ++ ins.toList).all fun o => o.ref.all (clearOf b)\n', '',
                            'copy.class.asm.out'),
}

# What sets a register local for a certificate (`Certificate.setBy`, `Certificate.localsReason`).
RULES = {
    'asm-readwrite-sets': one('if o.isReadWrite then none else part r', 'part r', 'asm.readwrite asm.readwrite.undef'),
    'asm-output-sets-nothing': one('if o.isReadWrite then none else part r', '(none : Option (List Nat))', 'asm undef.asm fields.asm'),
    'undef-keeps-set': one('set := set.filter (!path.isPrefixOf ·)', 'set := set', 'fields.undef.one fields.undef.whole'),
    'undef-after-set': one('| .store (.inst p) (.undef _) => parts.contains p', '| .store (.inst p) (.undef _) => parts.contains p && false',
                           'undef.after undef.after.nested fields.undef.after'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/asm_mutations.py'
mutations.GROUPS = {'wrapper': ('Air2Lean/SemAsm.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'block': ('Air2Lean/SemAsmIsa.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'values': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'locals': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'rules': ('Air2Lean/Certificate.lean', 'tests/roadmap/air-semantics/LocalReasons.lean')}
mutations.COMPILED = list(dict.fromkeys(source for source, _ in mutations.GROUPS.values()))
mutations.MUTANTS = {name: (group, mutant) for group, family in (('wrapper', WRAPPER), ('block', BLOCK), ('values', VALUES),
                                                      ('locals', LOCALS), ('rules', RULES)) for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
