#!/usr/bin/env python3
"""Mutants of the calls through a function pointer (`Air2Lean/SemIndirect.lean`, V01) and of the C-ABI
conversions of a call (`Sem.abiConv`, `Sem.callFn`), and of the calls of an open interface's environment
(`Sem.openCall`); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/indirect_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of which function an address is (`Program.fnAt`, `Program.fnTable`),
of which calls are outside the semantics (`Program.fnTypeReason`), or of what a converted call passes and
returns. The runner is mutations.py's: the
mutated module must build in a check tree, and then `SemArms.lean` must fail every check that the mutant
names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/SemIndirect.lean, and the SemArms checks that must fail.
FUNCTIONS = {
    'fn-signature-unchecked': one('(p.fnRows.filter (·.1 == tn)).mapM', '(p.fnRows.filter (fun _ => true)).mapM',
                                  'fn.signature'),
    'fn-offset-unchecked': one('match (if q.off == 0 then q.block else none).bind',
                               'match (if true then q.block else none).bind', 'fn.offset'),
    'fn-other-address-stuck': one('      else throw .illegal\n', '      else ExceptT.mk none\n',
                                  'fn.signature fn.offset fn.data fn.null fn.address fn.dangling'),
    'fn-open-interface-illegal': one('      if f.openFnTys.contains tn then if p.isOpen tn',
                                     '      if false then if p.isOpen tn', 'fn.open.other open.env open.env.data'),
    'open-name-unchecked': one('(·.openFnTys.contains tn) && (p.lookup tn).isNone &&', '(·.openFnTys.contains tn) &&',
                               'open.name'),
    # A pointer that an extern call converted to the call's type.
    'fn-converted-dropped': one('(taken ++ p.funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap (·.fnRow? taken)).eraseDups',
                                'taken.eraseDups', 'fn.converted ab.via ab.via.second ab.result.via'),
    'fn-converted-untaken-illegal': one('c.via.map fun tn => (tn, some c.callee, (taken.find? (·.2.1 == some c.callee)).bind (·.2.2))',
                                        'c.via.bind fun tn => (taken.find? (·.2.1 == some c.callee)).map fun r => (tn, r.2)',
                                        'fn.converted.untaken'),
    # A function that the export cut at the `std.Io` interface.
    'fn-cut-called': one('if f.ioModel == .translated && (p.lookup name).isNone then none else some name',
                         'some name', 'fn.cut'),
    'fn-cut-stuck': one('| some none => throw .illegal', '| some none => ExceptT.mk none', 'fn.cut'),
    'fn-reason-outside-dropped': one('  if names.any fun n => (p.lookup n).isNone && !p.isModel n then',
                                     '  if false then', 'fn.reason.gone'),
    # A registry model behind its address.
    'fn-reason-model-type-dropped': one('else if models.any fun n => (p.callRet? n).isNone then', 'else if false then',
                                        'fn.reason.model.auto'),
    'fn-reason-model-bytes-dropped': one('else if !models.isEmpty && names.any fun n => (p.lookup n).any (·.carries) then',
                                         'else if false then', 'fn.reason.model.bytes'),
    'fn-reason-model-cut-dropped': one('if p.cutsModel tn then', 'if false then', 'fn.reason.model.cut'),
}
# name -> the edit of Air2Lean/Program.lean about the type of a model's calls, and the checks.
RESULTS = {
    'model-signature-dropped': one('p.directRet? name <|> p.takenRet? name', 'p.directRet? name',
                                   'fn.model fn.model.open fn.reason.model'),
}
# name -> the edit of Air2Lean/Memory.lean about a function type's exported result, and the checks.
SIGNATURES = {
    'model-signature-other-type': one('| some (.other n) => n == tn | _ => false).bind', '| some (.other _) => true | _ => false).bind',
                                      'fn.model fn.model.open'),
    'model-signature-part-type': one('    | some (.other _) | none => false', '    | some (.other _) => true\n    | none => false',
                                     'fn.model.whole'),
    'model-signature-part-pointer': one('(layouts[t]?.bind (·.ptrAlign)).isSome', 'true', 'fn.model.pointer'),
}
# name -> the edit of Air2Lean/Sem.lean, and the checks.
CONVERSIONS = {
    'abi-null-admitted': one('nonNull := c.nonNull, align', 'nonNull := false, align',
                             'abi.opt.plain.null abi.nullable.plain.null ab.direct.null ab.via.null'),
    'abi-alignment-dropped': one('align := c.align, sentinel :=', 'align := 1, sentinel :=', 'abi.align.off'),
    'abi-sentinel-dropped': one('sentinel := c.sentinel.map (BitVec.ofNat 8)', 'sentinel := none', 'abi.sentinel.none'),
    'abi-form-kept': one('if c.dst == .optional then .ofOpt', 'if false then .ofOpt', 'abi.nullable.opt abi.nullable.opt.null'),
    'abi-arguments-unconverted': one('liftMem (abiArgs a 0 vs)', 'liftMem (pure vs)', 'ab.direct ab.direct.null ab.via.null'),
    'abi-argument-index': one('abiArgs a (k + 1) vs', 'abiArgs a k vs', 'ab.direct.second'),
    'abi-result-unconverted': one('liftMem (abiConv? a.ret r)', 'liftMem (pure r)', 'ab.result ab.result.null'),
    'abi-pointer-call-unconverted': one('callFn c (c.func.viaTy? (operandTy env callee)) name vs',
                                        'callFn c none name vs', 'ab.via ab.via.null ab.result.via'),
}# name -> the edit of Air2Lean/Sem.lean about the environment's functions, and the checks.
ENVIRONMENT = {
    'open-pointer-dropped': one('c.call tn (.ptr q :: vs)', 'c.call tn vs', 'open.env open.env.data'),
    'open-arguments-dropped': one('c.call tn (.ptr q :: vs)', 'c.call tn [.ptr q]', 'open.env open.env.data'),
    'open-type-unchecked': one('ConcM.liftMem (openValue p tn v)', 'ConcM.liftMem (pure v)', 'open.env.type'),
}

# mutations.py's runner over these families alone.
mutations.SELF = 'tests/roadmap/air-semantics/indirect_mutations.py'
ARMS = 'tests/roadmap/air-semantics/SemArms.lean'
mutations.GROUPS = {'fn': ('Air2Lean/SemIndirect.lean', ARMS), 'abi': ('Air2Lean/Sem.lean', ARMS),
                    'ret': ('Air2Lean/Program.lean', ARMS), 'sig': ('Air2Lean/Memory.lean', ARMS)}
mutations.COMPILED = [source for source, _ in mutations.GROUPS.values()]
mutations.MUTANTS = {**{name: ('fn', mutant) for name, mutant in FUNCTIONS.items()},
                     **{name: ('abi', mutant) for name, mutant in {**CONVERSIONS, **ENVIRONMENT}.items()},
                     **{name: ('ret', mutant) for name, mutant in RESULTS.items()},
                     **{name: ('sig', mutant) for name, mutant in SIGNATURES.items()}}


if __name__ == '__main__':
    sys.exit(mutations.main())
