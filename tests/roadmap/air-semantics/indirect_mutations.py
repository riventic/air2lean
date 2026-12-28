#!/usr/bin/env python3
"""Mutants of the calls through a function pointer (`Air2Lean/SemIndirect.lean`, V01); Q02,
docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/indirect_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change of which function an address is (`Program.fnAt`, `Program.fnTable`),
or of which calls are outside the semantics (`Program.fnTypeReason`). The runner is mutations.py's: the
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
    'fn-other-address-stuck': one('then ExceptT.mk none else throw .illegal\n',
                                  'then ExceptT.mk none else ExceptT.mk none\n',
                                  'fn.signature fn.offset fn.data fn.null fn.address fn.dangling'),
    'fn-open-interface-illegal': one('if f.openFnTys.contains tn then ExceptT.mk none',
                                     'if false then ExceptT.mk none', 'fn.open.other'),
    'fn-converted-called': one('  if p.converts tn then none else\n', '  if false then none else\n', 'fn.converted'),
    # A function that the export cut at the `std.Io` interface.
    'fn-cut-called': one('if f.ioModel == .translated && (p.lookup name).isNone then none else some name',
                         'some name', 'fn.cut'),
    'fn-cut-stuck': one('| some none => throw .illegal', '| some none => ExceptT.mk none', 'fn.cut'),
    'fn-reason-outside-dropped': one('if table.all fun (_, name) => name.all fun n => (p.lookup n).isSome then none',
                                     'if true then none', 'fn.reason.gone'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/indirect_mutations.py'
mutations.GROUPS = {'fn': ('Air2Lean/SemIndirect.lean', 'tests/roadmap/air-semantics/SemArms.lean')}
mutations.COMPILED = ['Air2Lean/SemIndirect.lean']
mutations.MUTANTS = {name: ('fn', mutant) for name, mutant in FUNCTIONS.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
