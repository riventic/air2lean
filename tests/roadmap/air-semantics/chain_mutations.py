#!/usr/bin/env python3
"""Mutants of the chain from the exported function to the canonical one (`Air2Lean/CanonChain.lean`, V02);
Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/chain_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant lets a link of the chain hold without its condition. The runner is mutations.py's: the module
must not build, and must fail in the declaration that the mutant names. The mutants of the evaluated data (the
exported body, the steps, the relation, the policies, the names) are test_lean.py's (`raw-*`).
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of CanonChain.lean, and the declaration whose proof it breaks.
CHAIN = {
    # A renaming that need not be injective.
    'chain-rename-unchecked': one('  | .rename to back bound, _ => to.inverse back bound\n', '  | .rename .., _ => true\n',
                                  '', proof=['bound']),
    # A copy forwarded without the obligation of its theorem.
    'chain-copies-unchecked': one('  | .copies gone, f => Copies.fwdOk gone.contains f\n', '  | .copies .., _ => true\n',
                                  '', proof=['bound']),
    # The rewrites up to `≼` as if they kept every run.
    'chain-drop-as-eq': one('  | .drop .. | .sink _ => .ub\n', '  | .drop .. | .sink _ => .eq\n', '', proof=['bound']),
    # A chain that goes on past a step whose obligation fails.
    'chain-skips-obligation': one('if s.rel.within r && s.ok f then chain', 'if s.rel.within r then chain',
                                  '', proof=['chain_bound']),
    # A name that a body calls, no panic handler, no OS row and not closed over.
    'chain-names-open': one('(cs.all fun c => called.any (Eval.sameName c) || (panicOf? c).isSome || (osFn? c).isSome) = true',
                            'cs.all (fun _ => true) = true', '', proof=['closed_of_calls']),
    # A call through a pointer that can reach a function outside the names.
    'chain-pointers-open': one('(ptrs = false ∨ (p.fnTargets f).all called.contains = true)', '(ptrs = false ∨ ptrs = true)',
                               '', proof=['closed_of_calls']),
    # Two programs whose functions have other types: another function behind a pointer.
    'chain-shell-without-types': one('def shell (f : Func) : Func := f.withBody #[] {}',
                                     'def shell (f : Func) : Func := { f.withBody #[] {} with types := #[] }',
                                     '', proof=['fnLookup_shell']),
    # Two programs whose calls of an open type have other result types.
    'chain-open-calls-unchecked': one('''∨
      sameCalls (openKeyK (openTys p)) q.funcs.toList p.funcs.toList = true ∧''', '∨ True ∧', '', proof=['openCall_of_shells']),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/chain_mutations.py'
mutations.GROUPS = {'chain': ('Air2Lean/CanonChain.lean', mutations.LINES)}
mutations.COMPILED = ['Air2Lean/CanonChain.lean']
mutations.MUTANTS = {name: ('chain', mutant) for name, mutant in CHAIN.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
