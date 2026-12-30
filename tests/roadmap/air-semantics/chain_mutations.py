#!/usr/bin/env python3
"""Mutants of the chain from the exported function to the canonical one (`Air2Lean/CanonStep.lean`,
`Air2Lean/CanonChain.lean`, V02); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/chain_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant lets a link of the chain hold without its condition. The runner is mutations.py's: CanonChain.lean
must not build, and must fail in the declaration that the mutant names. CanonStep.lean has definitions only: a
mutant of it builds, and CanonChain.lean fails over it. The mutants of the evaluated data (the
exported body, the steps, the relation, the policies, the names) are test_lean.py's (`raw-*`).
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_mutant  # noqa: E402
import mutations  # noqa: E402
from mutations import one  # noqa: E402

STEP_SOURCE = 'Air2Lean/CanonStep.lean'
CHAIN_SOURCE = 'Air2Lean/CanonChain.lean'

# name -> the edit of CanonStep.lean, and the declaration of CanonChain.lean whose proof it breaks.
STEP = {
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
    # Two programs whose functions have other types: another function behind a pointer.
    'chain-shell-without-types': one('def shell (f : Func) : Func := f.withBody #[] {}',
                                     'def shell (f : Func) : Func := { f.withBody #[] {} with types := #[] }',
                                     '', proof=['fnLookup_shell']),
}

# name -> the edit of CanonChain.lean, and the declaration whose proof it breaks.
CHAIN = {
    # A name that a body calls, no panic handler, no OS row and not closed over.
    'chain-names-open': one('(cs.all fun c => called.any (Eval.sameName c) || (panicOf? c).isSome || (osFn? c).isSome) = true',
                            'cs.all (fun _ => true) = true', '', proof=['closed_of_calls']),
    # A call through a pointer that can reach a function outside the names.
    'chain-pointers-open': one('(ptrs = false ∨ (p.fnTargets f).all called.contains = true)', '(ptrs = false ∨ ptrs = true)',
                               '', proof=['closed_of_calls']),
    # Two programs whose calls of an open type have other result types.
    'chain-open-calls-unchecked': one('''∨
      sameCalls (openKeyK (openTys p)) q.funcs.toList p.funcs.toList = true ∧''', '∨ True ∧', '', proof=['openCall_of_shells']),
}

kill_in_module = mutations.kill


def kill(tree, work, name):
    """mutations.kill, and for a mutant of CanonStep.lean the proofs of CanonChain.lean over the built mutant."""
    group, mutant = mutations.MUTANTS[name]
    if group != 'step':
        return kill_in_module(tree, work, name)
    try:
        text = lean_mutant.edit((mutations.ROOT / STEP_SOURCE).read_text(encoding='utf-8'), mutant['edits'], name)
        (tree / STEP_SOURCE).write_text(text, encoding='utf-8')
        mutations.build(tree, name, STEP_SOURCE)
        rc, out = mutations.lean(tree, CHAIN_SOURCE)
        lean_mutant.reject(name, rc, out, tree / CHAIN_SOURCE, mutant['proof'])
    finally:
        mutations.shutil.copy(mutations.ROOT / STEP_SOURCE, tree / STEP_SOURCE)
        mutations.restore(Path(work) / f'{tree.name}-CanonStep.olean', tree / mutations.olean(STEP_SOURCE))
    mutations.log_kill(mutations.SELF, name, mutations.SELF)
    print(f'{name}: killed by {CHAIN_SOURCE} ({", ".join(mutant["proof"])})', flush=True)


# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/chain_mutations.py'
mutations.GROUPS = {'step': (STEP_SOURCE, mutations.LINES), 'chain': (CHAIN_SOURCE, mutations.LINES)}
mutations.COMPILED = [STEP_SOURCE, CHAIN_SOURCE]
mutations.MUTANTS = {name: (group, mutant) for group, family in (('step', STEP), ('chain', CHAIN))
                     for name, mutant in family.items()}
mutations.kill = kill


if __name__ == '__main__':
    sys.exit(mutations.main())
