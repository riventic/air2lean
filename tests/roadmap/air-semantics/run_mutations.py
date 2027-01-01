#!/usr/bin/env python3
"""Mutants of the laws by which `simp` runs a body in a certificate (V02): `Air2Lean/SemRun.lean`; Q02,
docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/run_mutations.py [--list] [--only NAME]... [--jobs N]

Each law is a theorem, so a mutant changes no meaning: it is one change after which `simp` visits the rest of a body
before it knows the value that the rest starts with, or does not find a result. The runner is mutations.py's: the mutated
module must build in a check tree, and then `RunSteps.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/SemRun.lean, and the RunSteps checks that must fail.
RUNS = {
    'run-after-no-congr': one('@[congr] theorem after_congr', 'theorem after_congr', 'straight branches'),
    'run-result-no-congr': one('@[congr] theorem afterRes_congr', 'theorem afterRes_congr', 'straight branches'),
    'run-memory-no-congr': one('@[congr] theorem afterMem_congr', 'theorem afterMem_congr', 'cases'),
    # A congruence rule whose hypothesis changes nothing does not apply.
    'run-bind-unmarked': one('after (lead (x.run s)) fun a s', 'after (x.run s) fun a s', 'straight branches'),
    'run-match-not-reduced': one('dsimproc ↓ [air_sem] reduceRun', 'dsimproc_decl reduceRun', 'branches'),
    'run-try-unresolved': one(' execAt_ofExcept\n', '\n', 'try'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/run_mutations.py'
mutations.GROUPS = {'runs': ('Air2Lean/SemRun.lean', 'tests/roadmap/air-semantics/RunSteps.lean')}
mutations.COMPILED = ['Air2Lean/SemRun.lean']
mutations.MUTANTS = {name: ('runs', mutant) for name, mutant in RUNS.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
