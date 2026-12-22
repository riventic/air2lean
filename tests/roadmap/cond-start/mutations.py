#!/usr/bin/env python3
"""C14 mutants of the premises and invariant clauses that the starts of a condition and of a
reader/writer lock rest on (check.sh; the Lean tests of this directory show why each is needed).

`run WORK` elaborates one mutated copy of a library module per mutant. It must fail there, with an
error in each named declaration (scripts/lean_mutant.py). `--self-test` checks every anchor.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, reject, run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

FULL = "ZigLean/Sep/Full/"
# name -> (module, (anchor, replacement), the declarations that must fail)
MUTANTS = {
    # The condition starts while a thread waits at its own epoch (CondStart.lean,
    # `start_own_key_refused`: no invariant holds there).
    "condition-start-any-waiter": (
        FULL + "CondInv.lean",
        ("(hq : ∀ w ∈ m.waiters, w.2 ≠ C.Ep.key m) : C.Inv L G m where",
         "(hq : ∀ w ∈ m.waiters, True) : C.Inv L G m where"),
        ["Inv.start"]),
    # A reader may be `away` from both mutexes (RwLockAway.lean, `reader_refused`): it can sleep
    # behind the writer that waits for it, so the writer's liveness is not provable.
    "rwlock-reader-clause-dropped": (
        FULL + "RwLockBase.lean",
        ("    M.ph (G u) = .away → L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .holdsAway\n\nvariable (W) in",
         "    M.ph (G u) = .away → True\n\nvariable (W) in"),
        ["wlive"]),
}


def mutants():
    for name, (module, change, broken) in MUTANTS.items():
        yield name, module, edit((ROOT / module).read_text(encoding="utf-8"), [change], name), broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-start mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        for name, module, text, broken in mutants():
            copy = Path(argv[2]) / name / Path(module).name
            copy.parent.mkdir(parents=True)
            copy.write_text(text, encoding="utf-8")
            reject(name, *run([copy]), copy, broken)
            killed("tests/roadmap/cond-start/mutations.py", name, "tests/roadmap/cond-start/check.sh")
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
