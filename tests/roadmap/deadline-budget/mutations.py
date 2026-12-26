#!/usr/bin/env python3
"""C04 mutants of a solver under a time budget (check.sh).

`run ROOT` makes one change per mutant to the 0.17.1 translation (`DeadlineBudget/Gen.lean`); the
declarations named for it must then fail, and no other (scripts/lean_mutant.py). ROOT holds the sources
and the built modules (`ROOT/DeadlineBudget`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

# name -> (the function, (anchor, replacement), the declaration of Client.lean that must fail)
MUTANTS = {
    # A read at the deadline is a step more.
    "steps-at-the-deadline": (
        "solveUntil.loop7", ("Zig.ge true i15 i16", "Zig.gt true i15 i16"), "solveUntil_spec"),
    # A clock that can be set back ends no budget.
    "reads-the-wall-clock": (
        "solveUntil.loop7", ("Io_Clock_now Io_Clock.awake p0", "Io_Clock_now Io_Clock.real p0"),
        "solveUntil_spec"),
    # An exhausted budget is reported as the cap.
    "timeout-reported-as-cap": (
        "solveUntil.loop7", ("(.ret Verdict.expired)", "(.ret Verdict.capped)"), "solveUntil_spec"),
    # One step more than the cap.
    "cap-off-by-one": (
        "solveUntil.loop7", ("Zig.lt false i9 p3", "Zig.le false i9 p3"), "solveUntil_spec"),
    # The deadline is the time of the first read.
    "budget-dropped": (
        "solveWithin", ("solveUntil p0 p1 i5 p3", "solveUntil p0 p1 i4 p3"), "solveWithin_spec"),
}
SELF = "tests/roadmap/deadline-budget/mutations.py"
CHECK = "tests/roadmap/deadline-budget/check.sh"
GEN = Path("DeadlineBudget/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (function, change, broken) in MUTANTS.items():
        start = text.index(f"def {function} ")
        end = text.index("\n\n", start)
        yield name, text[:start] + edit(text[start:end], [change], name) + text[end:], broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"deadline-budget mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        source = lib / "DeadlineBudget/Client.lean"
        for name, text, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            reject(name, *run([source], target), source, [broken])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
