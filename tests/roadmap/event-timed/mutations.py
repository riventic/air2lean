#!/usr/bin/env python3
"""C14 mutants of std's `Thread.ResetEvent.timedWait` and `std.time.Timer` (check.sh).

`run ROOT` changes the retained 0.15.2 translation (`EventTimed/Gen.lean`) per mutant and elaborates
two modules over it. Both must fail, with an error in the named declaration (scripts/lean_mutant.py):
`Base.lean`, where the mutated function does not meet its part of the contract, and one kernel-computed
run of `Runs.lean`, which then ends in another result. ROOT holds the sources and the built modules of
the 0.15.2 translation (`ROOT/EventTimed`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

RECHECK = "        let i51 ← pure (i50 != (1 : BitVec 32))\n"
NOTHING_LEFT = ("        | .br6 => (do\n"
                '          pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))\n')
SINCE = "time_Instant_since i1 i3"
# name -> (edits, the declaration of Base.lean that must fail, the run that must fail)
MUTANTS = {
    # `waitUntilSet` returns `error.Timeout` although its last read found the event set.
    "event-timeout-without-recheck": (
        [(RECHECK, "        let i51 ← pure false\n")], "eventCode", "returned_late_run"),
    # `Thread.Futex.timedWait` with no time left returns as if the thread was woken.
    "futex-no-time-left-returns": (
        [(NOTHING_LEFT, NOTHING_LEFT.replace('.error "Timeout"', ".ok ()"))], "futexTimed",
        "timeout_zero_run"),
    # `Timer.read` subtracts the reading from the start.
    "timer-since-swapped": ([(SINCE, "time_Instant_since i3 i1")], "read_ct", "measure_run"),
}

SELF = "tests/roadmap/event-timed/mutations.py"
CHECK = "tests/roadmap/event-timed/check.sh"
GEN = Path("EventTimed/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (edits, proof, broken) in MUTANTS.items():
        yield name, edit(text, edits, name), (("Base", proof), ("Runs", broken))


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"event-timed mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, checks in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            for module, declaration in checks:
                source = lib / "EventTimed" / f"{module}.lean"
                reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
