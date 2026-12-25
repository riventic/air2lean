#!/usr/bin/env python3
"""C14 mutants of std's `Thread.Condition.timedWait` (check.sh).

`run ROOT` changes one step after a timeout in the retained 0.15.2 translation (`CondTimed/Gen.lean`)
per mutant and elaborates two modules over it (scripts/lean_mutant.py). `Base.lean` must fail with an
error in `condCode`: the wait is no longer the code whose contract is proved. And the named run of
`Runs.lean` has another outcome: the kernel proves the negation of its theorem. ROOT holds the sources
and the built modules of the 0.15.2 translation (`ROOT/CondTimed`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

LEAVE = "Zig.cmpxchgWeakC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i79 i77 i74"
# name -> ((anchor, replacement), the run of Runs.lean that must have another outcome)
MUTANTS = {
    # The waiter that timed out stays counted, so a later signal is posted for nobody.
    "timeout-keeps-registration": (
        (LEAVE, "pure (none : Option (BitVec 32))"), "timeout_run"),
    # `error.Timeout` comes back without the mutex.
    "timeout-without-mutex": (
        ("let _i86 ← Zig.callC (Thread_Mutex_lock p1)", "let _i86 ← pure ()"), "timeout_run"),
    # The waiter that timed out leaves although the state has a signal, which then stays for nobody.
    "timeout-leaves-signal": (
        ("let i49 ← pure (i48 != (0 : BitVec 32))", "let i49 ← pure false"), "absorbed_run"),
}

SELF = "tests/roadmap/cond-timed/mutations.py"
CHECK = "tests/roadmap/cond-timed/check.sh"
GEN = Path("CondTimed/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (change, broken) in MUTANTS.items():
        yield name, edit(text, [change], name), broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-timed mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "CondTimed/Base.lean"
            reject(name, *run([source], target), source, ["condCode"])
            other_outcome(name, HERE / "CondTimed/Runs.lean", broken, target)
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
