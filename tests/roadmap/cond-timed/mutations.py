#!/usr/bin/env python3
"""C14 mutants of std's `Thread.Condition.timedWait` (check.sh).

`run ROOT AIR` changes the 0.15.2 translation for the target AIR (`air`: x86_64-linux, `air-macos`:
aarch64-macos) once per mutant of that target and elaborates two modules over it
(scripts/lean_mutant.py). `Base.lean` must fail with an error in the named declaration: the mutated
function does not meet its part of the contract. And the named run of `Runs.lean` has another outcome:
the kernel proves the negation of its theorem. The mutants of std's condition run for both targets; those
of `DarwinImpl` change code that only the macOS translation has. ROOT holds the sources and the built
modules of the translation (`ROOT/CondTimed`).
`--self-test` checks each anchor in a retained translation (`RETAINED`).
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

LEAVE = "Zig.cmpxchgWeakC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i79 i77 i74"
TIMED_OUT = ("                  let i39 ← pure (!i38)\n"
             "                  if i39 then (do\n"
             '                    pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))\n')
# name -> ((anchor, replacement), the declaration of Base.lean that must fail, the run of Runs.lean
# that must have another outcome)
CONDITION = {
    # The waiter that timed out stays counted, so a later signal is posted for nobody.
    "timeout-keeps-registration": (
        (LEAVE, "pure (none : Option (BitVec 32))"), "condCode", "timeout_run"),
    # `error.Timeout` comes back without the mutex.
    "timeout-without-mutex": (
        ("let _i86 ← Zig.callC (Thread_Mutex_lock p1)", "let _i86 ← pure ()"), "condCode", "timeout_run"),
    # The waiter that timed out leaves although the state has a signal, which then stays for nobody.
    "timeout-leaves-signal": (
        ("let i49 ← pure (i48 != (0 : BitVec 32))", "let i49 ← pure false"), "condCode", "absorbed_run"),
}
DARWIN = {
    # `Thread.Futex.DarwinImpl.wait` returns after `ETIMEDOUT` as if the thread was woken: the waiter
    # stays registered and sleeps again, so the wait ends only with a signal.
    "darwin-timed-out-sleeps-again": (
        (TIMED_OUT, TIMED_OUT.replace('.error "Timeout"', ".ok ()")), "Futex.timed_eq", "timeout_run"),
    # `Thread.Mutex.DarwinImpl.unlock` keeps the `os_unfair_lock`: the wait sleeps with the mutex held.
    "darwin-unlock-keeps-lock": (
        ("let _i2 ← Zig.osUnfairUnlockC i1", "let _i2 ← pure ()"), "mutexCode", "timeout_run"),
}
MUTANTS = {"air": CONDITION, "air-macos": CONDITION | DARWIN}

SELF = "tests/roadmap/cond-timed/mutations.py"
CHECK = "tests/roadmap/cond-timed/check.sh"
GEN = Path("CondTimed/Gen.lean")
# A retained translation of 0.15.2 with the functions that the target's mutants change: std's code is the
# same in the macOS translation of examples/threadsync.
RETAINED = {"air": HERE / GEN,
            "air-macos": ROOT / "Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean"}


def mutants(air, gen):
    text = gen.read_text(encoding="utf-8")
    for name, (change, proof, broken) in MUTANTS[air].items():
        yield name, edit(text, [change], name), proof, broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-timed mutant self-test: {sum(len(list(mutants(*g))) for g in RETAINED.items())}")
    elif len(argv) == 4 and argv[1] == "run" and argv[3] in MUTANTS:
        lib = Path(argv[2])
        for name, text, proof, broken in mutants(argv[3], lib / GEN):
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "CondTimed/Base.lean"
            reject(name, *run([source], target), source, [proof])
            other_outcome(name, HERE / "CondTimed/Runs.lean", broken, target)
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT air|air-macos")


if __name__ == "__main__":
    main(sys.argv)
