#!/usr/bin/env python3
"""C14 mutants of std's `Thread.ResetEvent.timedWait` and `std.time.Timer`, and of their client `once`
(check.sh).

`run ROOT AIR` changes the 0.15.2 translation of the target AIR (`air`: x86_64-linux, `air-macos`:
aarch64-macos) per mutant of that target and elaborates two modules over it (scripts/lean_mutant.py).
`Base.lean` must fail with an error in the named declaration: the mutated function does not meet its part
of the contract. For a mutant of the client (`CLIENT`) that is `Client.lean`: the mutated code is no
instance of `once`'s theorem. And the named run of `Runs.lean` has another outcome: the kernel proves the
negation of its theorem. ROOT holds the sources and the built modules of that translation
(`ROOT/EventTimed`).
`--self-test` checks every anchor in a retained translation (`RETAINED`).
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

RECHECK = "        let i51 ← pure (i50 != (1 : BitVec 32))\n"
NOTHING_LEFT = ("        | .br6 => (do\n"
                '          pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))\n')
SINCE = "time_Instant_since i1 i3"
PASSED = "{ s with timeout_ns := i8 }"
TIMED_OUT = ("                  let i39 ← pure (!i38)\n"
             "                  if i39 then (do\n"
             '                    pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))\n')
CLOCK = "posix_clock_gettime c_clockid_t__enum_1.UPTIME_RAW"
SET = "Zig.callC (Thread_ResetEvent_set i1)\n    pure .ret) : Zig.CM Tgt setterLocals"
TIMED = "Zig.callC (Thread_ResetEvent_timedWait i13 p0)"
UNTIMED = "((fun _ => .ok ()) <$> Zig.callC (Thread_ResetEvent_wait i13))"
JOIN = "          let _i31 ← Zig.joinC v5\n"
# target -> name -> (edits, the declaration of Base.lean or Client.lean that must fail, the run that must
# have another outcome)
MUTANTS = {"air": {
    # `waitUntilSet` ignores its last read: after a timeout it returns `error.Timeout` although that read
    # found the event set.
    "event-timeout-without-recheck": (
        [(RECHECK, "        let i51 ← pure false\n")], "eventCode", "returned_late_run"),
    # `Thread.Futex.timedWait` with no time left returns as if the thread was woken, so the wait goes on
    # until the set.
    "futex-no-time-left-returns": (
        [(NOTHING_LEFT, NOTHING_LEFT.replace('.error "Timeout"', ".ok ()"))], "futexTimed",
        "timeout_zero_run"),
    # `Timer.read` subtracts the reading from the start.
    "timer-since-swapped": ([(SINCE, "time_Instant_since i3 i1")], "read_ct", "measure_run"),
    # The task does not set the event, and `once` waits for it without a timeout: a deadlock.
    "client-never-set": (
        [(SET, SET.replace("Zig.callC (Thread_ResetEvent_set i1)", "pure ()")), (TIMED, UNTIMED)],
        "setter_eq", "timeout_run"),
    # `once` does not join the task, which then sets an event that is gone.
    "client-no-join": ([(JOIN, "")], "once_eq", "timeout_run"),
}, "air-macos": {
    # `DarwinImpl.wait` passes 0 to `__ulock_wait2`, which is no timeout: the wait does not time out.
    "darwin-timeout-not-passed": (
        [(PASSED, PASSED.replace("i8", "(0 : BitVec 64)"))], "Futex.timed_eq", "timeout_run"),
    # `DarwinImpl.wait` returns after `ETIMEDOUT` as if the thread was woken.
    "darwin-timed-out-returns": (
        [(TIMED_OUT, TIMED_OUT.replace('.error "Timeout"', ".ok ()"))], "Futex.timed_eq", "late_set_run"),
    # The timer reads the wall clock.
    "darwin-timer-wall-clock": (
        [(CLOCK, CLOCK.replace("UPTIME_RAW", "REALTIME"))], "now_ct", "measure_clock_run"),
}}

# Lean's kernel also checks what is left of a proof whose walk failed (over 12 GB for `read_ct`). Only the
# elaborator's error is wanted, and without the kernel no more is rejected than with it.
NO_KERNEL = "-Ddebug.skipKernelTC=true"
CLIENT = {"client-never-set", "client-no-join"}
SELF = "tests/roadmap/event-timed/mutations.py"
CHECK = "tests/roadmap/event-timed/check.sh"
GEN = Path("EventTimed/Gen.lean")
# A retained translation of 0.15.2 with the functions that the target's mutants change: std's code is the
# same in the macOS translation of examples/threadsync.
RETAINED = {"air": HERE / GEN,
            "air-macos": ROOT / "Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean"}


def mutants(air, gen):
    text = gen.read_text(encoding="utf-8")
    for name, (edits, proof, broken) in MUTANTS[air].items():
        yield name, edit(text, edits, name), proof, broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"event-timed mutant self-test: {sum(len(list(mutants(*g))) for g in RETAINED.items())}")
    elif len(argv) == 4 and argv[1] == "run" and argv[3] in MUTANTS:
        lib = Path(argv[2])
        for name, text, proof, broken in mutants(argv[3], lib / GEN):
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "EventTimed" / ("Client.lean" if name in CLIENT else "Base.lean")
            reject(name, *run([NO_KERNEL, source], target), source, [proof])
            other_outcome(name, HERE / "EventTimed/Runs.lean", broken, target)
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT air|air-macos")


if __name__ == "__main__":
    main(sys.argv)
