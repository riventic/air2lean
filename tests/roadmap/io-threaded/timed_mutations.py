#!/usr/bin/env python3
"""E03 mutants of `Io.Threaded`'s wait with a timeout (check-timed.sh).

`run ROOT` changes the 0.17.1 Linux translation (`ROOT/IoThreaded/Slots.lean`, which the check makes)
per mutant. ROOT holds the sources and the built modules over it. Over the mutant
- the proof must fail, with an error in the named declaration (scripts/lean_mutant.py);
- the kernel proves the negation of the named run (`TimedRuns.lean`, `HandoffTimedRuns.lean`), so the run
  has another outcome.
`--self-test ROOT` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

CALL = "Zig.callC (Io_Threaded_Thread_futexWait p1 p2 v20)"
LEFT = "let i6 ← Zig.sub true i4 i5"
EXPIRED = "if i38 == os_linux_E__enum_1.TIMEDOUT then (do\n                        pure .br39)"
DEREGISTER = "let _i101 ← Zig.callC (Io_Condition_deregister p0 p1)"
RELOCK = "let _i102 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)"
# name -> (function, (anchor, replacement), (module, declaration) of the proof that must fail, (module,
# run) that must have another outcome)
MUTANTS = {
    # The slot waits without the timeout that it has computed.
    "threaded-wait-drops-timeout": (
        "Io_Threaded_futexWait", (CALL, CALL.replace("v20", "none")), ("Clock", "timedSlot_meets"),
        ("TimedRuns", "timeout_run")),
    # The time left until a deadline has the wrong sign.
    "threaded-time-left-reversed": (
        "Io_Timestamp_durationTo", (LEFT, LEFT.replace("i4 i5", "i5 i4")), ("Clock", "dur_spec"),
        ("TimedRuns", "left_run")),
    # The kernel's timeout is an error that std says cannot happen.
    "threaded-timeout-unreachable": (
        "Io_Threaded_Thread_futexWaitInner", (EXPIRED, EXPIRED.replace(
            "pure .br39", "throw (.site Io_Threaded_Thread_futexWaitInnerLocals 48 .unreachable)")),
        ("Futex", "cancel_eq"), ("TimedRuns", "timeout_run")),
    # The condition's waiter that timed out stays counted, so a later signal is posted for nobody.
    "threaded-cond-timeout-keeps-registration": (
        "Io_Condition_waitTimeout.loop24", (DEREGISTER, "let _i101 ← pure ()"),
        ("CondTimed", "ioCondTimedCode"), ("HandoffTimedRuns", "timeout_run")),
    # The condition's `error.Timeout` comes back without the mutex.
    "threaded-cond-timeout-without-mutex": (
        "Io_Condition_waitTimeout.loop24", (RELOCK, "let _i102 ← pure ()"),
        ("CondTimed", "ioCondTimedCode"), ("HandoffTimedRuns", "timeout_run")),
}

SELF = "tests/roadmap/io-threaded/timed_mutations.py"
CHECK = "tests/roadmap/io-threaded/check-timed.sh"
GEN = Path("IoThreaded/Slots.lean")


def mutants(root):
    text = (root / GEN).read_text(encoding="utf-8")
    for name, (function, change, proof, broken) in MUTANTS.items():
        start = text.index(f"\ndef {function} ")
        end = text.index("\n\n", start)
        yield name, text[:start] + edit(text[start:end], [change], name) + text[end:], proof, broken


def main(argv):
    if len(argv) != 3 or argv[1] not in ("run", "--self-test"):
        raise SystemExit("usage: timed_mutations.py --self-test ROOT | run ROOT")
    lib = Path(argv[2])
    for name, text, (module, declaration), (runs, broken) in mutants(lib):
        if argv[1] == "run":
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / f"IoThreaded/{module}.lean"
            reject(name, *run([source], target), source, [declaration])
            other_outcome(name, HERE / f"IoThreaded/{runs}.lean", broken, target,
                          "letI := ticking")
            killed(SELF, name, CHECK)
    print(f"io-threaded timed mutants: {len(MUTANTS)}")


if __name__ == "__main__":
    main(sys.argv)
