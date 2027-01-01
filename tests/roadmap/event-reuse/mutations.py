#!/usr/bin/env python3
"""C14 mutants of the programs that use one `Io.Event` twice (check.sh).

`run ROOT` changes the retained 0.17.1 translation (`EventReuse/Gen.lean`) per mutant. ROOT holds the
sources and the built modules of the 0.17.1 translation (`ROOT/EventReuse`). Over the mutant
- the proof must fail, with an error in the named declaration (scripts/lean_mutant.py): `Spec.lean` or
  `Timed.lean` when std's code changes, `Paused.lean` when the solver does, `Client.lean`,
  `TimedClient.lean` or `PausedClient.lean` when the client does;
- a kernel-computed run ends in another result. For `MUTANTS` the theorem of `Runs.lean` fails. For
  `TIMED` the kernel proves the negation of the theorem of `TimedRuns.lean` or `PausedRuns.lean`.
`--self-test` checks every anchor.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

RESET = "      let _i12 ← Zig.callC (Io_Event_reset i11)\n"
CHECKED = "let i16 ← pure (!i15)"
UNCHECKED = (CHECKED, "let i16 ← pure true")
SECOND = "      | .br18 v18 => (do\n"
SET = ("    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))\n"
       "    let _i11 ← Zig.callC (Io_Event_set i10 p1)\n")
LOCK = "    let i2 ← pure p0\n    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)\n"
STORE = "Zig.atomicStoreAsC Zig.AtomicOrder.relaxed 4 p0 Io_Event.unset"
# name -> (edits, (module, declaration) of the proof that must fail, the run that must fail)
MUTANTS = {
    # The second wait returns at once, before the second task's store.
    "event-not-reset": ([(RESET, ""), UNCHECKED], ("Client", "twiceCode"), "overlap_run"),
    # The second task can set the event before the reset, which then removes its set.
    "event-reset-after-spawn": (
        [(RESET, ""), UNCHECKED, (SECOND, SECOND + RESET.replace("      ", "        ", 1))],
        ("Client", "twiceCode"), "early_run"),
    # A task sets the event before it stores.
    "event-set-before-store": ([(SET, ""), (LOCK, SET + LOCK)], ("Client", "twiceCode"), "early_run"),
    # std's reset leaves the event set.
    "event-reset-stores-set": (
        [(STORE, STORE.replace("unset", "is_set"))], ("Spec", "ioEventCode"), "overlap_run"),
}
PASS = "Io_Event_waitTimeout.loop19"
ROUND = "solvePaused.loop8"
NOT_LEFT = "let i46 ← pure (Zig.le true i45 (0 : BitVec 96))"
TIMEOUT = 'pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit)))'
REGISTER = "Io_Event.unset Io_Event.waiting"
AGAIN = "let _i11 ← Zig.callC (Io_Event_waitUncancelable i10 p1)"
# The wait with a timeout: name -> (the function, (anchor, replacement), (module, declaration) of the
# proof that must fail, the file and the run in it that must have another outcome)
TIMED = {
    # At the deadline the wait does not end. (`timeout_run` then has no end; in `late_set_run` the
    # waiter's next look finds the event set.)
    "event-timeout-only-past-deadline": (
        PASS, (NOT_LEFT, NOT_LEFT.replace("Zig.le", "Zig.lt")), ("Timed", "loop_eq"),
        ("TimedRuns", "late_set_run")),
    # A wait that timed out says that the event is set.
    "event-timeout-returns-ok": (
        PASS, (TIMEOUT, TIMEOUT.replace('.error "Timeout"', ".ok ()")), ("Timed", "loop_eq"),
        ("TimedRuns", "timeout_run")),
    # The waiter sets the event itself, where it should register.
    "event-timeout-wait-sets": (
        "Io_Event_waitTimeout", (REGISTER, REGISTER.replace("waiting", "is_set")),
        ("Timed", "ioEventTimedCode"), ("TimedRuns", "woken_run")),
    # The client takes an error of the wait for its end, and goes on without a second wait.
    "event-timeout-client-goes-on": (
        "nextTimed", (AGAIN, "let _i11 ← pure ()"), ("TimedClient", "timedCode"),
        ("TimedRuns", "twice_expired")),
    # The solver takes one step more than its cap.
    "event-paused-cap-off-by-one": (
        ROUND, ("Zig.lt false i10 p4", "Zig.le false i10 p4"), ("Paused", "solvePaused_wp"),
        ("PausedRuns", "capped_run")),
    # A budget that is over is reported as an answer.
    "event-paused-expired-is-solved": (
        ROUND, (".ok Verdict.expired", ".ok Verdict.solved"), ("Paused", "solvePaused_wp"),
        ("PausedRuns", "expired_run")),
    # The client takes the solver's return for the event, and does not wait for it.
    "event-paused-client-goes-on": (
        "nextPaused", ("let _i16 ← Zig.callC (Io_Event_waitUncancelable i15 p1)", "let _i16 ← pure ()"),
        ("PausedClient", "pausedCode"), ("PausedRuns", "twice_paused")),
}

SELF = "tests/roadmap/event-reuse/mutations.py"
CHECK = "tests/roadmap/event-reuse/check.sh"
GEN = Path("EventReuse/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (edits, proof, broken) in MUTANTS.items():
        yield name, edit(text, edits, name), proof, broken
    for name, (function, change, proof, broken) in TIMED.items():
        start = text.index(f"def {function} ")
        end = text.index("\n\n", start)
        yield name, text[:start] + edit(text[start:end], [change], name) + text[end:], proof, broken


def negated_run(module, name):
    """A copy of the file MODULE whose one theorem is the negation of the run NAME. (A check that the
    run fails would say less, and a failed kernel evaluation takes three times the memory.)"""
    blocks = (HERE / f"EventReuse/{module}.lean").read_text(encoding="utf-8").split("\n\n")
    theorem = re.compile(r"^theorem (\w+)", re.M)
    text = "\n\n".join(b for b in blocks if set(theorem.findall(b)) <= {name})
    start = re.search(rf"^theorem {name} :(?: letI := .*)?\s+", text, re.M).end()
    end = text.index(" := by\n", start)
    return f"{text[:start]}¬ ({text[start:end]}){text[end:]}"


def main(argv):
    if argv[1:] == ["--self-test"]:
        for *_, run_of in TIMED.values():
            negated_run(*run_of)
        print(f"event-reuse mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, (module, declaration), broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / f"EventReuse/{module}.lean"
            reject(name, *run([source], target), source, [declaration])
            if name in TIMED:
                source = target / f"{broken[0]}.lean"
                source.write_text(negated_run(*broken), encoding="utf-8")
                rc, out = run([source], target)
                if rc != 0:
                    sys.stderr.write(out[-4000:])
                    raise SystemExit(f"{name}: SURVIVED: no proof that {broken[1]} has another outcome")
                print(f"{name}: {broken[1]} has another outcome")
            else:
                source = lib / "EventReuse/Runs.lean"
                reject(name, *run([source], target), source, [broken])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
