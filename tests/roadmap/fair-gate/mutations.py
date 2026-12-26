#!/usr/bin/env python3
"""Mutants of the C13 and C14 counterexamples to completion (`FairGate/`).

`mutations.py WORK` builds each mutant with `scripts/fixtures.py mutant` below WORK. A mutant changes
the oracle, the lock or the wake-up that one result rests on. Its proof must then fail in the named
theorems. `--self-test` checks only that every anchor occurs exactly once.
"""
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, reject  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

# name -> (module, [(old, new)], theorems that must fail)
MUTANTS = {
    # The oracle lets the weak CAS succeed from some turn on.
    "cas-succeeds": ("Gate", [("0, 0, 0, 0, 0, 0, 0].getD i 1", "0, 0, 0, 0, 0, 0, 0].getD i 0")],
        {"order_one"}),
    # A `lock` that returns without the lock is no `MutexImpl`.
    "lock-returns": ("Controls", [("fun _ _ => .leaf none", "fun _ m => .leaf (some (.ok ((), m)))")],
        {"noLock"}),
    # The wake-up that the client needs: the run does not deadlock.
    "broadcast-restored": ("Controls", [
        ("    Io_Condition_signal gateOpenExit.ret", "    Io_Condition_broadcast gateOpenExit.ret")],
        {"one_ends"}),
    # The thread wakes `main`: it is not alone any more, and its wake has no `reply`.
    "waiter-woken": ("Spin", [("def quiet : ConcM Unit Unit := spin",
        "def quiet : ConcM Unit Unit := ConcM.sync (.wake w 1) >>= fun _ => spin")], {"quiet_alone"}),
    # The counter with its unlock, and with its wake: neither run deadlocks.
    "unlock-restored": ("Counter", [("def noUnlock : Ptr → Io → ConcM Tgt Unit := fun _ _ => pure ()",
        "def noUnlock : Ptr → Io → ConcM Tgt Unit := Io_Mutex_unlock")], {"noUnlock_ends"}),
    "wake-restored": ("Counter", [("def noWake : Ptr → Io → ConcM Tgt Unit := fun p _ => do",
        "def noWake : Ptr → Io → ConcM Tgt Unit := fun p io => do\n  Io_Mutex_unlock p io")],
        {"noWake_ends"}),
    # The holder of the mutex is picked again: the counter does not starve.
    "holder-picked": ("Starve", [("def starve : Nat → Nat := fun i => if i = 1 then 0 else 1",
        "def starve : Nat → Nat := fun i => if i = 1 ∨ 10 ≤ i then 0 else 1")], {"starve_one"}),
    # The first futex wait sleeps: it does not return without a wake.
    "first-wait-sleeps": ("Starve", [("fun i => if i = 1 ∨ 10 ≤ i then 0 else 1",
        "fun i => if i = 1 ∨ 9 ≤ i then 0 else 1")], {"counter_early"}),
    # A fair run that deadlocks counts as starvation.
    "deadlock-starves": ("Kinds", [("(run env dispatch F o main m).run = some r ∧ r ≠ .error .deadlock",
        "(run env dispatch F o main m).run = some r ∧ True")], {"kinds_exclusive"}),
    # The waiter of the event reads the newest message from some turn on.
    "event-load-newest": ("EventStale", [("fun i => if i = 2 then 0 else 1",
        "fun i => if i = 2 ∨ 20 ≤ i then 0 else 1")], {"loop_noRet"}),
    # The hand model's futex wait in place of the OS futex: its compare is not seen by the waiter.
    "event-compare-unseen": ("EventStale", [
        ("⟨fun _ p e => discard (Os.futexWait p e false), IoFutexImpl.hand.ops.wake⟩",
         "IoFutexImpl.hand.ops")], {"os_returns"}),
}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    texts = {name: edit((HERE / f"FairGate/{module}.lean").read_text(encoding="utf-8"), edits, name)
             for name, (module, edits, _) in MUTANTS.items()}
    if sys.argv[1] == "--self-test":
        return
    work = Path(sys.argv[1])
    for name, (module, _, broken) in MUTANTS.items():
        src, log = work / name, work / f"{name}.log"
        shutil.copytree(HERE / "FairGate", src / "FairGate")
        source = src / f"FairGate/{module}.lean"
        source.write_text(texts[name], encoding="utf-8")
        done = subprocess.run([sys.executable, "-B", "scripts/fixtures.py", "mutant", f"fair-gate-{name}",
                               "--src", str(src), "--fails", f"FairGate.{module}", "--messages", str(log)],
                              cwd=ROOT, check=False)
        if done.returncode:
            raise SystemExit(f"{name}: not rejected")
        reject(name, 1, log.read_text(encoding="utf-8"), source, broken)
        killed("tests/roadmap/fair-gate/mutations.py", name, "tests/roadmap/fair-gate/check.sh")


if __name__ == "__main__":
    main()
