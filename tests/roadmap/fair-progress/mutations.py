#!/usr/bin/env python3
"""Mutants of the C13 counterexamples (`FairProgress/`, docs/research/C13.md).

`mutations.py WORK` builds each mutant with `scripts/fixtures.py mutant` below WORK. A mutant puts
the dropped condition back into one refuted statement, or changes the oracle or the load that a
counterexample rests on. Its proof must then fail in the named theorems: the counterexample is about
that condition and nothing else. `--self-test` checks only that every anchor occurs exactly once.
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

FULL = "¬ ProgressWith true true Falls"
# name -> (module, [(old, new)], theorems that must fail)
MUTANTS = {
    # Each condition of `Sched.progress` put back: the statement refuted is then a theorem (`full`).
    "fairness-restored": ("Spin", [("¬ ProgressWith false true Falls", FULL)], {"fairness_needed"}),
    "readiness-restored": ("Spin", [("¬ ProgressWith true false Falls", FULL)], {"readiness_needed"}),
    "payment-restored": ("Spin", [
        ("(fun _ a D a' D' => a' < a ∨ a' = a ∧ (∀ u,", "(fun t a D a' D' => a' < a ∨ a' = a ∧ ¬ D t ∧ (∀ u,")],
        {"payment_needed"}),
    "persistence-restored": ("Spin", [
        ("a' = a ∧ ¬ D t ∧ ∃ u, D' u)", "a' = a ∧ ¬ D t ∧ (∀ u, D u → D' u) ∧ ∃ u, D' u)")],
        {"persistence_needed"}),
    "someone-restored": ("Spin", [
        ("a' = a ∧ ¬ D t ∧ ∀ u, D u → D' u)", "a' = a ∧ ¬ D t ∧ (∀ u, D u → D' u) ∧ ∃ u, D' u)")],
        {"someone_needed"}),
    # The waits sleep instead of returning without a wake.
    "no-spurious-return": ("Futex", [("def ones : Nat → Nat := fun _ => 1", "def ones : Nat → Nat := fun _ => 0")],
        {"next_lone"}),
    # `main` has a duty only until it publishes, so nobody is due while the thread sleeps after that.
    "duty-ends-at-publish": ("FutexClient", [
        ("due G u := u = 0 ∧ (G 0 = 11 ∨ G 0 = 12)", "due G u := u = 0 ∧ G 0 = 12"),
        ("proto.Due G u ↔ u = 0 ∧ (G 0 = 11 ∨ G 0 = 12)", "proto.Due G u ↔ u = 0 ∧ G 0 = 12")],
        {"waiter_safe"}),
    # The cost does not count the spawned thread, so its last turn does not pay.
    "end-unpaid": ("FutexClient", [("fun N G => G 0 + if N = 1 then 0 else G 1", "fun _ G => G 0")], {"waiter_safe"}),
    # The loop's loads read the newest message.
    "newest-load": ("Stale", [("def ld : MemM (BitVec 32) := atomicLoadAt 1", "def ld : MemM (BitVec 32) := atomicLoadAt 0")],
        {"f_old", "ld_step"}),
    # A turn that was held, and the credits that the plain mode does make.
    "turn-held": ("Turns", [("¬ EUpd emp (turns 1)", "¬ EUpd (turns 1) (turns 1)")], {"no_turn_from_nothing"}),
    "plain-mode-credit": ("Turns", [("¬ EUpd plain (turns 1 ⋆ plain)", "¬ EUpd plain (credits 1 ⋆ plain)")],
        {"no_turn_in_plain_mode"}),
    # Each condition of `EUpd.atMost`, `MemAuth.auth_iff` and `Holds.addFrag` put back: the statement
    # refuted is then a theorem (`atMost_full`, `MemAuth.auth_iff`, `addTurn_full`).
    "no-authority-restored": ("Turns", [("¬ AtMostWith .turn FragsOnly", "¬ AtMostWith .turn Res.AtMost")],
        {"atMost_needs_no_authority"}),
    "authority-key-restored": ("Turns", [("¬ AtMostWith (.duty 0) Res.AtMost", "¬ AtMostWith .turn Res.AtMost")],
        {"atMost_needs_hasAuth"}),
    "unread-key-restored": ("Turns", [("¬ AtMostWith .cred Res.AtMost", "¬ AtMostWith .turn Res.AtMost")],
        {"atMost_needs_unread"}),
    "unread-authority-restored": ("Turns", [("¬ AuthIff .cred", "¬ AuthIff .turn")], {"auth_iff_needs_unread"}),
    "room-restored": ("Turns", [("¬ AddTurn Anything", "¬ AddTurn Room")], {"room_needed"}),
}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    texts = {name: edit((HERE / f"FairProgress/{module}.lean").read_text(encoding="utf-8"), edits, name)
             for name, (module, edits, _) in MUTANTS.items()}
    if sys.argv[1] == "--self-test":
        return
    work = Path(sys.argv[1])
    for name, (module, _, broken) in MUTANTS.items():
        src, log = work / name, work / f"{name}.log"
        shutil.copytree(HERE / "FairProgress", src / "FairProgress")
        source = src / f"FairProgress/{module}.lean"
        source.write_text(texts[name], encoding="utf-8")
        done = subprocess.run([sys.executable, "-B", "scripts/fixtures.py", "mutant", f"fair-progress-{name}",
                               "--src", str(src), "--fails", f"FairProgress.{module}", "--messages", str(log)],
                              cwd=ROOT, check=False)
        if done.returncode:
            raise SystemExit(f"{name}: not rejected")
        reject(name, 1, log.read_text(encoding="utf-8"), source, broken)
        killed("tests/roadmap/fair-progress/mutations.py", name, "tests/roadmap/fair-progress/check.sh")


if __name__ == "__main__":
    main()
