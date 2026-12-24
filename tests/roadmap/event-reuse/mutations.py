#!/usr/bin/env python3
"""C14 mutants of the program that uses one `Io.Event` twice (check.sh).

`run ROOT` changes the retained 0.17.1 translation (`EventReuse/Gen.lean`) per mutant and elaborates
two modules over it. Both must fail, with an error in the named declaration (scripts/lean_mutant.py):
the proof (`Spec.lean` when std's code changes, `Client.lean` when the client does) and one
kernel-computed run of `Runs.lean`, which then ends in another result. ROOT holds the sources and the
built modules of the 0.17.1 translation (`ROOT/EventReuse`).
`--self-test` checks every anchor.
"""
from pathlib import Path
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
    "event-not-reset": ([(RESET, ""), UNCHECKED], ("Client", "twice_wp"), "overlap_run"),
    # The second task can set the event before the reset, which then removes its set.
    "event-reset-after-spawn": (
        [(RESET, ""), UNCHECKED, (SECOND, SECOND + RESET.replace("      ", "        ", 1))],
        ("Client", "twice_wp"), "early_run"),
    # A task sets the event before it stores.
    "event-set-before-store": ([(SET, ""), (LOCK, SET + LOCK)], ("Client", "add_wp"), "early_run"),
    # std's reset leaves the event set.
    "event-reset-stores-set": (
        [(STORE, STORE.replace("unset", "is_set"))], ("Spec", "ioEventCode"), "overlap_run"),
}

SELF = "tests/roadmap/event-reuse/mutations.py"
CHECK = "tests/roadmap/event-reuse/check.sh"
GEN = Path("EventReuse/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (edits, proof, broken) in MUTANTS.items():
        yield name, edit(text, edits, name), (proof, ("Runs", broken))


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"event-reuse mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, checks in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            for module, declaration in checks:
                source = lib / "EventReuse" / f"{module}.lean"
                reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
