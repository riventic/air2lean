#!/usr/bin/env python3
"""C14 mutants of the client whose condition starts after a join (check.sh).

`run ROOT` changes the retained 0.17.1 translation (`CondLate/Gen.lean`) per mutant. ROOT holds the
sources and the built modules of the 0.17.1 translation (`ROOT/CondLate`). Over the mutant the proof must
fail, with an error in the named declaration of `Client.lean` (scripts/lean_mutant.py), and the kernel
proves that the named run of `Runs.lean` has another result. `condition-wait-not-looped` has no such run: std's
condition wakes no waiter without a signal, and the one signal of this program comes after `ready` is
true. Its proof fails, because the contract does not promise `ready` (`Neg.lean`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

JOIN = "      let _i10 ← Zig.joinC v5\n"
READ = "      let i13 ← Zig.load (BitVec 32) 4 i1\n"
SIGNAL = ("    let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))\n"
          "    let _i13 ← Zig.callC (Io_Condition_signal i12 p1)\n")
WAITED = ("      let _i56 ← Zig.callC (Io_Condition_waitUncancelable i54 p0 i55)\n"
          "      pure .br49)")
SET = "            let _i65 ← Zig.callC (Io_Event_set i64 p0)\n"
# name -> (edits, the declaration of Client.lean that must fail, the run with another result)
MUTANTS = {
    # `main` reads the seed for the `Box` before it joins the helper.
    "condition-box-before-join": ([(JOIN, ""), (READ, READ + JOIN)], "lateCode", "first_run"),
    # The producer stores `ready` and wakes nobody.
    "condition-signal-dropped": ([(SIGNAL, "")], "lateCode", "both_run"),
    # `main` goes on after its first wait, whatever `ready` is.
    "condition-wait-not-looped": (
        [(WAITED, WAITED.replace(".br49", ".br47"))], "lateCode", None),
    # `main` joins the bystander without the event's set.
    "condition-event-not-set": ([(SET, "")], "lateCode", "both_run"),
}

SELF = "tests/roadmap/cond-late/mutations.py"
CHECK = "tests/roadmap/cond-late/check.sh"
GEN = Path("CondLate/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (edits, declaration, broken) in MUTANTS.items():
        yield name, edit(text, edits, name), declaration, broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-late mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, declaration, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "CondLate/Client.lean"
            reject(name, *run([source], target), source, [declaration])
            if broken:
                other_outcome(name, HERE / "CondLate/Runs.lean", broken, target, "letI := handExt")
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
