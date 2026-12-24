#!/usr/bin/env python3
"""C14 mutants of std's `Io.Condition.waitTimeout` (check.sh).

`run ROOT` changes one step of the wait in the retained 0.17.1 translation (`CondTimeout/Gen.lean`) per
mutant. Over it `Spec.lean` must fail, with an error in the named declaration
(scripts/lean_mutant.py): the wait is no longer the code whose contract is proved. And the named run
of `Runs.lean` has another outcome: the kernel proves the negation of its theorem. ROOT holds the
sources and the built modules (`ROOT/CondTimeout`).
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

SIGNALS = "let i17 ← pure (Zig.min false i13 i16)"
CHECK_PAST = "let i99 ← pure (Zig.ge true i98 (0 : BitVec 96))"
# name -> (the function, (anchor, replacement), the declaration of Spec.lean that must fail, the run
# of Runs.lean that must have another outcome)
MUTANTS = {
    # The waiter that timed out stays counted, so a later signal is posted for nobody.
    "timeout-keeps-registration": (
        "Io_Condition_waitTimeout.loop24",
        ("let _i101 ← Zig.callC (Io_Condition_deregister p0 p1)", "let _i101 ← pure ()"),
        "ioCondTimedCode", "timeout_run"),
    # `error.Timeout` comes back without the mutex.
    "timeout-without-mutex": (
        "Io_Condition_waitTimeout.loop24",
        ("let _i102 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)", "let _i102 ← pure ()"),
        "ioCondTimedCode", "timeout_run"),
    # At the deadline the wait does not end. (`timeout_run` then has no end; in `absorbed_run` the
    # waiter's next look finds the signal.)
    "timeout-only-past-deadline": (
        "Io_Condition_waitTimeout.loop24", (CHECK_PAST, CHECK_PAST.replace("Zig.ge", "Zig.gt")),
        "ioCondTimedCode", "absorbed_run"),
    # The waiter that times out takes a pending signal with it, also one for another waiter.
    "timeout-takes-signal": (
        "Io_Condition_deregister.loop10",
        (SIGNALS, "let i17 ← pure (Zig.min false (i13 - Zig.min false i13 1) i16)"),
        "ioCondCancelCode", "kept_run"),
}

SELF = "tests/roadmap/cond-timeout/mutations.py"
CHECK = "tests/roadmap/cond-timeout/check.sh"
GEN = Path("CondTimeout/Gen.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (function, change, code, broken) in MUTANTS.items():
        start = text.index(f"def {function} ")
        end = text.index("\n\n", start)
        body = edit(text[start:end], [change], name)
        yield name, text[:start] + body + text[end:], code, broken


def negated_run(target, name):
    """A copy of Runs.lean whose one theorem is the negation of the run NAME. (A check that the run
    fails would say less, and a failed kernel evaluation takes three times the memory.)"""
    blocks = (HERE / "CondTimeout/Runs.lean").read_text(encoding="utf-8").split("\n\n")
    theorem = re.compile(r"^theorem (\w+)", re.M)
    text = "\n\n".join(b for b in blocks if set(theorem.findall(b)) <= {name})
    head = f"theorem {name} : letI := extAt 5\n    "
    start = text.index(head) + len(head)
    end = text.index(" := by\n", start)
    source = target / "Runs.lean"
    source.write_text(f"{text[:start]}¬ ({text[start:end]}){text[end:]}", encoding="utf-8")
    return source


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-timeout mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, code, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "CondTimeout/Spec.lean"
            reject(name, *run([source], target), source, [code])
            rc, out = run([negated_run(target, broken)], target)
            if rc != 0:
                sys.stderr.write(out[-4000:])
                raise SystemExit(f"{name}: SURVIVED: no proof that {broken} has another outcome")
            print(f"{name}: {broken} has another outcome")
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
