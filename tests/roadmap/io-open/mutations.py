#!/usr/bin/env python3
"""C14 mutants of the waking operation of std's `Io.Event`, `Io.Condition`, `Io.Semaphore` and
`Io.RwLock` (check.sh).

`run ROOT` changes one step of the retained 0.17.1 translation (`IoOpen/IoFutex.lean`) per mutant
and elaborates two modules over it. Both must fail, with an error in the named declaration
(scripts/lean_mutant.py): the primitive's code is no longer the code of its contract's instance, and
the kernel-computed run of `IoPrimRuns.lean`, whose sleeper nobody wakes, no longer completes. ROOT
holds the sources and the built modules of the 0.17.1 round (`ROOT/IoOpen`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

# name -> ((anchor, replacement), {module: the declaration that must fail})
MUTANTS = {
    # `set` wakes at most 0 threads instead of all.
    "io-event-set-wakes-nobody": (
        ("(Io_futexWake__anon_4452949d4fe3 p1 i7 (4294967295 : BitVec 32))",
         "(Io_futexWake__anon_4452949d4fe3 p1 i7 (0 : BitVec 32))"),
        {"IoEventSpec": "ioEventCode", "IoPrimRuns": "event_completes"}),
    # `signal` wakes a waiter but counts no signal, so the waiter sleeps again.
    "io-cond-signal-not-counted": (
        ("let i26 ← Zig.add false i25 (1 : BitVec 16)", "let i26 ← Zig.add false i25 (0 : BitVec 16)"),
        {"IoCondSpec": "ioCondCode", "IoPrimRuns": "cond_completes"}),
    # `post` adds a permit without a signal.
    "io-sem-post-no-signal": (
        ("let _i9 ← Zig.callC (Io_Condition_signal i8 p1)", "let _i9 ← pure ()"),
        {"IoSemSpec": "ioSemCode", "IoPrimRuns": "sem_completes"}),
    # The last reader leaves without a post for the waiting writer.
    "io-rwlock-last-reader-no-post": (
        ("let _i17 ← Zig.callC (Io_Semaphore_post i16 p1)", "let _i17 ← pure ()"),
        {"IoRwLockSpec": "ioRwLockCode", "IoPrimRuns": "rwlock_completes"}),
}


SELF = "tests/roadmap/io-open/mutations.py"
CHECK = "tests/roadmap/io-open/check.sh"
GEN = Path("IoOpen/IoFutex.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (change, broken) in MUTANTS.items():
        yield name, edit(text, [change], name), broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"io-open mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            for module, declaration in broken.items():
                source = lib / "IoOpen" / f"{module}.lean"
                reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
