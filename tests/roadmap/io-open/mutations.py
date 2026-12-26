#!/usr/bin/env python3
"""C14 mutants of std's code over an open `std.Io` (check.sh): the waking operation of `Io.Event`,
`Io.Condition`, `Io.Semaphore` and `Io.RwLock`, and the read-back of an operation's result in
`Io.File.writeStreaming` and `readStreaming`, and the index of `writeStreamingAll`'s loop.

`run ROOT` changes one step of a retained 0.17.1 translation (`IoOpen/IoFutex.lean`,
`IoOpen/IoFile.lean`) per mutant and elaborates the named modules over it. Each must fail, with an
error in the named declaration (scripts/lean_mutant.py): a primitive's code is no longer the code of
its contract's instance, and the kernel-computed run of `IoPrimRuns.lean`, whose sleeper nobody
wakes, no longer completes; a wrapper that reads the stored result back wrongly has no proof. ROOT
holds the sources and the built modules of the 0.17.1 round (`ROOT/IoOpen`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

# The changed translation -> name -> ((anchor, replacement), {module: the declaration that must fail}).
# A run of `RUNS` must have another outcome instead.
RUNS, RUN_PREFIX = "IoPrimRuns", "letI := handExt fw fk;"
MUTANTS = {"IoFutex": {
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
}, "IoFile": {
    # The payload is read at an error set without `error.BrokenPipe`, which the slot may return.
    "io-file-write-reads-smaller-error-set": (
        ('let i26 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc '
         '(⟨#["AccessDenied", "BrokenPipe", ',
         'let i26 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc '
         '(⟨#["AccessDenied", '),
        {"IoFileSpec": "writeStreaming_spec"}),
    # The tag check asks for the arm of the other operation.
    "io-file-read-checks-other-arm": (
        ("(i16 == Io_OperationTag.file_read_streaming)", "(i16 == Io_OperationTag.file_write_streaming)"),
        {"IoFileSpec": "readStreaming_spec"}),
    # `writeStreamingAll` goes on from the last count, not from the sum of the counts.
    "io-file-write-all-forgets-index": (
        ("let i44 ← Zig.add false i14 v40", "let i44 ← pure v40"),
        {"IoFileAll": "writeStreamingAll_spec"}),
}}


SELF = "tests/roadmap/io-open/mutations.py"
CHECK = "tests/roadmap/io-open/check.sh"


def mutants():
    for module, changes in MUTANTS.items():
        gen = Path("IoOpen") / f"{module}.lean"
        text = (HERE / gen).read_text(encoding="utf-8")
        for name, (change, broken) in changes.items():
            yield name, gen, edit(text, [change], name), broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"io-open mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, gen, text, broken in mutants():
            target = lib.parent / name
            shadow(lib, gen, target)
            build_gen(name, target, gen, text, target)
            for module, declaration in broken.items():
                if module == RUNS:
                    other_outcome(name, HERE / f"IoOpen/{module}.lean", declaration, target, RUN_PREFIX)
                else:
                    source = lib / "IoOpen" / f"{module}.lean"
                    reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
