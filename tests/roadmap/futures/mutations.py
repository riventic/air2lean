#!/usr/bin/env python3
"""C08 mutants of the retained futures translations (`Futures/Gen.lean`, `FuturesEnv17/Gen.lean`).

`run WORK` takes the directory `check.sh` built the clean Gen.olean files in (LEAN_PATH must
reach the Lake libraries), builds one mutated Gen.lean per mutant below it and runs the fixture's
own checks against it: a `runtime` mutant is run by `Futures/Runtime.lean` (every schedule of each
program) and killed only by the `require` failure named in the table, a `proof` mutant by the
elaboration of `Futures/Proofs.lean`, a `strict` mutant by `Futures/Strict.lean`, an `env` mutant
(of `FuturesEnv17/Gen.lean`) by `EnvRead/FuturesEnv17.lean`, killed only by
errors in the named theorems. A mutant that
fails to build, or fails for another reason, aborts the run; a survivor is a finding. Only a
rejected mutant reports its kill (`kill`). `--self-test` checks every anchor.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

GEN = "Futures/Gen.lean"
RUNTIME = HERE / "Futures/Runtime.lean"
PROOFS = HERE / "Futures/Proofs.lean"
STRICT = HERE / "Futures/Strict.lean"
ENV_GEN = "FuturesEnv17/Gen.lean"
ENV_PROOFS = HERE / "EnvRead/FuturesEnv17.lean"
AWAIT_VALUE_END = ("let i6 ← Zig.awaitC (α := BitVec 32) p0 i2\n    pure (.ret i6)) : Zig.CM Tgt awaitValueLocals "
                   "awaitValueExit).run' { (default : awaitValueLocals) with f := s2 }\n  Zig.free s2\n")

# name -> (edits, ("runtime", failing message) | ("proof", "strict" or "env", theorems that must fail)).
# Each `old` occurs exactly once in the retained translation.
MUTANTS = {
    # The task computes another function: the awaited value is not the task's result.
    "task-result-wrong": ([
        ("let i1 ← pure (Zig.mulWrap p0 p0)", "let i1 ← pure (Zig.addWrap p0 p0)"),
    ], ("runtime", "await did not return the task result for 1")),
    # The second `await` of a consumed future forgets the stored result.
    "second-await-result-dropped": ([
        ("let i8 ← pure (Zig.addWrap i6 i7)", "let i8 ← pure i6"),
    ], ("runtime", "a second await did not return the stored result for 1")),
    # Awaiting the first handle again would lose the second task and return the wrong result.
    "pair-reuses-first-handle": ([
        ("let i12 ← Zig.awaitC (α := BitVec 32) p0 i7", "let i12 ← Zig.awaitC (α := BitVec 32) p0 i3"),
    ], ("runtime", "two future results did not preserve their handles for 0")),
    # The task stores another value through its captured pointer.
    "task-write-through-capture-lost": ([
        ("Zig.store (α := BitVec 32) 4 p0 p1\n", "Zig.store (α := BitVec 32) 4 p0 (0 : BitVec 32)\n"),
    ], ("runtime", "the task's write through its captured pointer was lost for 1")),
    # The task's `error.Zero` is turned into a success.
    "task-error-not-propagated": ([
        ("pure (.ret (.error \"Zero\" : Except Zig.ErrName (BitVec 32)))",
         "pure (.ret (.ok (0 : BitVec 32) : Except Zig.ErrName (BitVec 32)))"),
    ], ("runtime", "error not propagated")),
    # `cancel` only awaits: the request is never recorded, so no schedule delivers `Canceled`.
    "cancel-is-await": ([
        ("Zig.cancelC (α := Except Zig.ErrName (BitVec 32)) p0 i2)",
         "Zig.awaitC (α := Except Zig.ErrName (BitVec 32)) p0 i2)"),
    ], ("runtime", "no schedule observed Canceled for 0")),
    # The task never reaches its cancelation point.
    "cancel-point-skipped": ([
        ("let i2 ← Zig.checkCancelC p0\n", "let i2 ← pure (Except.ok () : Except Zig.ErrName Unit)\n"),
    ], ("runtime", "no schedule observed Canceled for 0")),
    # The future's storage in the awaiting frame is never released. The partial result
    # (`awaitValue_wp`, an `fsym` walk) does not speak about the frame's blocks; the strict proof
    # owns the storage and releases it at the end (`wp_free_last`).
    "future-storage-leaked": ([
        (AWAIT_VALUE_END, AWAIT_VALUE_END.removesuffix("  Zig.free s2\n")),
    ], ("strict", ["awaitValue_main"])),
    # Freeing the future twice is illegal even if the task and the returned value are correct.
    "owned-future-double-free": ([
        ("  Zig.free s4\n  Zig.free s2", "  Zig.free s4\n  Zig.free s4\n  Zig.free s2"),
    ], ("strict", ["awaitOwned_main"])),
    # The task reports a failed read(2) as a read of no byte: the parent never sees the error.
    "env-task-error-swallowed": ([
        ("pure (.br5 (.error \"InputOutput\" : Except Zig.ErrName (BitVec 64)))",
         "pure (.br5 (.ok (0 : BitVec 64) : Except Zig.ErrName (BitVec 64)))"),
    ], ("env", ["readOne_spec", "returns_answers"])),
    # The parent ignores the task's count: at the end of input it returns its own initial byte.
    "env-parent-ignores-count": ([
        ("pure (.ret (.error \"EndOfStream\" : Except Zig.ErrName (BitVec 8)))", "pure .br14"),
    ], ("env", ["awaitRead_main", "returns_answers"])),
}


def generated(name):
    """The retained translation that the mutant changes."""
    return ENV_GEN if MUTANTS[name][1][0] == "env" else GEN


def build(name, work):
    edits, _ = MUTANTS[name]
    target, gen = Path(work) / "mutants" / name, generated(name)
    build_gen(name, target, gen, edit((HERE / gen).read_text(encoding="utf-8"), edits, name), work)
    return target


def run(work):
    for name, (_, how) in MUTANTS.items():
        target = build(name, work)
        if how[0] == "runtime":
            rc, out = run_lean(["-R", HERE, "--run", RUNTIME], target, work)
            if rc == 0 or f"uncaught exception: {how[1]}" not in out:
                sys.stderr.write(out[-3000:])
                raise SystemExit(f"{name}: SURVIVED or failed for another reason (expected {how[1]!r}, exit {rc})")
            print(f"{name}: rejected by the runtime schedules: {how[1]}")
        else:
            proof = ENV_PROOFS if how[0] == "env" else PROOFS
            if how[0] == "strict":
                # Strict imports the generated task equations from Proofs. Rebuild them
                # against this mutant so a stale clean olean can never furnish a proof.
                rc, out = run_lean(["-R", HERE, "-o", target / "Futures/Proofs.olean", PROOFS], target, work)
                if rc:
                    sys.stderr.write(out[-3000:])
                    raise SystemExit(f"{name}: prerequisite proofs failed before the strict check")
                proof = STRICT
            rc, out = run_lean(["-R", HERE, proof], target, work)
            reject(name, rc, out, proof, how[1])
        log_kill("tests/roadmap/futures/mutations.py", name, "tests/roadmap/futures/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name, (edits, _) in MUTANTS.items():
            source = (HERE / generated(name)).read_text(encoding="utf-8")
            assert edit(source, edits, name) != source, name
        print(f"futures mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
