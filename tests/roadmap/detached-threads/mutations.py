#!/usr/bin/env python3
"""C07 mutants of `Thread.detach` in the retained detached-threads translation (`Detached/Gen.lean`).

`run WORK` takes the directory `check.sh` built the clean `Detached/Gen.olean` in (LEAN_PATH must
reach the Lake libraries). For each mutant below it builds a copy of Gen.lean where every
`Zig.detachC` is a mutant detach (the model's checks, another change of the thread record),
elaborates `Detached/Witness.lean` against it and requires the named witnesses to fail
(`lean_mutant.reject`). A mutant that fails to build, or fails for another reason, aborts the run.
Only a rejected mutant reports its kill. `--self-test` checks every anchor.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

GEN = "Detached/Gen.lean"
WITNESS = HERE / "Detached/Witness.lean"
TGT_END = "  | readLocal (a : Zig.Ptr)\n"


def detach_with(update):
    """`Thread.detach` (`ZigLean/Mem/Thread.lean`) with the record change UPDATE, after `Tgt`."""
    return TGT_END + f"""
def mutantDetachC {{σ : Type}} (tid : Zig.ThreadId) : Zig.CM Tgt σ Unit :=
  Zig.callMC do
    let m ← get
    let some rec := m.threads[tid]?
      | throw .illegal
    if rec.spawner != m.current || rec.joined || m.isGated tid then throw .illegal
    set {{ m with threads := m.threads.set! tid {{ rec with {update} }} }}
"""


# The three detach calls of the translation (`detachGlobal`, `detachStack`, `joinAfterDetach`).
CALLS = [
    ("let _i10 ← Zig.detachC v1\n      pure", "let _i10 ← mutantDetachC v1\n      pure"),
    ("let _i12 ← Zig.detachC v3", "let _i12 ← mutantDetachC v3"),
    ("let _i10 ← Zig.detachC v1\n      let _i11", "let _i10 ← mutantDetachC v1\n      let _i11"),
]

# name -> (record change, witnesses of Witness.lean that must fail).
MUTANTS = {
    # The detach releases the thread but does not consume the handle: the join after it waits for
    # the thread and succeeds, and `main` ends with an unjoined thread.
    "keep-handle": ("released := true", ["join_after_detach_illegal", "detachGlobal_ok"]),
    # The detach consumes the handle as a join would, without `released`: `Mem.solo` counts the
    # running thread as joined and skips the race scan (docs/architecture-audit/2026-12-08-detached-solo-race.md).
    "not-released": ("joined := true", ["global_read_races"]),
}


def mutated(name):
    update, _ = MUTANTS[name]
    return edit((HERE / GEN).read_text(encoding="utf-8"), [(TGT_END, detach_with(update))] + CALLS, name)


def run(work):
    for name, (_, broken) in MUTANTS.items():
        target = Path(work) / "mutants" / name
        build_gen(name, target, GEN, mutated(name), work)
        rc, out = run_lean(["-R", HERE, WITNESS], target, work)
        reject(name, rc, out, WITNESS, broken)
        log_kill("tests/roadmap/detached-threads/mutations.py", name, "tests/roadmap/detached-threads/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            text = mutated(name)
            assert text != source and "Zig.detachC" not in text, name
        print(f"detached-threads mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
