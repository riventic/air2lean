#!/usr/bin/env python3
"""C14 mutants of std's `Thread.RwLock` and `Thread.Semaphore` (check.sh).

`run ROOT` changes the x86_64-linux translation of 0.15.2 once per mutant and elaborates two modules
over it (scripts/lean_mutant.py). `Spec.lean` must fail with an error in the named declaration: the
mutated function is not the code that the contract is proved from. And the named run of `Runs.lean` has
another outcome: the kernel proves the negation of its theorem. ROOT holds the sources and the built
modules of the translation (`ROOT/ThreadRwLock`).
`--self-test` checks each anchor in the retained translation.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

# name -> ((anchor, replacement), the declaration of Spec.lean that must fail, the run of Runs.lean
# that must have another outcome)
MUTANTS = {
    # `lock` goes on while readers hold the lock.
    "writer-ignores-readers": (
        ("""      let i10 ← pure (i9 != (0 : BitVec 64))
      if i10 then (do
        let i12""", """      let i10 ← pure false
      if i10 then (do
        let i12"""), "threadRwLockCode", "writer_waits"),
    # `unlock` keeps the writing bit: the next writer's add carries out of it.
    "unlock-keeps-writing": (
        ("(18446744073709551614 : BitVec 64)", "(18446744073709551615 : BitVec 64)"),
        "threadRwLockCode", "writer_waits"),
    # A reader on the slow path is not counted.
    "slow-reader-not-counted": (
        ("8 i31 (4294967296 : BitVec 64)", "8 i31 (0 : BitVec 64)"), "threadRwLockCode", "read_during"),
    # The last reader does not wake the writer that waits for it.
    "last-reader-no-post": (
        ("let _i16 ← Zig.callC (Thread_Semaphore_post i15)", "let _i16 ← pure ()"),
        "threadRwLockCode", "writer_waits"),
    # `tryLockShared` takes the refusal of the outer mutex for the lock.
    "try-reader-ignores-refusal": (
        ("let i22 ← Zig.callC (Thread_Mutex_tryLock i21)",
         "let i22 ← Zig.callC (Thread_Mutex_tryLock i21)\n        let i22 ← pure (i22 || true)"),
        "threadRwLockTryCode", "try_refused"),
    # `Semaphore.wait` does not take the permit.
    "wait-keeps-permit": (
        ("let i19 ← Zig.sub false i18 (1 : BitVec 64)", "let i19 ← Zig.sub false i18 (0 : BitVec 64)"),
        "threadSemCode", "leakyWait_deadlock"),
    # `Semaphore.post` gives no permit back.
    "post-without-permit": (
        ("let i5 ← Zig.add false i4 (1 : BitVec 64)", "let i5 ← Zig.add false i4 (0 : BitVec 64)"),
        "threadSemCode", "sem_run"),
}

SELF = "tests/roadmap/thread-rwlock/mutations.py"
CHECK = "tests/roadmap/thread-rwlock/check.sh"
GEN = Path("ThreadRwLock/Gen.lean")


def mutants(gen):
    text = gen.read_text(encoding="utf-8")
    for name, (change, proof, broken) in MUTANTS.items():
        yield name, edit(text, [change], name), proof, broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"thread-rwlock mutant self-test: {len(list(mutants(HERE / GEN)))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, proof, broken in mutants(lib / GEN):
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            source = lib / "ThreadRwLock/Spec.lean"
            reject(name, *run([source], target), source, [proof])
            other_outcome(name, HERE / "ThreadRwLock/Runs.lean", broken, target)
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
