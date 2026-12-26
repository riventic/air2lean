#!/usr/bin/env python3
"""C07 mutants of the join handles' rules (`docs/std-models.md`, "Join right of a thread handle").

`run WORK` takes the directory `check.sh` built the clean `Detached/Gen.olean` in (LEAN_PATH must
reach the Lake libraries).

* `MUTANTS`: `Thread.detach` in the retained translation. Each builds a copy of `Detached/Gen.lean`
  where every `Zig.detachC` is a mutant detach (the model's checks, another change of the thread
  record) and elaborates `Detached/Witness.lean` against it.
* `MODEL_MUTANTS`: the model. Each builds a copy of one library module, which shadows its original for
  `Runtime.lean` (`lean_mutant.shadow`).

The named theorems must fail (`lean_mutant.reject`). A mutant that fails to build, or fails for another
reason, aborts the run. Only a rejected mutant reports its kill. `--self-test` checks every anchor.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean, shadow  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

ROOT = HERE.parents[2]
LIB = ROOT / ".lake/build/lib/lean"
GEN = "Detached/Gen.lean"
WITNESS = HERE / "Detached/Witness.lean"
RUNTIME = HERE / "Runtime.lean"
SELF = "tests/roadmap/detached-threads/mutations.py"
CHECK = "tests/roadmap/detached-threads/check.sh"
TGT_END = "  | readLocal (a : Zig.Ptr)\n"


def detach_with(update):
    """`Thread.detach` (`ZigLean/Mem/Thread.lean`) with the record change UPDATE, after `Tgt`."""
    return TGT_END + f"""
def mutantDetachC {{σ : Type}} (tid : Zig.ThreadId) : Zig.CM Tgt σ Unit :=
  Zig.callMC do
    let m ← get
    let some rec := m.threads[tid]?
      | throw .illegal
    if !Zig.Thread.handleOpen m tid then throw .illegal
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
    # The detach does not consume the handle: the join after it waits for the thread and succeeds. (With
    # `released := true` alone the wait is `.illegal`, too: `Thread.joinValid` admits no released thread.)
    "keep-handle": ("joined := false", ["detachGlobal_ok", "join_after_detach_illegal"]),
    # The detach consumes the handle as a join would, without `released`: `Mem.solo` counts the
    # running thread as joined and skips the race scan (docs/architecture-audit/2026-12-08-detached-solo-race.md).
    "not-released": ("joined := true", ["global_read_races"]),
}

THREAD = "ZigLean/Mem/Thread.lean"
OWN, COVERED = "rec.spawner == m.current", "m.born[tid]?.any (VClock.le · (m.clocks[m.current]!))"
TAKE = "def groupTake (g : Ptr) : MemM (Array ThreadId) := do\n"
TOKEN = "  let t ← groupTokenOk g\n"
# name -> (module, edits, theorems of Runtime.lean that must fail).
MODEL_MUTANTS = {
    # Who may consume a handle (`Thread.handleOpen`): only the spawner, as before C07; anyone; again
    # after a detach; again while a join waits. (Without the edge check `await_unordered_illegal` holds:
    # the plain write at the end of the await races with the spawner's count of the task.)
    "handle-spawner-only": (THREAD, [(f"({OWN} || {COVERED})", f"({OWN})")],
                            ["moved_ok", "movedDetach_ok", "hand_over_acq_rel_ok"]),
    "handle-no-edge": (THREAD, [(f"({OWN} || {COVERED})", f"({OWN} || true)")],
                       ["hand_over_relaxed_illegal"]),
    "handle-after-detach": (THREAD, [("!rec.joined && rec.joiner.isNone && !m", "rec.joiner.isNone && !m")],
                            ["detach_twice_illegal"]),
    "handle-while-joined": (THREAD, [("!rec.joined && rec.joiner.isNone && !m", "!rec.joined && !m")],
                            ["detach_while_joined_illegal"]),
    # A circle of joins is not looked for: a deadlock.
    "join-circle": (THREAD, [(" &&\n    !joinCycle m caller", "")], ["circle_illegal"]),
    # The end of a block spares the accesses of a thread that the current one spawned and another joined.
    "free-exempts-spawner": ("ZigLean/Mem/Basic.lean", [("r.joiner == some m.current && r.joined && !r.released",
                                                         "r.spawner == m.current && r.joined && !r.released")],
                             ["free_unordered_illegal"]),
    # The take of a group (`Thread.groupTake`): no access to the group's bytes, so no edge from the end of
    # the await before it; a second awaiter, which finds a group without tasks (the token's
    # test and the write of `state` reject one too, so the mutant takes the token from the record).
    "group-take-no-edge": (THREAD, [(TOKEN, "  let t : Option ThreadId := none\n")],
                           ["reuse_unordered_illegal"]),
    "group-second-awaiter": (THREAD, [(f"{TAKE}  if (← get).groupAwaited g then throw .illegal\n{TOKEN}",
                                        f"{TAKE}  let _ ← groupToken g\n"
                                        "  let t := ((← get).groupTasks g).back?\n")],
                             ["inside_task_awaited_illegal"]),
    # `main`'s end ends the run: a detached thread takes no turn after it.
    "main-end-exits": ("ZigLean/Conc/Sched.lean", [("if s.detachedRuns s.mem then", "if false then")],
                       ["stack_read_after_main", "freed_at_end_illegal"]),
    # After `main`'s end only detached threads take turns.
    "main-end-detached-only": ("ZigLean/Conc/Sched.lean",
                               [("  | fuel + 1, s =>\n    let ready := s.ready\n",
                                 "  | fuel + 1, s =>\n    let ready := s.ready.filter fun t => s.mem.threads[t]?.any (·.released)\n")],
                               ["undetached_beside_detached_illegal"]),
    # `main`'s end asks only for the threads that `main` spawned.
    "leak-by-child": (THREAD, [("m.threads.any fun r => !r.joined", "m.threads.any fun r => r.spawner == 0 && !r.joined")],
                      ["child_leak_illegal"]),
    # `main`'s end asks for nothing while the program has only joinable threads.
    "leak-never": ("ZigLean/Conc/Sched.lean", [("  m.unjoined && !s.detachedRuns m", "  m.unjoined && s.detachedRuns m")],
                   ["unjoined_illegal", "child_leak_illegal", "lost_illegal", "held_by_detached_ok"]),
}


def mutated(name):
    update, _ = MUTANTS[name]
    return edit((HERE / GEN).read_text(encoding="utf-8"), [(TGT_END, detach_with(update))] + CALLS, name)


def model_mutated(name):
    module, edits, _ = MODEL_MUTANTS[name]
    return edit((ROOT / module).read_text(encoding="utf-8"), edits, name)


def run(work):
    for name, (_, broken) in MUTANTS.items():
        target = Path(work) / "mutants" / name
        build_gen(name, target, GEN, mutated(name), work)
        rc, out = run_lean(["-R", HERE, WITNESS], target, work)
        reject(name, rc, out, WITNESS, broken)
        log_kill(SELF, name, CHECK)
    for name, (module, _, broken) in MODEL_MUTANTS.items():
        target = Path(work) / "mutants" / name
        shadow(LIB, module, target)
        build_gen(name, target, module, model_mutated(name), work)
        rc, out = run_lean([RUNTIME], target, work)
        reject(name, rc, out, RUNTIME, broken)
        log_kill(SELF, name, CHECK)


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            text = mutated(name)
            assert text != source and "Zig.detachC" not in text, name
        for name, (module, _, _) in MODEL_MUTANTS.items():
            assert model_mutated(name) != (ROOT / module).read_text(encoding="utf-8"), name
        print(f"detached-threads mutant self-test: {len(MUTANTS) + len(MODEL_MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
