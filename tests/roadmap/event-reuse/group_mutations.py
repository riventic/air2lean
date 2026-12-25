#!/usr/bin/env python3
"""C14 mutants of the program that uses one `Thread.WaitGroup` twice (check.sh).

`run ROOT` changes `group.zig`'s `twice` in the translation `ROOT/EventReuse/Group.lean`. ROOT also
holds the built modules over that translation. Over the mutant
- the proof fails: `GroupClient.lean`'s `twice_eq`, from which `twice_spec` and `twice_safe` follow
  (scripts/lean_mutant.py);
- the run of `GroupRuns.lean` has another outcome: the kernel proves the negation of
  `twice_completes`.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, other_outcome, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

WAIT = "      let _i12 ← Zig.callC (Thread_WaitGroup_wait i11)\n"
RESET = "      let _i14 ← Zig.callC (Thread_WaitGroup_reset i13)\n"
MUTANTS = {
    # The first wait's mark is still in the group's state when `main` calls `isDone`.
    "group-not-reset": [(RESET, "")],
    # `main` resets the group while the first task can still call `finish`.
    "group-reset-before-finish": [(WAIT, "")],
}

SELF = "tests/roadmap/event-reuse/group_mutations.py"
CHECK = "tests/roadmap/event-reuse/check.sh"
GEN = Path("EventReuse/Group.lean")


def main(argv):
    if len(argv) != 3 or argv[1] != "run":
        raise SystemExit("usage: group_mutations.py run ROOT")
    lib = Path(argv[2])
    text = (lib / GEN).read_text(encoding="utf-8")
    client, runs = (lib / f"EventReuse/{module}.lean" for module in ("GroupClient", "GroupRuns"))
    for name, edits in MUTANTS.items():
        target = lib.parent / f"{lib.name}-{name}"
        shadow(lib, GEN, target)
        build_gen(name, target, GEN, edit(text, edits, name), target)
        reject(name, *run([client], target), client, ["twice_eq"])
        other_outcome(name, runs, "twice_completes", target)
        killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
