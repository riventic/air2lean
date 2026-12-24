#!/usr/bin/env python3
"""C07 mutants of the target gate of `Thread.detach` (premise STD-03).

`run` builds the translator with each mutant below in a check tree and runs `targets.py`'s check
on it. The mutant is killed only if the check finds an export admitted that must be rejected
(`targets.Admitted`); a mutant that does not build, or fails otherwise, aborts the run. A run
takes a translator build per mutant, so `check.sh` only checks the anchors (`--self-test`).
"""
import argparse
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(HERE)]
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402
import targets  # noqa: E402

SELF = "tests/roadmap/detached-threads/gate_mutants.py"
KILLER = "tests/roadmap/detached-threads/check.sh"
TABLE = "Air2Lean/StdModels.lean"
# mutant -> (file, [(old, new)])
MUTANTS = {
    # The review of 0.14.1 and 0.15.2 covers every target.
    "every-target": (TABLE, [("(pthreadsOnly [.v0_14_1, .v0_15_2] detachClearTid threadZig)", "threadZig")]),
    # An export that does not record `link_libc` counts as one with libc.
    "unrecorded-libc": ("Air2Lean/Air/Dialect.lean", [('(d.os == "linux" && d.linkLibc == some true)',
                                                       '(d.os == "linux" && d.linkLibc != some false)')]),
}


def mutated(name):
    path, edits = MUTANTS[name]
    return path, edit((ROOT / path).read_text(encoding="utf-8"), edits, name)


def run(work):
    work.mkdir(parents=True, exist_ok=True)
    for name in MUTANTS:
        path, text = mutated(name)
        source = work / f"{name}.lean"
        source.write_text(text, encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"detach-gate-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{path}={source}"], cwd=ROOT, check=True)
        built = subprocess.run(["lake", "build", "air2lean"], cwd=tree, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        if built.returncode != 0:
            sys.stderr.write(built.stdout[-4000:])
            raise SystemExit(f"{name}: the mutated translator does not build (an invalid mutant)")
        try:
            targets.check(tree / ".lake/build/bin/air2lean")
        except targets.Admitted as missed:
            print(f"{name}: rejected: {missed}")
            log_kill(SELF, name, KILLER)
            continue
        raise SystemExit(f"{name}: SURVIVED (targets.py passes on the mutant)")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("command", nargs="?", choices=["run"])
    parser.add_argument("work", type=Path, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        for name in MUTANTS:
            mutated(name)
        print(f"detach gate mutant self-test: {len(MUTANTS)}")
    elif args.command == "run" and args.work:
        run(args.work)
    else:
        parser.error("usage: gate_mutants.py --self-test | run WORK")


if __name__ == "__main__":
    main()
