#!/usr/bin/env python3
"""Mutants of the Zig 0.14.1 `threadsync` translation (C14: the `Thread.*` contracts over every
enrolled version).

`run` builds, per mutant, a check tree (scripts/check-tree.py) with one mutated copy of the
committed 0.14.1 translation `tests/golden/0.14.1/threadsync/Gen.lean` in place of
`Proofs/Threadsync/Gen.lean`, and builds the proof module that must reject it there with Lake (so
the precompiled `fsym` engine runs as in the real build). The modules it imports must still build
(`imports`: the mutant changes only the code the module is about); the module must fail: Lake's
failed targets are that module alone, every error lies in its source, and only in the
declarations `broken`. A mutant that still builds, or fails elsewhere, aborts the run: a survivor
is a finding. Only a rejected mutant reports its kill. `--self-test` checks every anchor.

- `wake-wrong-op`: `Thread.Futex.LinuxImpl.wake` passes `FUTEX_WAIT | FUTEX_PRIVATE` (128), not
  `FUTEX_WAKE | FUTEX_PRIVATE` (129): the instance `Futex.linuxWake` (`LinuxWakeCode.impl_eq`,
  whose normal form fixes the op) has no proof.
- `wake-wrong-clamp`: its `math.cast(i32, c) orelse maxInt(i32)` falls back to `maxInt(i32) - 1`:
  for `c > maxInt(i32)` the count is not `LinuxWakeCode.count c`.
- `unlock-drops-wake`: `Thread.Mutex.FutexImpl.unlock` of a contended mutex (state 3) wakes no
  waiter (a lost wake-up): `ThreadMutex.mutexCode` (`ThreadMutexCode.futexUnlock_eq`) has no proof
  (Lean gives up on the equation with a deterministic heartbeat timeout), so `lock_wp`,
  `lock_wp_resource` and `unlock_wp`, stated through it, are undefined.
"""
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, error_decls  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

GEN = "tests/golden/0.14.1/threadsync/Gen.lean"
PUBLIC = "Proofs/Threadsync/Gen.lean"
CHECK = "tests/roadmap/threadsync-versions/check.sh"

# name -> (translated function, the one line of it that the mutant edits (a regex), its
# replacement, the proof module that must fail, the modules that must still build, the
# declarations that must hold the errors).
MUTANTS = {
    "wake-wrong-op": ("Thread_Futex_LinuxImpl_wake",
                      r"^ *let i\d+ ← Zig\.callC \(Zig\.Os\.Linux\.futex_3arg i\d+ \(129 : BitVec 32\) v\d+\)\n",
                      lambda line: line.replace("(129 : BitVec 32)", "(128 : BitVec 32)"),
                      "Proofs.Threadsync.Futex", [], ["linuxWake"]),
    "wake-wrong-clamp": ("Thread_Futex_LinuxImpl_wake",
                         r"^ *pure \(\.br\d+ \(2147483647 : BitVec 32\)\)\)\) .*\n",
                         lambda line: line.replace("(2147483647 : BitVec 32)", "(2147483646 : BitVec 32)"),
                         "Proofs.Threadsync.Futex", [], ["linuxWake"]),
    "unlock-drops-wake": ("Thread_Mutex_FutexImpl_unlock",
                          r"^ *let _i\d+ ← Zig\.callC \(Thread_Futex_wake i\d+ \(1 : BitVec 32\)\)\n",
                          lambda line: "",
                          "Proofs.Threadsync.ThreadMutex", ["Proofs.Threadsync.Futex"],
                          # the instance, and the theorems stated through it (then undefined)
                          ["mutexCode", "lock_wp", "lock_wp_resource", "unlock_wp"]),
}
# Lake prints a Lean error as `error: FILE:LINE:COL: message`; lean_mutant reads `FILE:LINE:COL: error`.
LAKE_ERROR = re.compile(r"^error: (\S+?):(\d+):(\d+): ", re.M)


def lake(tree, targets):
    done = subprocess.run(["lake", "build", *targets], cwd=tree, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def block(source, fn):
    """A translated function's declarations: from its `<fn>Locals` structure to the
    `attribute [zig_run]` line that ends with its name."""
    found = re.search(rf"^structure {fn}Locals where\n(?:.*\n)*?attribute \[zig_run\] {fn}\n",
                      source, re.M)
    if found is None:
        raise SystemExit(f"no declarations of {fn} in {GEN}")
    return found[0]


def mutants():
    """(name, mutated translation, module, imports, declarations that must fail) of every mutant."""
    source = (ROOT / GEN).read_text(encoding="utf-8")
    for name, (fn, pattern, change, module, imports, broken) in MUTANTS.items():
        decls = block(source, fn)
        lines = re.findall(pattern, decls, re.M)
        if len(lines) != 1:
            raise SystemExit(f"{GEN}: {len(lines)} anchors of {name} in {fn}, expected one")
        changed = decls.replace(lines[0], change(lines[0]))
        yield name, edit(source, [(decls, changed)], name), module, imports, broken


def run(work):
    work = Path(work)
    for name, text, module, imports, broken in mutants():
        module_source = ROOT / (module.replace(".", "/") + ".lean")
        mutated = work / f"{name}.Gen.lean"
        mutated.write_text(text, encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"threadsync-versions-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{PUBLIC}={mutated}"], cwd=ROOT, check=True)
        # One build: an imported proof that fails is among Lake's failed targets (an invalid mutant).
        rc, out = lake(tree, [*imports, module])
        failed = re.search(r"^Some required targets logged failures:\n((?:- .*\n?)*)", out, re.M)
        failed = {line[2:].strip() for line in failed.group(1).splitlines()} if failed else set()
        decls, stray = error_decls(LAKE_ERROR.sub(r"\1:\2:\3: error: ", out), module_source)
        problems = []
        if rc == 0:
            problems.append(f"{module} still builds")
        elif failed != {module}:
            problems.append(f"failed targets {sorted(failed)}, not {module} alone")
        if stray:
            problems.append(f"errors outside {module_source.name}: {stray[:3]}")
        if sorted(decls) != sorted(broken):
            problems.append(f"errors in {sorted(decls)}, expected in {sorted(broken)}")
        if problems:
            sys.stderr.write(out[-4000:])
            raise SystemExit(f"{name}: SURVIVED or rejected for another reason: " + "; ".join(problems))
        print(f"{name}: rejected, errors in {sorted(decls)}")
        log_kill("tests/roadmap/threadsync-versions/mutations.py", name, CHECK)


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (ROOT / GEN).read_text(encoding="utf-8")
        count = 0
        for name, text, *_ in mutants():
            assert text != source, name
            count += 1
        assert count == len(MUTANTS), count
        print(f"threadsync-versions mutant self-test: {count}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
