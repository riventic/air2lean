#!/usr/bin/env python3
"""Mutants of the `threadsync` translations (C14: the `Thread.*` contracts over every enrolled
version and target).

`run` builds, per mutant, a check tree (scripts/check-tree.py) with one mutated copy of the
committed 0.14.1 translation `tests/golden/0.14.1/threadsync/Gen.lean` in place of
`Proofs/Threadsync/Gen.lean`, and builds the proof module that must reject it there with Lake (so
the precompiled `fsym` engine runs as in the real build). The modules it imports must still build
(`imports`: the mutant changes only the code the module is about); the module must fail: Lake's
failed targets are that module alone, every error lies in its source, and only in the
declarations `broken`. A mutant that still builds, or fails elsewhere, aborts the run: a survivor
is a finding. Only a rejected mutant reports its kill. `--self-test` checks every anchor.

- `wake-wrong-op`: `Thread.Futex.LinuxImpl.wake` passes `FUTEX_WAIT | FUTEX_PRIVATE` (128), not
  `FUTEX_WAKE | FUTEX_PRIVATE` (129): the instance `Futex.wakeCode` (`LinuxWakeCode.impl_eq`,
  whose normal form fixes the op) has no proof.
- `wake-wrong-clamp`: its `math.cast(i32, c) orelse maxInt(i32)` falls back to `maxInt(i32) - 1`:
  for `c > maxInt(i32)` the count is not `LinuxWakeCode.count c`.
- `wait-wrong-op`: `Thread.Futex.LinuxImpl.wait` passes `FUTEX_WAKE | FUTEX_PRIVATE` (129), not
  `FUTEX_WAIT | FUTEX_PRIVATE` (128), to `futex_4arg`: the instance `Futex.waitCode`
  (`LinuxWaitCode.impl_eq`, whose normal form fixes the op) has no proof, nor has `Futex.timed_eq`,
  the same for a wait with a timeout.
- `lock-drops-recheck`: `Thread.Mutex.FutexImpl.lockSlow`'s loop leaves after `Thread.Futex.wait`
  returns, without swapping the state again (a woken or spuriously returning waiter takes a held
  mutex): `ThreadMutex.mutexCode` (`ThreadMutexCode.body_eq`, whose body repeats after the wait)
  has no proof.
- `unlock-drops-wake`: `Thread.Mutex.FutexImpl.unlock` of a contended mutex (state 3) wakes no
  waiter (a lost wake-up): `ThreadMutex.mutexCode` (`ThreadMutexCode.futexUnlock_eq`) has no proof
  (Lean gives up on the equation with a deterministic heartbeat timeout), so `lock_wp`,
  `unlock_wp`, `threadMutex` and `mutexOf`, stated through it, are undefined.
- `cond-take-keeps-signal`: `Thread.Condition.FutexImpl.wait`'s take of a signal (its inner loop,
  `loop108`) subtracts the waiter but not the signal (`state - 1 - 0`, not `- 65536`): a later
  waiter takes the signal again. This mutant is of the code structure's instance, not of the public
  translation: it mutates the x86_64-linux 0.14.1 case module
  `Proofs/Threadsync/Gen/V0_14_1/H_6c696e7578/Gen.lean` in place, and
  `CaseContracts.V0_14_1.H_6c696e7578.condCode` (`ThreadCondCode.inner_eq`) has no proof.
- `darwin-wake-wrong-op`: the 0.15.2 macOS `Thread.Futex.DarwinImpl.wake` asks `__ulock_wake` for
  `UNFAIR_LOCK`, not `COMPARE_AND_WAIT` (the op of the word its waiters sleep on, a lost
  wake-up): it mutates the macOS case module `Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean`
  in place, and `CaseContracts.V0_15_2.H_64617277696e.Futex.wakeCode` (`DarwinWakeCode.impl_eq`,
  whose request `ulOp` fixes the op) has no proof.
- `darwin-unlock-drops-release`: the macOS `Thread.Mutex.DarwinImpl.unlock` no longer calls
  `os_unfair_lock_unlock` (the mutex is never released, its waiters never woken), in the same
  module: `CaseContracts.V0_15_2.H_64617277696e.mutexCode` (`DarwinMutexCode.darwinUnlock_eq`) has no
  proof, and the macOS `MutexCounter.mutexCounter_completes` run no longer returns 4.
- `wg-start-adds-nothing`: `Thread.WaitGroup.startMany(n)` adds `0 * n`, not `2 * n` (its threads
  then finish without a start): the instance of the wait-group contract, `WG.groupCode`
  (`ThreadGroupCode.startMany_eq`), has no proof, and the `waitGroup_completes` run no longer
  returns 2.
- `wg-wait-returns-early`: `Thread.WaitGroup.wait` with a finish pending does not wait at the event
  and returns: `WG.groupCode` (`ThreadGroupCode.wait_eq`) has no proof (Lean gives up on the
  equation with a deterministic heartbeat timeout), so `waitGroupImpl`, `code`, `waitGroup_spec`
  and `waitGroup_safe`, stated through it, are undefined, and the `waitGroup_completes` run no
  longer returns 2.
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
CASE = "Proofs/Threadsync/Gen/V0_14_1/H_6c696e7578/Gen.lean"
DARWIN = "Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean"
CHECK = "tests/roadmap/threadsync-versions/check.sh"

# name -> (translated function (`f.loopN`: one generated loop of `f`), the one line of it that the
# mutant edits (a regex), its replacement, the proof module that must fail, the modules that must
# still build, the declarations that must hold the errors). A mutant of `GEN` replaces `PUBLIC`
# in its check tree; a mutant named in `IN_PLACE` edits that module of the tree itself.
MUTANTS = {
    "wake-wrong-op": ("Thread_Futex_LinuxImpl_wake",
                      r"^ *let i\d+ ← Zig\.callC \(Zig\.Os\.Linux\.futex_3arg i\d+ \(129 : BitVec 32\) v\d+\)\n",
                      lambda line: line.replace("(129 : BitVec 32)", "(128 : BitVec 32)"),
                      "Proofs.Threadsync.Futex", [], ["wakeCode"]),
    "wake-wrong-clamp": ("Thread_Futex_LinuxImpl_wake",
                         r"^ *pure \(\.br\d+ \(2147483647 : BitVec 32\)\)\)\) .*\n",
                         lambda line: line.replace("(2147483647 : BitVec 32)", "(2147483646 : BitVec 32)"),
                         "Proofs.Threadsync.Futex", [], ["wakeCode"]),
    "unlock-drops-wake": ("Thread_Mutex_FutexImpl_unlock",
                          r"^ *let _i\d+ ← Zig\.callC \(Thread_Futex_wake i\d+ \(1 : BitVec 32\)\)\n",
                          lambda line: "",
                          "Proofs.Threadsync.ThreadMutex", ["Proofs.Threadsync.Futex"],
                          # the instance, and the declarations stated through it (then undefined;
                          # `threadMutex` goes through `ThreadMutex.mutex`, which Lean keeps)
                          ["mutexCode", "lock_wp", "unlock_wp", "mutex", "mutexOf"]),
    "cond-take-keeps-signal": ("Thread_Condition_FutexImpl_wait.loop108",
                               r"^ *let i\d+ ← Zig\.sub false i\d+ \(65536 : BitVec 32\)\n",
                               lambda line: line.replace("(65536 : BitVec 32)", "(0 : BitVec 32)"),
                               "Proofs.Threadsync.CondCases",
                               ["Proofs.Threadsync.MutexCases", "Proofs.Threadsync.CondCode"],
                               ["condCode"]),
    "wait-wrong-op": ("Thread_Futex_LinuxImpl_wait",
                      r"^ *let i\d+ ← Zig\.callC \(Zig\.Os\.Linux\.futex_4arg i\d+ \(128 : BitVec 32\) i\d+ v\d+\)\n",
                      lambda line: line.replace("(128 : BitVec 32)", "(129 : BitVec 32)"),
                      "Proofs.Threadsync.Futex", [],
                      # the untimed wait and the wait with a timeout are the same function
                      ["timed_eq", "waitCode"]),
    "lock-drops-recheck": ("Thread_Mutex_FutexImpl_lockSlow.loop16",
                           r"^ *pure \.br17\)\n",
                           lambda line: line.replace(".br17", ".br15"),
                           "Proofs.Threadsync.ThreadMutex", ["Proofs.Threadsync.Futex"],
                           ["mutexCode"]),
    "darwin-wake-wrong-op": ("Thread_Futex_DarwinImpl_wake",
                             r"^ *let _i\d+ ← modify \(fun s => \{ s with local2 := \{ s\.local2 with op := "
                             r"c_darwin_UL_Op\.COMPARE_AND_WAIT \} \}\)\n",
                             lambda line: line.replace("COMPARE_AND_WAIT", "UNFAIR_LOCK"),
                             "Proofs.Threadsync.FutexCases", [], ["Futex.wakeCode"]),
    "darwin-unlock-drops-release": ("Thread_Mutex_DarwinImpl_unlock",
                                    r"^ *let _i\d+ ← Zig\.callC \(Zig\.Os\.Darwin\.os_unfair_lock_unlock i\d+\)\n",
                                    lambda line: "",
                                    "Proofs.Threadsync.MutexCases", ["Proofs.Threadsync.FutexCases"],
                                    # the instance, and the macOS counter's concrete run (no
                                    # longer 4: the second locker never acquires)
                                    ["mutexCode", "mutexCounter_completes"]),
    "wg-start-adds-nothing": ("Thread_WaitGroup_startMany",
                              r"^ *let i\d+ ← Zig\.mul false \(2 : BitVec 64\) p1\n",
                              lambda line: line.replace("(2 : BitVec 64)", "(0 : BitVec 64)"),
                              "Proofs.Threadsync.WaitGroup",
                              ["Proofs.Threadsync.ThreadMutex", "Proofs.Threadsync.Event"],
                              ["groupCode", "waitGroup_completes"]),
    "wg-wait-returns-early": ("Thread_WaitGroup_wait",
                              r"^ *let _i\d+ ← Zig\.callC \(Thread_ResetEvent_wait i\d+\)\n",
                              lambda line: "",
                              "Proofs.Threadsync.WaitGroup",
                              ["Proofs.Threadsync.ThreadMutex", "Proofs.Threadsync.Event"],
                              # the instance, the declarations stated through it (then
                              # undefined), and the concrete run
                              ["groupCode", "waitGroupImpl", "code", "waitGroup_spec",
                               "waitGroup_safe", "waitGroup_completes"]),
}
# mutant -> the module it edits in place (and reads its function from).
IN_PLACE = {"cond-take-keeps-signal": CASE, "darwin-wake-wrong-op": DARWIN,
            "darwin-unlock-drops-release": DARWIN}
# Lake prints a Lean error as `error: FILE:LINE:COL: message`; lean_mutant reads `FILE:LINE:COL: error`.
LAKE_ERROR = re.compile(r"^error: (\S+?):(\d+):(\d+): ", re.M)


def lake(tree, targets):
    done = subprocess.run(["lake", "build", *targets], cwd=tree, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def block(source, fn, path):
    """A translated function's declarations: from its `<fn>Locals` structure to the
    `attribute [zig_run]` line that ends with its name; for `f.loopN`, that loop's `def`."""
    if "." in fn:
        found = re.search(rf"^def {re.escape(fn)} (?:.*\n)*?(?=^(?:def|attribute) )", source, re.M)
    else:
        found = re.search(rf"^structure {fn}Locals where\n(?:.*\n)*?attribute \[zig_run\] (?:\S+ )*{fn}\n",
                          source, re.M)
    if found is None:
        raise SystemExit(f"no declarations of {fn} in {path}")
    return found[0]


def mutants(only=None):
    """(name, source, mutated translation, the module it replaces, proof module, imports,
    declarations that must fail) of every mutant (of those named in `only`, when given)."""
    for name, (fn, pattern, change, module, imports, broken) in MUTANTS.items():
        if only and name not in only:
            continue
        path = IN_PLACE.get(name, GEN)
        source = (ROOT / path).read_text(encoding="utf-8")
        decls = block(source, fn, path)
        lines = re.findall(pattern, decls, re.M)
        if len(lines) != 1:
            raise SystemExit(f"{path}: {len(lines)} anchors of {name} in {fn}, expected one")
        changed = decls.replace(lines[0], change(lines[0]))
        yield (name, source, edit(source, [(decls, changed)], name), IN_PLACE.get(name, PUBLIC),
               module, imports, broken)


def run(work, only=None):
    work = Path(work)
    if only and only - MUTANTS.keys():
        raise SystemExit(f"unknown mutants: {sorted(only - MUTANTS.keys())}")
    for name, _, text, target, module, imports, broken in mutants(only):
        module_source = ROOT / (module.replace(".", "/") + ".lean")
        mutated = work / f"{name}.Gen.lean"
        mutated.write_text(text, encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"threadsync-versions-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{target}={mutated}"], cwd=ROOT, check=True)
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
        count = 0
        for name, source, text, *_ in mutants():
            assert text != source, name
            count += 1
        assert count == len(MUTANTS), count
        print(f"threadsync-versions mutant self-test: {count}")
    elif len(argv) >= 3 and argv[1] == "run":
        run(argv[2], set(argv[3:]))
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK [MUTANT ...]")


if __name__ == "__main__":
    main(sys.argv)
