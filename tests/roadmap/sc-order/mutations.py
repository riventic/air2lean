#!/usr/bin/env python3
"""C10: wrong observations and mutants of the SC floors, of Sc.lean's oracles and of its
observation check (Q02).

    mutations.py WORK     (check.sh; needs the built imports of Sc.lean)

C10's phase 2 (docs/research/C10.md) gives `seq_cst` loads, stores and RMWs the SC floors of
`ZigLean/Mem/Thread.lean`; Sc.lean checks the model against its executable oracles (the
sequentially consistent interleavings `scExplore` and the axiomatic RC11 oracle
`consistent`/`oracleWith`) and checks the native observations (`main`). This file covers all
three:

* `BAD_OBSERVATIONS`: a committed observation file with one line changed must be rejected by the
  unmutated Sc.lean with the named message (an SC-forbidden outcome of an all-`seq_cst` test, an
  outcome outside the model, a missing test).
* `MODEL_MUTANTS`: one change of the model (`ZigLean/Mem/Thread.lean`) each, elaborated
  together with Sc.lean (the mutated module's text, then Sc.lean without its import), killed at a
  named `#guard`.
* `MUTANTS`: one change of Sc.lean each, killed in the way its entry names:
  - `(GUARD, PREFIX)`: elaboration fails, every error is at a `#guard`, and the guard that
    starts with PREFIX is among them;
  - `(ACCEPTS, NAME)`: the mutant elaborates and accepts the wrong observation NAME, which the
    unmutated check rejects.
A mutant that survives, or fails for another reason, aborts the run. Kills are reported to
AIR2LEAN_MUTATION_KILL_LOG (scripts/mutation_kill_log.py).
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import ERROR, edit, error_decls, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = "tests/roadmap/sc-order/mutations.py"
CHECK = "tests/roadmap/sc-order/check.sh"
SC = HERE / "Sc.lean"
THREAD = ROOT / "ZigLean/Mem/Thread.lean"
OBSERVED = sorted((HERE / "observed").glob("*.txt"))
SC_EXCLUDED = '#guard [("sb", "00"), ("2+2w", "11"), ("iriw", "1010")].all'
WEAK_KEPT = '#guard [("sb", "release_acquire", "00")'
# The guards of the RC11 oracle: against the interleavings, the model never misses an RC11
# outcome, equality without `cmpxchg`, the divergence (the unfloored `cmpxchg`).
ORACLE_SC = "#guard family.all fun t => !t.allSc || sameSet (oracle t) (scOutcomes t)"
SOUND = "#guard rows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains"
FLOORS_EQUAL = "#guard rows.all fun r => r.test.hasCas || r.model == r.rc11"
DIVERGENCE = "#guard divergence == "
NOT_MODEL = "is not a model outcome"
GUARD, ACCEPTS = "guard", "accepts"
CONSISTENT = "  values && atomic && coherent && noThinAir && psc.acyclic"

# name -> (the line that starts with this, what is appended to it ('' drops the line), the
# message of the rejection).
BAD_OBSERVATIONS = {
    # The SC-forbidden outcomes: since the SC floors they are no model outcomes either, so the
    # model check rejects them before the SC check (`main`) would.
    "sb-seq-cst-both-zero": ("litmus sb seq_cst ", " 00:1", f"sb seq_cst: outcome 00 (1 rounds) {NOT_MODEL}"),
    "2+2w-seq-cst-first-writes-last": ("litmus 2+2w seq_cst ", " 11:1",
                                       f"2+2w seq_cst: outcome 11 (1 rounds) {NOT_MODEL}"),
    "iriw-seq-cst-readers-disagree": ("litmus iriw seq_cst ", " 1010:1",
                                      f"iriw seq_cst: outcome 1010 (1 rounds) {NOT_MODEL}"),
    "sb-relaxed-outside-model": ("litmus sb relaxed ", " 22:1", f"sb relaxed: outcome 22 (1 rounds) {NOT_MODEL}"),
    "sb-mixed-line-missing": ("litmus sb mixed ", "", "no line for sb mixed"),
}

# `scExplore`'s choice of the next thread: every thread that has an operation left.
STEPS = "progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)"
REST = "fun (op, k) =>\n    let rest"
LOAD_FLOOR = "  pure (li, scReads ord.isSc m.atomics[li]! (readOpts m li rmw))"
STORE_FLOOR = "  pure (li, scSlots ord.isSc m.atomics[li]! (writeSlots m li))"
# name -> (edits of ZigLean/Mem/Thread.lean, the guard that kills it)
MODEL_MUTANTS = {
    # The floors dropped: the SC-forbidden outcomes come back.
    "sc-read-floor-dropped": ([(LOAD_FLOOR, "  pure (li, readOpts m li rmw)")], FLOORS_EQUAL),
    "sc-write-floor-dropped": ([(STORE_FLOOR, "  pure (li, writeSlots m li)")], FLOORS_EQUAL),
    # Only loads floored: a `seq_cst` RMW reads behind the newest SC write (`sb+xchg-r` `00`).
    "sc-rmw-read-floor-dropped": ([(LOAD_FLOOR,
        "  pure (li, scReads (ord.isSc && !rmw) m.atomics[li]! (readOpts m li rmw))")], FLOORS_EQUAL),
    # The flag on the wrong writes: a release store marked as `seq_cst` floors later SC loads
    # behind it and loses RC11 outcomes (the soundness direction).
    "release-store-sets-sc": ([("writer := some m.current, sc := ord.isSc }\n  insertMsg li slot msg",
                                "writer := some m.current, sc := ord.isRel }\n  insertMsg li slot msg")],
                              SOUND),
    # A `seq_cst` RMW (a `cmpxchg` success) that does not mark its message: a later SC load may read
    # behind it (`sb+cas` `000`), an outcome RC11 forbids.
    "rmw-write-unmarked": ([("writer := some m.current, sc := ord.isSc }\n  insertMsg li (pos + 1) msg",
                             "writer := some m.current }\n  insertMsg li (pos + 1) msg")], DIVERGENCE),
}

# name -> (edits of Sc.lean, kill)
MUTANTS = {
    # The oracle: a load that ignores the store, a store that is lost, threads that never interleave.
    "sc-load-reads-initial": ([("scExplore final mem (regs.set! reg mem[loc]!) rest",
                                "scExplore final mem (regs.set! reg 0) rest")], (GUARD, SC_EXCLUDED)),
    "sc-store-dropped": ([("scExplore final (mem.set! loc v) regs rest", "scExplore final mem regs rest")],
                         (GUARD, SC_EXCLUDED)),
    "sc-threads-never-interleave": ([(f"({STEPS}).flatMap {REST}", f"(({STEPS}).take 1).flatMap {REST}")],
                                    (GUARD, ORACLE_SC)),
    # The RC11 oracle: the SC axiom, coherence, atomicity and synchronization dropped.
    "rc11-sc-axiom-dropped": ([(CONSISTENT, "  values && atomic && coherent && noThinAir")],
                              (GUARD, SOUND)),
    "rc11-coherence-dropped": ([(CONSISTENT, "  values && atomic && noThinAir && psc.acyclic")],
                               (GUARD, SOUND)),
    "rc11-atomicity-dropped": ([(CONSISTENT, "  values && coherent && noThinAir && psc.acyclic")],
                               (GUARD, SOUND)),
    "rc11-release-acquire-dropped": ([("(e a).write && relOrd (e a).ord", "(e a).write && false")],
                                     (GUARD, FLOORS_EQUAL)),
    # The observation check: its rejections removed. (Its SC check of an all-`seq_cst` test stays
    # as a second line of defence but has no mutant: with the floors every model outcome of such a
    # test is sequentially consistent, `FLOORS_EQUAL` and `ORACLE_SC`, so the model check always
    # rejects first.)
    "model-outcome-check-dropped": ([("if !os.contains o then", "if false then")], (ACCEPTS, "sb-relaxed-outside-model")),
    "missing-test-accepted": ([('| [] => bad := bad ++ [s!"{file}: no line for {key t}"]', "| [] => pure ()")],
                              (ACCEPTS, "sb-mixed-line-missing")),
}


def fail(name, why, out):
    sys.stderr.write(out[-4000:])
    raise SystemExit(f"{name}: {why}")


def bad_observation(name, work):
    """The first committed observation file with the change NAME, written below WORK."""
    prefix, tail, _ = BAD_OBSERVATIONS[name]
    lines = OBSERVED[0].read_text(encoding="utf-8").splitlines()
    hits = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    if len(hits) != 1:
        raise SystemExit(f"{name}: {OBSERVED[0].name} has no single line {prefix!r}")
    lines[hits[0]:hits[0] + 1] = [lines[hits[0]] + tail] if tail else []
    path = work / f"{name}.txt"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def check(source, files):
    """Run SOURCE's `main` on FILES: (exit code, output, the lines of SOURCE with an elaboration
    error). An error in another file (an import) is no result of SOURCE: the run aborts."""
    rc, out = run_lean(["--run", source, *files])
    stray = error_decls(out, source)[1]
    if stray:
        fail(Path(source).stem, f"errors outside {Path(source).name}: {stray[:3]}", out)
    lines = Path(source).read_text(encoding="utf-8").splitlines()
    return rc, out, [lines[int(m["line"]) - 1] for m in ERROR.finditer(out)]


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    work = Path(argv[1])
    work.mkdir(parents=True, exist_ok=True)
    bad = {name: bad_observation(name, work) for name in BAD_OBSERVATIONS}
    # One run of the unmutated check: every wrong file is rejected, each for its one reason.
    rc, out, errors = check(SC, list(bad.values()))
    wanted = {f"error: {path}: {BAD_OBSERVATIONS[name][2]}" for name, path in bad.items()}
    # Counted in the text, not by line: the output interleaves stdout (the matches) and stderr.
    if rc != 1 or errors or out.count("error: ") != len(wanted) or any(w not in out for w in wanted):
        fail("wrong observations", "not rejected one by one with their messages", out)
    print(f"{len(bad)} wrong observations rejected: {', '.join(bad)}")
    sc_body = "".join(SC.read_text(encoding="utf-8").splitlines(keepends=True)[1:])
    if not SC.read_text(encoding="utf-8").startswith("import ZigLean.Mem.Thread\n"):
        raise SystemExit("Sc.lean must start with its one import, ZigLean.Mem.Thread")
    for name, (edits, guard) in MODEL_MUTANTS.items():
        mutant = work / f"{name}.lean"
        mutant.write_text(edit(THREAD.read_text(encoding="utf-8"), edits, name) + "\n" + sc_body,
                          encoding="utf-8")
        rc, out, errors = check(mutant, OBSERVED)
        if rc == 0 or not errors or any(not e.startswith("#guard") for e in errors) or not any(
                e.startswith(guard) for e in errors):
            fail(name, f"SURVIVED or rejected for another reason (errors at {errors})", out)
        log_kill(SELF, name, CHECK)
        print(f"{name}: killed (guard {guard})")
    for name, (edits, kill) in MUTANTS.items():
        mutant = work / f"{name}.lean"
        mutant.write_text(edit(SC.read_text(encoding="utf-8"), edits, name), encoding="utf-8")
        how, what = kill
        accepted = what if how == ACCEPTS else None
        rc, out, errors = check(mutant, [bad[accepted]] if accepted else OBSERVED)
        if how == GUARD:
            if rc == 0 or not errors or any(not e.startswith("#guard") for e in errors) or not any(
                    e.startswith(what) for e in errors):
                fail(name, f"SURVIVED or rejected for another reason (errors at {errors})", out)
        elif errors:
            fail(name, "the mutant does not elaborate (an invalid mutant)", out)
        elif accepted:
            if rc != 0:
                fail(name, f"the mutant still rejects {accepted}, so that observation does not detect it", out)
        else:
            raise SystemExit(f"{name}: unknown kill {kill!r}")
        log_kill(SELF, name, CHECK)
        print(f"{name}: killed ({f'guard {what}' if how == GUARD else f'accepts {accepted}'})")
    print(f"sc-order: {len(BAD_OBSERVATIONS)} wrong observations rejected, "
          f"{len(MODEL_MUTANTS)} model and {len(MUTANTS)} oracle mutants killed")


if __name__ == "__main__":
    main(sys.argv)
