#!/usr/bin/env python3
"""C10: wrong observations and mutants of the model's `seq_cst` rule, of Sc.lean's oracles and of
its observation check (Q02).

    mutations.py WORK     (check.sh; needs the built imports of Sc.lean)

The model reads `seq_cst` as `acq_rel` (premise ORD-03, docs/research/C10.md). Sc.lean checks it
against its executable oracles (the sequentially consistent interleavings `scExplore` and the
axiomatic RC11 oracle `consistent`/`oracleWith`) and checks the native observations (`main`).
This file covers all three:

* `BAD_OBSERVATIONS`: a committed observation file with one line changed must be rejected by the
  unmutated Sc.lean with the named message (an SC-forbidden outcome of an all-`seq_cst` test, an
  outcome outside the model, a missing test).
* `MODEL_MUTANTS`: one change of the model (`ZigLean/Mem/Thread.lean` and
  `ZigLean/Mem/Unordered.lean`) each, elaborated together with Sc.lean (the mutated text of the
  two modules, then Sc.lean without its import), killed at a named `#guard`.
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
UNORDERED = ROOT / "ZigLean/Mem/Unordered.lean"
OBSERVED = sorted((HERE / "observed").glob("*.txt"))
SC_EXCLUDED = '#guard [("sb", "00"), ("2+2w", "11"), ("iriw", "1010")].all'
# The guards of the RC11 oracle: against the interleavings, the model never misses an RC11
# outcome (on the family, and at every order of every single operation), equality with RC11
# without the SC axiom, the divergence from RC11.
ORACLE_SC = "#guard rows.all fun r => !r.test.allSc || sameSet r.rc11 (scOutcomes r.test)"
SOUND = "#guard rows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains"
SOUND_PER_OP = "#guard perOpRows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains"
NO_SC_EQUAL = "#guard (rows ++ perOpRows).all fun r => r.model == r.rc11NoSc"
DIVERGENCE = "#guard divergence == "
NOT_MODEL = "is not a model outcome"
NOT_SC = "is not sequentially consistent"
GUARD, ACCEPTS = "guard", "accepts"
CONSISTENT = "  values && atomic && coherent && noThinAir && (!scAxiom || psc.acyclic)"

# name -> (the line that starts with this, what is appended to it ('' drops the line), the
# message of the rejection).
BAD_OBSERVATIONS = {
    "sb-seq-cst-both-zero": ("litmus sb seq_cst ", " 00:1", f"sb seq_cst: outcome 00 (1 rounds) {NOT_SC}"),
    "2+2w-seq-cst-first-writes-last": ("litmus 2+2w seq_cst ", " 11:1",
                                       f"2+2w seq_cst: outcome 11 (1 rounds) {NOT_SC}"),
    "iriw-seq-cst-readers-disagree": ("litmus iriw seq_cst ", " 1010:1",
                                      f"iriw seq_cst: outcome 1010 (1 rounds) {NOT_SC}"),
    "sb-relaxed-outside-model": ("litmus sb relaxed ", " 22:1", f"sb relaxed: outcome 22 (1 rounds) {NOT_MODEL}"),
    "sb-mixed-line-missing": ("litmus sb mixed ", "", "no line for sb mixed"),
}

# `scExplore`'s choice of the next thread: every thread that has an operation left.
STEPS = "progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)"
REST = "fun (op, k) =>\n    let rest"
# The SC floors that C10's phase 2 had (docs/architecture-audit/2026-12-21-sc-floors-mixed-orders.md):
# a `seq_cst` op reads (`READ_FLOOR`) or writes (`WRITE_FLOOR`) at or after the newest `seq_cst`
# message of its location. The mark of such a message is a writer id that no thread has (`Msg` is
# in another module, and only a mutex unlock reads the writer).
LOAD_OPTIONS = "  pure (li, readOpts (← get) li rmw)"
STORE_SLOTS = "  pure (li, writeSlots (← get) li)"
LAST_SC = ("  let m ← get\n  let last := m.atomics[li]!.msgs.zipIdx.foldl (fun a (x, i) =>\n"
           "    if x.writer.any (1000 ≤ ·) then Nat.max a i else a) 0\n")
READ_FLOOR = LAST_SC + "  pure (li, (readOpts m li rmw).takeWhile fun p => ord != .seqCst || last ≤ p)"
WRITE_FLOOR = LAST_SC + "  pure (li, (writeSlots m li).takeWhile fun p => ord != .seqCst || last < p)"
MARK = "writer := some (m.current + if ord == .seqCst then 1000 else 0) }"
MARK_SC = [(f"writer := some m.current }}\n  insertMsg li {place} msg", f"{MARK}\n  insertMsg li {place} msg")
           for place in ("slot", "(pos + 1)")]
UNORDERED_READ = "  let f := hbFloorPos m li\n  (Array.range (n - f)).map fun k => n - 1 - k"
UNORDERED_SLOTS = "  let f := hbFloorPos m li\n  ((Array.range (n - f)).map fun k => n - k).filter"
UNORDERED_MSG = ("    { id := m.nextMsg, bytes, clock := m.clocks[m.current]!, relClock := #[],\n"
                 "      writer := some m.current }\n")
UNORDERED_VALUE = "  intOfBytes n ((← get).atomics[li]!.msgs[pos]!.bytes)\n"
# name -> (edits of the model, the guard that kills it, the guards that must pass)
MODEL_MUTANTS = {
    # Each floor loses an outcome that RC11 allows (`mp` 10, `s` 121) when the `seq_cst` accesses of
    # x surround a weaker access of y. The family with one order per kind does not notice the read
    # floor; it notices the write floor by `s` with `seq_cst` stores and `unordered` loads.
    "sc-read-floor-added": (MARK_SC + [(LOAD_OPTIONS, READ_FLOOR)], SOUND_PER_OP, [SOUND]),
    "sc-write-floor-added": (MARK_SC + [(STORE_SLOTS, WRITE_FLOOR)], SOUND_PER_OP, []),
    # `unordered` made as coherent as relaxed (the load heeds the thread's view, the load changes it,
    # the store heeds it): outcomes of ORD-08 lost.
    "unordered-load-coherent": ([(UNORDERED_READ, UNORDERED_READ.replace("hbFloorPos", "floorPos"))],
                                SOUND, []),
    "unordered-load-observes": ([(UNORDERED_VALUE, "  observe li (← get).atomics[li]!.msgs[pos]!.id\n"
                                  + UNORDERED_VALUE)], SOUND, []),
    "unordered-store-coherent": ([(UNORDERED_SLOTS, UNORDERED_SLOTS.replace("hbFloorPos", "floorPos"))],
                                 SOUND, []),
    # An `unordered` store that synchronizes with an acquire load: outcomes lost.
    "unordered-store-releases": ([(UNORDERED_MSG, UNORDERED_MSG.replace("#[]", "m.clocks[m.current]!"))],
                                 SOUND_PER_OP, []),
    # Too weak: the load reads a message that a later one, which happened before it, hides; the
    # store goes between an RMW and the message it read; the store replaces the thread's view of a
    # newer message.
    "unordered-load-ignores-hb": ([(UNORDERED_READ, UNORDERED_READ.replace("hbFloorPos m li", "0"))],
                                  NO_SC_EQUAL, [SOUND, SOUND_PER_OP]),
    "unordered-store-splits-rmw": ([(UNORDERED_SLOTS + " fun p => p == n || !l.hasRmwAfter (p - 1)",
                                     UNORDERED_SLOTS + " fun _ => true")], NO_SC_EQUAL, [SOUND, SOUND_PER_OP]),
    "unordered-store-observes": ([(UNORDERED_MSG, UNORDERED_MSG + "  observe li m.nextMsg\n")],
                                 NO_SC_EQUAL, [SOUND, SOUND_PER_OP]),
}

# name -> (edits of Sc.lean, kill)
MUTANTS = {
    # The oracle: a load that ignores the store, a store that is lost, threads that never interleave.
    "sc-load-reads-initial": ([("| .ld loc reg _ => scExplore final mem (regs.set! reg mem[loc]!) rest",
                                "| .ld loc reg _ => scExplore final mem (regs.set! reg 0) rest")],
                              (GUARD, SC_EXCLUDED)),
    "sc-store-dropped": ([("| .st loc v _ => scExplore final (mem.set! loc v) regs rest",
                           "| .st loc v _ => scExplore final mem regs rest")], (GUARD, SC_EXCLUDED)),
    "sc-threads-never-interleave": ([(f"({STEPS}).flatMap {REST}", f"(({STEPS}).take 1).flatMap {REST}")],
                                    (GUARD, ORACLE_SC)),
    # The RC11 oracle: the SC axiom, coherence, atomicity and synchronization dropped.
    "rc11-sc-axiom-dropped": ([(CONSISTENT, "  values && atomic && coherent && noThinAir")],
                              (GUARD, DIVERGENCE)),
    "rc11-coherence-dropped": ([(CONSISTENT, CONSISTENT.replace(" && coherent", ""))], (GUARD, SOUND)),
    "rc11-atomicity-dropped": ([(CONSISTENT, CONSISTENT.replace(" && atomic", ""))], (GUARD, SOUND)),
    "rc11-release-acquire-dropped": ([("(e a).write && relOrd (e a).ord", "(e a).write && false")],
                                     (GUARD, SOUND)),
    # The reading of ORD-03 (`rc11NoSc`: no SC axiom) made plain RC11.
    "ord03-reading-dropped": ([("else oracleWith false false t }", "else oracleWith false true t }")],
                              (GUARD, NO_SC_EQUAL)),
    # The observation check: each of its three rejections removed.
    "sc-outcome-check-dropped": ([("else if t.allSc && !sc then", "else if false then")],
                                 (ACCEPTS, "sb-seq-cst-both-zero")),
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


def without_import(source, module, name):
    """SOURCE (the text of NAME) without its first line, which must import MODULE."""
    first, body = source.split("\n", 1)
    if first != f"import {module}" or body.lstrip().startswith("import "):
        raise SystemExit(f"{name} must start with its one import, {module}")
    return body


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
    sc_src = SC.read_text(encoding="utf-8")
    sc_body = without_import(sc_src, "ZigLean.Mem.Unordered", "Sc.lean")
    model = (THREAD.read_text(encoding="utf-8") + "\n"
             + without_import(UNORDERED.read_text(encoding="utf-8"), "ZigLean.Mem.Thread", UNORDERED.name))
    for name, (edits, guard, passing) in MODEL_MUTANTS.items():
        mutant = work / f"{name}.lean"
        mutant.write_text(edit(model, edits, name) + "\n" + sc_body, encoding="utf-8")
        rc, out, errors = check(mutant, OBSERVED)
        if rc == 0 or not errors or any(not e.startswith("#guard") for e in errors) or not any(
                e.startswith(guard) for e in errors):
            fail(name, f"SURVIVED or rejected for another reason (errors at {errors})", out)
        if any(e.startswith(p) for e in errors for p in passing):
            fail(name, f"rejected by a guard that should not notice it (errors at {errors})", out)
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
