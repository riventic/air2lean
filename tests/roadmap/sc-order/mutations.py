#!/usr/bin/env python3
"""C10: wrong observations and mutants of the model's `seq_cst` rule, of Sc.lean's oracles and of
its observation check (Q02).

    mutations.py WORK     (check.sh; needs the built imports of Sc.lean)

The model has the SC floors of premise ORD-07 (docs/research/C10.md). Sc.lean checks them against
its executable oracles (the sequentially consistent interleavings `scExplore` and the axiomatic
RC11 oracle `consistent`/`oracleWith`) by the named entries of `checks`, and checks the native
observations (`main`).
Kernel.lean checks the edges between threads that are no memory access. This file covers all of it:

* `BAD_OBSERVATIONS`: a committed observation file with one line changed must be rejected by the
  unmutated Sc.lean with the named message (an SC-forbidden outcome of an all-`seq_cst` test, an
  outcome outside the model, a missing test).
* `MODEL_MUTANTS`: one change of the model (`ZigLean/Mem/Thread.lean` and
  `ZigLean/Mem/Unordered.lean`) each, elaborated together with Sc.lean (the mutated text of the
  two modules, then Sc.lean without its import), killed by a named check.
* `MUTANTS`: one change of Sc.lean each, killed in the way its entry names:
  - `(CHECK_FAILS, NAME)`: the only error is the one of the `#eval` that runs `checks`, and NAME
    is among the failed checks;
  - `(ACCEPTS, NAME)`: the mutant elaborates and accepts the wrong observation NAME, which the
    unmutated check rejects.
* `KERNEL_MUTANTS`: one edge outside memory each that no longer takes a thread off the SC order. The
  changed module is built and shadows its original for Kernel.lean, whose failed checks must be
  exactly the entry's.
A mutant that survives, or fails for another reason, aborts the run. Kills are reported to
AIR2LEAN_MUTATION_KILL_LOG (scripts/mutation_kill_log.py).
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import ERROR, build_gen, edit, error_decls, run as run_lean, shadow  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = "tests/roadmap/sc-order/mutations.py"
CHECK = "tests/roadmap/sc-order/check.sh"
SC = HERE / "Sc.lean"
KERNEL = HERE / "Kernel.lean"
LIB = ROOT / ".lake/build/lib/lean"
THREAD = ROOT / "ZigLean/Mem/Thread.lean"
UNORDERED = ROOT / "ZigLean/Mem/Unordered.lean"
OBSERVED = sorted((HERE / "observed").glob("*.txt"))
NOT_MODEL = "is not a model outcome"
CHECK_FAILS, ACCEPTS = "check", "accepts"
# The error of Sc.lean's one run of `checks`.
FAILED = re.compile(r"error: failed checks: \[([^\]]*)\]")
CONSISTENT = "  values && atomic && coherent && noThinAir && (!scAxiom || psc.acyclic)"

# name -> (the line that starts with this, what is appended to it ('' drops the line), the
# message of the rejection).
BAD_OBSERVATIONS = {
    "sb-seq-cst-both-zero": ("litmus sb seq_cst ", " 00:1", f"sb seq_cst: outcome 00 (1 rounds) {NOT_MODEL}"),
    "2+2w-seq-cst-first-writes-last": ("litmus 2+2w seq_cst ", " 11:1",
                                       f"2+2w seq_cst: outcome 11 (1 rounds) {NOT_MODEL}"),
    "iriw-seq-cst-readers-disagree": ("litmus iriw seq_cst ", " 1010:1",
                                      f"iriw seq_cst: outcome 1010 (1 rounds) {NOT_MODEL}"),
    "sb-relaxed-outside-model": ("litmus sb relaxed ", " 22:1", f"sb relaxed: outcome 22 (1 rounds) {NOT_MODEL}"),
    "sb-mixed-line-missing": ("litmus sb mixed ", "", "no line for sb mixed"),
}

# `scExplore`'s choice of the next thread: every thread that can run.
STEPS = "(enabled progs).flatMap fun (op, k) =>\n    let rest"
FLOORED = "  !(ord.isSc && m.onSc m.current) || "
READ_FLOOR = FLOORED + "l.lastSc.all (· ≤ p) || m.weakRead ord l.msgs[p]!"
WRITE_FLOOR = FLOORED + "(m.atomics[li]!).lastSc.all (· < p)"
WEAK_READ = "  | some w => w != m.current && !(ord.isSc && msg.sc && !msg.dirty)"
RMW_WRITE = ("def rmwWriteOf (li pos : Nat) (ord : AtomicOrder) (rd : Msg) (bytes : Array Byte) : "
             "MemM Unit := do\n")
CHILD = "    scOff := if !gated && m.onSc parent then m.scOff else m.scOff.push child }"
JOINED = "    scOff := m.scOffIf (!m.onSc tid),"
COMPARE = "  { m with scOff := m.scOffIf true, compared := m.compared.push (m.current, b, o) }"
CAS_FLOOR = "    m.scReadOk li (if casMsgEq m li expected pos then succ else fail) pos"
UNORDERED_READ = "  let f := hbFloorPos m li\n  (Array.range (n - f)).map fun k => n - 1 - k"
UNORDERED_SLOTS = "  let f := hbFloorPos m li\n  ((Array.range (n - f)).map fun k => n - k).filter"
UNORDERED_MSG = ("    { id := m.nextMsg, bytes, clock := m.clocks[m.current]!, relClock := #[],\n"
                 "      writer := some m.current, dirty := !m.onSc m.current }\n")
UNORDERED_TAINT = "  leaveScIf ((← get).weakRead .relaxed msg)\n"
UNORDERED_VALUE = "  intOfBytes n msg.bytes\n"
# name -> (edits of the model, the check that kills it, the checks that must pass)
MODEL_MUTANTS = {
    # No floor: `seq_cst` is `acq_rel` (the retired premise ORD-03).
    "sc-read-floor-dropped": ([(READ_FLOOR, "  true")], "sc-excluded", ["sound", "sound-per-op"]),
    "sc-write-floor-dropped": ([(WRITE_FLOOR, "  true")], "sc-excluded", ["sound", "sound-per-op"]),
    # The floors of C10's phase 2 (docs/architecture-audit/2026-12-21-sc-floors-mixed-orders.md), which
    # hold for every thread: `mp` 10 and `s` 121 are lost when the `seq_cst` accesses of x surround a
    # weaker access of y.
    "sc-read-floor-for-all": ([(READ_FLOOR, READ_FLOOR.replace("(ord.isSc && m.onSc m.current)", "ord.isSc"))],
                              "sound-per-op", []),
    "sc-write-floor-for-all": ([(WRITE_FLOOR, WRITE_FLOOR.replace("(ord.isSc && m.onSc m.current)", "ord.isSc"))],
                               "sound-per-op", []),
    # `isa2`: a read below the floor of a message that takes the thread off the SC order.
    "sc-read-floor-hides-weak": ([(READ_FLOOR, READ_FLOOR.replace(" || m.weakRead ord l.msgs[p]!", ""))],
                                 "sound", []),
    # An edge that the SC order does not have, and the thread stays on it: a weaker read, a `seq_cst`
    # read of a message whose writer had left, an RMW's read, a spawned thread, a joined one, the
    # kernel's compare, a write after it.
    "sc-weak-read-kept": ([(WEAK_READ, "  | some _ => false")], "sound-per-op", []),
    "sc-unordered-read-kept": ([(UNORDERED_TAINT + UNORDERED_VALUE, UNORDERED_VALUE)], "sound-per-op", []),
    "sc-dirty-read-kept": ([(WEAK_READ, WEAK_READ.replace(" && !msg.dirty", ""))], "sound", ["sound-per-op"]),
    "sc-rmw-read-kept": ([(RMW_WRITE + "  leaveScIf ((← get).weakRead ord rd)\n", RMW_WRITE)],
                         "sound", ["sound-per-op"]),
    "sc-child-kept": ([(CHILD, "    scOff := m.scOff }")], "sound", ["sound-per-op"]),
    "sc-join-kept": ([(JOINED, "    scOff := m.scOff,")], "sound", ["sound-per-op"]),
    "sc-compare-kept": ([(COMPARE, COMPARE.replace("m.scOffIf true", "m.scOff"))], "sound", ["sound-per-op"]),
    "sc-write-after-compare-kept": ([(COMPARE, COMPARE.replace(".push (m.current, b, o)", ""))],
                                    "sound", ["sound-per-op"]),
    # A failed `cmpxchg` under the floor of the success order (`sb+cas-fail` with `monotonic`).
    "sc-cas-failure-as-success": ([(CAS_FLOOR, "    m.scReadOk li succ pos")], "sound", ["sound-per-op"]),
    # Too weak: a spawn or a join takes every thread off the SC order.
    "sc-spawn-leaves": ([(CHILD, "    scOff := m.scOff.push child }")], "divergence", ["sound", "sound-per-op"]),
    "sc-join-leaves": ([(JOINED, "    scOff := m.scOffIf true,")], "divergence", ["sound", "sound-per-op"]),
    # `unordered` made as coherent as relaxed (the load heeds the thread's view, the load changes it,
    # the store heeds it): outcomes of ORD-08 lost.
    "unordered-load-coherent": ([(UNORDERED_READ, UNORDERED_READ.replace("hbFloorPos", "floorPos"))],
                                "sound", []),
    "unordered-load-observes": ([(UNORDERED_TAINT + UNORDERED_VALUE, "  observe li msg.id\n"
                                  + UNORDERED_TAINT + UNORDERED_VALUE)], "sound", []),
    "unordered-store-coherent": ([(UNORDERED_SLOTS, UNORDERED_SLOTS.replace("hbFloorPos", "floorPos"))],
                                 "sound", []),
    # An `unordered` store that synchronizes with an acquire load: outcomes lost.
    "unordered-store-releases": ([(UNORDERED_MSG, UNORDERED_MSG.replace("#[]", "m.clocks[m.current]!"))],
                                 "sound-per-op", []),
    # Too weak: the load reads a message that a later one, which happened before it, hides; the
    # store goes between an RMW and the message it read; the store replaces the thread's view of a
    # newer message.
    "unordered-load-ignores-hb": ([(UNORDERED_READ, UNORDERED_READ.replace("hbFloorPos m li", "0"))],
                                  "equal-per-op", ["sound", "sound-per-op"]),
    "unordered-store-splits-rmw": ([(UNORDERED_SLOTS + " fun p => p == n || !l.hasRmwAfter (p - 1)",
                                     UNORDERED_SLOTS + " fun _ => true")], "extra-only-sc", ["sound", "sound-per-op"]),
    "unordered-store-observes": ([(UNORDERED_MSG, UNORDERED_MSG + "  observe li m.nextMsg\n")],
                                 "extra-only-sc", ["sound", "sound-per-op"]),
}

# name -> (edits of Sc.lean, kill)
MUTANTS = {
    # The oracle: a load that ignores the store, a store that is lost, threads that never interleave.
    "sc-load-reads-initial": ([("| .ld loc reg _ => scExplore final mem (regs.set! reg mem[loc]!) rest",
                                "| .ld loc reg _ => scExplore final mem (regs.set! reg 0) rest")],
                              (CHECK_FAILS, "sc-excluded")),
    "sc-store-dropped": ([("| .st loc v _ => scExplore final (mem.set! loc v) regs rest",
                           "| .st loc v _ => scExplore final mem regs rest")], (CHECK_FAILS, "sc-excluded")),
    "sc-threads-never-interleave": ([(STEPS, STEPS.replace("(enabled progs)", "((enabled progs).take 1)"))],
                                    (CHECK_FAILS, "oracle-sc")),
    # The RC11 oracle: the SC axiom, coherence, atomicity and synchronization dropped.
    "rc11-sc-axiom-dropped": ([(CONSISTENT, "  values && atomic && coherent && noThinAir")],
                              (CHECK_FAILS, "oracle-sc")),
    "rc11-coherence-dropped": ([(CONSISTENT, CONSISTENT.replace(" && coherent", ""))], (CHECK_FAILS, "sound")),
    "rc11-atomicity-dropped": ([(CONSISTENT, CONSISTENT.replace(" && atomic", ""))], (CHECK_FAILS, "sound")),
    "rc11-release-acquire-dropped": ([("(e a).write && relOrd (e a).ord", "(e a).write && false")],
                                     (CHECK_FAILS, "sound")),
    # The bound on what the model adds to RC11 (`rc11NoSc`: no SC axiom) made plain RC11.
    "rc11-no-sc-bound-dropped": ([("else oracleWith false false t }", "else oracleWith false true t }")],
                                 (CHECK_FAILS, "extra-only-sc")),
    # The observation check: each of its two rejections removed.
    "model-outcome-check-dropped": ([("if !os.contains o then", "if false then")], (ACCEPTS, "sb-relaxed-outside-model")),
    "missing-test-accepted": ([('| [] => bad := bad ++ [s!"{file}: no line for {key t}"]', "| [] => pure ()")],
                              (ACCEPTS, "sb-mixed-line-missing")),
}


# name -> (the module, its edits as (old, new, occurrences), the checks of Kernel.lean that fail)
KERNEL_MUTANTS = {
    # The contracts state the taint too, so the change is made in both.
    "kernel-host-kept": ("ZigLean/Env/Bytes.lean", [("leaveSc true", "leaveSc false", 1)],
                         ["host-write", "host-read", "host-close", "host-call"]),
    # `writev` and `readv` of no bytes: the library's `writev_eq` and `readv_eq` reject the same change.
    "kernel-host-zero-kept": ("ZigLean/Env/Linux.lean", [
        ("toNat = 0 then pure (0, m.leaveSc true)", "toNat = 0 then pure (0, m.leaveSc false)", 2),
        ("after = before.leaveSc true", "after = before.leaveSc false", 2)], ["host-write-zero", "host-read-zero"]),
    "kernel-device-kept": ("ZigLean/Mem/Device.lean", [("m.scOffIf true", "m.scOff", 1)],
                           ["device-load", "device-store", "device-asm", "device-asm-effect"]),
    "kernel-clock-kept": ("ZigLean/Os/Clock.lean", [("m.scOffIf true", "m.scOff", 1)], ["clock"]),
    "kernel-group-add-kept": (
        "ZigLean/Mem/Thread.lean", [("scOff := m.scOffIf true, groups := m.groups.push", "groups := m.groups.push", 1)],
        ["group-add"]),
    "kernel-group-take-kept": (
        "ZigLean/Mem/Thread.lean",
        [("scOff := m.scOffIf true, groups := m.groups.filter", "groups := m.groups.filter", 1)], ["group-take"]),
    "kernel-deferred-task-kept": ("ZigLean/Mem/Thread.lean", [("if !gated && m.onSc parent", "if m.onSc parent", 1)],
                                  ["deferred-task"]),
    "kernel-cancel-request-kept": (
        "ZigLean/Mem/Thread.lean", [("    scOff := m.scOffIf true,\n    cancels", "    cancels", 1)], ["cancel-request"]),
    "kernel-cancel-take-kept": (
        "ZigLean/Mem/Thread.lean", [("scOff := m.scOffIf true, cancels", "cancels", 1)], ["cancel-take"]),
    "kernel-future-cancel-again-kept": (
        "ZigLean/Conc/Future.lean", [("then m.leaveSc true", "then m", 1)], ["future-cancel-again"]),
    "kernel-future-cancel-request-kept": (
        "ZigLean/Conc/Future.lean", [("scOff := m.scOffIf true, cancels := m.cancels.push", "cancels := m.cancels.push", 1)],
        ["future-cancel-request"]),
    "kernel-future-cancel-take-kept": (
        "ZigLean/Conc/Future.lean",
        [("scOff := m.scOffIf true, cancels := m.cancels.erase", "cancels := m.cancels.erase", 1)], ["future-cancel-take"]),
    "kernel-wake-kept": ("ZigLean/Mem/Thread.lean", [("m.scOffIf (!woke.isEmpty)", "m.scOff", 2)], ["wake", "wake-key"]),
    "kernel-wake-os-kept": ("ZigLean/Os/Futex.lean", [("m.scOffIf (!ts.isEmpty)", "m.scOff", 1)], ["wake-os"]),
    "kernel-interrupt-kept": ("ZigLean/Os/Futex.lean", [("m.scOffIf true", "m.scOff", 1)], ["interrupt"]),
    "kernel-compare-kept": ("ZigLean/Mem/Thread.lean", [(COMPARE, COMPARE.replace("m.scOffIf true", "m.scOff"), 1)],
                            ["compare", "unfair-wait"]),
    "kernel-unfair-try-kept": ("ZigLean/Mem/Thread.lean", [("    readMsg li .relaxed rd\n    pure false",
                                                           "    observe li rd.id\n    pure false", 1)], ["unfair-try"]),
    "kernel-liveness-kept": ("ZigLean/Os/Thread.lean", [("scOff := Array.range m.threads.size", "scOff := m.scOff", 1)],
                             ["tgkill", "pthread-kill", "threadid", "liveness-before-spawn"]),
    # Only the caller leaves: a thread spawned after the answer is still after what the caller did.
    "kernel-liveness-caller-only": (
        "ZigLean/Os/Thread.lean", [("scOff := Array.range m.threads.size", "scOff := m.scOffIf true", 1)],
        ["liveness-before-spawn"]),
    # An allocation that gets the address of a block freed off the order: the records of the frees, then
    # what the allocations do with them.
    "kernel-free-kept": ("ZigLean/Mem/Basic.lean", [("dirtyFree := m.freedRange blk.addr blk.bytes.size",
                                                     "dirtyFree := m.dirtyFree", 1)], ["free-alloc"]),
    "kernel-munmap-kept": ("ZigLean/Os/Mmap.lean", [("m.freedRange (blk.addr + off) cut", "m.dirtyFree", 1)],
                           ["munmap-mmap", "munmap-tail-mmap", "munmap-grow", "munmap-move"]),
    "kernel-shrink-kept": (
        "ZigLean/Os/Mmap.lean",
        [("m.freedRange (blk.addr + (lo + n)) (blk.bytes.size - (lo + n))", "m.dirtyFree", 1)], ["shrink-mmap"]),
    "kernel-move-kept": (
        "ZigLean/Os/Mmap.lean", [("m.freedRange (blk.addr + lo) (blk.bytes.size - lo)", "m.dirtyFree", 1)], ["move-mmap"]),
    "kernel-alloc-reuse-kept": (
        "ZigLean/Mem/Basic.lean", [("m.scOffIf (m.reusesDirty (m.allocAddr kind size align) size)", "m.scOff", 1)],
        ["free-alloc"]),
    "kernel-mmap-reuse-kept": (
        "ZigLean/Os/Mmap.lean",
        [("addr := m.mapAddr P n }\n    scOff := m.scOffIf (m.reusesDirty (m.mapAddr P n) n) }",
          "addr := m.mapAddr P n } }", 1)],
        ["munmap-mmap", "munmap-tail-mmap", "shrink-mmap", "move-mmap"]),
    "kernel-grow-reuse-kept": (
        "ZigLean/Os/Mmap.lean", [("m.scOffIf (m.reusesDirty (blk.addr + lo) n)", "m.scOff", 1)], ["munmap-grow"]),
    "kernel-move-reuse-kept": (
        "ZigLean/Os/Mmap.lean",
        [("    scOff := m.scOffIf (m.reusesDirty (m.mapAddr P n) n)\n    dirtyFree", "    dirtyFree", 1)], ["munmap-move"]),
    # A taint too many: a free by a thread on the order, and an allocation elsewhere, order nothing new.
    "kernel-every-free-recorded": (
        "ZigLean/Mem/Basic.lean", [("if m.onSc m.current then m.dirtyFree else m.dirtyFree.push (A, n)",
                                    "m.dirtyFree.push (A, n)", 1)],
        ["free-alloc-on-order", "munmap-mmap-on-order", "munmap-tail-mmap-on-order", "shrink-mmap-on-order",
         "move-mmap-on-order", "munmap-grow-on-order", "munmap-move-on-order"]),
    "kernel-every-alloc-leaves": (
        "ZigLean/Mem/Basic.lean",
        [("m.dirtyFree.any fun (B, k) => decide (A < B + k) && decide (B < A + n)", "!m.dirtyFree.isEmpty", 1)],
        ["free-alloc-elsewhere"]),
    # A taint too many: a wake that finds nobody orders nothing.
    "kernel-wake-of-nobody-leaves": (
        "ZigLean/Mem/Thread.lean", [("m.scOffIf (!woke.isEmpty)", "m.scOffIf true", 2)], ["wake-of-nobody"]),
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
    """Run SOURCE's `main` on FILES: (exit code, output, the failed names of its `checks`, whether
    it has another elaboration error). An error in another file (an import) is no result of SOURCE:
    the run aborts."""
    rc, out = run_lean(["--run", source, *files])
    stray = error_decls(out, source)[1]
    if stray:
        fail(Path(source).stem, f"errors outside {Path(source).name}: {stray[:3]}", out)
    names = FAILED.findall(out)
    return rc, out, names[0].split(", ") if names else [], len(ERROR.findall(out)) > len(names)


def killed_by(name, source, what, passing=()):
    """The mutant SOURCE of NAME must fail the check WHAT and none of PASSING, for no other reason."""
    rc, out, failed, other = check(source, OBSERVED)
    if rc == 0 or other or what not in failed:
        fail(name, f"SURVIVED or rejected for another reason (failed checks {failed})", out)
    if set(failed) & set(passing):
        fail(name, f"rejected by a check that should not notice it (failed checks {failed})", out)
    return f"check {what}"


def model_mutant(name, model, sc_body, work):
    edits, what, passing = MODEL_MUTANTS[name]
    mutant = work / f"{name}.lean"
    mutant.write_text(edit(model, edits, name) + "\n" + sc_body, encoding="utf-8")
    return killed_by(name, mutant, what, passing)


def oracle_mutant(name, sc_src, bad, work):
    edits, (how, what) = MUTANTS[name]
    mutant = work / f"{name}.lean"
    mutant.write_text(edit(sc_src, edits, name), encoding="utf-8")
    if how == CHECK_FAILS:
        return killed_by(name, mutant, what)
    if how != ACCEPTS:
        raise SystemExit(f"{name}: unknown kill {how!r}")
    rc, out, failed, other = check(mutant, [bad[what]])
    if failed or other:
        fail(name, "the mutant does not elaborate (an invalid mutant)", out)
    if rc != 0:
        fail(name, f"the mutant still rejects {what}, so that observation does not detect it", out)
    return f"accepts {what}"


def kernel_mutant(name, work):
    source, edits, what = KERNEL_MUTANTS[name]
    text = (ROOT / source).read_text(encoding="utf-8")
    for old, new, count in edits:
        if text.count(old) != count:
            raise SystemExit(f"{name}: {source} has the mutation anchor {text.count(old)} times: {old!r}")
        text = text.replace(old, new)
    target = work / name
    shadow(LIB, source, target)
    build_gen(name, target, source, text, target)
    rc, out = run_lean([KERNEL], target)
    failed = {check for names in FAILED.findall(out) for check in names.split(", ")}
    if rc == 0 or failed != set(what) or len(ERROR.findall(out)) != 1:
        fail(name, f"the failed checks are {sorted(failed)}, not {what}", out)
    return f"check {', '.join(what)}"


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    work = Path(argv[1])
    work.mkdir(parents=True, exist_ok=True)
    bad = {name: bad_observation(name, work) for name in BAD_OBSERVATIONS}
    # One run of the unmutated check: every wrong file is rejected, each for its one reason.
    rc, out, failed, other = check(SC, list(bad.values()))
    wanted = {f"error: {path}: {BAD_OBSERVATIONS[name][2]}" for name, path in bad.items()}
    # Counted in the text, not by line: the output interleaves stdout (the matches) and stderr.
    if rc != 1 or failed or other or out.count("error: ") != len(wanted) or any(w not in out for w in wanted):
        fail("wrong observations", "not rejected one by one with their messages", out)
    print(f"{len(bad)} wrong observations rejected: {', '.join(bad)}")
    sc_src = SC.read_text(encoding="utf-8")
    sc_body = without_import(sc_src, "ZigLean.Mem.Unordered", "Sc.lean")
    model = (THREAD.read_text(encoding="utf-8") + "\n"
             + without_import(UNORDERED.read_text(encoding="utf-8"), "ZigLean.Mem.Thread", UNORDERED.name))
    jobs = [(name, model_mutant, (name, model, sc_body, work)) for name in MODEL_MUTANTS]
    jobs += [(name, oracle_mutant, (name, sc_src, bad, work)) for name in MUTANTS]
    jobs += [(name, kernel_mutant, (name, work)) for name in KERNEL_MUTANTS]
    with ThreadPoolExecutor(max_workers=int(os.environ.get("AIR2LEAN_MUTANT_JOBS", "1"))) as pool:
        results = [(name, pool.submit(run, *args)) for name, run, args in jobs]
        try:
            for name, result in results:
                how = result.result()
                log_kill(SELF, name, CHECK)
                print(f"{name}: killed ({how})", flush=True)
        except BaseException:
            pool.shutdown(cancel_futures=True)
            raise
    print(f"sc-order: {len(BAD_OBSERVATIONS)} wrong observations rejected, "
          f"{len(MODEL_MUTANTS)} model, {len(MUTANTS)} oracle and {len(KERNEL_MUTANTS)} kernel mutants killed")


if __name__ == "__main__":
    main(sys.argv)
