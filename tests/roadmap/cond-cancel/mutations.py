#!/usr/bin/env python3
"""C14 mutants of the canceled waiter's step of std's `Io.Condition`, `deregister` (check.sh).

`run ROOT` changes one step of `deregister` in the retained 0.17.1 translation
(`CondCancel/Receive.lean`) per mutant and elaborates two modules over it. Both must fail, with an
error in the named declaration (scripts/lean_mutant.py): `deregister` is no longer the code whose
contract is proved (`ReceiveSpec.lean`), and the kernel-computed run of `ReceiveRuns.lean`, in which a
waiter is canceled while threads signal, no longer completes. ROOT holds the sources and the built
modules of the 0.17.1 translation (`ROOT/CondCancel`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SIGNALS = "let i17 ← pure (Zig.min false i13 i16)"
EPOCH = "Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i49 (1 : BitVec 32)"
# name -> ((anchor, replacement), the run that must fail)
MUTANTS = {
    # The epoch keeps its value, so a waiter on its way to sleep misses the wake that is passed on.
    "deregister-epoch-kept": ((EPOCH, EPOCH.replace("(1 :", "(0 :")), "epoch_run"),
    # `signals` is not clamped to the waiters that are left: a later signal posts nothing.
    "deregister-signals-not-clamped": ((SIGNALS, "let i17 ← pure i13"), "clamp_run"),
    # The canceled waiter takes a pending signal with it, also one for another waiter.
    "deregister-takes-signal": (
        (SIGNALS, "let i17 ← pure (Zig.min false (i13 - Zig.min false i13 1) i16)"), "consume_run"),
}

SELF = "tests/roadmap/cond-cancel/mutations.py"
CHECK = "tests/roadmap/cond-cancel/check.sh"
GEN = Path("CondCancel/Receive.lean")


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    start = text.index("def Io_Condition_deregister.loop10")
    end = text.index("attribute [zig_run] Io_Condition_deregister.loop10", start)
    for name, (change, broken) in MUTANTS.items():
        body = edit(text[start:end], [change], name)
        yield name, text[:start] + body + text[end:], broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"cond-cancel mutant self-test: {len(list(mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, broken in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            for module, declaration in (("ReceiveSpec", "ioCondCancelCode"), ("ReceiveRuns", broken)):
                source = lib / "CondCancel" / f"{module}.lean"
                reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
