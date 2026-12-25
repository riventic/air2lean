#!/usr/bin/env python3
"""X01 mutants of the C-ABI conversion of function pointers and of the calls through them.

`generate FNPTR OUT` writes `OUT/<name>/` with one mutation applied and prints `<name> <module>`:
the module of checks or proofs that must fail on it. Each mutant is well-typed Lean:

* of the retained `ExternAbi/Order.lean` (`order.c`): the null check of `qsort`'s comparator
  dropped, or the call without the arm of a comparator (`ExternAbi.OrderEval` fails), or the arms of
  two comparators swapped (`ExternAbi.OrderProofs` fails);
* of FNPTR, a directory with the modules `Fnptr.Gen` (the 0.17.1 x86_64-linux translation of
  `fnptr.zig` that check.sh makes), `Fnptr.Eval` and `Fnptr.Text`: a value that a call through a
  converted pointer passes to the function, or takes from it, without the check of its type:
  non-null, alignment, sentinel, a non-null result (`Fnptr.Eval`, `Fnptr.Text` fail). The functions
  concerned ignore the value, so nothing else rejects it.

check.sh builds each one with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`: the
translation builds and the module fails on it. Only then it reports the kill (`kill NAME`).
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

REQ = "({{ nonNull := {}, align := {}, sentinel := {} }} : Zig.AbiPtrReq)"
ANY = REQ.format("false", 1, "none")
NON_NULL = REQ.format("true", 1, "none")
ALIGN4 = REQ.format("false", 4, "none")
SENTINEL = REQ.format("false", 1, "some (0 : BitVec 8)")


def arm(address, function, args):
    """The arm of a call through a pointer that runs FUNCTION, at the function block ADDRESS."""
    return f"== (⟨some {address}, 0⟩ : Zig.Ptr) then (do Zig.callM ({function} {args})) else "


def argument(function, req):
    return f"Zig.callM ({function} (← Zig.callM (Zig.abiPtr {req} "


ORDER_ARGS = " ".join(f"(← Zig.callM (Zig.abiPtrOpt {ANY} {p}))" for p in ("p0", "p1"))
UP, DOWN = arm(1, "up", ORDER_ARGS), arm(2, "down", ORDER_ARGS)
COMPARE = f"let i11 ← (if i10 {UP}if i10 {DOWN}"
QSORT = "(4 : BitVec 64) (← Zig.callM (Zig.abiPtr {} (Zig.ptrOfOptional v19)))"
DROP = ("let _i2 ← (if p0 == (⟨some 10, 0⟩ : Zig.Ptr) then (Zig.callM (pick p1) >>= fun r => "
        "Zig.callM (Zig.abiPtr {} ")

# name -> (the module that fails, old, new): each `old` occurs exactly once in the translation.
MUTANTS = {
    "comparator-null-admitted": ("ExternAbi.OrderEval", QSORT.format(NON_NULL), QSORT.format(ANY)),
    "comparator-arm-dropped": ("ExternAbi.OrderEval", COMPARE, f"let i11 ← (if i10 {UP}"),
    "comparator-arms-swapped": (
        "ExternAbi.OrderProofs", COMPARE,
        f"let i11 ← (if i10 {arm(1, 'down', ORDER_ARGS)}if i10 {arm(2, 'up', ORDER_ARGS)}"),
    "callback-null-admitted": (
        "Fnptr.Eval", argument("ignored", NON_NULL), argument("ignored", ANY)),
    "callback-alignment-dropped": (
        "Fnptr.Eval", argument("address", ALIGN4), argument("address", ANY)),
    "callback-sentinel-dropped": (
        "Fnptr.Text", argument("untouched", SENTINEL), argument("untouched", ANY)),
    "callback-null-result-admitted": ("Fnptr.Eval", DROP.format(NON_NULL), DROP.format(ANY)),
}


def generate(fnptr, out):
    for name, (module, old, new) in MUTANTS.items():
        target = Path(out) / name
        if module.startswith("Fnptr."):
            shutil.copytree(fnptr, target)
            gen = target / "Fnptr/Gen.lean"
        else:
            shutil.copytree(HERE / "ExternAbi", target / "ExternAbi")
            gen = target / "ExternAbi/Order.lean"
        gen.write_text(edit(gen.read_text(encoding="utf-8"), [(old, new)], name), encoding="utf-8")
        print(name, module)


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/extern-abi/mutations.py", name, "tests/roadmap/extern-abi/check.sh")


def main(argv):
    if len(argv) == 4 and argv[1] == "generate":
        generate(argv[2], argv[3])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py generate FNPTR OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
