#!/usr/bin/env python3
"""T05 mutants of the retained 0.17.1 wasm32-freestanding translation of the kernels.

`generate OUT` copies the Lake library WasmCorrespondence to `OUT/<name>/WasmCorrespondence` with
one mutation applied to `WasmCorrespondence/V0_17_1/Wasm32/Gen.lean` and prints `<name> <module>`:
the module whose theorem must fail on it. That is `WasmCorrespondence.V0_17_1.Proofs`, for a float
kernel `WasmCorrespondence.V0_17_1.FloatProofs` (one proof for every target, so a wrong wasm32
translation fails the statement every target shares), or, for the event queue,
`WasmCorrespondence.V0_17_1.Wasm32.Queue` (one proof text for every target). Each mutant is
well-typed Lean:

* `int-mix-constant`: `int_mix`'s golden-ratio multiplier off by one;
* `divmod-panics-swapped`: `minInt / -1` panics with `divisionByZero` and a zero divisor with
  `integerOverflow`;
* `add-checked-wraps`: `int_add_checked`'s `+` wraps instead of panicking on overflow;
* `shl-exact-cast-unchecked`: `int_shl_exact`'s `@intCast` to `u6` truncates a count of 64 or
  more instead of panicking;
* `queue-order-reversed`: the sift-up of a pushed event compares the parent with the child, so the
  heap is not in the event order (`drain`: the result);
* `queue-array-not-freed`: `des_queue_drain` keeps its stack array (`drain`: the room it gives back);
* `arith-sub-dropped`: `f64_arith` omits `- y`;
* `sqrt-dropped`: `f64_sqrt` returns its operand;
* `to-i64-unchecked`: `f64_to_i64` has no range check: illegal behaviour instead of a panic;
* `fma-native-rule`: `f32_fma` rounds once, as the aarch64 instruction does (the native rule is not
  the wasm32 one);
* `fma-one-route`: `f32_fma` has the result of compiler_rt's `fmaf` for all operands, also where a build
  that folds the call returns another word;
* `sin-cos`: `f64_sin` calls the target's `cos`.

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`:
the translation builds and the module fails on it. Only then it reports the kill (`kill NAME`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402
LIBRARY = "WasmCorrespondence"
GEN = "WasmCorrespondence/V0_17_1/Wasm32/Gen.lean"
PROOFS = "WasmCorrespondence.V0_17_1.Proofs"
FLOATS = "WasmCorrespondence.V0_17_1.FloatProofs"
QUEUE = "WasmCorrespondence.V0_17_1.Wasm32.Queue"

# name -> (module, old, new): each `old` occurs exactly once in the retained translation GEN.
MUTANTS = {
    "int-mix-constant": (PROOFS, "(Zig.mulWrap p1 (11400714819323198485 : BitVec 64))",
                         "(Zig.mulWrap p1 (11400714819323198484 : BitVec 64))"),
    "divmod-panics-swapped": (
        PROOFS,
        "throw (.site int_divmodLocals 10 .overflow))) : Zig.M int_divmodLocals int_divmodExit) with\n"
        "    | .br7 => (do\n"
        "      let i12 ← pure (i3 != (0 : BitVec 64))\n"
        "      match ← ((do\n"
        "        if i12 then (do\n"
        "          pure .br13)\n"
        "        else (do\n"
        "          throw (.site int_divmodLocals 16 .divByZero)))",
        "throw (.site int_divmodLocals 10 .divByZero))) : Zig.M int_divmodLocals int_divmodExit) with\n"
        "    | .br7 => (do\n"
        "      let i12 ← pure (i3 != (0 : BitVec 64))\n"
        "      match ← ((do\n"
        "        if i12 then (do\n"
        "          pure .br13)\n"
        "        else (do\n"
        "          throw (.site int_divmodLocals 16 .overflow)))"),
    "add-checked-wraps": (
        PROOFS,
        "    let i2 ← Zig.add false p0 p1\n    pure (.ret i2)) : Zig.M int_add_checkedLocals",
        "    let i2 ← pure (Zig.addWrap p0 p1)\n    pure (.ret i2)) : Zig.M int_add_checkedLocals"),
    "shl-exact-cast-unchecked": (
        PROOFS,
        "    let i3 ← Zig.intCast false false 6 p1\n    let i4 ← pure (Zig.shl p0 i3)\n",
        "    let i3 ← Zig.intCast false false 6 p1 (safe := false)\n    let i4 ← pure (Zig.shl p0 i3)\n"),
    "queue-order-reversed": (QUEUE, "let i83 ← Zig.callR (before i75 i82)", "let i83 ← Zig.callR (before i82 i75)"),
    "queue-array-not-freed": (QUEUE, "with heap := s2 }\n  Zig.free s2\n", "with heap := s2 }\n"),
    "arith-sub-dropped": (FLOATS, "let i7 ← pure (Zig.Float.sub i6 i3)", "let i7 ← pure i6"),
    "sqrt-dropped": (FLOATS, "let i2 ← pure (Zig.Float.sqrt i1)", "let i2 ← pure i1"),
    "to-i64-unchecked": (FLOATS, "Zig.Float.toInt true 64 true i1", "Zig.Float.toInt true 64 false i1"),
    "fma-native-rule": (FLOATS, "let i9 ← Zig.Float.fmaRoutes Zig.Float.fmaRt017Chk [] i4 i6 i8",
                        "let i9 ← pure (Zig.Float.fmaRt017Fused i4 i6 i8)"),
    "fma-one-route": (FLOATS, "let i9 ← Zig.Float.fmaRoutes Zig.Float.fmaRt017Chk [] i4 i6 i8",
                      "let i9 ← Zig.Float.fmaRt017Chk i4 i6 i8"),
    "sin-cos": (FLOATS, "Zig.Float.libmCall libmImpl .sin i1", "Zig.Float.libmCall libmImpl .cos i1"),
}


def mutate(source, name):
    _, old, new = MUTANTS[name]
    if source.count(old) != 1:
        raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
    return source.replace(old, new)


def generate(out):
    source = (HERE / GEN).read_text(encoding="utf-8")
    for name, (module, _, _) in MUTANTS.items():
        target = Path(out) / name
        shutil.copytree(HERE / LIBRARY, target / LIBRARY)
        (target / GEN).write_text(mutate(source, name), encoding="utf-8")
        print(name, module)


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/wasm-correspondence/mutations.py", name,
             "tests/roadmap/wasm-correspondence/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            assert mutate(source, name) != source, name
        print(f"wasm-correspondence mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
