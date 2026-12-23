#!/usr/bin/env python3
"""T05 mutants of the retained 0.17.1 wasm32-freestanding translation of the integer kernels.

`generate OUT` copies the Lake library WasmCorrespondence to `OUT/<name>/WasmCorrespondence` with
one mutation applied to `WasmCorrespondence/V0_17_1/Wasm32/Gen.lean` and prints `<name> <module>`:
the module whose one-statement theorem must fail on it, `WasmCorrespondence.V0_17_1.Proofs`
(`int_mix_eq`, `int_divmod_eq`, `int_add_checked_eq`, `int_shl_exact_eq`: one proof for every
target, so a wrong wasm32 translation fails the statement every target shares). Each mutant is
well-typed Lean:

* `int-mix-constant`: `int_mix`'s golden-ratio multiplier off by one;
* `divmod-panics-swapped`: `minInt / -1` panics with `divisionByZero` and a zero divisor with
  `integerOverflow`;
* `add-checked-wraps`: `int_add_checked`'s `+` wraps instead of panicking on overflow;
* `shl-exact-cast-unchecked`: `int_shl_exact`'s `@intCast` to `u6` truncates a count of 64 or
  more instead of panicking.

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

# name -> (old, new): each `old` occurs exactly once in the retained translation GEN.
MUTANTS = {
    "int-mix-constant": ("(Zig.mulWrap p1 (11400714819323198485 : BitVec 64))",
                         "(Zig.mulWrap p1 (11400714819323198484 : BitVec 64))"),
    "divmod-panics-swapped": (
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
    "add-checked-wraps": ("    let i2 ← Zig.add false p0 p1\n    pure (.ret i2)) : Zig.M int_add_checkedLocals",
                          "    let i2 ← pure (Zig.addWrap p0 p1)\n    pure (.ret i2)) : Zig.M int_add_checkedLocals"),
    "shl-exact-cast-unchecked": (
        "    let i3 ← Zig.intCast false false 6 p1\n    let i4 ← pure (Zig.shl p0 i3)\n",
        "    let i3 ← Zig.intCast false false 6 p1 (safe := false)\n    let i4 ← pure (Zig.shl p0 i3)\n"),
}


def mutate(source, name):
    old, new = MUTANTS[name]
    if source.count(old) != 1:
        raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
    return source.replace(old, new)


def generate(out):
    source = (HERE / GEN).read_text(encoding="utf-8")
    for name in MUTANTS:
        target = Path(out) / name
        shutil.copytree(HERE / LIBRARY, target / LIBRARY)
        (target / GEN).write_text(mutate(source, name), encoding="utf-8")
        print(name, PROOFS)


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
