#!/usr/bin/env python3
"""`@mulAdd` per target, Zig version and CPU: actual-CLI regressions over exporter-schema AIR.

An `f16` `@mulAdd` is lowered in four ways (`F16MulAdd` in `Air2Lean/Air/Dialect.lean`,
docs/floats.md §Targets): the `f16` instruction on an aarch64 CPU with `fullfp16`; an `f32`
multiply-add rounded to `f16` (LLVM up to Zig 0.16.0, compiler_rt's `__fmah`, the self-hosted
x86_64 backend); from Zig 0.17.1 an `f64` multiply-add rounded to `f16` (an instruction on aarch64
and s390x, the `fma` routine on x86_64); and on wasm32 an `f64` multiplication and addition. In a
Debug build of 0.17.1 on aarch64 without `fullfp16` it is the second or the third, by function
(`debug_cases`; native rows: `tests/roadmap/mul-add-lowering/expected/f16.txt`). The other
native rows are the `fma` and `cpu` rows of `expected/<zig>/<triple>-ReleaseSafe.txt`, which
`Model.lean` checks against the same rule (`Dialect.f16MulAdd`); here the term that the translator
emits (each route of the build: docs/floats.md §Routes) is checked for every qualified target, recorded version, `fullfp16` setting and float mode,
and an aarch64 profile without the float instructions (`fp_armv8`) is rejected. `--self-test`
checks the expected table without a translator.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
# The aarch64 profiles of the native AIR exports, and the CLI call.
spec = importlib.util.spec_from_file_location("float_atomics",
                                              Path(__file__).with_name("test_float_atomics.py"))
float_atomics = importlib.util.module_from_spec(spec)
spec.loader.exec_module(float_atomics)
invoke = float_atomics.invoke
VERSIONS =("0.17.1", "0.16.0", "0.15.2", "0.14.1")
MODES = ("ieee", "compiler-rt")
LLVM, SELF_HOSTED = "stage2_llvm", "stage2_x86_64"
# name -> (profile fields, the row's `f16` rule from Zig 0.17.1 without an `f16` instruction)
TARGETS = {
    "x86_64-linux": (dict(target_triple="x86_64-linux-gnu", abi="gnu", cpu="x86_64", features=["sse", "sse2"]),
                     "f64-routine"),
    "aarch64-linux": (float_atomics.PROFILES["aarch64-linux-gnu"], "f64-instruction"),
    "aarch64-macos": (float_atomics.PROFILES["aarch64-macos-none"], "f64-instruction"),
    "s390x-linux": (dict(target_triple="s390x-linux-gnu", abi="gnu", cpu="arch8", features=[],
                         endian="big", name="abi64-be-v1"), "f64-instruction"),
    "mips64-linux": (dict(target_triple="mips64-linux-muslabi64", abi="muslabi64", cpu="mips64r2",
                          features=[], endian="big", name="abi64-be-v1"), "f32"),
    "wasm32-wasi": (dict(target_triple="wasm32-wasi-musl", abi="musl", cpu="lime1", features=[],
                         pointer_bits=32), "f64-mul-add"),
}
AARCH64 = ("aarch64-linux", "aarch64-macos")
A, B, C = "p0", "p1", "p2"
# An `f16` done in `f32` in one function and in `f64` in another.
PER_FUNCTION = f"Zig.Float.fmaRoutes Zig.Float.fmaChk [(Zig.Float.viaF64 Zig.Float.fmaChk)] {A} {B} {C}"


def profile(target, version, backend=LLVM, features=None):
    fields = dict(name="abi64-le-v1", pointer_bits=64, endian="little", zig_version=version,
                  backend=backend, build_mode="Debug" if backend == SELF_HOSTED else "ReleaseSafe",
                  float_mode="per-instruction",
                  error_set_bits=16, error_layout="type-table", error_tracing=False,
                  export_stage="analyzed-air")
    fields.update(TARGETS[target][0])
    if features is not None:
        fields["features"] = features
    return fields


def document(bits, prof):
    """`fn(a: fN, b: fN, c: fN) fN { return @mulAdd(fN, a, b, c); }`: types 0 fN, 1 noreturn."""
    body = [dict(id=i, tag="arg", ty=0, param=i) for i in range(3)] + [
        dict(id=3, tag="mul_add", ty=0, args=[dict(inst=0), dict(inst=1), dict(inst=2)]),
        dict(id=4, tag="ret", ty=1, args=[dict(inst=3)])]
    return dict(schema=12, zig_version=prof["zig_version"], target_endian=prof["endian"],
                profile=prof, name=f"mul_add_f{bits}", module="root",
                types=[dict(k="float", bits=bits, abi_size=bits // 8, abi_align=bits // 8),
                       dict(k="noreturn")],
                params=[0, 0, 0], noalias=[], ret=0, body=body, globals=[])


def rule(target, version, backend, features):
    """The `f16` rule (`Dialect.f16MulAdd`)."""
    if target in AARCH64 and "fullfp16" in features:
        return "f16"
    if version != "0.17.1" or backend == SELF_HOSTED:
        return "f32"
    return TARGETS[target][1]


def helper_only(bits, target, version, backend):
    """`Dialect.helperOnly .mulAdd`: every build calls compiler_rt's routine
    (`tests/roadmap/float-routes/record.txt`)."""
    if backend == SELF_HOSTED:
        return True
    return bits == 16 and version in {"s390x-linux": ("0.14.1", "0.15.2"),
                                      "mips64-linux": ("0.14.1", "0.17.1"),
                                      "wasm32-wasi": ("0.14.1", "0.15.2", "0.16.0")}.get(target, ())


def routes(first, *others):
    return f"Zig.Float.fmaRoutes {first} [{', '.join(others)}] {A} {B} {C}"


def expected(bits, target, version, mode, backend=LLVM, features=None):
    """The emitted term (`FCtx.mulAddExpr`, `Dialect.mulAddRoutes?`)."""
    features = TARGETS[target][0]["features"] if features is None else features
    aarch64 = target in AARCH64
    rt = "" if mode == "ieee" else "Rt017" if version == "0.17.1" else "Rt"
    kind = rule(target, version, backend, features) if bits == 16 else None
    routine, exact = f"Zig.Float.fma{rt}Chk", "Zig.Float.fmaChk"
    if kind == "f16" or aarch64 and bits != 16:
        return f"pure (Zig.Float.fma{rt}Fused {A} {B} {C})"
    if helper_only(bits, target, version, backend) or bits != 16 and not rt:
        return f"{routine} {A} {B} {C}"
    if bits != 16:
        return routes(routine)
    if kind == "f64-mul-add":
        return routes("(Zig.Float.viaF64 Zig.Float.mulThenAdd)")
    if kind != "f32":
        routine, exact = f"(Zig.Float.viaF64 {routine})", f"(Zig.Float.viaF64 {exact})"
    # The widened operation is compiler_rt's routine, or LLVM folds it.
    calls = rt and not aarch64 and kind != "f64-instruction"
    return routes(routine, exact) if calls else routes(exact)


def instruction(bits, target, features):
    """The CPU has a multiply-add instruction on `bits`-bit floats (`Dialect.mulAddInstruction`)."""
    arch = target.split("-")[0]
    if bits == 16:
        return {"aarch64": "fullfp16", "x86_64": "avx512fp16"}.get(arch) in features
    return arch in ("aarch64", "s390x") or arch == "x86_64" and bool({"fma", "fma4"} & set(features))


def lowering(bits, target, version, backend, features):
    """How the profile's backend computes it for its CPU (`Dialect.mulAddLowering?`): None when
    that is not recorded."""
    if backend not in (LLVM, SELF_HOSTED):
        return None
    if instruction(bits, target, features):
        return f"f{bits}-instruction"
    if bits != 16:
        return f"f{bits}-routine"
    if version != "0.17.1" or backend == SELF_HOSTED:
        return "f32"
    row = TARGETS[target][1]
    if row in ("f64-routine", "f64-instruction"):
        return "f64-instruction" if instruction(64, target, features) else "f64-routine"
    return row


def model(bits, target, version, backend, features):
    """The lowering that the translation states (`Dialect.mulAddModel`)."""
    if bits != 16:
        return f"f{bits}-instruction" if target in AARCH64 else f"f{bits}-routine"
    kind = rule(target, version, backend, features)
    if kind == "f16":
        return "f16-instruction"
    if kind == "f64-routine" and target in AARCH64:
        return "f64-instruction"
    return kind


def rejected(bits, target, version, backend=LLVM, features=None):
    """`CheckCtx.checkMulAdd`: the profile's lowering is not the model's."""
    features = TARGETS[target][0]["features"] if features is None else features
    return lowering(bits, target, version, backend, features) != \
        model(bits, target, version, backend, features)


def cpu_cases():
    """As `cases`, for CPUs and backends other than each target's own: an x86_64 CPU with a
    multiply-add instruction (`fma`, `fma4`; `avx512fp16` for `f16`) and a backend whose
    lowering is not recorded."""
    result = []
    sse = TARGETS["x86_64-linux"][0]["features"]  # required (`Target.requiredFeatures`)
    for version in VERSIONS:
        for mode in MODES:
            for features in (["fma"], ["fma4"], ["avx512fp16", "fma"], ["avx512fp16"], ["avx2"]):
                for bits in (16, 32, 64):
                    result.append((bits, "x86_64-linux", version, mode, LLVM, sse + features))
            for bits in (16, 32, 64):
                result.append((bits, "x86_64-linux", version, mode, "stage2_c", None))
            if version != "0.14.1":
                for bits in (16, 32):
                    result.append((bits, "x86_64-linux", version, mode, SELF_HOSTED, sse + ["fma"]))
    return result


def cases():
    """(bits, target, version, mode, backend, features or None for the target's own)."""
    result = []
    for version in VERSIONS:
        for mode in MODES:
            for target in TARGETS:
                for bits in (16, 32, 64):
                    result.append((bits, target, version, mode, LLVM, None))
            for target in AARCH64:
                own = TARGETS[target][0]["features"]
                result.append((16, target, version, mode, LLVM, sorted(set(own) ^ {"fullfp16"})))
            if version != "0.14.1":  # the self-hosted backend's Debug profile (from 0.15.2)
                result.append((16, "x86_64-linux", version, mode, SELF_HOSTED, None))
    return result


def debug_cases():
    """(target, version, mode, features, term): an `f16` `@mulAdd` in a Debug build on LLVM. Only
    0.17.1 on aarch64 without `fullfp16` differs from ReleaseSafe (`Dialect.f16MulAddPerFunction`)."""
    result = []
    for version in VERSIONS:
        for mode in MODES:
            for target in TARGETS:
                own = TARGETS[target][0]["features"]
                for features in [own] + ([sorted(set(own) ^ {"fullfp16"})] if target in AARCH64 else []):
                    per_function = version == "0.17.1" and target in AARCH64 and "fullfp16" not in features
                    result.append((target, version, mode, features,
                                   PER_FUNCTION if per_function
                                   else expected(16, target, version, mode, features=features)))
    return result


def write(air, doc):
    for old in air.glob("*.json"):
        old.unlink()
    (air / f"{doc['name']}.json").write_text(json.dumps(doc))


def check_cases(binary, tmp, air):
    out = tmp / "Gen.lean"
    checks = 0
    for bits, target, version, mode, backend, features in cases() + cpu_cases():
        where = (bits, target, version, mode, backend, features)
        write(air, document(bits, profile(target, version, backend, features)))
        # The self-hosted backend's modes are not all qualified (docs/build-modes.md), and no
        # other backend's is: opt in.
        extra = ["--allow-unqualified-build-mode"] if backend != LLVM else []
        out.write_text("KEEP\n")
        result = invoke(binary, air, "-o", out, "--namespace", "MulAdd", "--float-semantics", mode,
                        *extra)
        checks += 1
        if rejected(bits, target, version, backend, features):
            # The profile's lowering is not the model's (`CheckCtx.checkMulAdd`), in both modes.
            assert result.returncode == 1, (where, result.stderr)
            assert f"`@mulAdd` on f{bits} is outside the subset for this profile" in result.stderr, \
                (where, result.stderr)
            assert out.read_text() == "KEEP\n", where
            continue
        assert result.returncode == 0, (where, result.stderr)
        line = f" ← {expected(bits, target, version, mode, backend, features)}\n"
        assert out.read_text().count(line) == 1, (where, line, out.read_text())
    for target, version, mode, features, term in debug_cases():
        where = (target, version, mode, features, "Debug")
        write(air, document(16, profile(target, version, features=features) | {"build_mode": "Debug"}))
        result = invoke(binary, air, "-o", out, "--namespace", "MulAdd", "--float-semantics", mode,
                        "--allow-unqualified-build-mode")
        assert result.returncode == 0, (where, result.stderr)
        assert out.read_text().count(f" ← {term}\n") == 1, (where, term, out.read_text())
        checks += 1
    # Without the float instructions every float op is a compiler_rt call: outside the rules.
    for target in AARCH64:
        for version in VERSIONS:
            soft = [f for f in TARGETS[target][0]["features"] if f != "fp_armv8"]
            write(air, document(16, profile(target, version, features=soft)))
            out.write_text("KEEP\n")
            result = invoke(binary, air, "-o", out, "--namespace", "MulAdd")
            assert result.returncode == 1, (target, version, result.stderr)
            assert "needs the CPU feature fp_armv8" in result.stderr, (target, version, result.stderr)
            assert out.read_text() == "KEEP\n", (target, version)
            checks += 1
    return checks


class SelfTest(unittest.TestCase):
    def test_f16_rules(self):
        for target, version, backend, features, want in (
                ("aarch64-macos", "0.14.1", LLVM, ["fp_armv8", "fullfp16"], "f16"),
                ("aarch64-linux", "0.17.1", LLVM, ["fp_armv8", "fullfp16"], "f16"),
                ("aarch64-linux", "0.16.0", LLVM, ["fp_armv8"], "f32"),
                ("aarch64-macos", "0.16.0", LLVM, ["fp_armv8"], "f32"),
                ("aarch64-linux", "0.17.1", LLVM, ["fp_armv8"], "f64-instruction"),
                ("aarch64-macos", "0.17.1", LLVM, ["fp_armv8"], "f64-instruction"),
                ("x86_64-linux", "0.16.0", LLVM, [], "f32"),
                ("x86_64-linux", "0.17.1", LLVM, [], "f64-routine"),
                ("x86_64-linux", "0.17.1", SELF_HOSTED, [], "f32"),
                ("s390x-linux", "0.17.1", LLVM, [], "f64-instruction"),
                ("mips64-linux", "0.17.1", LLVM, [], "f32"),
                ("wasm32-wasi", "0.17.1", LLVM, [], "f64-mul-add"),
                ("wasm32-wasi", "0.15.2", LLVM, [], "f32")):
            self.assertEqual(rule(target, version, backend, features), want, (target, version))

    def test_terms(self):
        def several(first, *others):
            return f"Zig.Float.fmaRoutes {first} [{', '.join(others)}] p0 p1 p2"

        for args, want in (
                ((16, "aarch64-linux", "0.17.1", "ieee"), several("(Zig.Float.viaF64 Zig.Float.fmaChk)")),
                ((16, "aarch64-linux", "0.17.1", "compiler-rt"), several("(Zig.Float.viaF64 Zig.Float.fmaChk)")),
                ((16, "aarch64-linux", "0.16.0", "compiler-rt"), several("Zig.Float.fmaChk")),
                ((16, "aarch64-macos", "0.17.1", "ieee"), "pure (Zig.Float.fmaFused p0 p1 p2)"),
                ((32, "aarch64-linux", "0.16.0", "ieee"), "pure (Zig.Float.fmaFused p0 p1 p2)"),
                ((16, "x86_64-linux", "0.17.1", "compiler-rt"),
                 several("(Zig.Float.viaF64 Zig.Float.fmaRt017Chk)", "(Zig.Float.viaF64 Zig.Float.fmaChk)")),
                ((16, "x86_64-linux", "0.16.0", "compiler-rt"),
                 several("Zig.Float.fmaRtChk", "Zig.Float.fmaChk")),
                ((16, "x86_64-linux", "0.16.0", "ieee"), several("Zig.Float.fmaChk")),
                ((16, "x86_64-linux", "0.17.1", "compiler-rt", SELF_HOSTED), "Zig.Float.fmaRt017Chk p0 p1 p2"),
                ((16, "s390x-linux", "0.17.1", "compiler-rt"), several("(Zig.Float.viaF64 Zig.Float.fmaChk)")),
                ((16, "s390x-linux", "0.15.2", "compiler-rt"), "Zig.Float.fmaRtChk p0 p1 p2"),
                ((16, "mips64-linux", "0.17.1", "compiler-rt"), "Zig.Float.fmaRt017Chk p0 p1 p2"),
                ((16, "wasm32-wasi", "0.17.1", "ieee"), several("(Zig.Float.viaF64 Zig.Float.mulThenAdd)")),
                ((64, "x86_64-linux", "0.17.1", "ieee"), "Zig.Float.fmaChk p0 p1 p2"),
                ((64, "x86_64-linux", "0.17.1", "compiler-rt"), several("Zig.Float.fmaRt017Chk"))):
            self.assertEqual(expected(*args), want, args)

    def test_debug_differs_only_where_the_native_rows_do(self):
        either = [c for c in debug_cases() if c[4] == PER_FUNCTION]
        self.assertEqual({(c[0], c[1]) for c in either}, {(t, "0.17.1") for t in AARCH64})
        self.assertFalse(any("fullfp16" in c[3] for c in either))
        self.assertEqual(len(either), len(AARCH64) * len(MODES))

    def test_rejections(self):
        """The profile's lowering against the model's, for the target's own CPU and others."""
        for args, want in (
                # Every target's own CPU and backend: admitted, but for s390x `f32`/`f64` (the
                # `maebr`/`madbr` instructions, where the model states compiler_rt's routines).
                ((32, "x86_64-linux", "0.16.0"), False), ((16, "x86_64-linux", "0.17.1"), False),
                ((64, "aarch64-linux", "0.17.1"), False), ((16, "aarch64-macos", "0.14.1"), False),
                ((16, "mips64-linux", "0.17.1"), False), ((64, "wasm32-wasi", "0.17.1"), False),
                ((32, "s390x-linux", "0.16.0"), True), ((64, "s390x-linux", "0.17.1"), True),
                ((16, "s390x-linux", "0.17.1"), False), ((16, "s390x-linux", "0.16.0"), False),
                # x86_64 with `fma`: `f32`/`f64` by `vfmadd…`; an `f16` through `f32` stays the
                # model's rule up to 0.16.0, and from 0.17.1 its `f64` op is the instruction.
                ((32, "x86_64-linux", "0.16.0", LLVM, ["fma"]), True),
                ((64, "x86_64-linux", "0.14.1", LLVM, ["fma4"]), True),
                ((16, "x86_64-linux", "0.16.0", LLVM, ["fma"]), False),
                ((16, "x86_64-linux", "0.17.1", LLVM, ["fma"]), True),
                ((16, "x86_64-linux", "0.15.2", LLVM, ["avx512fp16"]), True),
                ((32, "x86_64-linux", "0.17.1", LLVM, ["avx512fp16"]), False),
                ((32, "x86_64-linux", "0.17.1", SELF_HOSTED, ["fma"]), True),
                ((16, "x86_64-linux", "0.17.1", SELF_HOSTED, ["fma"]), False),
                # Unrecorded backends are rejected at every width and version.
                ((16, "x86_64-linux", "0.17.1", "stage2_c", []), True),
                ((16, "x86_64-linux", "0.16.0", "stage2_c", []), True),
                ((32, "x86_64-linux", "0.17.1", "stage2_c", ["fma"]), True),
                ((64, "x86_64-linux", "0.17.1", "stage2_c", []), True)):
            self.assertEqual(rejected(*args), want, args)
        # The accepted cases of the CLI run still cover every target but for those two formats.
        self.assertEqual({(c[0], c[1]) for c in cases() if rejected(c[0], c[1], c[2], c[4], c[5])},
                         {(32, "s390x-linux"), (64, "s390x-linux")})
        self.assertTrue(any(rejected(c[0], c[1], c[2], c[4], c[5]) for c in cpu_cases()))
        self.assertTrue(any(not rejected(c[0], c[1], c[2], c[4], c[5]) for c in cpu_cases()))

    def test_cases_cover_every_target_version_mode_and_fullfp16(self):
        seen = {(target, version, mode) for _, target, version, mode, _, _ in cases()}
        self.assertEqual(len(seen), len(TARGETS) * len(VERSIONS) * len(MODES))
        flipped = [c for c in cases() if c[5] is not None]
        self.assertEqual(len(flipped), len(AARCH64) * len(VERSIONS) * len(MODES))
        for _, target, _, _, _, features in flipped:
            self.assertNotEqual("fullfp16" in features, "fullfp16" in TARGETS[target][0]["features"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        unittest.main(argv=[sys.argv[0]])
        return
    if not args.binary:
        parser.error("provide a root-built translator, or --self-test")
    binary = args.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="air2lean-mul-add-") as tmp:
        tmp = Path(tmp)
        air = tmp / "air"
        air.mkdir()
        checks = check_cases(binary, tmp, air)
    print(f"mulAdd checks: {checks}")


if __name__ == "__main__":
    main()
