#!/usr/bin/env python3
"""Exercise a previously built translator. This driver never builds a compiler."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CURRENT = json.loads((HERE / "current.json").read_text())
LEGACY = json.loads((HERE / "legacy.json").read_text())
LEGACY_PROFILE = ["--profile", "legacy-abi64-le"]


def run(binary, documents, extra=(), error=None, mode="ieee"):
    with tempfile.TemporaryDirectory(prefix="air2lean-profiles-") as directory:
        directory = Path(directory)
        air = directory / "air"
        air.mkdir()
        for i, doc in enumerate(documents):
            (air / f"{i}.json").write_text(json.dumps(doc))
        out = directory / "out.lean"
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "ProfileTests", *extra],
                                text=True, capture_output=True, check=False)
        if error is not None:
            assert result.returncode != 0, (error, result.stdout, result.stderr)
            assert error in result.stderr, (error, result.stderr)
            assert out.read_text() == "sentinel\n", "rejection overwrote previous output"
        else:
            assert result.returncode == 0, result.stderr
            marker = out.read_text().splitlines()[0]
            assert marker.startswith("-- air2lean-profile: "), marker
            metadata = json.loads(marker.removeprefix("-- air2lean-profile: "))
            expected = "abi64-le-v1" if documents[0]["schema"] == 12 else "legacy-abi64-le"
            assert metadata["profile"]["name"] == expected
            assert metadata["float_semantics"] == mode
            assert metadata["correspondence"] == "model"
            assert "pure (.ret" in out.read_text()
            return out.read_text()


def check_platform_libm(binary, doc):
    """`--assume-platform-libm` (premise MTH-08): only where the platform's routine serves every call."""
    flags = ["--allow-unqualified-build-mode", "--assume-platform-libm"]

    def case(version, triple, error=None, base=doc, **profile):
        changed = copy.deepcopy(base)
        changed["zig_version"] = version
        changed["profile"].update(dict(zig_version=version, target_triple=triple,
                                       abi=triple.split("-")[2].split(".")[0], link_libc=True,
                                       link_mode="static", build_mode="Debug", backend="stage2_llvm"), **profile)
        return run(binary, [changed], flags, error=error)

    linux = "x86_64-linux.5.10...6.18-"
    mac = dict(triple="aarch64-macos.13.0...15.0-none", cpu="apple_m1", features=["fp_armv8", "fullfp16", "neon"])
    for libm, out in [
            ("musl", case("0.14.1", linux + "musl")), ("libsystem", case("0.14.1", **mac)),
            ("musl", case("0.14.1", linux + "musl", build_mode="ReleaseSafe", backend="stage2_x86_64")),
            ("libsystem", case("0.15.2", **mac))]:
        header = out.splitlines()[0]
        assert '"admission":"unqualified-build-mode,platform-libm"' in header, header
        assert f'"platform_libm":"{libm}"' in header, header
    case("0.14.1", linux + "musl", "are compiler_rt's, not the platform's", link_libc=False)
    case("0.14.1", linux + "musl", "compiler host's libm", build_mode="ReleaseSafe")
    case("0.14.1", linux + "musl", "dynamic linkage lacks runtime library identity", link_mode="dynamic")
    case("0.14.1", linux + "musl", "calls no transcendental function", base=CURRENT)
    # Zig links compiler_rt's routines into these programs, although they link libc; no native row
    # covers the last one.
    big = dict(base=dict(doc, target_endian="big"), name="abi64-be-v1", endian="big", cpu="arch8", features=[])
    for version, target in [("0.14.1", dict(triple=linux + "gnu.2.31")), ("0.15.2", dict(triple=linux + "musl")),
                            ("0.16.0", mac), ("0.17.1", dict(triple=linux + "musl")),
                            ("0.14.1", dict(triple="s390x-linux.5.10...6.18-musl", **big))]:
        case(version, error="is not recorded to link the platform's libm", **target)


def check_libm(binary):
    """Separate static models and reject calls whose dynamic runtime cannot be identified."""
    doc = copy.deepcopy(CURRENT)
    doc["params"] = [0]
    doc["types"][0] = dict(k="float", bits=64, abi_size=8, abi_align=8)
    doc["body"] = [
        dict(id=0, tag="arg", ty=0, param=0),
        dict(id=1, tag="sin", ty=0, args=[dict(inst=0)]),
        dict(id=2, tag="ret", ty=1, args=[dict(inst=1)]),
    ]
    legacy = {key: doc[key] for key in LEGACY}
    legacy["schema"] = 11
    run(binary, [legacy], LEGACY_PROFILE, error="profile.link_libc")
    keys = set()
    # `folds` (`Dialect.libmFolds`): whether the compiler may compute a call itself.
    for libc, mode, backend, folds in [
            (False, "ReleaseSafe", "stage2_llvm", True),
            (True, "ReleaseSafe", "stage2_llvm", True),
            (True, "ReleaseFast", "stage2_llvm", True),
            (True, "ReleaseSmall", "stage2_llvm", True),
            (True, "Debug", "stage2_llvm", False),
            (True, "Debug", "stage2_x86_64", False),
            (True, "ReleaseSafe", "stage2_x86_64", False),
            (True, "Debug", "stage2_c", True)]:
        doc["profile"].update(link_libc=libc, link_mode="static", build_mode=mode, backend=backend)
        out = run(binary, [doc], ["--allow-unqualified-build-mode"])
        impl = next(line for line in out.splitlines() if "def libmImpl :" in line)
        assert impl.endswith(f", folds := {str(folds).lower()} }}"), (mode, backend, impl)
        assert "Zig.callM (Zig.Float.libmCall libmImpl .sin " in out, out
        assert "def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : " in out, out
        keys.add(impl)
    assert len(keys) == 8, keys
    check_platform_libm(binary, doc)
    doc["profile"].update(build_mode="ReleaseSafe", backend="stage2_llvm")
    for libc in (True, False):
        dynamic = copy.deepcopy(doc)
        dynamic["profile"].update(link_mode="dynamic", link_libc=libc)
        first = copy.deepcopy(CURRENT)
        first.update(name="first", profile=dynamic["profile"])
        # A dynamic link by itself is fine. A later function can introduce a libm call.
        run(binary, [first])
        for op in ("sin", "cos", "tan", "exp", "exp2", "log", "log2", "log10"):
            dynamic["body"][1]["tag"] = op
            run(binary, [first, dynamic], error="dynamic linkage lacks runtime library identity")
        # A self-declared property in AIR cannot supply trusted runtime evidence.
        dynamic["profile"]["runtime_library"] = "libm.so"
        run(binary, [dynamic], error="unsupported profile field 'runtime_library'")
    for field in ("link_libc", "link_mode"):
        missing = copy.deepcopy(doc)
        del missing["profile"][field]
        run(binary, [missing], error=f"profile.{field}")
        # A non-libm function may be first and must never supply an unrelated key.
        first = copy.deepcopy(CURRENT)
        first.update(name="first", profile=missing["profile"])
        run(binary, [first, doc], error=f"field '{field}' differs")


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    check_libm(binary)
    linked = copy.deepcopy(CURRENT)
    linked["profile"].update(link_libc=True, link_mode="static")
    run(binary, [linked], ["--assume-no-libc"], error="contradicts profile.link_libc")
    linked["profile"]["link_libc"] = False
    run(binary, [linked], ["--assume-no-libc"])
    del linked["profile"]["link_libc"]
    run(binary, [linked], ["--assume-no-libc"])
    run(binary, [CURRENT])
    # A schema-11 export records no profile: its ABI is an assumption the caller admits by name.
    run(binary, [LEGACY], error="has no target profile")
    run(binary, [LEGACY], LEGACY_PROFILE)
    versioned = copy.deepcopy(CURRENT)
    versioned["profile"]["target_triple"] = "x86_64-linux.4.19...6.1-gnu.2.28"
    run(binary, [versioned])
    for feature in ("sse", "sse2"):
        x87 = copy.deepcopy(versioned)
        x87["profile"]["features"].remove(feature)
        run(binary, [x87], error=f"needs the CPU feature {feature}")
    mac = copy.deepcopy(CURRENT)
    mac["profile"]["target_triple"] = "aarch64-macos.13.0...15.0-none"
    mac["profile"]["abi"] = "none"
    mac["profile"]["cpu"] = "apple_m1"
    mac["profile"]["features"] = ["fp_armv8", "fullfp16", "neon"]
    run(binary, [mac])
    # aarch64-linux (T04): gnu only (every supported Zig version has a native probe record).
    arm = copy.deepcopy(CURRENT)
    arm["profile"].update(target_triple="aarch64-linux.6.8...6.8-gnu.2.39", cpu="generic",
                          features=["fp_armv8", "neon"])
    run(binary, [arm])
    arm17 = copy.deepcopy(arm)
    arm17["zig_version"] = arm17["profile"]["zig_version"] = "0.17.1"
    arm17["profile"]["build_mode"] = "safe"
    run(binary, [arm17])
    musl = copy.deepcopy(arm)
    musl["profile"].update(target_triple="aarch64-linux-musl", abi="musl")
    run(binary, [musl], error="qualified for the gnu ABI only")
    # The f16 @mulAdd rule follows the CPU's fullfp16 on both aarch64 targets
    # (tests/roadmap/aarch64-abi/test_mul_add.py); the float rules need the float instructions.
    for base in (arm, mac):
        other = copy.deepcopy(base)
        fs = other["profile"]["features"]
        other["profile"]["features"] = sorted(set(fs) ^ {"fullfp16"})
        run(binary, [other])
        soft = copy.deepcopy(base)
        soft["profile"]["features"] = [f for f in fs if f != "fp_armv8"]
        run(binary, [soft], error="needs the CPU feature fp_armv8")
    run(binary, [CURRENT], ["--profile", "abi64-le-v1", "--float-semantics", "compiler-rt"], mode="compiler-rt")
    for field in CURRENT["profile"]:
        malformed = copy.deepcopy(CURRENT)
        del malformed["profile"][field]
        run(binary, [malformed], error="profile")
    for field, value, error in [
        ("pointer_bits", 32, "64-bit"), ("endian", "big", "little-endian"),
        ("target_triple", "wasm32-freestanding-none", "ABI differs"),
        ("target_triple", "riscv64-linux-gnu", "model ABI scope"),
        ("zig_version", "0.15.2", "differs from top-level"),
        ("error_set_bits", 0, "1..32-bit"), ("error_set_bits", 33, "1..32-bit"),
        ("error_tracing", "false", "error_tracing"),
        ("link_libc", 1, "link_libc"), ("link_mode", "auto", "link_mode"),
        ("export_stage", "shipping-binary", "binary correspondence is unqualified"),
        ("float_mode", "fast", "optimized AIR remains unsupported"),
        ("features", ["sse", "sse"], "duplicate feature"),
    ]:
        malformed = copy.deepcopy(CURRENT)
        malformed["profile"][field] = value
        run(binary, [malformed], error=error)
    malformed = copy.deepcopy(CURRENT)
    malformed["profile"] = None
    run(binary, [malformed], error="profile: object expected")
    for schema in (0, 13, 999):
        malformed = copy.deepcopy(CURRENT)
        malformed["schema"] = schema
        run(binary, [malformed], error="unsupported AIR schema")
    malformed = copy.deepcopy(CURRENT)
    malformed["profile"]["binary_correspondence"] = "verified"
    run(binary, [malformed], error="unsupported profile field")
    malformed = copy.deepcopy(CURRENT)
    del malformed["profile"]
    run(binary, [malformed], error="requires 'profile'")
    malformed = copy.deepcopy(CURRENT)
    malformed["schema"] = 11
    run(binary, [malformed], error="requires AIR schema 12")
    malformed = copy.deepcopy(LEGACY)
    malformed["target_endian"] = "big"
    run(binary, [malformed], error="little-endian")
    run(binary, [CURRENT], ["--profile", "legacy-abi64-le"], error="selected profile")
    run(binary, [CURRENT], ["--profile", "unqualified"], error="invalid --profile")
    run(binary, [CURRENT], ["--profile"], error="missing value")
    mixed_current = copy.deepcopy(CURRENT)
    mixed_current["name"] = "secondProfileFixture"
    # A schema-11 and a schema-12 export differ before their profiles are compared: only the
    # newer one names its modules.
    run(binary, [LEGACY, mixed_current], error="cannot be combined with AIR that names modules")
    run(binary, [LEGACY, mixed_current], LEGACY_PROFILE, error="cannot be combined with AIR that names modules")
    for field, value in [("cpu", "haswell"), ("build_mode", "Debug"),
                         ("backend", "stage2_x86_64"), ("error_tracing", True),
                         ("features", ["sse2", "sse"])]:
        changed = copy.deepcopy(CURRENT)
        changed["name"] = "secondProfileFixture"
        changed["profile"][field] = value
        run(binary, [CURRENT, changed], error="mixed AIR profiles")
    changed = copy.deepcopy(LEGACY)
    changed["schema"] = 10
    changed["name"] = "secondProfileFixture"
    run(binary, [LEGACY, changed], error="mixed AIR profiles")
    print("profile CLI positive/negative checks passed")


if __name__ == "__main__":
    main()
