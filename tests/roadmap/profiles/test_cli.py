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


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    run(binary, [CURRENT])
    # A schema-11 export records no profile: its ABI is an assumption the caller admits by name.
    run(binary, [LEGACY], error="has no target profile")
    run(binary, [LEGACY], LEGACY_PROFILE)
    versioned = copy.deepcopy(CURRENT)
    versioned["profile"]["target_triple"] = "x86_64-linux.4.19...6.1-gnu.2.28"
    run(binary, [versioned])
    # Without SSE, f64 arithmetic runs on the x87 and rounds twice (T04).
    x87 = copy.deepcopy(versioned)
    x87["profile"]["features"] = [f for f in x87["profile"]["features"] if f != "sse2"]
    run(binary, [x87], error="needs the CPU feature sse2")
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
        # A feature without evidence in the version's feature-sweep record (`Target.sweptFeatures`,
        # T04): one whose lowering no record checks, and one the record does not name.
        for feature in ("lse128", "rcpc3", "not_a_feature"):
            wide = copy.deepcopy(base)
            wide["profile"]["features"] = sorted(fs + [feature])
            run(binary, [wide], error=f"the CPU feature {feature} is outside")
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
