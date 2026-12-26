#!/usr/bin/env python3
"""CLI regressions for the aarch64 CRC32 instructions (A02, the aarch64 half of premise ASM-07).

`air/<os>/<version>` are fresh exports of `crc32.zig` (exports.json). The 0.17.1 aarch64-linux
translation is the retained `Crc32/Gen.lean`; aarch64-macos translates to the same text apart from the
profile header. std's own code differs between the versions, the eight asm blocks do not. A build
profile whose CPU lacks `crc`, and an instruction outside the modelled forms, are rejected and named.
Never builds or invokes compilers.
"""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RETAINED = HERE / "Crc32" / "Gen.lean"
VERSIONS = ("0.17.1", "0.16.0", "0.15.2")
OFF = "is not on the reviewed asm allowlist"


def load(system, version):
    return {p.name: json.loads(p.read_text()) for p in sorted((HERE / "air" / system / version).glob("*.json"))}


def translate(binary, docs):
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-crc32-") as d:
        air, out = Path(d) / "air", Path(d) / "Gen.lean"
        air.mkdir()
        for name, document in docs.items():
            (air / name).write_text(json.dumps(document))
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "Crc32", "--prefix", "crc32.",
                                 "--profile", "abi64-le-v1"], text=True, capture_output=True, check=False, timeout=120)
        return result, out.read_text()


def blocks(text):
    """The instruction of each generated block."""
    return sorted(re.findall(r"op := (\.crc32 \w+ \.w\d+)", text))


def nodes(value):
    """Every asm instruction of a document, at any depth."""
    if isinstance(value, dict):
        if value.get("tag") == "assembly":
            yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


def reject(binary, mutate, *markers):
    docs = load("linux", "0.17.1")
    mutate(docs)
    result, text = translate(binary, docs)
    assert result.returncode == 1 and text == "sentinel\n", (markers, result.stderr)
    for marker in markers:
        assert marker in result.stderr, (marker, result.stderr)
    return 1


def replace(old, new):
    def mutate(docs):
        found = [i for i in nodes(docs) if old in i["source"]]
        assert found, old
        for i in found:
            i["source"] = i["source"].replace(old, new)
    return mutate


def without_crc(docs):
    for document in docs.values():
        document["profile"]["features"].remove("crc")


def main(binary):
    checks = 0
    retained = RETAINED.read_text()
    family = sorted(f".crc32 {c} .w{w}" for c in ("true", "false") for w in (8, 16, 32, 64))
    for version in VERSIONS:
        texts = {}
        for system in ("linux", "macos"):
            result, texts[system] = translate(binary, load(system, version))
            assert result.returncode == 0, (system, version, result.stderr)
            assert blocks(texts[system]) == family, (system, version)
            checks += 1
        assert texts["linux"].splitlines()[1:] == texts["macos"].splitlines()[1:], version
        if version == "0.17.1":
            assert texts["linux"] == retained, "Crc32/Gen.lean is not the fresh 0.17.1 aarch64-linux translation"
    assert retained.count(".check = none := by decide") == 8 and "opaque" not in retained, retained
    checks += 1

    checks += reject(binary, without_crc, "crc32", "on a CPU that lacks its features")
    checks += reject(binary, replace("crc32cx %[out:w], %[state:w], %[data:x]", "crc32cx %[out:w], %[state:w], %[data:w]"),
                     OFF, "crc32cx")
    checks += reject(binary, replace("crc32b %[out:w]", "crc32b %[out:x]"), OFF, "crc32b")
    checks += reject(binary, replace("crc32h %[out:w], %[state:w], %[data:w]", "crc32h %[out:w], %[state:w], #1"),
                     OFF, "crc32h")
    print(f"PASS asm-crc32 CLI: {checks} checks")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean"))
