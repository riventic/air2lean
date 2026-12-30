#!/usr/bin/env python3
"""CLI regressions for the identity of an assembly definition (`Air2Lean/AsmIdentity.lean`).

`air/<source>/<version>` are fresh exports (exports.json). The two functions of `pack.zig` and of
`divide.zig` differ only in the names of their asm operands: each must call its own definition. The two
blocks of `collide.zig` differ, but their names (a 32-bit hash) are equal: the translator writes
nothing and says `ASM_NAME_COLLISION`. Zig 0.14.1 exports no inline asm. Never builds or invokes
compilers.
"""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERSIONS = ("0.17.1", "0.16.0", "0.15.2")
PROFILE = ["--profile", "abi64-le-v1"]


def translate(binary, source, version):
    """Translate the exports: (result, the output file's text)."""
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-identity-") as d:
        out = Path(d) / "Gen.lean"
        out.write_text("sentinel\n")
        result = subprocess.run(
            [str(binary), str(HERE / "air" / source / version), "-o", str(out), "--namespace",
             source.capitalize(), "--prefix", f"{source}.", *PROFILE],
            text=True, capture_output=True, check=False, timeout=120)
        return result, out.read_text()


def called(text, function):
    """The block definitions that the body of FUNCTION calls."""
    body = re.search(rf"^def {function} .*?^attribute", text, re.M | re.S)
    assert body, function
    return {name.removesuffix("_fault") for name in re.findall(r"airIsa_\d+(?:_fault)?", body[0])}


def main(binary):
    checks = 0
    for source, functions in (("pack", ("rgb565", "bgr565")), ("divide", ("quotient", "quotientSelf"))):
        retained = (HERE / source.capitalize() / "Gen.lean").read_text()
        for version in VERSIONS:
            result, text = translate(binary, source, version)
            assert result.returncode == 0, (source, version, result.stderr)
            names = [called(text, function) for function in functions]
            assert all(len(n) == 1 for n in names) and names[0] != names[1], (source, version, names)
            assert set(re.findall(r"^def (airIsa_\d+)_block", text, re.M)) == names[0] | names[1], (source, version)
            assert text.splitlines()[1:] == retained.splitlines()[1:], (source, version, "Gen.lean is stale")
            checks += 1
    for version in VERSIONS:
        result, text = translate(binary, "collide", version)
        assert result.returncode == 1 and text == "sentinel\n", (version, result.stderr)
        for marker in ("ASM_NAME_COLLISION", "airIsa_1547370170", "#161", "#1783"):
            assert marker in result.stderr, (version, marker, result.stderr)
        report = subprocess.run([str(binary), "--diagnostics-json", str(HERE / "air/collide" / version), *PROFILE],
                                text=True, capture_output=True, check=False, timeout=120)
        assert report.returncode == 1, (version, report.stderr)
        codes = [d["code"] for d in json.loads(report.stdout)["diagnostics"]]
        assert codes == ["ASM_NAME_COLLISION"], (version, codes)
        checks += 1
    print(f"PASS asm-identity CLI: {checks} checks")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean"))
