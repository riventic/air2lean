#!/usr/bin/env python3
"""Registry rows at a target with 32-bit pointers through the CLI (docs/external-models.md §Pointer
width), and host imports without a contract. Needs the committed AIR; runs no Lean.
Usage: test_cli.py <air2lean>."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "models"))
from fill_registry import fill  # noqa: E402

BINDINGS = json.loads((HERE / "bindings.json").read_text())

VERSIONS = ("0.17.1", "0.16.0", "0.15.2", "0.14.1")


def air2lean(exe, air, *flags):
    return subprocess.run([exe, str(HERE / "air" / air), *map(str, flags)], capture_output=True,
                          text=True, timeout=120, check=False)


def template(exe, tmp, air):
    out = Path(tmp) / "template.json"
    done = air2lean(exe, air, "-o", out, "--namespace", "T", "--model-registry-template")
    assert done.returncode == 0, done.stderr
    return json.loads(out.read_text())


def translate(exe, tmp, air, registry):
    path = Path(tmp) / "registry.json"
    path.write_text(json.dumps(registry))
    out = Path(tmp) / "Out.lean"
    done = air2lean(exe, air, "-o", out, "--namespace", "T", "--model-registry", path)
    return done, out.read_text() if done.returncode == 0 else ""


def row(registry, symbol):
    return next(m for m in registry["models"] if m["symbol"] == symbol)


def width_cases(exe, tmp, version):
    """Each target takes a family at its own width; a row of the other width is rejected."""
    rows = {}
    for target, width in (("wasm32", "w32"), ("x86_64", "w64")):
        air = f"{version}/{target}"
        empty = template(exe, tmp, air)
        # The template asks for a family where only a family is accepted.
        fields = {m.get("pointer_width") for m in empty["models"]}
        assert fields == ({"target"} if width == "w32" else {None}), (air, fields)
        rows[target] = fill(BINDINGS, empty)
        done, text = translate(exe, tmp, air, rows[target])
        assert done.returncode == 0, (air, done.stderr)
        for name in ("fillBytes", "fillBytesContract", "fillBytesEvidence", "fillSlice"):
            assert f"(_root_.FillModel.{name} Zig.PtrWidth.{width})" in text, (air, name)
        other = "w64" if width == "w32" else "w32"
        assert f"PtrWidth.{other}" not in text, air
    wasm = f"{version}/wasm32"

    def rejects(change, *needles, air=wasm, base="wasm32"):
        registry = copy.deepcopy(rows[base])
        change(registry)
        done, _ = translate(exe, tmp, air, registry)
        assert done.returncode == 1, (needles, done.returncode)
        for needle in needles:
            assert needle in done.stderr, (needle, done.stderr)

    # The row of one target does not serve the other.
    rejects(lambda r: None, "the row is for 64-bit pointers, the program has 32-bit pointers",
            base="x86_64")
    rejects(lambda r: None, "the row is for 32-bit pointers, the program has 64-bit pointers",
            air=f"{version}/x86_64")
    # Declarations of the 64-bit model (no field, or 64) do not serve a 32-bit target.
    for symbol in ("extern:fill_bytes", "filler.fill"):
        needles = (f"model '{symbol}'", "64-bit pointers", "Zig.PtrWidth")
        rejects(lambda r, s=symbol: row(r, s).pop("pointer_width"), *needles)
        rejects(lambda r, s=symbol: row(r, s).update(pointer_width=64), *needles)
        for value in (32, 16, "64", True, None):
            rejects(lambda r, s=symbol, v=value: row(r, s).update(pointer_width=v), "pointer_width")

    # A model that relies on a built-in model of 64-bit targets.
    rejects(lambda r: row(r, "filler.fill").update(dependencies=["Thread.join"]),
            "semantic dependency 'Thread.join' is outside the 32-bit pointer model")

    # The 64-bit `usize` as the length, and as the result.
    wide = row(rows["x86_64"], "extern:fill_bytes")["signature"]

    def wide_length(registry):
        row(registry, "extern:fill_bytes")["signature"]["params"][1] = wide["params"][1]

    def wide_result(registry):
        row(registry, "extern:fill_bytes")["signature"]["return"] = wide["return"]
    rejects(wide_length, "parameter 1 is", "of size 4 in the program", "of size 8 in the row")
    rejects(wide_result, "the result is", "of size 4 in the program", "of size 8 in the row")


def host_import_cases(exe, tmp, version):
    """A host import of a wasm32 module without a contract: no premise covers it."""
    air = f"{version}/host-import"
    done = air2lean(exe, air, "-o", Path(tmp) / "Out.lean", "--namespace", "T")
    assert done.returncode == 1 and "CALLEE_EXTERN_UNBOUND" in done.stderr, (air, done.stderr)
    assert "host_log" in done.stderr, done.stderr
    report = subprocess.run([exe, "--diagnostics-json", str(HERE / "air" / air)], capture_output=True,
                            text=True, timeout=120, check=False)
    found = json.loads(report.stdout)["diagnostics"]
    # The function's own finding, and the program's with the same cause.
    assert report.returncode == 1 and all("host_log" in d["message"] for d in found), (air, found)
    assert "CALLEE_EXTERN_UNBOUND" in {d["code"] for d in found}, (air, found)


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        for version in VERSIONS:
            width_cases(exe, tmp, version)
            host_import_cases(exe, tmp, version)
    print(f"registry-width cli: {len(VERSIONS)} versions, both widths, host imports rejected")


if __name__ == "__main__":
    main(sys.argv[1])
