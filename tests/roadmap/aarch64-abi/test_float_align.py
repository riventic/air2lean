#!/usr/bin/env python3
"""The aarch64 float alignment caps (`Target.floatAlign8`, `Dialect.floatAlignCap`) over real AIR exports.

Zig 0.17.1 aligns `f80` to 8 bytes on both aarch64 profiles and `f128` on aarch64-macos-none (where
it is not `c_longdouble`); before 0.17 both align to 16 (the native `float` rows of
`expected/<zig>/<triple>-ReleaseSafe.txt`). For each patched compiler given (`--zig-air`), this
exports `float_align.zig` (`f80`/`f128` alone in memory, as an `auto` struct field and as an array
item) for both aarch64 profiles and the x86_64-linux control at `-mcpu=baseline`, and checks:

- the exporter's layouts are the table `CAPPED` (which `--self-test` checks against the native
  rows of every expected file);
- the translator accepts each export, and the translation binds the capped encoding
  (`Zig.floatEncOf .little .f80 (some 8)`) exactly where the table has a cap, and no cap elsewhere;
- fail closed: the same export with the float's alignment changed to the other value (16 where
  the model caps it at 8, 8 where it does not) is rejected by the layout check and leaves the
  output untouched.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = HERE / "float_align.zig"
TARGETS = ("aarch64-linux-gnu", "aarch64-macos-none", "x86_64-linux-gnu")
VERSIONS = ("0.17.1", "0.16.0", "0.15.2", "0.14.1")
# (target, version) -> the float widths aligned to 8 (16 bytes in size).
CAPPED = {("aarch64-linux-gnu", "0.17.1"): {80}, ("aarch64-macos-none", "0.17.1"): {80, 128}}
# `checkMemTy`'s layout mismatch, of a type in memory or of a field of one (Check.lean).
LAYOUT = re.compile(r"the memory model gives type \d+(?:, a field of .+?)?,? size 16 and alignment (8|16), "
                    r"the compiler 16 and (?!\1)(8|16)\b")


def capped(target, version):
    return CAPPED.get((target, version), set())


def run(*argv, **kw):
    return subprocess.run([str(a) for a in argv], capture_output=True, text=True, check=False, **kw)


def export(zig, target, air):
    result = run(zig, "build-obj", "-fno-emit-bin", "-OReleaseSafe", "-fno-error-tracing",
                 "-target", target, "-mcpu=baseline", SOURCE, cwd=air.parent,
                 env={"ZIG_AIR_JSON_DIR": str(air), "ZIG_AIR_JSON_FILTER": "float_align.",
                      "PATH": "/usr/bin:/bin", "HOME": str(air.parent)}, timeout=600)
    assert result.returncode == 0, (target, result.stderr)
    docs = {p: json.loads(p.read_text()) for p in sorted(air.glob("*.json"))}
    assert docs, target
    return docs


def float_layouts(docs):
    """bits -> {(size, align)} over every float type of the exports."""
    seen = {}
    for doc in docs.values():
        for ty in doc["types"]:
            if ty.get("k") == "float":
                seen.setdefault(ty["bits"], set()).add((ty["abi_size"], ty["abi_align"]))
    return seen


def flipped(doc, bits):
    """`doc` with the alignment of `f<bits>` turned to the other of 8 and 16 (and the pointers to it)."""
    doc = json.loads(json.dumps(doc))
    ids = [i for i, ty in enumerate(doc["types"]) if ty.get("k") == "float" and ty["bits"] == bits]
    for i in ids:
        ty = doc["types"][i]
        ty["abi_align"] = 16 if ty["abi_align"] == 8 else 8
    for ty in doc["types"]:
        if ty.get("k") == "ptr" and ty.get("child") in ids and ty.get("ptr_align") in (8, 16):
            ty["ptr_align"] = doc["types"][ty["child"]]["abi_align"]
    return doc


def check(binary, zig, tmp):
    checks = 0
    for target in TARGETS:
        air = tmp / f"air-{target}"
        air.mkdir()
        docs = export(zig, target, air)
        version = next(iter(docs.values()))["zig_version"]
        where = (version, target)
        caps = capped(target, version)
        layouts = float_layouts(docs)
        for bits in (80, 128):
            assert layouts.get(bits) == {(16, 8 if bits in caps else 16)}, (where, bits, layouts)
        result = run(binary, "--diagnostics-json", air, timeout=600)
        try:
            report = json.loads(result.stdout)
        except json.JSONDecodeError:
            raise AssertionError((where, "no diagnostics report", result.stderr[-500:])) from None
        assert result.returncode == 0 and report["status"] == "checked", (where, report["diagnostics"][:3])
        out = tmp / f"Gen-{target}.lean"
        result = run(binary, air, "-o", out, "--namespace", "FloatAlign", timeout=600)
        assert result.returncode == 0, (where, result.stderr[-500:])
        gen = out.read_text()
        for bits in (80, 128):
            enc = f"Zig.floatEncOf .little .f{bits} (some 8)"
            assert (enc in gen) == (bits in caps), (where, enc)
        if target.startswith("x86_64"):
            assert "(some 8)" not in gen, where
        # Fail closed: the other alignment is rejected by the layout check, and the output stays.
        for bits in (80, 128):
            if target.startswith("x86_64") and bits == 80:
                continue  # x87 `f80`: its layout is the reference's, not this table's
            bad = tmp / f"air-{target}-flip{bits}"
            bad.mkdir()
            for path, doc in docs.items():
                (bad / path.name).write_text(json.dumps(flipped(doc, bits)))
            out.write_text("KEEP\n")
            result = run(binary, bad, "-o", out, "--namespace", "FloatAlign", timeout=600)
            assert result.returncode == 1 and LAYOUT.search(result.stderr), (where, bits, result.stderr[-500:])
            assert out.read_text() == "KEEP\n", (where, bits)
        print(f"{version} {target}: {len(docs)} functions, capped {sorted(caps) or 'none'}")
        checks += 1
    return checks


class SelfTest(unittest.TestCase):
    def test_table_is_the_native_rows(self):
        """`CAPPED` is what every recorded aarch64 expected file prints (`float f80`/`float f128`)."""
        for target in TARGETS[:2]:
            for version in VERSIONS:
                text = (HERE / "expected" / version / f"{target}-ReleaseSafe.txt").read_text()
                for bits in (80, 128):
                    row = re.search(rf"^float f{bits} (\d+) (\d+) ", text, re.M)
                    self.assertIsNotNone(row, (target, version, bits))
                    want = (16, 8 if bits in capped(target, version) else 16)
                    self.assertEqual((int(row.group(1)), int(row.group(2))), want, (target, version, bits))

    def test_layout_message(self):
        """Both of `checkMemTy`'s messages match, and only with two different alignments."""
        top = "f: near line 3: the memory model gives type 7 size 16 and alignment 8, the compiler 16 and 16"
        field = "the memory model gives type 7, a field of struct 'S', size 16 and alignment 16, the compiler 16 and 8"
        self.assertTrue(LAYOUT.search(top) and LAYOUT.search(field))
        self.assertIsNone(LAYOUT.search(top.replace("and 16", "and 8")))

    def test_flipped(self):
        doc = {"types": [{"k": "float", "bits": 80, "abi_size": 16, "abi_align": 8},
                         {"k": "ptr", "child": 0, "ptr_align": 8}]}
        out = flipped(doc, 80)
        self.assertEqual((out["types"][0]["abi_align"], out["types"][1]["ptr_align"]), (16, 16))
        self.assertEqual(doc["types"][0]["abi_align"], 8)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("--zig-air", type=Path, action="append", default=[])
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        unittest.main(argv=[sys.argv[0]])
        return
    if not args.binary or not args.zig_air:
        parser.error("provide a root-built translator and --zig-air, or --self-test")
    checks = 0
    for zig in args.zig_air:
        with tempfile.TemporaryDirectory(prefix="air2lean-float-align-") as tmp:
            checks += check(args.binary.resolve(strict=True), zig.resolve(strict=True), Path(tmp))
    print(f"float-align: {checks} checks passed")


if __name__ == "__main__":
    main()
