#!/usr/bin/env python3
"""The outline-atomics `cmpxchg` rejection (`OUTLINE_ATOMIC`) over real AIR exports.

With `outline_atomics` and without `lse`, LLVM lowers a 16-byte `cmpxchg` (strong or weak) to a
call of compiler_rt's `__aarch64_cas16_*`, whose fallback returns an exclusive pair read without a
store-exclusive when the comparison fails: Arm does not make that read single-copy atomic, so the
model's `cmpxchg` (premise ORD-01) does not hold
(docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md, docs/aarch64-abi.md §Lowering of
atomics). The translator rejects exactly that family (`CheckCtx.checkOutlineAtomic`).

`outline_cas16.zig` holds every `cmpxchg` (both kinds, every ordering pair) on each cell with a
16-byte atomic representation (`u128`, `i128`, `enum(u128)`, a packed struct backed by `u128`),
the 16-byte loads, stores and RMWs, and the same ops on 8-byte cells. For each patched compiler
given (`--zig-air`, Zig 0.17.1, 0.16.0, 0.15.2, 0.14.1) and each CPU of `CPUS`, this exports its
AIR and checks the translator's report: the wide `cmpxchg`s, and nothing else, are rejected with
`OUTLINE_ATOMIC` on a CPU whose features have `outline_atomics` and not `lse` (`lse2` does not
lift it); everything is accepted otherwise, and a rejected translation leaves the output
untouched. `--self-test` checks the classifier without a compiler or translator.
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
SOURCE = HERE / "outline_cas16.zig"
# (target, -mcpu, the wide `cmpxchg`s are rejected): the baseline and LSE CPUs of the T04 probe,
# the outline-atomics CPU, both with `lse` (inline `casp`) and with `lse2` only, and
# aarch64-macos's baseline (`apple_m1`: `lse`), also with `outline_atomics`.
CPUS = [
    ("aarch64-linux-gnu", "baseline", False),
    ("aarch64-linux-gnu", "generic+outline_atomics", True),
    ("aarch64-linux-gnu", "generic+outline_atomics+lse", False),
    ("aarch64-linux-gnu", "generic+outline_atomics+lse2", True),
    ("aarch64-linux-gnu", "generic+lse+rcpc", False),
    ("aarch64-macos-none", "baseline", False),
    ("aarch64-macos-none", "apple_m1+outline_atomics", False),
]
WIDE = ("u128", "i128", "outline_cas16.E128", "outline_cas16.P128")
NAME = re.compile(r"^outline_cas16\.(Cmpxchg|Rmw|Load|Store)\(([^,)]+)[,)]")
# Ops per kind: `cmpxchg` on 6 cells x 2 kinds x 9 ordering pairs, load and store on 6 cells,
# RMW: 9 ops on u128, i128, u64 and `.Xchg` on the enum and the packed struct.
COUNTS = {"Cmpxchg": 108, "Load": 6, "Store": 6, "Rmw": 29}


def affected(features):
    """The CPU calls `__aarch64_cas16_*` for a 16-byte `cmpxchg` (or cannot be classified)."""
    return not features or ("outline_atomics" in features and "lse" not in features)


def expected(function, features):
    """`None` if the function is accepted, else the `@` builtin its rejection names."""
    m = NAME.match(function)
    assert m, function
    kind, ty = m.groups()
    if kind != "Cmpxchg" or ty not in WIDE or not affected(features):
        return None
    weak = function.split(",")[1]
    return "@cmpxchgWeak" if weak == "true" else "@cmpxchgStrong"


def run(*argv, **kw):
    return subprocess.run([str(a) for a in argv], capture_output=True, text=True, check=False, **kw)


def export(zig, target, cpu, air):
    result = run(zig, "build-obj", "-fno-emit-bin", "-OReleaseSafe", "-fno-error-tracing",
                 "-target", target, f"-mcpu={cpu}", SOURCE, cwd=air.parent,
                 env={"ZIG_AIR_JSON_DIR": str(air), "ZIG_AIR_JSON_FILTER": "outline_cas16.",
                      "PATH": "/usr/bin:/bin", "HOME": str(air.parent)}, timeout=600)
    assert result.returncode == 0, (target, cpu, result.stderr)
    docs = [json.loads(p.read_text()) for p in sorted(air.glob("*.json"))]
    assert docs, (target, cpu)
    return docs


def check(binary, zig, tmp):
    checks = 0
    for target, cpu, rejects in CPUS:
        air = tmp / f"air-{target}-{cpu}"
        air.mkdir()
        docs = export(zig, target, cpu, air)
        features = docs[0]["profile"]["features"]
        version = docs[0]["zig_version"]
        where = (version, target, cpu)
        assert all(d["profile"]["features"] == features for d in docs), where
        names = [d["name"] for d in docs]
        kinds = [NAME.match(n).group(1) for n in names]
        assert {k: kinds.count(k) for k in COUNTS} == COUNTS, (where, len(names))
        want = {n: expected(n, features) for n in names}
        rejected = {n: b for n, b in want.items() if b is not None}
        # The CPU's features classify it as `CPUS` says (`lse2` alone keeps the helper call).
        assert len(rejected) == (72 if rejects else 0), (where, features)
        result = run(binary, "--diagnostics-json", air, timeout=600)
        assert result.stderr == "", (where, result.stderr)
        report = json.loads(result.stdout)
        diags = report["diagnostics"]
        if not rejected:
            assert result.returncode == 0 and report["status"] == "checked", (where, diags[:3])
        else:
            assert result.returncode == 1 and report["status"] == "rejected", where
            # Exactly one OUTLINE_ATOMIC per wide `cmpxchg`, and no other diagnostic.
            assert all(d["code"] == "OUTLINE_ATOMIC" for d in diags), (where, diags[:3])
            assert sorted(d["function"] for d in diags) == sorted(rejected), where
            for d in diags:
                assert (d["phase"], d["category"]) == ("check", "unsupported_semantics"), d
                assert d["anchor"]["id_space"] == "canonical", d
                msg = d["message"]
                assert rejected[d["function"]] in msg and "16-byte" in msg, d
                assert "outline_atomics" in msg and "outline-cas16-torn-read" in msg, d
        # Translation: a rejected program fails closed and leaves the output untouched.
        out = tmp / "Gen.lean"
        out.write_text("KEEP\n")
        result = run(binary, air, "-o", out, "--namespace", "OutlineCas16", timeout=600)
        if rejected:
            assert result.returncode == 1 and "outline-cas16-torn-read" in result.stderr, \
                (where, result.stderr[-500:])
            assert out.read_text() == "KEEP\n", where
        else:
            assert result.returncode == 0 and out.read_text() != "KEEP\n", (where, result.stderr[-500:])
        print(f"{version} {target} -mcpu={cpu}: {len(names)} functions, {len(rejected)} rejected")
        checks += 1
    # A profile without CPU features cannot be classified: a profile error, and the wide
    # `cmpxchg` fails closed as well (`d.features.isEmpty`).
    strong = "outline_cas16.Cmpxchg(u128,false,.seq_cst,.seq_cst).f"
    source = next(p for p in (tmp / "air-aarch64-linux-gnu-baseline").glob("*.json")
                  if json.loads(p.read_text())["name"] == strong)
    doc = json.loads(source.read_text())
    del doc["profile"]["features"]
    bare = tmp / "air-no-features"
    bare.mkdir()
    (bare / "f.json").write_text(json.dumps(doc))
    report = json.loads(run(binary, "--diagnostics-json", bare, timeout=600).stdout)
    codes = sorted(d["code"] for d in report["diagnostics"])
    assert codes == ["OUTLINE_ATOMIC", "PROFILE_FAILURE"], codes
    return checks + 1


class SelfTest(unittest.TestCase):
    LINUX_OUTLINE = ["fp_armv8", "neon", "outline_atomics"]

    def test_family(self):
        strong = "outline_cas16.Cmpxchg(u128,false,.seq_cst,.seq_cst).f"
        weak = "outline_cas16.Cmpxchg(outline_cas16.P128,true,.monotonic,.monotonic).f"
        self.assertEqual(expected(strong, self.LINUX_OUTLINE), "@cmpxchgStrong")
        self.assertEqual(expected(weak, self.LINUX_OUTLINE), "@cmpxchgWeak")
        for name in ("outline_cas16.Cmpxchg(u64,false,.seq_cst,.seq_cst).f",
                     "outline_cas16.Rmw(u128,.Add,.seq_cst).f", "outline_cas16.Load(i128).f",
                     "outline_cas16.Store(outline_cas16.E128).f"):
            self.assertIsNone(expected(name, self.LINUX_OUTLINE), name)

    def test_features(self):
        self.assertTrue(affected(self.LINUX_OUTLINE))
        self.assertTrue(affected(self.LINUX_OUTLINE + ["lse2"]))
        self.assertTrue(affected([]))
        self.assertFalse(affected(self.LINUX_OUTLINE + ["lse"]))
        self.assertFalse(affected(["fp_armv8", "neon"]))
        self.assertFalse(affected(["fp_armv8", "lse", "lse2", "neon"]))

    def test_source_names_parse(self):
        text = SOURCE.read_text()
        for kind in COUNTS:
            self.assertIn(f"fn {kind}(", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("--zig-air", type=Path, action="append", default=[],
                        help="a patched AIR-exporting compiler (repeat for each version)")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        unittest.main(argv=[sys.argv[0]])
        return
    if not args.binary or not args.zig_air:
        parser.error("provide a root-built translator and at least one --zig-air, or --self-test")
    binary = args.binary.resolve(strict=True)
    checks = 0
    for zig in args.zig_air:
        with tempfile.TemporaryDirectory(prefix="air2lean-outline-atomics-") as tmp:
            checks += check(binary, zig.resolve(strict=True), Path(tmp))
    print(f"outline atomic checks: {checks}")


if __name__ == "__main__":
    main()
