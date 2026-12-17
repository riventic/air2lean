#!/usr/bin/env python3
"""The aarch64 16-byte atomic rejections (`OUTLINE_ATOMIC`, `SEQ_CST_LOWERING`) over real AIR exports.

With `outline_atomics` and without `lse`, LLVM lowers a 16-byte `cmpxchg` (strong or weak) to a
call of compiler_rt's `__aarch64_cas16_*`, whose fallback returns an exclusive pair read without a
store-exclusive when the comparison fails: Arm does not make that read single-copy atomic, so the
model's `cmpxchg` (premise ORD-01) does not hold
(docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md, docs/aarch64-abi.md §Lowering of
atomics). The translator rejects exactly that family (`CheckCtx.checkOutlineAtomic`).

With `lse2`, LLVM lowers a `seq_cst` 16-byte load to `ldp; dmb ish`, which is not an RCsc
Load-Acquire: an earlier `seq_cst` store (`stlr`) can be reordered after it, and the model's SC
floors exclude that (docs/architecture-audit/2026-12-14-sc-load-128-lse2.md). The translator
rejects exactly that load (`CheckCtx.checkSeqCstLowering`); `.acquire` and `.monotonic` stay.

`outline_cas16.zig` holds every `cmpxchg` (both kinds, every ordering pair) on each cell with a
16-byte atomic representation (`u128`, `i128`, `enum(u128)`, a packed struct backed by `u128`),
the 16-byte loads (`.monotonic`, `.acquire`, `.seq_cst`), stores and RMWs, and the same ops on
8-byte cells. For each patched compiler given (`--zig-air`, Zig 0.17.1, 0.16.0, 0.15.2, 0.14.1)
and each CPU of `CPUS`, this exports its AIR and checks the translator's report: the wide
`cmpxchg`s are rejected with `OUTLINE_ATOMIC` on a CPU whose features have `outline_atomics` and
not `lse` (`lse2` does not lift it), the wide `seq_cst` loads with `SEQ_CST_LOWERING` on a CPU
whose features have `lse2`, nothing else is, and a rejected translation leaves the output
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
# (target, -mcpu, the wide `cmpxchg`s are rejected, the wide `seq_cst` loads are rejected): the
# baseline and LSE CPUs of the T04 probe, the outline-atomics CPU, both with `lse` (inline `casp`)
# and with `lse2` only, a Linux CPU with `lse` and `lse2` (`neoverse_v1`), and aarch64-macos's
# baseline (`apple_m1`: `lse`, `lse2`), also with `outline_atomics`.
CPUS = [
    ("aarch64-linux-gnu", "baseline", False, False),
    ("aarch64-linux-gnu", "generic+outline_atomics", True, False),
    ("aarch64-linux-gnu", "generic+outline_atomics+lse", False, False),
    ("aarch64-linux-gnu", "generic+outline_atomics+lse2", True, True),
    ("aarch64-linux-gnu", "generic+lse+rcpc", False, False),
    ("aarch64-linux-gnu", "neoverse_v1", False, True),
    ("aarch64-macos-none", "baseline", False, True),
    ("aarch64-macos-none", "apple_m1+outline_atomics", False, True),
]
WIDE = ("u128", "i128", "outline_cas16.E128", "outline_cas16.P128")
# `outline_cas16.<Kind>(<type>[,<arg>…])`: a `Cmpxchg`'s second argument is its `weak` flag, a
# `Load`'s its ordering.
NAME = re.compile(r"^outline_cas16\.(Cmpxchg|Rmw|Load|Store)\(([^,)]+)(?:,([^,)]+))?")
# Ops per kind: `cmpxchg` on 6 cells x 2 kinds x 9 ordering pairs, load on 6 cells x 3 orderings,
# store on 6 cells, RMW: 9 ops on u128, i128, u64 and `.Xchg` on the enum and the packed struct.
COUNTS = {"Cmpxchg": 108, "Load": 18, "Store": 6, "Rmw": 29}
STRONG = "outline_cas16.Cmpxchg(u128,false,.seq_cst,.seq_cst).f"
SC_LOAD = "outline_cas16.Load(u128,.seq_cst).f"
# What each rejection's diagnostic and translation error name.
AUDIT = {"OUTLINE_ATOMIC": "outline-cas16-torn-read", "SEQ_CST_LOWERING": "sc-load-128-lse2"}


def affected(features):
    """The CPU calls `__aarch64_cas16_*` for a 16-byte `cmpxchg` (or cannot be classified)."""
    return not features or ("outline_atomics" in features and "lse" not in features)


def ldp_sc_load(features):
    """The CPU lowers a 16-byte `seq_cst` load to `ldp; dmb ish` (or cannot be classified)."""
    return not features or "lse2" in features


def expected(function, features):
    """`None` if the function is accepted, else its rejection's (code, `@` builtin)."""
    m = NAME.match(function)
    assert m, function
    kind, ty, arg = m.groups()
    if ty not in WIDE:
        return None
    if kind == "Cmpxchg" and affected(features):
        return ("OUTLINE_ATOMIC", "@cmpxchgWeak" if arg == "true" else "@cmpxchgStrong")
    if kind == "Load" and arg == ".seq_cst" and ldp_sc_load(features):
        return ("SEQ_CST_LOWERING", "@atomicLoad(.seq_cst)")
    return None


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
    unclassified = {}
    for target, cpu, cas16, sc_load in CPUS:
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
        rejected = {n: r for n, r in want.items() if r is not None}
        codes = [code for code, _ in rejected.values()]
        # The CPU's features classify it as `CPUS` says (`lse2` alone keeps the helper call).
        assert codes.count("OUTLINE_ATOMIC") == (72 if cas16 else 0), (where, features)
        assert codes.count("SEQ_CST_LOWERING") == (4 if sc_load else 0), (where, features)
        result = run(binary, "--diagnostics-json", air, timeout=600)
        assert result.stderr == "", (where, result.stderr)
        report = json.loads(result.stdout)
        diags = report["diagnostics"]
        if not rejected:
            assert result.returncode == 0 and report["status"] == "checked", (where, diags[:3])
        else:
            assert result.returncode == 1 and report["status"] == "rejected", where
            # Exactly one diagnostic per rejected function, with its code, and no other.
            assert sorted((d["function"], d["code"]) for d in diags) == \
                sorted((n, code) for n, (code, _) in rejected.items()), (where, diags[:3])
            for d in diags:
                assert (d["phase"], d["category"]) == ("check", "unsupported_semantics"), d
                assert d["anchor"]["id_space"] == "canonical", d
                msg = d["message"]
                assert rejected[d["function"]][1] in msg and "16-byte" in msg, d
                assert AUDIT[d["code"]] in msg, d
                if d["code"] == "OUTLINE_ATOMIC":
                    assert "outline_atomics" in msg, d
                else:
                    assert "lse2" in msg, d
        # Translation: a rejected program fails closed and leaves the output untouched.
        out = tmp / "Gen.lean"
        out.write_text("KEEP\n")
        result = run(binary, air, "-o", out, "--namespace", "OutlineCas16", timeout=600)
        if rejected:
            assert result.returncode == 1 and any(AUDIT[c] in result.stderr for c in set(codes)), \
                (where, result.stderr[-500:])
            assert out.read_text() == "KEEP\n", where
        else:
            assert result.returncode == 0 and out.read_text() != "KEEP\n", (where, result.stderr[-500:])
        print(f"{version} {target} -mcpu={cpu}: {len(names)} functions, {len(rejected)} rejected")
        checks += 1
        if not unclassified:
            unclassified = {code: next(d for d in docs if d["name"] == n)
                            for code, n in (("OUTLINE_ATOMIC", STRONG), ("SEQ_CST_LOWERING", SC_LOAD))}
    # A profile without CPU features cannot be classified: a profile error, and the wide
    # `cmpxchg` and `seq_cst` load fail closed as well (`Dialect.cas16ViaHelper`,
    # `Dialect.scLoad16ViaLdp`).
    for code, doc in unclassified.items():
        doc = dict(doc, profile={k: v for k, v in doc["profile"].items() if k != "features"})
        bare = tmp / f"air-no-features-{code}"
        bare.mkdir()
        (bare / "f.json").write_text(json.dumps(doc))
        report = json.loads(run(binary, "--diagnostics-json", bare, timeout=600).stdout)
        codes = sorted(d["code"] for d in report["diagnostics"])
        assert codes == sorted([code, "PROFILE_FAILURE"]), codes
    return checks + 1


class SelfTest(unittest.TestCase):
    LINUX_OUTLINE = ["fp_armv8", "neon", "outline_atomics"]
    LSE2 = ["fp_armv8", "lse", "lse2", "neon"]

    def test_family(self):
        weak = "outline_cas16.Cmpxchg(outline_cas16.P128,true,.monotonic,.monotonic).f"
        self.assertEqual(expected(STRONG, self.LINUX_OUTLINE), ("OUTLINE_ATOMIC", "@cmpxchgStrong"))
        self.assertEqual(expected(weak, self.LINUX_OUTLINE), ("OUTLINE_ATOMIC", "@cmpxchgWeak"))
        for name in ("outline_cas16.Cmpxchg(u64,false,.seq_cst,.seq_cst).f",
                     "outline_cas16.Rmw(u128,.Add,.seq_cst).f", "outline_cas16.Load(i128,.seq_cst).f",
                     "outline_cas16.Store(outline_cas16.E128).f"):
            self.assertIsNone(expected(name, self.LINUX_OUTLINE), name)

    def test_sc_load(self):
        self.assertEqual(expected(SC_LOAD, self.LSE2), ("SEQ_CST_LOWERING", "@atomicLoad(.seq_cst)"))
        self.assertEqual(expected("outline_cas16.Load(outline_cas16.P128,.seq_cst).f", []),
                         ("SEQ_CST_LOWERING", "@atomicLoad(.seq_cst)"))
        for name in ("outline_cas16.Load(u128,.acquire).f", "outline_cas16.Load(u128,.monotonic).f",
                     "outline_cas16.Load(u64,.seq_cst).f", "outline_cas16.Store(u128).f",
                     "outline_cas16.Rmw(u128,.Xchg,.seq_cst).f", STRONG):
            self.assertIsNone(expected(name, self.LSE2), name)
        self.assertIsNone(expected(SC_LOAD, self.LINUX_OUTLINE))

    def test_features(self):
        self.assertTrue(affected(self.LINUX_OUTLINE))
        self.assertTrue(affected(self.LINUX_OUTLINE + ["lse2"]))
        self.assertTrue(affected([]))
        self.assertFalse(affected(self.LINUX_OUTLINE + ["lse"]))
        self.assertFalse(affected(["fp_armv8", "neon"]))
        self.assertFalse(affected(self.LSE2))
        self.assertTrue(ldp_sc_load(self.LSE2))
        self.assertTrue(ldp_sc_load([]))
        self.assertFalse(ldp_sc_load(self.LINUX_OUTLINE + ["lse"]))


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
