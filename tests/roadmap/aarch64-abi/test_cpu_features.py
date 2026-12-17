#!/usr/bin/env python3
"""CPU features outside a target's model are rejected (`CPU_FEATURE_UNMODELLED`).

`Target.unmodelledFeatures` (Air2Lean/Air/Dialect.lean, aarch64: `Target.aarch64Unmodelled`) must
be exactly the features with an `unchecked` row in `features/<version>.txt` (`feature_sweep.py`:
each feature switched at the probed CPUs, the resulting `lower` rows checked by `Lowering.lean`).
`--self-test` compares the two and checks that every record row is well formed. With a translator:
a profile of each aarch64 target and recorded version whose features are the probed baseline's
plus one feature of the records is rejected with `CPU_FEATURE_UNMODELLED` exactly when the feature
is unmodelled; an aarch64 or x86_64 profile without one of its target's `requiredFeatures`
(`fp_armv8`; `sse`, `sse2`) is rejected with the same code; and the CPU of every aarch64 and
x86_64 golden export (`apple_m5`, whose lowering passes `Lowering.lean`, and `znver4` at 0.17.1)
stays accepted.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


float_atomics = load("float_atomics", HERE / "test_float_atomics.py")
sweep = load("feature_sweep", HERE / "feature_sweep.py")
rows = load("required_features", ROOT / "tests/roadmap/profiles/test_required_features.py")
RECORDS = sorted((HERE / "features").glob("*.txt"))
CODE = "CPU_FEATURE_UNMODELLED"
# The probed baseline profile of each target (aarch64: the native T04 exports).
PROFILES = dict(float_atomics.PROFILES, **{
    "x86_64-linux-gnu": dict(target_triple="x86_64-linux.4.19...6.1-gnu.2.28", abi="gnu", cpu="x86_64",
                             features=["64bit", "cmov", "cx8", "fxsr", "mmx", "sse", "sse2", "x87"])})


def golden_cpus():
    """(version, target, CPU) -> the profile of an aarch64 or x86_64 golden export
    (`tests/golden`): they must stay accepted."""
    out = {}
    for path in sorted((ROOT / "tests/golden").glob("*/*/air*/*.json")):
        profile = json.loads(path.read_text()).get("profile", {})
        arch, os_, abi = (profile.get("target_triple", "").split("-") + ["", "", ""])[:3]
        name = f"{arch}-{os_.split('.')[0]}-{abi.split('.')[0]}"
        if name in PROFILES:
            out.setdefault((profile["zig_version"], name, profile["cpu"]), profile)
    return out


def dialect_list():
    """The aarch64 rows' `Target.unmodelledFeatures` as Air2Lean/Air/Dialect.lean states them."""
    (features,) = rows.lean_rows("unmodelledFeatures")["aarch64"]
    return sorted(features)


def required(triple):
    """The target's `requiredFeatures` (Dialect.lean's `Target.qualified` row)."""
    (features,) = rows.lean_rows("requiredFeatures")[triple.split("-")[0]]
    return features


def record_features():
    """Every feature some record row switches."""
    return sorted({m.group(1) for m in sweep.record_rows(RECORDS)})


def document(triple, version, features, profile=None):
    """A `u32` RMW under the triple's probed profile with `features`, or under `profile` whole."""
    doc = float_atomics.document("u32", "rmw_Add", "atomic_rmw", "Add", "aarch64-linux-gnu", version)
    if profile is None:
        doc["profile"].update(PROFILES[triple], features=features)
    else:
        doc["profile"] = dict(profile)
    doc["name"] = "cpu_features"
    return doc


def verdict(binary, air, doc):
    float_atomics.write(air, doc["name"], doc)
    result = float_atomics.invoke(binary, "--diagnostics-json", air)
    report = json.loads(result.stdout)
    return result.returncode, report["status"], sorted({d["code"] for d in report["diagnostics"]}), \
        [d["message"] for d in report["diagnostics"]]


def check(binary, _zig=None, _tmp=None):
    """Every recorded feature at the newest version (the rule reads no version) and the
    unmodelled and required ones at every version, per target; then the golden profiles."""
    unmodelled = dialect_list()
    recorded = sorted(set(record_features()) | set(unmodelled))
    checks = 0
    with tempfile.TemporaryDirectory(prefix="air2lean-cpu-features-") as work:
        air = Path(work)
        for triple, base in PROFILES.items():
            for version in float_atomics.VERSIONS:
                switched = [] if not triple.startswith("aarch64-") else \
                    recorded if version == float_atomics.VERSIONS[0] else unmodelled
                for f in switched:
                    features = sorted(set(base["features"]) | {f})
                    code, status, codes, messages = verdict(binary, air, document(triple, version, features))
                    where = (triple, version, f)
                    if f in unmodelled:
                        assert code == 1 and status == "rejected" and codes == [CODE], (where, codes)
                        assert any(f"CPU feature {f} " in m for m in messages), (where, messages)
                    else:
                        assert code == 0 and status == "checked", (where, codes, messages[:2])
                    checks += 1
                for f in required(triple):
                    soft = [g for g in base["features"] if g != f]
                    code, status, codes, messages = verdict(binary, air, document(triple, version, soft))
                    assert code == 1 and codes == [CODE], (triple, version, f, codes)
                    assert any(f"needs the CPU feature {f} " in m for m in messages), messages
                    checks += 1
        for (version, triple, cpu), profile in golden_cpus().items():
            code, status, codes, _ = verdict(binary, air, document(triple, version, None, profile))
            assert code == 0 and status == "checked", (version, triple, cpu, codes)
            checks += 1
    return checks


class SelfTest(unittest.TestCase):
    def test_dialect_list_is_the_records(self):
        self.assertTrue(RECORDS, "no feature records")
        self.assertEqual(dialect_list(), sweep.classify(RECORDS))

    def test_records_are_complete(self):
        """Each record names its version and has one well-formed row per feature and base."""
        versions = set()
        for path in RECORDS:
            lines = path.read_text().splitlines()
            self.assertEqual(lines[0], f"meta zig {path.stem}", path)
            versions.add(path.stem)
            self.assertEqual(lines[2], f"meta bases {' '.join(sweep.BASES)}", path)
            matches = [sweep.ROW.match(line) for line in lines[3:]]
            self.assertTrue(all(matches), path)
            pairs = {(m.group(1), m.group(2)) for m in matches}
            # The full grid: every feature at every base, once (a truncated record fails here).
            grid = {(f, b) for f, _ in pairs for b in sweep.BASES}
            self.assertEqual(len(pairs), len(matches), path)
            self.assertEqual(pairs, grid, path)
        self.assertEqual(versions, set(float_atomics.VERSIONS))

    def test_golden_cpus_are_in_the_model(self):
        cpus = golden_cpus()
        self.assertIn(("0.17.1", "aarch64-macos-none", "apple_m5"), cpus)
        self.assertIn(("0.17.1", "x86_64-linux-gnu", "znver4"), cpus)
        for (version, triple, cpu), profile in cpus.items():
            features = set(profile["features"])
            if triple.startswith("aarch64-"):
                self.assertFalse(features & set(dialect_list()), (version, cpu))
            self.assertTrue(set(required(triple)) <= features, (version, cpu))

    def test_baselines_have_the_required_features(self):
        for triple, base in PROFILES.items():
            self.assertTrue(set(required(triple)) <= set(base["features"]), triple)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        unittest.main(argv=[sys.argv[0]])
        return
    if not args.binary:
        parser.error("provide a root-built translator, or --self-test")
    print(f"cpu-features: {check(args.binary.resolve(strict=True))} checks passed")


if __name__ == "__main__":
    main()
