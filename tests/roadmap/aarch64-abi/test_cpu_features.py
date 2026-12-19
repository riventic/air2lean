#!/usr/bin/env python3
"""Offline checks for the CPU switch evidence and the failed per-feature rule."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import feature_sweep as sweep
from test_float_atomics import PROFILES, VERSIONS

ROOT = sweep.ROOT


def golden_cpus():
    """Each distinct retained profile, including different flags on the same named CPU."""
    out = {}
    for path in sorted((ROOT / "tests/golden").glob("*/*/air*/*.json")):
        profile = json.loads(path.read_text()).get("profile", {})
        arch, os_, abi = (profile.get("target_triple", "").split("-") + ["", "", ""])[:3]
        name = f"{arch}-{os_.split('.')[0]}-{abi.split('.')[0]}"
        if name in PROFILES:
            out.setdefault(json.dumps(profile, sort_keys=True), (name, profile))
    return list(out.values())


class SelfTest(unittest.TestCase):
    def test_batch_requires_a_verdict_for_every_file(self):
        target = "aarch64-macos-none"
        result = subprocess.CompletedProcess([], 1, "lowering: a: 12 atomic operations at 1 CPUs\n",
                                             "lowering: b: instruction refused\n")
        with patch.object(sweep.subprocess, "run", return_value=result) as run:
            self.assertEqual(sweep.check(["lean"], target, ["a", "b"]), {"a": True, "b": False})
            self.assertEqual(run.call_args.args[0][-3:], [target, "a", "b"])
            for code, error in [(1, ""), (0, result.stderr), (1, "lowering: b: not a macos file")]:
                result.returncode, result.stderr = code, error
                with self.assertRaises(SystemExit):
                    sweep.check(["lean"], target, ["a", "b"])

    def test_bad_evidence_is_rejected(self):
        source = sweep.RECORDS[0]
        lines = source.read_text().splitlines()
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / source.parent.name / source.name
            path.parent.mkdir()
            for bad in (["meta zig 0.0.0", *lines[1:]], lines[:-1], lines + lines[-1:],
                        lines + ["feature bad generic + unknown"]):
                path.write_text("\n".join(bad))
                with self.assertRaises(ValueError):
                    sweep.read_record(path)

    def test_records_are_complete(self):
        expected = {(target, v) for target in PROFILES for v in VERSIONS}
        records = {(p.parent.name, p.stem): sweep.read_record(p) for p in sweep.RECORDS}
        self.assertEqual(len(records), len(sweep.RECORDS))
        self.assertEqual(records.keys(), expected)
        for version in VERSIONS:
            linux = records["aarch64-linux-gnu", version]
            mac = records["aarch64-macos-none", version]
            self.assertEqual(linux.keys(), mac.keys(), version)
            self.assertEqual(mac["lse"]["apple_m1+outline_atomics"], ("-", "no-compile"))
            self.assertEqual(linux["lse"]["generic+outline_atomics"], ("+", "checked"))

    def test_distinct_flags_on_the_same_cpu_are_checked(self):
        with tempfile.TemporaryDirectory() as work, patch.dict(globals(), ROOT=Path(work)):
            air = ROOT / "tests/golden/0.17.1/demo/air"
            air.mkdir(parents=True)
            for i, flags in enumerate((["a"], ["b"], ["a"])):
                profile = dict(PROFILES["aarch64-macos-none"], zig_version="0.17.1", features=flags)
                (air / f"{i}.json").write_text(json.dumps({"profile": profile}))
            self.assertEqual([p["features"] for _, p in golden_cpus()], [["a"], ["b"]])

    def test_single_feature_rule_would_reject_darwin_lse(self):
        # Reproduce the failed rule on actual profiles without using it for admission.
        profiles = golden_cpus()
        self.assertEqual({target for target, _ in profiles}, set(PROFILES))
        profiles.extend((target, dict(base, zig_version=v))
                        for target, base in PROFILES.items() for v in VERSIONS)
        records = {(p.parent.name, p.stem): sweep.read_record(p) for p in sweep.RECORDS}
        for target, profile in profiles:
            version = profile["zig_version"]
            grid = records[target, version]
            with self.subTest(target=profile["target_triple"], version=version, cpu=profile["cpu"],
                              feature_count=len(profile["features"])):
                missing = {f for f in profile["features"]
                           if f not in grid or any(kind not in {"same", "checked"}
                                                   for _, kind in grid[f].values())}
                self.assertEqual(missing, {"lse"} if target == "aarch64-macos-none" else set())


if __name__ == "__main__":
    unittest.main(argv=[arg for arg in sys.argv if arg != "--self-test"])
