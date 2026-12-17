#!/usr/bin/env python3
"""T02, ORD-06 on wasm32: the memory-model qualification of wasm32 (assurance/premises.json
`memory_model.targets.wasm32-*`) holds only for an export whose CPU lacks the `atomics` feature,
and the target binding checks that condition on what the translation records.

For each exported Zig version, a previously built translator translates `pointer_width.zig`'s
wasm32-freestanding and wasm32-wasi exports (the default CPU, `lime1`: no `atomics`) and its
`-mcpu=lime1+atomics` export (`air/<version>/pointer_width/wasm32-atomics`, exports.json). The
profile header of each records the CPU features; `scripts/premises.py target_binding_problems`
over the repository's premise configuration admits ORD-06 (and THR-01, which implies it) for the
default exports and rejects it for the `atomics` export, as `scripts/claims.py` does for a claim.

Usage: test_memory_model.py TRANSLATOR
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VERSIONS = ("0.17.1", "0.16.0", "0.15.2", "0.14.1")
TRANSLATOR = None


def _premises():
    spec = importlib.util.spec_from_file_location("premises", ROOT / "scripts/premises.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PREMISES = _premises()


def default_dir(version: str, target: str) -> Path:
    """pointer_width.zig's export for `target` (0.16.0's by check.sh --export, the others by
    exports.json)."""
    return HERE / "air" / version / (target if version == "0.16.0" else f"pointer_width/{target}")


def recorded(air: Path, work: Path):
    """The `RecordedTarget` of the translator's output for the export `air`."""
    out = work / f"{air.parent.name}-{air.name}-{len(list(work.iterdir()))}.lean"
    subprocess.run([TRANSLATOR, str(air), "-o", str(out), "--namespace", "MemoryModel",
                    "--prefix", "pointer_width."], check=True, capture_output=True, text=True)
    return PREMISES.recorded_target(PREMISES.profile_header(out.read_text()))


class MemoryModelTests(unittest.TestCase):
    def setUp(self):
        self.config = PREMISES.load_config(ROOT / PREMISES.CONFIG)
        self.work = Path(tempfile.mkdtemp())

    def problems(self, premise, target):
        return PREMISES.target_binding_problems(self.config, PREMISES.close(self.config, {premise: []}), {target})

    def test_wasm32_qualified_only_without_atomics(self):
        for version in VERSIONS:
            for target in ("wasm32-freestanding", "wasm32-wasi"):
                found = recorded(default_dir(version, target), self.work)
                self.assertEqual(found.name, target)
                self.assertIsNotNone(found.features, f"{version} {target} records no CPU features")
                self.assertNotIn("atomics", found.features)
                for premise in ("ORD-06", "THR-01"):
                    self.assertEqual(self.problems(premise, found), [], f"{version} {target}")
            found = recorded(HERE / "air" / version / "pointer_width/wasm32-atomics", self.work)
            self.assertEqual(found.name, "wasm32-freestanding")
            self.assertIn("atomics", found.features, version)
            for premise in ("ORD-06", "THR-01"):
                problems = self.problems(premise, found)
                self.assertEqual(len(problems), 1, problems)
                self.assertIn("carries ORD-06 for target wasm32-freestanding in memory_model.targets, whose "
                              "qualification holds only without the CPU features atomics, and the "
                              "translation's CPU has atomics", problems[0])
            # A sequential claim is not bound: the condition is about ORD-06 only.
            self.assertEqual(self.problems("SEM-01", found), [])

    def test_header_without_features_is_not_qualified(self):
        """Fail closed: a wasm32 header that records no CPU features cannot show the condition."""
        found = PREMISES.RecordedTarget("wasm32-wasi", None)
        self.assertIn("the translation records no CPU features", self.problems("ORD-06", found)[0])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: test_memory_model.py TRANSLATOR")
    TRANSLATOR = sys.argv.pop(1)
    unittest.main()
