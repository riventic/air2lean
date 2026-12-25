#!/usr/bin/env python3
"""scripts/diff.sh runs a prebuilt native side (AIR2LEAN_DIFF_PREBUILT) only under the stock Zig
version, optimize mode, backend and target that built it (`air2lean-native.txt`). A fake `zig`
answers `version`; the run stops before any build or harness run. Two runs of one checkout wait for
each other. No Zig or Lean."""
import fcntl
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]


class PrebuiltNative(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        self.zig = self.dir / "zig"
        self.zig.write_text('#!/bin/sh\n[ "$1" = version ] && echo 0.16.0 && exit 0\nexit 3\n')
        self.zig.chmod(0o755)
        self.native = self.dir / "native"
        self.native.mkdir()

    def tearDown(self):
        self.tmp.cleanup()

    def run_diff(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("AIR2LEAN_")}
        env.update(AIR2LEAN_ZIG=str(self.zig), AIR2LEAN_DIFF_PREBUILT=str(self.native),
                   AIR2LEAN_EXAMPLES="basic", AIR2LEAN_DIFF_REPORT=str(self.dir / "report.json"),
                   PYTHONDONTWRITEBYTECODE="1",
                   AIR2LEAN_DIFF_LOCKED=str(ROOT))  # stops before it writes to tests/diff/out
        return subprocess.run(["bash", str(ROOT / "scripts/diff.sh")], cwd=ROOT, env=env,
                              capture_output=True, text=True, timeout=120)

    def stamp(self, text):
        (self.native / "air2lean-native.txt").write_text(text + "\n")

    def test_a_second_run_in_the_checkout_waits(self):
        root = self.dir / "tree"
        (root / "scripts").mkdir(parents=True)
        for name in ("diff.sh", "diff-report.py", "panic-policy.tsv", "example-selection.sh"):
            shutil.copy(ROOT / "scripts" / name, root / "scripts" / name)
        for name in ("tests/diff/basic/harness.zig", "examples/basic/basic.zig", "tests/diff/out/.run.lock"):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).touch()
        self.stamp("zig=0.15.2 optimize=ReleaseSafe backend=default target=host")
        env = {k: v for k, v in os.environ.items() if not k.startswith("AIR2LEAN_")}
        env.update(AIR2LEAN_ZIG=str(self.zig), AIR2LEAN_DIFF_PREBUILT=str(self.native),
                   AIR2LEAN_EXAMPLES="basic", AIR2LEAN_DIFF_REPORT=str(self.dir / "report.json"),
                   PYTHONDONTWRITEBYTECODE="1")
        report = self.dir / "report.json"
        report.write_text("the first run's report")
        with open(root / "tests/diff/out/.run.lock") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            second = subprocess.Popen(["bash", str(root / "scripts/diff.sh")], env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.addCleanup(second.kill)
            self.assertIn("waiting for the other differential run", second.stderr.readline())
            self.assertIsNone(second.poll())
            self.assertEqual(report.read_text(), "the first run's report")
        _, errors = second.communicate(timeout=120)
        self.assertEqual(second.returncode, 1, errors)
        self.assertIn("was built with 'zig=0.15.2", errors)

    def test_native_qualification_refuses_inherited_diff_overrides(self):
        for key in ("AIR2LEAN_DIFF_TARGET", "AIR2LEAN_DIFF_PREBUILT"):
            with self.subTest(key=key):
                env = {k: v for k, v in os.environ.items() if not k.startswith("AIR2LEAN_")}
                env.update(AIR2LEAN_ZIG=str(self.zig), **{key: "override"})
                result = subprocess.run(["bash", "scripts/build-mode-native.sh", "0.16.0", "llvm",
                                         str(self.dir), "Debug"], cwd=ROOT, env=env,
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 2)
                self.assertIn(key, result.stderr)

    def test_rosetta_cannot_claim_a_native_run(self):
        # A Rosetta machine reports x86_64 and VirtualApple, even with its link workaround off.
        for name, script in {
            "uname": 'case "$1" in -s) echo Linux;; -m) echo x86_64;; esac',
            "grep": 'test "$2" = VirtualApple && test "$3" = /proc/cpuinfo',
        }.items():
            path = self.dir / name
            path.write_text("#!/bin/sh\n" + script + "\n")
            path.chmod(0o755)
        env = {k: v for k, v in os.environ.items() if not k.startswith("AIR2LEAN_")}
        env.update(AIR2LEAN_ZIG=str(self.zig), AIR2LEAN_ROSETTA="0", PATH=f"{self.dir}:{env['PATH']}")
        result = subprocess.run(["bash", "scripts/build-mode-native.sh", "0.17.1", "stage2_x86_64",
                                 str(self.dir), "Debug"], cwd=ROOT, env=env,
                                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 1)
        self.assertIn("without emulation", result.stderr)

    def test_other_zig_version_is_refused(self):
        self.stamp("zig=0.15.2 optimize=ReleaseSafe backend=default target=host")
        r = self.run_diff()
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertIn("was built with 'zig=0.15.2", r.stderr)

    def test_other_mode_is_refused(self):
        self.stamp("zig=0.16.0 optimize=Debug backend=default target=host")
        r = self.run_diff()
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertIn("was built with 'zig=0.16.0 optimize=Debug", r.stderr)

    def test_unrecorded_is_refused(self):
        r = self.run_diff()
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertIn("was built with 'unrecorded'", r.stderr)

    def test_same_build_passes_the_guard(self):
        self.stamp("zig=0.16.0 optimize=ReleaseSafe backend=default target=host")
        r = self.run_diff()
        # It goes on to run the (missing) harnesses and fails there, past the guard.
        self.assertNotIn("was built with", r.stderr)
        self.assertIn("== running zig harnesses ==", r.stderr)


if __name__ == "__main__":
    unittest.main()
