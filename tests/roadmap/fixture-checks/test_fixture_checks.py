#!/usr/bin/env python3
"""scripts/fixture-checks.py: a unit runs unless a pass of exactly its inputs is recorded.

The regression for the false green of a reused pass (docs/ci.md#full-build): a unit whose input
is reached by a path built in code (tests/roadmap/callbacks/mutants.py reaches
`ROADMAP / "asm-effects"`) kept the key of its last pass after that input changed, and the stale
pass was reused while the check failed. A key now covers everything a unit can read
(`run_inputs`: every file of the checkout, the Lake build outputs, the toolchains, the
environment), not the files its text names. Here a synthetic unit reads a file whose path no
text of the unit names; it stands for a file of the checkout (`run_inputs` is replaced by one
that reads it), and `RunInputs` checks the real `run_inputs` on a scratch checkout.
Offline: no toolchain, no Lean.
"""
import contextlib
import fcntl
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("air2lean_fixture_checks", ROOT / "scripts/fixture-checks.py")
fc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fc)


def no_toolchain(kind, version):
    raise fc.Unavailable("no %s Zig %s in this test" % (kind, version))


@contextlib.contextmanager
def offline_runtime_run(fails=None):
    """assumptions.runtime_run without Lake or a Lean toolchain: publishes a record, or fails."""
    os.environ[fc.assumptions.RUNTIME_RUN] = "offline-record"
    try:
        yield
    finally:
        del os.environ[fc.assumptions.RUNTIME_RUN]
    if fails:
        raise fails


@contextlib.contextmanager
def offline_prepared_tool(prepare=lambda: None):
    """assumptions.prepared_tool without Lake: `prepare` stands for the extractor's preparation."""
    prepare()
    yield {}


class ShellInputs(unittest.TestCase):
    def test_only_the_shell_identity_disappears(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ('one', 'two'):
                (root / name / 'bin').mkdir(parents=True)

            def shell(session, version):
                alias = root / session
                alias.symlink_to(version)
                env = {'FNM_MULTISHELL_PATH': str(alias), 'CODEX_TOOL_CALL_ID': session,
                       'PATH': os.pathsep.join(['first', str(alias / 'bin'), '', 'last'])}
                fc.normalize_shell(env)
                return env

            a = shell('a', 'one')
            self.assertEqual(a, shell('b', 'one'))
            self.assertNotEqual(a, shell('c', 'two'))
            self.assertEqual(a, {'PATH': os.pathsep.join(
                ['first', str(root.resolve() / 'one/bin'), '', 'last'])})
            self.assertIn('FNM_MULTISHELL_PATH', shell('d', 'missing'))


class FocusedLibraries(unittest.TestCase):
    def test_prepare_root_builds_before_standalone_readers(self):
        unit = {"checks": ["tests/roadmap/volatile-effects/check-device.sh"],
                "run": "# lake build Proofs.No\nlake build ZigLean \\\n  Air2Lean.Check air2lean 2>&1 | tee log"}
        self.assertIsNone(fc.focused_libraries([unit]))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(fc, "shared_build") as build, \
                mock.patch.object(fc.assumptions, "prepared_tool", offline_prepared_tool):
            build.return_value = 1
            error = fc.prepare_shared(Path(tmp) / "build.log", 4, None, [unit])
            self.assertIn("root", error)
            self.assertEqual(build.call_count, 1)
            self.assertEqual(build.call_args.args[0],
                             ["lake", "build", "Air2Lean.Air.Anon", "Air2Lean.Air.Normalize", "Air2Lean.Census",
                              "Air2Lean.Check", "ZigLean", "ZigLean.Sep.Core.Cost",
                              "ZigLean.Sep.Core.Ghost", "ZigLean.Sep.Fsym.AutoAll", "ZigLean.Sep.Fsym.AutoAttr",
                              "ZigLean.Sep.Inv.ListSeg", "air2lean"])

    def test_prepare_the_whole_root_package_for_a_step_its_job_hands_it_to(self):
        for package, expected in ((True, True), (False, False)):
            unit = {"checks": ["scripts/weak-cas.sh"], "run": "scripts/weak-cas.sh full\n", "package": package}
            with tempfile.TemporaryDirectory() as tmp, \
                    mock.patch.object(fc, "shared_build", return_value=1) as build, \
                    mock.patch.object(fc.DEPS, "all_targets", return_value=["Proofs", "air2lean"]), \
                    mock.patch.object(fc.assumptions, "prepared_tool", offline_prepared_tool):
                fc.prepare_shared(Path(tmp) / "build.log", 1, None, [unit])
            built = build.call_args_list[0].args[0] if build.call_args_list else []
            self.assertEqual({"Proofs", "air2lean"} <= set(built), expected)

    def test_prepare_translator_and_imports_of_sentinel_checks(self):
        unit = {"checks": ["tests/roadmap/byte-sentinel/check.sh"]}
        self.assertLessEqual({"Air2Lean", "Air2Lean.Check", "Air2Lean.Emit", "ZigLean", "air2lean"},
                             set(fc.root_build_targets([unit])))
        self.assertIn("ZigLean.Mem.Null",
                      fc.root_build_targets([{"checks": ["tests/roadmap/address-reuse/check.sh"]}]))
        dynamic = {"checks": [], "run": 'lake build -q ZigLean "$other" Proofs.Unknown'}
        self.assertEqual(fc.root_build_targets([dynamic]), ["ZigLean"])

    def test_prepare_invgen_before_readers_only_for_its_clients(self):
        def unit(name):
            return {"checks": [f"tests/roadmap/{name}/check.sh"]}

        for path in ("alloc-fba", "queue-adt", "env-boundaries", "loop-tactics", "loop-tactics/nested",
                     "volatile-effects"):
            self.assertTrue(fc.needs_invgen([unit("lists-fba"), unit(path)]))
        self.assertFalse(fc.needs_invgen([unit("lists-fba"), unit("address-reuse")]))
        self.assertTrue(fc.needs_invgen([dict(unit("other"), run="scripts/invgen.py check")]))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(fc, "shared_build") as build, \
                mock.patch.object(fc.assumptions, "prepared_tool", offline_prepared_tool):
            build.side_effect = [0, 0, 1]
            error = fc.prepare_shared(Path(tmp) / "build.log", 4, ("QueueAdt",), [unit("queue-adt")])
            self.assertIn("invariant generator", error)
            self.assertIn("ZigLean.Sep.Iface.Queue", build.call_args_list[0].args[0])
            self.assertEqual(build.call_args_list[1].args[0], [*fc.FIXTURE_BUILD, "QueueAdt"])
            self.assertEqual(build.call_args_list[2].args[0],
                             ["lake", "build", "-q", "Air2Lean.InvGenMain", *fc.invgen.LIBRARY])

    def test_standalone_checks_do_not_require_fixture_libraries(self):
        env = {"checks": ["tests/roadmap/env-boundaries/check.sh"],
               "run": "lake build ZigLean ZigLean.Env ZigLean.Env.Linux air2lean"}
        device = {"checks": ["tests/roadmap/volatile-effects/check-device.sh"]}
        # Their modules are workspaces of their own.
        split = {"checks": ["tests/roadmap/emit-large/check.sh"]}
        width = {"checks": ["tests/roadmap/pointer-width/check.sh"]}
        for units in ([env], [device], [env, device], [split], [width]):
            self.assertIsNone(fc.focused_libraries(units))
        self.assertEqual(fc.focused_libraries([]), ())
        for command in ("fixtures.py audit Extra", 'fixtures.py build "$target"',
                        "fixtures.py instance A && fixtures.py mutant X",
                        "fixtures.py workspace A --src S; fixtures.py axioms --workspace A M",
                        "lake -d tests/roadmap build", "ls tests/roadmap/.lake",
                        "ls tests/roadmap/.lake/workspaces tests/roadmap/.lake/build"):
            self.assertEqual(fc.focused_libraries([dict(env, run=command)]), (), command)
            allocator = {"checks": ["tests/roadmap/alloc-fba/check.sh"]}
            self.assertEqual(fc.focused_libraries([allocator, dict(env, run=command)]), (), command)

    def test_allocator_version_checks_stay_in_the_allocator_library(self):
        unit = {"checks": ["tests/roadmap/alloc-fba/check.sh"]}
        self.assertEqual(fc.focused_libraries([unit]), ("AllocFba",))
        # A library, and a workspace per translation with a name that the script computes.
        self.assertEqual(fc.focused_libraries([{"checks": ["tests/roadmap/c-ptr-arith/check.sh"]}]), ("CPtrArith",))

    def test_check_can_build_an_importer_in_a_different_directory(self):
        unit = {"checks": ["tests/roadmap/outcome-taxonomy/check.sh"]}
        self.assertEqual(fc.focused_libraries([unit]), ("Outcomes", "StrengthLog"))
        self.assertEqual(fc.focused_libraries([dict(unit, run='scripts/fixtures.py build "$target"')]), ())
        chained = 'scripts/fixtures.py build Outcomes && scripts/fixtures.py build "$target"'
        self.assertEqual(fc.focused_libraries([dict(unit, run=chained)]), ())

    def test_nested_and_shared_directories_build_once_without_siblings(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            (package / "lakefile.toml").write_text(
                '[[lean_lib]]\nname="Alpha"\nsrcDir="a"\n'
                '[[lean_lib]]\nname="Beta"\nsrcDir="a/nested"\n'
                '[[lean_lib]]\nname="Gamma"\nsrcDir="a"\n'
                '[[lean_lib]]\nname="Extra"\nsrcDir="ab"\n')
            def unit(path, content=""):
                script = package / path / "check.sh"
                script.parent.mkdir(parents=True, exist_ok=True)
                script.write_text(content)
                return {"checks": [f"tests/roadmap/{path}/check.sh"]}
            parent, nested = unit("a"), unit("a/nested")
            (package / "alias").symlink_to(package / "a", target_is_directory=True)
            self.assertEqual(fc.focused_libraries([{"checks": ["tests/roadmap/alias/check.sh"]}], package), ())
            source = unit("source", "python3 scripts/fixtures.py instance source.lean")
            comment = "  # The source is instantiated (scripts/fixtures.py instance).\n"
            annotated = unit("annotated", comment + "python3 scripts/fixtures.py instance source.lean")
            self.assertIsNone(fc.focused_libraries([annotated], package))
            audit = unit("audit", comment + "python3 scripts/fixtures.py audit Extra")
            self.assertEqual(fc.focused_libraries([audit], package), ())
            self.assertIsNone(fc.focused_libraries([source], package))
            self.assertEqual(fc.focused_libraries([source, parent], package), ("Alpha", "Beta", "Gamma"))
            chained = unit("chained", "scripts/fixtures.py instance X && scripts/fixtures.py audit Y")
            self.assertEqual(fc.focused_libraries([chained], package), ())
            for selection in ([parent], [nested], [parent, nested, unit("standalone")]):
                self.assertEqual(fc.focused_libraries(selection, package), ("Alpha", "Beta", "Gamma"))
            for unknown in (unit("other", "python3 scripts/fixtures.py build Extra"),
                            {"checks": ["tests/roadmap/missing/check.sh"]},
                            {"checks": ["tests/external/check.sh"]},
                            {"checks": []}, dict(parent, error="unknown")):
                self.assertEqual(fc.focused_libraries([parent, unknown], package), ())

    def test_scripts_that_a_unit_or_a_check_runs_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp).resolve()
            package = repo / "tests/roadmap"
            files = {
                "tests/roadmap/lakefile.toml": "".join(
                    f'[[lean_lib]]\nname="{name.title()}"\nsrcDir="{name}"\n' for name in ("alpha", "beta", "gamma")),
                "scripts/gate.sh": "",
                "tests/roadmap/alpha/check.sh": "",
                "tests/roadmap/beta/extra.sh": "scripts/fixtures.py build Beta",
                "tests/roadmap/beta/native.sh": "echo no library",
                "tests/roadmap/gamma/step.sh": 'bash "$repo/tests/roadmap/beta/extra.sh"',
                "tests/roadmap/dynamic/step.sh": 'scripts/fixtures.py build "$1"',
                "tests/roadmap/chain/check.sh": 'bash "$here/first.sh"\nbash "$repo/scripts/gate.sh"',
                "tests/roadmap/chain/first.sh": "bash tests/roadmap/gamma/step.sh\nbash ${here}/first.sh",
                "tests/roadmap/lost/check.sh": 'bash "$here/missing.sh"',
            }
            for name, text in files.items():
                (repo / name).parent.mkdir(parents=True, exist_ok=True)
                (repo / name).write_text(text)

            def libraries(run, *checks):
                return fc.focused_libraries([{"run": run, "checks": [f"tests/roadmap/{c}/check.sh" for c in checks]}],
                                            package)
            for run, checks, expected in (
                    ("bash tests/roadmap/beta/extra.sh", ["alpha"], ("Alpha", "Beta")),
                    ("# bash tests/roadmap/beta/extra.sh", ["alpha"], ("Alpha",)),
                    ("bash tests/roadmap/beta/native.sh", ["alpha"], ("Alpha",)),
                    ("", ["chain"], ("Beta",)),
                    ("bash tests/roadmap/dynamic/step.sh", ["alpha"], ()),
                    ("bash tests/roadmap/gone.sh", ["alpha"], ()),
                    ("", ["lost"], ())):
                self.assertEqual(libraries(run, *checks), expected, (run, checks))
        unit = next(u for u in fc.discover(fc.Tree()) if "tests/roadmap/big-endian/concurrency.sh" in u["run"]
                    and "tests/roadmap/big-endian/check.sh" not in u["checks"])
        self.assertIn("BigEndian", fc.focused_libraries([unit]))


class Executables(unittest.TestCase):
    def test_the_root_of_every_executable_is_a_librarys(self):
        """The shared build builds libraries: a root in none is built by the units themselves."""
        package = fc.ROOT / "tests/roadmap"
        config = fc.tomllib.loads((package / "lakefile.toml").read_text())
        modules = {(lib.get("srcDir", "."), glob.split(".")[0]) for lib in config["lean_lib"]
                   for glob in lib.get("globs", [lib["name"]])}
        self.assertTrue(config["lean_exe"])
        for exe in config["lean_exe"]:
            self.assertIn((exe.get("srcDir", "."), exe["root"].split(".")[0]), modules, exe["name"])


class RootModules(unittest.TestCase):
    """The shared build makes every root module a unit names, so that no unit's `lake build` adds
    one while another unit's kernel replay reads the package."""

    def tree(self, files):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        lakefile = '[[lean_lib]]\nname = "ZigLean"\n[[lean_lib]]\nname = "Proofs"\n'
        for name, text in {"lakefile.toml": lakefile, **files}.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        for patch in (mock.patch.object(fc, "ROOT", root), mock.patch.object(fc.DEPS, "ROOT", root)):
            patch.start()
            self.addCleanup(patch.stop)

    def test_every_named_root_module_of_a_mock_tree(self):
        modules = ("Imported", "Generated", "Listed", "Helper", "Shared", "Step", "Comment", "Other", "Extracted")
        self.tree({**{"Proofs/%s.lean" % m: "" for m in modules},
                   "tests/roadmap/x/check.sh":
                       "# Proofs.Comment is only described here\n"
                       "python3 -B tests/roadmap/y/gen.py\n"
                       "cat <<'LEAN'\nimport Proofs.Generated\nLEAN\n"
                       "sed -n p Proofs/Extracted/$1.lean  # a path, no module name\n"
                       'translator=".lake/build/bin/air2lean"\n',
                   "tests/roadmap/x/X/Spec.lean": "/-! Proofs.Comment -/\nimport Proofs.Imported\n"
                                                  "import X.Gen\n",
                   "tests/roadmap/x/mutants.py": 'targets = ["Proofs.Listed", "Proofs.Absent"]\n',
                   "tests/roadmap/y/gen.py": 'print("import Proofs.Helper")\n',
                   "tests/roadmap/z/check.sh": "lake build Proofs.Other\n",
                   "scripts/gate.sh": "lake env lean Proofs.Shared\n"})
        unit = {"checks": ["tests/roadmap/x/check.sh"], "run": "bash tests/roadmap/x/check.sh\n"}
        self.assertEqual(fc.root_build_targets([unit]),
                         ["Proofs.Generated", "Proofs.Helper", "Proofs.Imported", "Proofs.Listed", "air2lean"])
        gate = {"checks": ["scripts/gate.sh"], "run": "lake build Proofs.Step && scripts/gate.sh\n"}
        self.assertEqual(fc.root_build_targets([gate]), ["Proofs.Shared", "Proofs.Step"])
        directory = {"checks": ["tests/roadmap/z"]}  # the check's own directory, not every fixture's
        self.assertEqual(fc.root_build_targets([directory]), ["Proofs.Other"])

    def test_the_modules_that_raced_in_batch_31_are_built_first(self):
        with mock.patch.object(fc, "HOST", "x86_64-linux"):
            targets = fc.root_build_targets(fc.discover(fc.Tree()))
        for module in ("Proofs.Threadsync.EventCode", "Proofs.Threadsync.CondCode", "ZigLean.Sep.Mem.TryBlock"):
            self.assertIn(module, targets)


class Passes(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="air2lean fixture-checks ")
        self.addCleanup(temp.cleanup)
        self.temp = Path(temp.name)
        self.cas = self.temp / "cas"
        self.cas.mkdir()
        self.hidden = self.temp / "hidden"
        self.hidden.mkdir()
        self.runs = self.temp / "runs"
        # The path is assembled at run time: no text of the unit spells out "hidden/input".
        self.unit = {"name": "synthetic: hidden input", "job": "synthetic", "rows": ["synthetic"],
                     "zig": "0.0.0", "checks": ["tests/roadmap/synthetic/check.sh"],
                     "run": 'echo run >> "$RUNS"\nf="$HIDDEN_DIR"/in""put\necho "read $f"\n[ "$(cat "$f")" = ok ]\n',
                     "env": {"HIDDEN_DIR": str(self.hidden), "RUNS": str(self.runs)}, "runner": fc.HOST,
                     "skipped": [], "error": None, "toolchains": {"patched": [], "stock": []}}
        # The hidden file stands for a file of the checkout: an input of every unit.
        # (a source, and a build output below a package's `.lake`)
        def inputs(tree):
            out = self.hidden / "out"
            return {"worktree": ["/w", [["src/input", (self.hidden / "input").read_text()],
                                        [".lake/out", out.read_text() if out.exists() else None]], "g"]}
        # A concurrent local build must not change this synthetic checkout. The race
        # tests below install their own real compiled files under the temporary root.
        for patch in (mock.patch.object(fc, "Tree", return_value=object()),
                      mock.patch.object(fc, "SHARED", (self.temp / "build",)),
                      mock.patch.object(fc, "discover", lambda tree: [dict(self.unit)]),
                      mock.patch.object(fc, "resolve", no_toolchain),
                      mock.patch.object(fc, "run_inputs", inputs),
                      mock.patch.object(fc, "PASSES", self.temp / "passes"),
                      mock.patch.object(fc, "IN_CI", False),  # these tests also run in CI
                      mock.patch.object(fc.assumptions, "runtime_run", offline_runtime_run),
                      mock.patch.object(fc.assumptions, "prepared_tool", offline_prepared_tool),
                      mock.patch.object(fc, "FIXTURE_BUILD", ["true"]),
                      mock.patch.dict(os.environ, {"AIR2LEAN_CAS_DIR": str(self.cas),
                                                   "AIR2LEAN_FIXTURE_SCHEDULE": str(self.temp / "schedule.json")})):
            patch.start()
            self.addCleanup(patch.stop)

    def run_checks(self, *argv):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = fc.main(["--jobs", "1", "--logs", str(self.temp / "logs"), *argv])
        return status, out.getvalue(), err.getvalue()

    def runs_of_unit(self):
        return len(self.runs.read_text().split()) if self.runs.exists() else 0

    def test_an_edit_of_an_input_runs_the_unit_again(self):
        (self.hidden / "input").write_text("ok\n")
        status, out, err = self.run_checks()
        self.assertEqual(status, 0, out + err)
        (self.hidden / "input").write_text("broken\n")
        status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)  # rerun, not the first run's pass
        self.assertIn("1 failed", out)
        self.assertIn("FAILED synthetic: hidden input", err)
        progress = (self.temp / "logs" / "progress.txt").read_text()
        self.assertIn("1/1 done, 1 failed | FAILED exit=1", progress)
        self.assertNotIn("| ok ", progress)
        self.assertEqual(self.run_checks()[0], 1)  # a failure records no pass
        self.assertEqual(self.runs_of_unit(), 3)
        (self.hidden / "input").write_text("ok\n")
        self.assertEqual(self.run_checks()[0], 0)  # the first run's inputs: its pass, no run
        self.assertEqual(self.runs_of_unit(), 3)
        self.assertEqual(list(self.cas.iterdir()), [])  # no pass is published to the shared store

    def test_a_failed_unit_ends_its_log_with_the_step_and_command(self):
        def log():  # the unit's, not shared-build.log
            return max((self.temp / "logs").glob("0*.log"), key=lambda p: p.stat().st_mtime_ns).read_text()

        self.unit["run"] = "false\necho unreached\n"
        status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        self.assertTrue(log().rstrip().endswith('step "synthetic: hidden input": exit 1: false'), log())
        self.assertIn('exit 1: false', err)
        # Steps made one unit: the failed one and its command are named after the later ones' output.
        steps = [{**self.unit, "job": "j", "env": {}, "name": "j: " + name, "steps": [name], "step": i,
                  "run": run, "state": {"shared"}} for i, (name, run) in
                 enumerate([("first", "test -e absent\n"), ("second", "echo later\n"), ("third", "exit 3\n")])]
        [self.unit] = fc.CI_STEPS.joined(steps)
        status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        tail = log().split("fixture-checks: FAILED")[-1].splitlines()[1:]
        self.assertEqual(tail, ['  step "j: first": exit 1: test -e absent', '  step "j: first": exit 1',
                                '  step "j: third": exit 3'], log())

    def test_pending_only_hashes_possible_hits(self):
        (self.hidden / "input").write_text("ok\n")
        with mock.patch.object(fc, "git_state", return_value=["a"]):
            with mock.patch.object(fc, "run_inputs", side_effect=AssertionError):
                self.assertEqual(self.run_checks("--pending")[0], 1)
            self.assertEqual(self.run_checks()[0], 0)
            self.assertEqual(self.run_checks("--pending")[0], 0)
            with mock.patch.object(fc, "run_inputs", side_effect=AssertionError):
                self.assertEqual(self.run_checks("--pending", "--rerun")[0], 1)
            (self.hidden / "input").write_text("edited\n")
            self.assertEqual(self.run_checks("--pending")[0], 1)
        with mock.patch.object(fc, "git_state", return_value=["b"]), \
                mock.patch.object(fc, "run_inputs", side_effect=AssertionError):
            self.assertEqual(self.run_checks("--pending")[0], 1)

    def test_a_pass_of_the_same_inputs_is_reused_unless_rerun(self):
        (self.hidden / "input").write_text("ok\n")
        self.assertEqual(self.run_checks("--pending")[0], 1)
        self.assertEqual(self.run_checks()[0], 0)
        status, out, _ = self.run_checks()
        self.assertEqual((status, self.runs_of_unit()), (0, 1))
        self.assertIn("a pass of the same inputs is recorded", out)
        self.assertIn("0 units (0 checks) run, 0 failed, 1 with a recorded pass", out)
        self.assertEqual(self.run_checks("--pending")[0], 0)
        self.assertEqual(self.run_checks("--rerun")[0], 0)
        self.assertEqual(self.runs_of_unit(), 2)
        self.unit["run"] += "true\n"  # another CI step: another key
        self.assertEqual(self.run_checks()[0], 0)
        self.assertEqual(self.runs_of_unit(), 3)

    def test_ci_never_reuses_or_records_a_pass(self):
        (self.hidden / "input").write_text("ok\n")
        self.assertEqual(self.run_checks()[0], 0)  # a local run records its pass
        with mock.patch.object(fc, "IN_CI", True):
            for _ in range(2):
                self.assertEqual(self.run_checks()[0], 0)
            self.assertEqual(self.run_checks("--pending")[0], 1)
        self.assertEqual(self.runs_of_unit(), 3)
        self.assertEqual(len(list((self.temp / "passes").iterdir())), 1)  # only the local one

    def test_no_pass_when_an_input_changes_during_the_run(self):
        (self.hidden / "input").write_text("ok\n")
        self.unit["run"] = 'echo run >> "$RUNS"\nprintf "ok\\n\\n" > "$HIDDEN_DIR/input"\n'
        status, out, _ = self.run_checks()
        self.assertEqual(status, 0)
        self.assertIn("the inputs changed during the run: no pass is recorded: src/input", out)
        (self.hidden / "input").write_text("ok\n")
        self.run_checks()
        self.assertEqual(self.runs_of_unit(), 2)
        self.assertFalse((self.temp / "passes").exists())

    def test_the_shared_build_writing_an_input_does_not_prevent_the_pass(self):
        # The proof-fixture package and the extractor are built into the worktree before the units:
        # their outputs are inputs the units start from, not a change during the run.
        (self.hidden / "input").write_text("ok\n")
        build = ["sh", "-c", 'printf "built\\n" > "$1"', "sh", str(self.hidden / "out")]
        with mock.patch.object(fc, "FIXTURE_BUILD", build):
            status, out, err = self.run_checks()
            self.assertEqual(status, 0, out + err)
            self.assertNotIn("inputs changed", out)
            self.assertEqual(len(list((self.temp / "passes").iterdir())), 1)
            self.assertEqual(self.run_checks()[0], 0)
        self.assertEqual(self.runs_of_unit(), 1)  # the second run reused the pass

    def test_a_source_edited_during_the_shared_build_records_no_pass(self):
        # The build may have compiled the old text: its outputs are not of the edited source.
        (self.hidden / "input").write_text("ok\n")
        build = ["sh", "-c", 'printf "ok\\n\\n" > "$1"; printf "built\\n" > "$2"', "sh",
                 str(self.hidden / "input"), str(self.hidden / "out")]
        with mock.patch.object(fc, "FIXTURE_BUILD", build):
            status, out, err = self.run_checks()
        self.assertEqual(status, 0, out + err)
        self.assertIn("changed during the shared build: no pass is recorded: src/input", out)
        self.assertNotIn(".lake/out", out)
        self.assertFalse((self.temp / "passes").exists())

    def test_a_changed_worktree_path_is_named(self):
        def snapshot(*records, git="g"):
            return {"worktree": ["/w", [list(r) for r in records], git], "lean": ["s", "x"]}
        before = snapshot(("a", "1"), ("b", "1"), ("c", "1"))
        after = snapshot(("a", "1"), ("b", "2"), ("d", "1"), git="h")
        self.assertEqual(fc.changed_inputs(before, after), ["b", "c", "d", "git state"])
        self.assertEqual(fc.changed_inputs(before, {**before, "lean": ["s", "y"]}), ["lean"])
        self.assertEqual(fc.changed_inputs(before, before), [])
        many = snapshot(*[("p%02d" % i, "1") for i in range(30)])
        named = fc.changed_inputs(snapshot(), many)
        self.assertEqual((len(named), named[-1]), (11, "... (30 paths in all)"))

    def test_a_rerun_of_the_staged_command_starts_from_a_fresh_temp(self):
        # build-guard reruns a unit stopped at its charge with the same argv and env; the first
        # attempt's outputs in RUNNER_TEMP are gone, the staged host-zig links stay.
        stock = self.temp / "stock" / "zig"
        stock.parent.mkdir()
        unit = dict(self.unit, toolchains={"patched": [], "stock": ["9.9.9"]},
                    run='[ ! -e "$RUNNER_TEMP/out" ]\nmkdir "$RUNNER_TEMP/out"\n'
                        '[ -d "$RUNNER_TEMP/host-zig-9.9.9" ]\n')
        with mock.patch.object(fc, "resolve", lambda kind, version: stock if version == "9.9.9"
                               else no_toolchain(kind, version)):
            argv, env = fc.stage(unit, self.temp / "scratch")
        for _ in range(2):
            run = subprocess.run(argv, env=env, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(sorted(p.name for p in (self.temp / "scratch" / "temp").iterdir()),
                         ["host-zig-9.9.9", "out"])

    def test_a_unit_staged_before_the_first_build_sees_its_outputs(self):
        # The shared build runs after the units are staged; in a fresh worktree it creates `.lake`.
        root = self.temp / "fresh"
        root.mkdir()
        unit = dict(self.unit, toolchains={"patched": [], "stock": []},
                    run='[ "$(cat "$GITHUB_WORKSPACE/.lake/build/bin/tool")" = built ]\n')
        with mock.patch.object(fc, "ROOT", root), mock.patch.object(fc, "resolve", no_toolchain):
            argv, env = fc.stage(unit, self.temp / "scratch")
        (root / ".lake/build/bin").mkdir(parents=True)
        (root / ".lake/build/bin/tool").write_text("built\n")
        run = subprocess.run(argv, env=env, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_the_schedule_orders_and_sizes_but_never_decides(self):
        (self.hidden / "input").write_text("ok\n")
        self.assertEqual(self.run_checks()[0], 0)
        hint = json.loads((self.temp / "schedule.json").read_text())[self.unit["name"]]
        self.assertEqual(sorted(hint), ["elapsed_s", "lean_threads", "peak_rss_kib", "version"])  # no status
        self.assertEqual(hint["version"], fc.HINT_VERSION)
        (self.hidden / "input").write_text("broken\n")
        self.assertEqual(self.run_checks()[0], 1)  # a measured unit still runs and fails
        units = [{"name": n} for n in ("short", "long", "new", "bad", "wide", "old")]
        v = fc.HINT_VERSION
        (self.temp / "schedule.json").write_text(json.dumps({
            "short": {"version": v, "elapsed_s": 1, "lean_threads": 2, "peak_rss_kib": [100 << 10]},
            "long": {"version": v, "elapsed_s": 9, "lean_threads": 2, "peak_rss_kib": [4000 << 10, 6000 << 10]},
            "bad": {"version": v, "elapsed_s": 5},  # malformed: unmeasured, not a crash
            "wide": {"version": v, "elapsed_s": 3, "lean_threads": 1, "peak_rss_kib": [1000 << 10]},
            # Version 1 measured a sub-admission's guard alone (~36 MB): unmeasured, never trusted.
            "old": {"elapsed_s": 2, "lean_threads": 2, "peak_rss_kib": [36 << 10]}}))
        with mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "2"}):
            order, requests = fc.schedule(units, 5000)
        self.assertEqual([units[i]["name"] for i in order], ["new", "bad", "old", "long", "wide", "short"])
        # A peak measured with fewer Lean threads is scaled up to this run's count.
        self.assertEqual(requests, [fc.MEM_FLOOR_MIB, int(6000 * fc.MEM_MARGIN), 5000, 5000,
                                    int(1000 * fc.MEM_MARGIN * 2), 5000])
        with mock.patch.dict(os.environ, {"AIR2LEAN_FIXTURE_SCHEDULE": str(self.temp)}), \
             contextlib.redirect_stderr(io.StringIO()) as err:
            fc.write_hints(units[:1], [{"elapsed_s": 1, "peak_rss_kib": 1}])  # a directory: not written
        self.assertIn("not recorded", err.getvalue())

    def test_a_unit_never_measured_is_charged_the_measured_units_typical_request(self):
        # The rule of a Lean module never measured (lean-peaks.py `typical`), not the declared
        # bound: an 11000 MiB charge made every new unit an 11-slot queue head.
        units = [{"name": "u%02d" % k} for k in range(1, 21)] + [{"name": "new"}]
        hints = {u["name"]: {"version": fc.HINT_VERSION, "elapsed_s": 1, "lean_threads": 1, "peak_rss_kib": [(100 * k) << 10]}
                 for k, u in enumerate(units[:-1], 1)}
        (self.temp / "schedule.json").write_text(json.dumps(hints))
        with mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "1"}):
            requests = fc.schedule(units, 5000, elastic=True)[1]
            self.assertEqual(requests[:-1], [max(fc.MEM_FLOOR_MIB, int(100 * k * fc.MEM_MARGIN))
                                             for k in range(1, 21)])
            # The 95th percentile (nearest rank: the 19th of 20), not the largest.
            self.assertEqual(requests[-1], int(1900 * fc.MEM_MARGIN))
            # Of every unit measured, not only those selected (--only): the guess is the machine's.
            self.assertEqual(fc.schedule([units[0], units[-1]], 5000, elastic=True)[1],
                             [requests[0], requests[-1]])
            self.assertEqual(fc.schedule(units, 5000)[1][-1], 5000)  # not elastic: no limit backs it
            with mock.patch.object(fc.GUARD, "PROCESS_MIB", 2000):
                self.assertEqual(fc.schedule(units, 5000, elastic=True)[1][-1], 2000)  # at most the bound
            (self.temp / "schedule.json").write_text("{}")
            self.assertEqual(fc.schedule(units, 5000, elastic=True)[1], [fc.GUARD.PROCESS_MIB] * 21)  # none measured

    def test_dispatch_packs_whole_slots_and_leaves_the_base_held(self):
        jobs = [fc.par.Job(str(i), ["true"]) for i in range(3)]
        requests = [1024, 1025, 17000]
        grant = {"budget_mib": 16383, "rss_mib": 1025}
        self.assertEqual(fc.dispatch_budget(jobs, requests, grant), 13 * 1024)
        self.assertEqual([j.mem_mib for j in jobs], [1024, 2048, 11 * 1024])
        with mock.patch.object(fc.par, "memory_budget_mib", return_value=10000):
            self.assertEqual(fc.dispatch_budget(jobs, requests, None), 8500)
        self.assertEqual([j.mem_mib for j in jobs], requests)

    def test_a_unit_in_an_elastic_guard_is_a_sub_admission_charged_its_request(self):
        grant = {"lock": "/l/build.lock", "elastic": {"id": "e"}}
        with mock.patch.dict(os.environ, {fc.GUARD.INHERIT: json.dumps(grant)}):
            self.assertEqual(fc.elastic_grant(), grant)
        for value in (json.dumps({"lock": "/l/build.lock"}), "not json", ""):  # plain, malformed, none
            with mock.patch.dict(os.environ, {fc.GUARD.INHERIT: value}):
                self.assertIsNone(fc.elastic_grant())
        with mock.patch.dict(os.environ, {"AIR2LEAN_JOBS": "8", "LEAN_NUM_THREADS": "2"}):
            argv = fc.admitted(["bash", "-c", "check"], 3474, grant)
        options = argv[argv.index("--sub-admission"):argv.index("--")]
        pairs = dict(zip(options[1::2], options[2::2]))
        self.assertEqual((pairs["--charge-mib"], pairs["--rss-mib"], pairs["--lock"]),
                         ("3474", str(fc.GUARD.PROCESS_MIB), "/l/build.lock"))
        # The units' jobs and Lean threads, which the sub-admission's guard sets again.
        self.assertEqual((pairs["--jobs"], pairs["--lean-threads"]), ("8", "2"))
        self.assertEqual(argv[argv.index("--") + 1:], ["bash", "-c", "check"])

    def test_there_is_no_selection_by_key(self):
        # `--base REF` chose the units by the key's files; it is rejected, not ignored.
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exit_:
            fc.main(["--base", "HEAD"])
        self.assertEqual(exit_.exception.code, 2)

    def test_prepare_resolves_every_units_toolchains_each_time(self):
        self.unit["toolchains"] = {"patched": [], "stock": ["0.16.0"]}
        resolved = []
        with mock.patch.object(fc, "resolve", lambda kind, version: resolved.append((kind, version)) or "zig"):
            for _ in range(2):
                self.assertEqual(self.run_checks("--prepare")[0], 0)
        self.assertEqual(resolved, [("stock", "0.16.0")] * 2)

    def test_a_missing_native_runner_fails_the_unit_naming_it(self):
        # Unit 12 of 2026-11-04: big-endian/check.sh sent the runner's stderr to a file, so a
        # missing qemu-s390x-static failed with exit 127 and no message.
        (self.hidden / "input").write_text("ok\n")
        self.unit["env"].update({"AIR2LEAN_S390X_RUN": "no-such-runner-air2lean -cpu max",
                                 "AIR2LEAN_X86_64_RUN": ""})
        status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        self.assertIn("missing prerequisite: AIR2LEAN_S390X_RUN=no-such-runner-air2lean -cpu max", err)
        self.unit["runner"] = "s390x-linux"  # a unit for another host runs no native step here
        self.assertEqual(self.run_checks()[0], 0)

    def test_a_missing_declared_tool_is_refused_at_the_start_naming_it_and_the_unit(self):
        (self.hidden / "input").write_text("ok\n")
        self.unit["tools"] = ["sh", "no-such-tool-air2lean"]
        status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        self.assertIn("refused: synthetic: hidden input: needs no-such-tool-air2lean, which is not installed", err)
        self.assertIn("NOT RUN synthetic: hidden input", err)
        self.assertIn("0 units (0 checks) run, 0 failed, 0 with a recorded pass of the same inputs, 1 refused", out)
        self.assertEqual(self.runs_of_unit(), 0)
        self.assertEqual(self.run_checks("--pending")[0], 1)
        listed = self.run_checks("--list")[1]
        self.assertIn("needs: sh, no-such-tool-air2lean", listed)
        self.assertIn("refused on this host: needs no-such-tool-air2lean", listed)
        self.unit["tools"] = ["sh"]
        self.assertEqual(self.run_checks()[0], 0)
        self.unit.update(tools=["no-such-tool-air2lean"], skipped=["x.sh --native"])  # native runs left out
        self.assertEqual(self.run_checks()[0], 0)

    def test_a_refused_unit_keeps_the_others_running_and_recorded_and_starts_nothing_itself(self):
        (self.hidden / "input").write_text("ok\n")
        other = dict(self.unit, name="synthetic: needs a tool", tools=["no-such-tool-air2lean"], generated=True,
                     run="exit 0\n")
        with mock.patch.object(fc, "discover", lambda tree: [dict(self.unit), dict(other)]), \
                mock.patch.object(fc, "GENERATE", ["false"]):
            status, out, err = self.run_checks()
            self.assertEqual(status, 1, out + err)
            self.assertIn("1 units (1 checks) run, 0 failed", out)
            self.assertEqual(self.runs_of_unit(), 1)
            status, out, err = self.run_checks()  # the other unit's pass was recorded
            self.assertEqual(status, 1, out + err)
            self.assertIn("1 with a recorded pass of the same inputs, 1 refused", out)
            self.assertEqual(self.runs_of_unit(), 1)

    def test_a_unit_that_runs_alone_is_refused_without_an_exclusive_admission(self):
        (self.hidden / "input").write_text("ok\n")
        self.unit["alone"] = True
        for grant in (None, {"exclusive": False}):
            with mock.patch.object(fc.GUARD, "read_grant", return_value=grant):
                status, out, err = self.run_checks()
            self.assertEqual(status, 1, out + err)
            self.assertIn("refused: synthetic: hidden input: runs alone", err)
        self.assertEqual(self.runs_of_unit(), 0)
        with mock.patch.object(fc.GUARD, "read_grant", return_value={"exclusive": True}):
            self.assertEqual(self.run_checks("--alone")[0], 0)
        self.assertEqual(self.runs_of_unit(), 1)

    def test_alone_and_together_split_the_units(self):
        (self.hidden / "input").write_text("ok\n")
        self.assertIn("0 units (0 checks) run", self.run_checks("--alone")[1])
        self.assertEqual(self.run_checks("--list-alone")[1], "")
        self.unit["alone"] = True
        self.assertIn("0 units (0 checks) run", self.run_checks("--together")[1])
        self.assertEqual(self.run_checks("--list-alone")[1], "synthetic: hidden input\n")
        self.assertEqual(self.runs_of_unit(), 0)

    def test_a_unit_that_declares_no_cache_gets_nothing_the_run_shares(self):
        (self.hidden / "input").write_text("ok\n")
        cache = {name: "x" for name in fc.CAS.LAKE_CACHE_VARIABLES}
        self.unit["run"] = 'echo run >> "$RUNS"\n[ -z "${LAKE_ARTIFACT_CACHE:-}${LAKE_CACHE_DIR:-}${LAKE_RESTORE_ARTIFACTS:-}${AIR2LEAN_TOOLCHAIN_RUNTIME_RUN:-}${AIR2LEAN_FIXTURE_REPLAY_CACHE:-}" ]\n'
        with mock.patch.dict(os.environ, cache):
            self.assertEqual(self.run_checks()[0], 1)
            self.unit["uncached"] = True
            self.assertEqual(self.run_checks()[0], 0)
        with mock.patch.dict(os.environ, {"AIR2LEAN_CAS_DIR": str(self.cas)}):
            self.assertEqual(sorted(fc.CAS.lake_env()), sorted(fc.CAS.LAKE_CACHE_VARIABLES))

    def test_generated_files_are_made_before_the_units_that_need_them(self):
        (self.hidden / "input").write_text("ok\n")
        made = self.temp / "made"
        self.unit.update(generated=True, run='[ -f "$MADE" ]\n', env=dict(self.unit["env"], MADE=str(made)))
        with mock.patch.object(fc, "GENERATE", ["touch", str(made)]):
            self.assertEqual(self.run_checks("--pending")[0], 1)
            self.assertFalse(made.exists())
            status, out, err = self.run_checks()
        self.assertEqual(status, 0, out + err)
        made.unlink()
        with mock.patch.object(fc, "GENERATE", ["sh", "-c", "echo no network; exit 1"]):
            status, out, err = self.run_checks("--rerun")
        self.assertEqual(status, 1, out + err)
        self.assertIn("could not make: no network", err)
        self.unit.update(generated=False, run="true\n")
        with mock.patch.object(fc, "GENERATE", ["false"]):
            self.assertEqual(self.run_checks()[0], 0)

    def two_mutating_units(self, own_tree):
        """Two units started together, each changing src.txt in place and reading it back after the
        other has changed it: their exit statuses."""
        root, flags = self.temp / ("repo-%s" % own_tree), self.temp / ("flags-%s" % own_tree)
        (root / "scripts").mkdir(parents=True)
        flags.mkdir()
        shutil.copy(ROOT / "scripts/check-tree.py", root / "scripts")
        (root / "src.txt").write_text("original\n")
        for args in (["init", "-q"], ["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "c"]):
            subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)
        run = ('echo "mutant $ME" > src.txt\ntouch "$FLAGS/$ME"\n'
               'for i in $(seq 200); do [ -e "$FLAGS/$OTHER" ] && break; sleep 0.05; done\n'
               '[ "$(cat src.txt)" = "mutant $ME" ]\n[ "$(git ls-files src.txt)" = src.txt ]\n'
               '[ "$(cat "$GITHUB_WORKSPACE/src.txt")" = "mutant $ME" ]\n')
        started = []
        with mock.patch.object(fc, "ROOT", root), mock.patch.object(fc, "resolve", no_toolchain):
            for me, other in (("a", "b"), ("b", "a")):
                unit = dict(self.unit, own_tree=own_tree, run=run,
                            env={"ME": me, "OTHER": other, "FLAGS": str(flags)})
                argv, env = fc.stage(unit, self.temp / ("scratch-%s" % own_tree) / me)
                started.append(subprocess.Popen(argv, env=env, cwd=root, stdout=subprocess.DEVNULL,
                                                stderr=subprocess.DEVNULL))
        return [p.wait(timeout=60) for p in started], (root / "src.txt").read_text()

    def test_units_that_change_sources_do_not_see_each_others_changes(self):
        statuses, source = self.two_mutating_units(own_tree=True)
        self.assertEqual((statuses, source), ([0, 0], "original\n"))
        # The control: in one tree, one reads the other's change.
        self.assertNotEqual(self.two_mutating_units(own_tree=False)[0], [0, 0])

    def test_copies_of_a_stopped_run_are_removed_and_a_live_runs_are_not(self):
        ended = subprocess.Popen(["true"])
        ended.wait()
        with mock.patch.object(fc, "ROOT", self.temp / "swept"):
            live = fc.unit_trees(Path("run"))
            stale = live.with_name("%d-run" % ended.pid)
            for tree in (live, stale):
                (tree / "00-unit").mkdir(parents=True)
            fc.sweep_unit_trees()
        self.assertEqual((live.exists(), stale.exists()), (True, False))

    def test_a_second_mutation_run_in_one_checkout_waits_for_the_lock(self):
        root = self.temp / "locked"
        (root / "scripts").mkdir(parents=True)
        (root / ".lake").mkdir()
        shutil.copy(ROOT / "scripts/mutate.sh", root / "scripts")
        env = dict(os.environ, AIR2LEAN_LOCK_WAIT="0")
        env.pop("AIR2LEAN_MUTATE_LOCKED", None)
        run = lambda: subprocess.run(["bash", str(root / "scripts/mutate.sh")], env=env, capture_output=True,
                                     text=True, timeout=60)
        with open(root / ".lake/mutate.lock", "w") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            blocked = run()
        self.assertEqual(blocked.returncode, 1)
        self.assertIn("another mutation run holds", blocked.stderr)
        self.assertNotIn("another mutation run holds", run().stderr)  # free: it goes on

    def test_a_unit_that_rebuilds_a_root_module_fails_the_run(self):
        # The race of 2026-10-20: a unit rebuilt root modules in place while others imported them.
        shared = self.temp / "build"
        (shared / "M").mkdir(parents=True)
        (shared / "M" / "A.olean").write_text("a")
        (shared / "M" / "A.trace").write_text("t")
        (self.hidden / "input").write_text("ok\n")
        self.unit["env"]["SHARED"] = str(shared)
        with mock.patch.object(fc, "SHARED", (self.temp / "root-build", shared)):
            self.assertEqual(self.run_checks()[0], 0)
            self.unit["run"] = 'printf t2 > "$SHARED/M/A.trace"\n'  # an up-to-date check: no race
            self.assertEqual(self.run_checks()[0], 0)
            self.unit["run"] = 'rm "$SHARED/M/A.olean"; printf b > "$SHARED/M/A.olean"\n'
            status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        self.assertIn("build outputs changed while the units ran", err)
        self.assertIn("M/A.olean", err)
        self.assertIn("M.A (written while these ran: synthetic: hidden input)", err)

    def test_a_unit_that_adds_a_root_module_is_named_with_the_module(self):
        shared = self.temp / "build"
        shared.mkdir()
        (self.hidden / "input").write_text("ok\n")
        self.unit["env"]["SHARED"] = str(shared)
        self.unit["run"] = ('echo "✔ [1/2] Built Proofs.New (1.5s)"\nmkdir -p "$SHARED/Proofs"\n'
                            'echo x > "$SHARED/Proofs/New.olean"\n')
        other = dict(self.unit, name="synthetic: bystander", run='echo "Built Proofs.NewOther"\n')
        with mock.patch.object(fc, "SHARED", (shared,)), \
                mock.patch.object(fc, "discover", lambda tree: [dict(other), dict(self.unit)]):
            status, out, err = self.run_checks()
        self.assertEqual(status, 1, out + err)
        self.assertIn("Proofs.New (built by synthetic: hidden input)\n", err)

    def test_the_extractor_is_prepared_before_the_units(self):
        # The race of 2026-11-04: a unit's audit rebuilt tools/Assurance.olean under the others.
        # Its preparation, which may rebuild it, runs before the units, outside the comparison.
        shared = self.temp / "build"
        (shared / "tools").mkdir(parents=True)
        (shared / "tools" / "Assurance.olean").write_text("a")
        (self.hidden / "input").write_text("ok\n")
        marker = self.temp / "unit-ran"
        self.unit["run"] = 'touch "%s"\n' % marker

        def rebuild():
            self.assertFalse(marker.exists(), "a unit ran before the extractor was prepared")
            (shared / "tools" / "Assurance.olean").unlink()
            (shared / "tools" / "Assurance.olean").write_text("b")

        with mock.patch.object(fc, "SHARED", (shared,)), \
                mock.patch.object(fc.assumptions, "prepared_tool", lambda: offline_prepared_tool(rebuild)):
            status, out, err = self.run_checks()
        self.assertEqual(status, 0, out + err)
        self.assertTrue(marker.exists())
        marker.unlink()

        def fail():
            raise RuntimeError("command failed (1): lake --rehash build AssuranceTools assurance")

        # The inputs are the ones just passed (the mock is no input): --rerun runs the unit.
        with mock.patch.object(fc.assumptions, "prepared_tool", lambda: offline_prepared_tool(fail)):
            status, out, err = self.run_checks("--rerun")
        self.assertEqual(status, 1, out + err)
        self.assertIn("FAILED the assurance extractor: command failed", err)
        self.assertFalse(marker.exists(), "a unit ran without a prepared extractor")

    def test_the_replays_are_prepared_before_the_units_in_an_elastic_admission(self):
        # The audits of one run share the replay workspace: four of them spent 834 s of 2159 s
        # waiting for each other's receipts (2026-12-22), written one at a time.
        (self.hidden / "input").write_text("ok\n")
        marker, calls = self.temp / "unit-ran", []
        self.unit["run"] = 'touch "%s"\n' % marker

        def prepare(closures, package, env):
            self.assertFalse(marker.exists(), "a unit ran before the replays were prepared")
            calls.append((closures, package, env))
            return len(closures)

        grant = {"elastic": True, "lock": str(self.temp / "lock")}
        with mock.patch.object(fc, "audit_closures", return_value=[("A", "B")]), \
                mock.patch.object(fc, "lean_processes_env", return_value={"LEAN": "wrapped"}), \
                mock.patch.object(fc.assumptions, "prepare_replays", prepare):
            with mock.patch.object(fc, "elastic_grant", return_value=grant):
                self.assertIsNone(fc.prepare_shared(self.temp / "log", 6, None, [self.unit]))
                self.assertEqual(calls, [([("A", "B")], fc.ROOT / "tests/roadmap",
                                          {"LEAN": "wrapped", "LEAN_NUM_THREADS": "6"})])
                # A failure may concern a module that no audit reaches: the audits decide.
                with mock.patch.object(fc.assumptions, "prepare_replays", side_effect=RuntimeError("killed")), \
                        contextlib.redirect_stdout(io.StringIO()) as out:
                    self.assertIsNone(fc.prepare_shared(self.temp / "log", 6, None, [self.unit]))
                self.assertIn("left to the audits, their preparation failed: killed", out.getvalue())
            # Without processes admitted on their own the audits write them, within their own limits.
            with mock.patch.object(fc, "elastic_grant", return_value=None):
                self.assertIsNone(fc.prepare_shared(self.temp / "log", 6, None, [self.unit]))
        self.assertEqual(len(calls), 1)

    def test_audit_closures_are_the_built_imports_of_each_audited_module(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            package = root / "tests/roadmap"
            built = (root / ".lake/build/lib/lean", package / ".lake/build/lib/lean")
            sources = {"ZigLean/Used.lean": "import Init\nimport ZigLean.Below\n", "ZigLean/Below.lean": "",
                       "ZigLean/Unused.lean": "", "ZigLean/Named.lean": "import ZigLean.Below\n", "tests/roadmap/a/A.lean": "import A.One\nimport Unbuilt\n",
                       "tests/roadmap/a/A/One.lean": "import ZigLean.Used\n", "tests/roadmap/b/B.lean": "",
                       "tests/roadmap/a/check.sh": "# ZigLean.Unused\nmodules=(ZigLean.Named)\n"
                                                    'python3 -B scripts/fixtures.py audit A "${modules[@]}"\n',
                       "tests/roadmap/b/check.sh": "python3 -B scripts/fixtures.py build B\n"}
            for name, text in sources.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            (package / "lakefile.toml").write_text(
                'name = "fixtures"\n[[lean_lib]]\nname = "A"\nsrcDir = "a"\n[[lean_lib]]\nname = "B"\nsrcDir = "b"\n')
            for lib, names in zip(built, (("ZigLean/Used", "ZigLean/Below", "ZigLean/Unused",
                                                "ZigLean/Named"), ("A", "A/One", "B"))):
                for name in names:
                    (lib / name).parent.mkdir(parents=True, exist_ok=True)
                    (lib / (name + ".olean")).write_text("")
            units = [{"checks": ["tests/roadmap/%s/check.sh" % d]} for d in "ab"]
            with mock.patch.object(fc, "ROOT", root), mock.patch.object(fc, "SHARED", built):
                self.assertEqual(fc.audit_closures(units), [
                    ("A", "A.One", "ZigLean.Below", "ZigLean.Used"), ("A.One", "ZigLean.Below", "ZigLean.Used"),
                    ("ZigLean.Below", "ZigLean.Named")])
                self.assertEqual(fc.audit_closures(units[1:]), [])
                self.assertEqual(fc.audit_closures([dict(units[0], error="no toolchain")]), [])

    def test_standalone_selection_still_prepares_extractor_and_runs_the_unit(self):
        (self.hidden / "input").write_text("ok\n")
        self.unit["checks"] = ["tests/roadmap/volatile-effects/check-device.sh"]
        # The check names root modules and has a generated invariant: `shared_build` would build
        # them and the generator with Lake.
        roots = fc.root_build_targets([self.unit])
        self.assertTrue(roots)
        with mock.patch.object(fc, "build_package", side_effect=AssertionError), \
                mock.patch.object(fc, "shared_build", return_value=0) as shared, \
                mock.patch.object(fc.assumptions, "prepared_tool", wraps=offline_prepared_tool) as tool:
            status, out, err = self.run_checks("--only", "volatile-effects")
        self.assertEqual(status, 0, out + err)
        self.assertEqual([call.args[0] for call in shared.call_args_list],
                         [["lake", "build", *roots], fc.invgen.BUILD_COMMAND])
        tool.assert_called_once()
        self.assertEqual(self.runs_of_unit(), 1)
        self.assertIn("shared libraries: none (standalone)", (self.temp / "logs/progress.txt").read_text())
        with mock.patch.object(fc, "build_package", return_value=0) as build, \
                mock.patch.object(fc, "shared_build", return_value=0):
            status, out, err = self.run_checks("--rerun")
        self.assertEqual(status, 0, out + err)
        self.assertEqual(build.call_args.args[1], ())

    def test_the_fixture_package_is_built_before_the_units(self):
        # The race of 2026-11-04 (L8j): a unit rebuilt AuditClaims in the shared fixture package
        # while five other units' audits walked it (a missing AsmTotal.olean, "imported inputs
        # changed"). Every library is built before the units; a failed build stops the run.
        (self.hidden / "input").write_text("ok\n")
        built, marker = self.temp / "fixtures-built", self.temp / "unit-ran"
        self.unit["run"] = '[ -e "%s" ] && touch "%s"\n' % (built, marker)
        with mock.patch.object(fc, "FIXTURE_BUILD", ["sh", "-c", 'touch "%s"' % built]):
            status, out, err = self.run_checks()
        self.assertEqual(status, 0, out + err)
        self.assertTrue(marker.exists())
        marker.unlink()
        with mock.patch.object(fc, "FIXTURE_BUILD", ["sh", "-c", "echo lake failed; exit 1"]):
            status, out, err = self.run_checks("--rerun")
        self.assertEqual(status, 1, out + err)
        self.assertIn("FAILED the proof-fixture package:", err)
        self.assertIn("lake failed", (self.temp / "logs" / "shared-build.log").read_text())
        self.assertFalse(marker.exists(), "a unit ran without the fixture package")

    def test_build_only_samples_after_admission_and_preserves_explicit_count(self):
        with mock.patch.object(fc, "build_package", return_value=0) as build, \
                mock.patch.object(fc.par, "build_workers", return_value=13) as sample:
            for value, expected in [("auto", 13), ("5", 5)]:
                self.assertEqual(fc.main(["--build-lean-threads", value, "--build-only", "SepAuto.WP"]), 0)
                build.assert_called_with(expected, ["SepAuto.WP"])
            sample.assert_called_once_with()

    def test_build_only_uses_one_graph_and_propagates_failure_without_running_units(self):
        with mock.patch.object(fc, "build_package", return_value=7) as build, \
                mock.patch.object(fc, "discover", side_effect=AssertionError):
            self.assertEqual(fc.main(["--build-lean-threads", "12", "--build-only",
                                      "SepAuto.Walk", "SepAuto.WP"]), 7)
            build.assert_called_once_with(12, ["SepAuto.Walk", "SepAuto.WP"])

    def test_the_fixture_package_is_built_by_several_lean_processes_only_when_each_is_admitted(self):
        # With the units' LEAN_NUM_THREADS (1 in the full build) Lake built the package one module
        # at a time. In an elastic admission each Lean process is a sub-admission, so Lake may run
        # --build-lean-threads of them; outside one nothing bounds them: the units' count stays.
        seen = self.temp / "threads"
        build = ["sh", "-c", 'printf %%s "$LEAN_NUM_THREADS" > "%s"' % seen]
        grant = {"lock": "/l/build.lock", "elastic": {"id": "e"}}
        with mock.patch.object(fc, "FIXTURE_BUILD", build), \
                mock.patch.object(fc.assumptions, "prepared_tool", offline_prepared_tool), \
                mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "1"}):
            with mock.patch.object(fc, "elastic_grant", lambda: grant), \
                    mock.patch.object(fc, "lean_processes_env", lambda grant: dict(os.environ, LEAN="guarded")):
                self.assertIsNone(fc.prepare_shared(self.temp / "a.log", 6))
                self.assertEqual(seen.read_text(), "6")
                self.assertIsNone(fc.prepare_shared(self.temp / "b.log"))
                self.assertEqual(seen.read_text(), "1")
            with mock.patch.object(fc, "elastic_grant", lambda: None):
                self.assertIsNone(fc.prepare_shared(self.temp / "c.log", 6))
                self.assertEqual(seen.read_text(), "1")

    def test_the_units_share_the_runs_toolchain_digest_and_a_change_fails_the_run(self):
        (self.hidden / "input").write_text("ok\n")
        self.unit["run"] = '[ "$AIR2LEAN_TOOLCHAIN_RUNTIME_RUN" = offline-record ]\n'
        self.assertEqual(self.run_checks()[0], 0)
        shutil.rmtree(self.temp / "passes")
        for error in (ValueError("toolchain runtime changed during the run"), OSError("no lake")):
            with mock.patch.object(fc.assumptions, "runtime_run", lambda: offline_runtime_run(error)):
                status, out, err = self.run_checks()
            self.assertEqual(status, 1, out + err)
            self.assertIn("the toolchain runtime: " + str(error), err)
        # The unit itself passed, but its run failed a shared step: no pass is recorded.
        self.assertFalse((self.temp / "passes").exists())


class Workflow(unittest.TestCase):
    """The units of the repository's own workflow (`discover`)."""
    def test_a_step_that_renders_the_same_for_every_row_is_one_unit(self):
        # A job-wide `env` value that depends on the row makes every step of that row a unit of
        # its own: AIR2LEAN_EXAMPLES, set for the whole job, ran five audits twice (2026-12-22).
        for job_id, job in fc.CR.load_workflow(fc.ROOT)["jobs"].items():
            self.assertNotIn("matrix.", json.dumps(job.get("env") or {}),
                             "%s: set it on the steps that read it" % job_id)

    def test_a_step_that_reaches_node_declares_it(self):
        """A host without Node.js refuses the unit at the start, not after its proofs (exit 127)."""
        node = re.compile(r"^\s*node\s|run=\(node\s", re.M)
        scripts = {str(p.relative_to(fc.ROOT)) for p in (fc.ROOT / "tests/roadmap").glob("*/*.sh")
                   if node.search(p.read_text())}
        self.assertIn("tests/roadmap/const-bases/check.sh", scripts)
        for job_id, job in fc.CR.load_workflow(fc.ROOT)["jobs"].items():
            for step in job.get("steps") or []:
                run = str(step.get("run", ""))
                if any(re.search(re.escape(script) + r"[ \t]+--native", run) for script in scripts) \
                        or re.search(r"wasm-correspondence\.py record[^\n]*--target wasm32", run):
                    self.assertIn("node", str((step.get("env") or {}).get("AIR2LEAN_TOOLS", "")),
                                  "%s: %s: AIR2LEAN_TOOLS" % (job_id, step.get("name")))

    def test_a_compiler_outside_the_workspace_is_refused(self):
        """A unit's steps run in a tree of their own: there `$PWD` is not `github.workspace`."""
        def toolchains(run):
            return fc.toolchains({"run": run, "env": {}, "zig": "0.17.1"})
        for prefix in (fc.WS, "$GITHUB_WORKSPACE"):
            self.assertEqual(toolchains('check "%s/host-zig/zig"' % prefix)["stock"], ["0.17.1"])
        for run in ('check "$PWD/host-zig/zig"', "check host-zig/zig", 'check "$PWD/zig-air-0.17.1/bin/zig"'):
            with self.assertRaisesRegex(fc.Unsupported, "not at github.workspace"):
                toolchains(run)

    def test_what_ci_gives_a_step_is_derived_for_the_units(self):
        with mock.patch.object(fc, "HOST", "x86_64-linux"):
            units = fc.discover(fc.Tree())

        def unit(text):
            return next(u for u in units if text in u["name"])
        self.assertTrue(unit("Weak CAS")["package"] and unit("Weak CAS")["generated"])
        self.assertTrue(unit("Tutorials")["generated"])
        self.assertTrue(unit("Performance budget regression gate (portable)")["alone"])
        self.assertTrue(unit("(normalized proofs)")["alone"])
        self.assertFalse(unit("Weak CAS")["alone"] or unit("Weak CAS")["uncached"])
        self.assertTrue(unit("theorem audit receipt")["uncached"])
        self.assertTrue(all(u["own_tree"] == ("Mutation check" in u["name"]) for u in units))
        self.assertEqual(unit("WASM correspondence records")["tools"], ["node"])
        fixture = unit("Callback contracts")
        self.assertFalse(fixture["package"] or fixture["generated"] or fixture["alone"])


class RunInputs(unittest.TestCase):
    """`run_inputs` covers every file of a scratch worktree (ignored ones and every `.lake` too),
    its git state, the toolchain, the stock Zig every unit runs and the environment, but not the
    run's own variables; what it cannot read makes the run unkeyable."""

    def test_every_file_git_state_compiler_and_variable_is_an_input(self):
        with tempfile.TemporaryDirectory() as directory:
            root, sysroot, zig = Path(directory) / "wt", Path(directory) / "lean", Path(directory) / "zig"
            for d in (root, sysroot / "bin", zig / "lib"):
                d.mkdir(parents=True)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            (root / "tracked").write_text("1")
            (root / ".gitignore").write_text(".lake/\nignored\n")
            subprocess.run(["git", "-C", str(root), "add", "tracked", ".gitignore"], check=True)
            (root / "untracked").write_text("1")
            (root / "ignored").write_text("1")
            build = root / "tests/roadmap/.lake/build/lib/lean"
            build.mkdir(parents=True)
            (build / "M.olean").write_text("1")
            (root / ".lake/assurance").mkdir(parents=True)
            (root / "__pycache__").mkdir()
            (sysroot / "bin/lean").write_text("lean")
            (zig / "zig").write_text("zig")
            (zig / "lib/std.zig").write_text("std")
            outside = Path(directory) / "outside"
            outside.write_text("1")
            unit = {"name": "u", "zig": "0.16.0", "toolchains": {"patched": [], "stock": []}}
            with mock.patch.object(fc, "ROOT", root), \
                    mock.patch.object(fc.assumptions, "lake_env", lambda name: str(sysroot)), \
                    mock.patch.object(fc, "resolve", lambda kind, version: zig / "zig"), \
                    mock.patch.dict(os.environ, {"AIR2LEAN_JOBS": "1"}):
                key = lambda: fc.CAS.digest(fc.run_inputs([unit]))
                first = key()
                (root / "__pycache__/m.pyc").write_text("bytecode")  # bytecode: no input
                for variable in ("AIR2LEAN_JOBS", "PWD", "CLAUDE_CODE_SESSION_ID", "WARP_X", "TERM", "TERM_PROGRAM",
                                 "WSL_INTEROP"):
                    os.environ[variable] = "changed"
                self.assertEqual(key(), first)
                git = lambda *args: subprocess.run(["git", "-C", str(root), *args], check=True)
                for change in (lambda: (root / "tracked").write_text("2"),
                               lambda: (root / "untracked").write_text("2"),
                               lambda: (root / "ignored").write_text("2"),
                               lambda: (root / "new").write_text(""),
                               lambda: (build / "M.olean").write_text("2"),
                               lambda: (root / ".lake/assurance/cache.json").write_text("{}"),
                               lambda: git("add", "untracked"),
                               lambda: (root / "link").symlink_to(outside),
                               lambda: outside.write_text("2"),
                               lambda: (sysroot / "bin/lean").write_text("lean2"),
                               lambda: (zig / "lib/std.zig").write_text("std2"),
                               lambda: os.environ.__setitem__("SOME_NEW_VARIABLE", "1"),
                               lambda: os.environ.__setitem__("TERMINFO", "x")):
                    before = key()
                    change()
                    self.assertNotEqual(key(), before)
                with mock.patch.object(fc.assumptions, "lake_env", lambda name: ""), self.assertRaises(fc.Unkeyable):
                    key()

    def test_a_check_scripts_output_roots_are_no_input_but_every_other_file_is(self):
        # What a check writes into the worktree while it runs (check trees, claim reports) is no
        # input, at the start of a run and at its end alike; an edit anywhere else still is one.
        with tempfile.TemporaryDirectory() as directory:
            root, toolchain = Path(directory) / "wt", Path(directory) / "toolchain"
            for d in (root, toolchain / "lib"):
                d.mkdir(parents=True)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            (root / "src").write_text("1")
            (toolchain / "zig").write_text("zig")
            with mock.patch.object(fc, "ROOT", root), \
                    mock.patch.object(fc.assumptions, "lake_env", lambda name: str(toolchain)), \
                    mock.patch.object(fc, "resolve", lambda kind, version: toolchain / "zig"):
                unit = {"name": "u", "zig": "0.16.0", "toolchains": {"patched": [], "stock": []}}
                key = lambda: fc.CAS.digest(fc.run_inputs([unit]))
                first = key()
                for number, output in enumerate(fc.OUTPUT_ROOTS):
                    for name in ("a/b.json", "c"):
                        (root / output / name).parent.mkdir(parents=True, exist_ok=True)
                        (root / output / name).write_text(str(number))
                    self.assertEqual(key(), first, output)
                    (root / output / "c").write_text("again")  # rewritten by the next run
                    self.assertEqual(key(), first, output)
                # Not output roots: a sibling, a path that merely starts like a root, a tracked source.
                for other in (".lake/architecture-audit/other.json", ".lake/check-tree-x/f", ".lake/build/M.olean",
                              "tests/roadmap/.lake/build/M.olean", ".lake/assurance/other.json", "replay/f",
                              "check-tree/f", "src"):
                    before = key()
                    (root / other).parent.mkdir(parents=True, exist_ok=True)
                    (root / other).write_text("edited")
                    self.assertNotEqual(key(), before, other)


if __name__ == "__main__":
    unittest.main()
