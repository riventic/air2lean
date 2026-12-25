"""scripts/fixtures.py: module-name ownership and mutant verdicts (docs/build-cache.md#proof-fixtures).

A tiny repository stands in for the real one: a root package `air2lean` with the library `Lib`
and a fixture package `tests/roadmap` that requires it by path. Lake builds its few one-line
modules (seconds), without the shared artifact cache.

- Two libraries with a module of the same name: Lake builds one of them and reports success for
  both (the other is never elaborated), so the build refuses; so it does for a fixture module
  under a root of the root package.
- A mutant is killed only when the module that must fail fails itself: a failed import, a module
  that still builds or a missing expected message is no kill.
"""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location("air2lean_fixtures", ROOT / "scripts/fixtures.py")
fx = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fx)


def without_cache():
    """This environment without the shared artifact cache (the tests' modules stay out of it)."""
    env = {k: v for k, v in os.environ.items() if k != "AIR2LEAN_CAS_DIR" and not k.startswith("LAKE_")}
    return mock.patch.dict(os.environ, env, clear=True)


class Repo(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-fixtures-test.")
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name).resolve()
        shutil.copy(ROOT / "lean-toolchain", self.repo / "lean-toolchain")
        self.write("lakefile.toml", 'name = "air2lean"\n[[lean_lib]]\nname = "Lib"\n')
        self.write("Lib.lean", "def lib : Nat := 1\n")
        self.package = self.repo / "tests/roadmap"
        for patch in (mock.patch.object(fx, "ROOT", self.repo), mock.patch.object(fx, "PACKAGE", self.package),
                      without_cache()):
            patch.start()
            self.addCleanup(patch.stop)

    def write(self, name, text):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def fixtures(self, libs):
        self.write("tests/roadmap/lakefile.toml", 'name = "fixtures"\n[[require]]\nname = "air2lean"\npath = "../.."\n'
                   + "".join(f'[[lean_lib]]\nname = "{n}"\nsrcDir = "{d}"\nglobs = {g}\n' for n, d, g in libs))


class Names(Repo):
    def test_claims_build_includes_unimported_witnesses(self):
        self.write("lakefile.toml", 'name = "air2lean"\n[[lean_lib]]\nname = "ZigLean"\n')
        self.write("ZigLean/Witnesses/More/Proof.lean", "theorem ok : True := trivial\n")
        self.write("tests/roadmap/a/A.lean", "def x := 1\n")
        self.write("tests/roadmap/b/B.lean", "def y := 2\n")
        self.fixtures([("Claims", "a", '["A"]'), ("Other", "b", '["B"]')])
        witness = self.repo / ".lake/build/lib/lean/ZigLean/Witnesses/More/Proof.olean"
        self.assertEqual(fx.build(["Other"]), 0)
        self.assertFalse(witness.exists())
        for targets in (["Claims"], []):
            self.assertEqual(fx.build(targets), 0)
            self.assertTrue(witness.exists())
            witness.unlink()

    def test_same_module_in_two_libraries(self):
        self.write("tests/roadmap/a/Eval.lean", "def x := 1\n")
        self.write("tests/roadmap/b/Eval.lean", 'def y : Nat := "not a Nat"\n')
        self.fixtures([("A", "a", '["Eval"]'), ("B", "b", '["Eval"]')])
        with self.assertRaises(SystemExit) as raised:
            fx.check_names(self.package)
        self.assertIn("module root Eval is in libraries A and B", str(raised.exception))

    def test_root_package_root(self):
        self.write("tests/roadmap/a/Lib/Extra.lean", "def z := 1\n")
        self.fixtures([("A", "a", '["Lib.+"]')])
        with self.assertRaises(SystemExit) as raised:
            fx.check_names(self.package)
        self.assertIn("module root Lib is a root of the root package", str(raised.exception))

    def test_distinct_roots(self):
        self.write("tests/roadmap/a/A/Eval.lean", "def x := 1\n")
        self.write("tests/roadmap/a/Spec.lean", "def s := 1\n")
        self.write("tests/roadmap/b/B/Eval.lean", "def y := 1\n")
        self.fixtures([("A", "a", '["A.+", "Spec"]'), ("B", "b", '["B.+"]')])
        self.assertEqual(fx.check_names(self.package), {"A": ["A.Eval", "Spec"], "B": ["B.Eval"]})
        self.assertEqual(fx.files(self.repo), ["tests/roadmap/a/A/Eval.lean", "tests/roadmap/a/Spec.lean",
                                               "tests/roadmap/b/B/Eval.lean"])

    def test_source_roots_read_globs_as_lake(self):
        # Lake/Config/Glob.lean: `M.+` is M's submodules only, `M.*` M and its submodules.
        for name in ("P", "P/X", "S", "S/Y", "One", "One/Z"):
            self.write(f"tests/roadmap/a/{name}.lean", "def v := 1\n")
        self.fixtures([("A", "a", '["P.+", "S.*", "One"]')])
        modules = ["One", "P.X", "S", "S.Y"]
        self.assertEqual(sorted(fx.check_names(self.package)["A"]), modules)
        self.assertEqual(fx.source_roots(self.repo),
                         {f"tests/roadmap/a/{m.replace('.', '/')}.lean": "tests/roadmap/a" for m in modules})

    def test_library_outside_the_package(self):
        # tests/diff's environment is a library here too: its module's path is the file's own.
        self.write("tests/diff/Env.lean", "def e := 1\n")
        self.fixtures([("Env", "../diff", '["Env"]')])
        self.assertEqual(fx.source_modules(self.repo), {"Env": ("tests/diff/Env.lean", "tests/diff")})
        self.assertEqual(fx.source_roots(self.repo), {"tests/diff/Env.lean": "tests/diff"})


class Mutant(Repo):
    def mutant(self, base, use, expect=()):
        src = self.repo / "src"
        shutil.rmtree(src, ignore_errors=True)
        (src / "Fix").mkdir(parents=True)
        (src / "Fix/Base.lean").write_text(base)
        (src / "Fix/Use.lean").write_text("import Fix.Base\nimport Lib\n" + use)
        return fx.mutant("t", src, ["Fix.Use"], list(expect))

    def test_kill_in_the_module_itself(self):
        self.assertEqual(self.mutant("def base : Nat := 2\n", "example : base = 1 := by decide\n",
                                     ["proved that the proposition"]), 0)

    def test_failed_import_is_no_kill(self):
        self.assertEqual(self.mutant('def base : Nat := "two"\n', "example : base = 1 := by decide\n"), 1)

    def test_still_builds(self):
        self.assertEqual(self.mutant("def base : Nat := 1\n", "example : base = 1 := by decide\n"), 1)

    def test_expected_message_missing(self):
        self.assertEqual(self.mutant("def base : Nat := 2\n", "example : base = 1 := by decide\n",
                                     ["did not evaluate to"]), 1)

    def test_messages_are_located_as_lean_prints_them(self):
        messages = self.repo / "messages.txt"
        src = self.repo / "src/Fix"
        src.mkdir(parents=True)
        (src / "Base.lean").write_text("def base : Nat := 2\n")
        (src / "Use.lean").write_text("import Fix.Base\n\nexample : base = 1 := by decide\n")
        self.assertEqual(fx.mutant("t", src.parent, ["Fix.Use"], [], messages), 0)
        self.assertRegex(messages.read_text(), r"(?m)^src/Fix/Use\.lean:3:\d+: error: ")


class ReusedRejection(Repo):
    """`mutant --reuse` (scripts/rejection/lakefile.lean): Lake keeps the rejection of a module under
    the module's own trace. The verdict is the one without `--reuse`, first run or not."""
    BASE, USE = "def base : Nat := 2\n", "example : base = 1 := by decide\n"

    def mutant(self, base, use, expect=(), reuse=True):
        """The exit code, whether the rejection was a recorded one, and the messages."""
        src = self.repo / "src"
        shutil.rmtree(src, ignore_errors=True)
        (src / "Fix").mkdir(parents=True)
        (src / "Fix/Base.lean").write_text(base)
        (src / "Fix/Use.lean").write_text("import Fix.Base\nimport Lib\n" + use)
        messages = self.repo / "messages.txt"
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = fx.mutant("t", src, ["Fix.Use"], list(expect), messages, reuse)
        located = [line for line in messages.read_text().splitlines() if ": error: " in line]
        return code, "(recorded, same inputs)" in out.getvalue(), located

    def test_same_inputs_give_the_recorded_rejection(self):
        code, recorded, plain = self.mutant(self.BASE, self.USE, reuse=False)
        self.assertEqual((code, recorded, len(plain)), (0, False, 1))
        # The workspace was made without the facet's package: `--reuse` still finds it.
        self.assertEqual(self.mutant(self.BASE, self.USE), (0, False, plain))
        self.assertEqual(self.mutant(self.BASE, self.USE), (0, True, plain))
        # The caller's requirements read the recorded messages on every run.
        self.assertEqual(self.mutant(self.BASE, self.USE, ["did not evaluate to"])[:1], (1,))
        self.assertEqual(self.mutant(self.BASE, self.USE, reuse=False), (0, False, plain))

    def test_a_changed_input_is_elaborated_again(self):
        self.assertEqual(self.mutant(self.BASE, self.USE)[:2], (0, False))
        self.assertEqual(self.mutant("def base : Nat := 3\n", self.USE)[:2], (0, False))  # an import
        self.assertEqual(self.mutant("def base : Nat := 3\n", "\n" + self.USE)[:2], (0, False))  # the source
        self.write("Lib.lean", "def lib : Nat := 7\n")  # a module of the root package
        self.assertEqual(self.mutant("def base : Nat := 3\n", "\n" + self.USE)[:2], (0, False))
        self.assertEqual(self.mutant("def base : Nat := 3\n", "\n" + self.USE)[:2], (0, True))

    def test_changed_rules_leave_no_old_record(self):
        rules = self.repo / "rules/lakefile.lean"
        rules.parent.mkdir()
        shutil.copy(fx.REJECTION_LAKEFILE, rules)
        with mock.patch.object(fx, "REJECTION_LAKEFILE", rules):
            self.assertEqual(self.mutant(self.BASE, self.USE)[:2], (0, False))
            self.assertEqual(self.mutant(self.BASE, self.USE)[:2], (0, True))
            rules.write_text(rules.read_text().replace('["deep recursion"', '["proved that", "deep recursion"'))
            self.assertEqual(self.mutant(self.BASE, self.USE)[:2], (0, False))

    def test_a_recorded_rejection_hides_no_survivor(self):
        for _ in range(2):
            self.assertEqual(self.mutant(self.BASE, self.USE)[0], 0)
        for _ in range(2):  # the proof holds over the changed import; no import is no kill
            self.assertEqual(self.mutant("def base : Nat := 1\n", self.USE)[:2], (1, False))
            self.assertEqual(self.mutant('def base : Nat := "two"\n', self.USE)[:2], (1, False))

    def test_only_a_verdict_of_lean_is_recorded(self):
        exits = "#eval (IO.Process.exit 137 : IO Unit)\n"  # as a Lean killed under memory pressure
        limit = '#eval (throw (IO.userError "(kernel) deep recursion detected") : IO Unit)\n'
        for use in (self.USE + exits, exits, limit):
            first, second = self.mutant(self.BASE, use), self.mutant(self.BASE, use)
            self.assertEqual((first[1], second[1]), (False, False), use)
            self.assertEqual(first, self.mutant(self.BASE, use, reuse=False), use)

    def test_kill_evidence_is_never_a_recorded_rejection(self):
        for _ in range(2):
            self.mutant(self.BASE, self.USE)
        with mock.patch.dict(os.environ, {"AIR2LEAN_MUTATION_KILL_LOG": str(self.repo / "kills.log")}):
            self.assertEqual(self.mutant(self.BASE, self.USE)[:2], (0, False))


class Workspace(Repo):
    """`workspace` builds changed sources under the fixture's module names; `axioms` and `run` read
    its modules, never the fixture package's."""

    def workspace(self, use, targets=()):
        src = self.repo / "src"
        shutil.rmtree(src, ignore_errors=True)
        (src / "Fix").mkdir(parents=True)
        (src / "Fix/Base.lean").write_text("def base : Nat := 2\n")
        (src / "Fix/Use.lean").write_text("import Fix.Base\nimport Lib\n" + use)
        return fx.build_workspace("w", src, list(targets))

    def test_every_module_must_build(self):
        wrong = "theorem two : base = 1 := by decide\n"
        self.assertEqual(self.workspace("theorem two : base = 2 := rfl\n"), 0)
        self.assertEqual(self.workspace(wrong), 1)
        self.assertEqual(self.workspace(wrong, ["Fix.Base"]), 0)
        with self.assertRaises(SystemExit):
            self.workspace(wrong, ["Fix.Gone"])

    def test_a_removed_module_leaves_nothing_to_import(self):
        # The compiled modules are on the workspace's import path, where Lake's build finds them too.
        self.assertEqual(self.workspace("theorem two : base = 2 := rfl\n"), 0)
        src, lib = self.repo / "src", self.package / ".lake/workspaces/w/.lake/build/lib/lean"
        built = (lib / "Fix/Use.olean").stat().st_mtime_ns
        (src / "Other").mkdir()
        (src / "Other/Gen.lean").write_text("def other : Nat := 2\n")
        self.assertEqual(fx.build_workspace("w", src, []), 0)
        shutil.rmtree(src / "Other")
        self.assertEqual(fx.build_workspace("w", src, []), 0)
        self.assertEqual([p.name for p in lib.iterdir()], ["Fix"])
        self.assertEqual((lib / "Fix/Use.olean").stat().st_mtime_ns, built)  # still up to date
        (src / "Fix/Base.lean").unlink()
        self.assertEqual(fx.build_workspace("w", src, []), 1)

    def test_run_reads_the_workspace(self):
        self.write("tests/roadmap/a/Fix/Use.lean", 'def Fix.main : IO Unit := IO.println "package"\n')
        self.fixtures([("A", "a", '["Fix.+"]')])
        self.assertEqual(fx.build(["A"]), 0)
        self.assertEqual(self.workspace('def Fix.main : IO Unit := IO.println "workspace"\n'), 0)
        out = self.repo / "out"
        for package, text in ((None, "package\n"), (self.package / ".lake/workspaces/w", "workspace\n")):
            self.assertEqual(fx.run(out, ["Fix.Use:Fix.main"], package), 0)
            self.assertEqual((out / "Fix.main.txt").read_text(), text)

    def test_axioms(self):
        package = self.package / ".lake/workspaces/w"
        honest = "theorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"
        for text, said in ((honest, "Fix.Use: 1 constants, standard axioms only"),
                           (honest + "theorem bad : base = 1 := sorry\n", "bad (Fix.Use): axioms [sorryAx]"),
                           (honest + "private theorem bad : base = 1 := sorry\n", "bad (Fix.Use): axioms [sorryAx]"),
                           (honest + "def bad : {n : Nat // n = 1} := ⟨base, sorry⟩\n", "bad (Fix.Use): axioms [sorryAx]"),
                           (honest + "theorem eq_1 : base = 1 := sorry\n", "eq_1 (Fix.Use): axioms [sorryAx]"),
                           (honest + "axiom unused : base = 1\n", "unused (Fix.Use): axioms [unused]")):
            with self.subTest(text):
                self.assertEqual(self.workspace(text), 0)
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    status = fx.axioms(["Fix.Use"], package)
                self.assertIn(said, out.getvalue())
                self.assertEqual(status, 0 if text == honest else 1)

    def test_axioms_refuses_a_stale_module(self):
        self.assertEqual(self.workspace("theorem two : base = 2 := rfl\n"), 0)
        package = self.package / ".lake/workspaces/w"
        (package / "src/Fix/Use.lean").write_text("import Fix.Base\ntheorem two : base = 2 := sorry\n")
        self.assertEqual(fx.axioms(["Fix.Use"], package), 1)


class Instance(unittest.TestCase):
    """`fixtures.py instance`: an instance is its primary with whole name components renamed, in
    text and path; a drifted instance, a partial-name match or an absent name fails."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-fixtures-instance-test.")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.primary = self.dir / "Fix/V0_17_1/Model.lean"
        self.primary.parent.mkdir(parents=True)
        self.primary.write_text("import Fix.V0_17_1.Gen\nnamespace Fix.V0_17_1.Model\n"
                                "-- XV0_17_1 V0_17_1x stay\nend Fix.V0_17_1.Model\n")
        self.instance = self.dir / "Fix/V0_14_1/Model.lean"

    def test_write_then_check(self):
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], True), 0)
        self.assertEqual(self.instance.read_text(), "import Fix.V0_14_1.Gen\nnamespace Fix.V0_14_1.Model\n"
                         "-- XV0_17_1 V0_17_1x stay\nend Fix.V0_14_1.Model\n")
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], False), 0)

    def test_dotted_new_nests_namespace_and_directory(self):
        primary = self.dir / "Old/Model.lean"
        primary.parent.mkdir(parents=True)
        primary.write_text("import Old.Gen\nnamespace Old.Model\nend Old.Model\n")
        self.assertEqual(fx.instance(primary, ["Old=Old.V0_17_1"], True), 0)
        self.assertEqual((self.dir / "Old/V0_17_1/Model.lean").read_text(),
                         "import Old.V0_17_1.Gen\nnamespace Old.V0_17_1.Model\nend Old.V0_17_1.Model\n")
        self.assertEqual(fx.instance(primary, ["Old=Old.V0_17_1"], False), 0)
        with self.assertRaises(SystemExit):
            fx.instance(primary, ["Old=Old..V0_17_1"], False)

    def test_drift_fails(self):
        fx.instance(self.primary, ["V0_17_1=V0_14_1"], True)
        self.instance.write_text(self.instance.read_text() + "theorem extra : True := trivial\n")
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], False), 1)

    def test_missing_instance_fails(self):
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], False), 1)

    def test_absent_name_fails(self):
        with self.assertRaises(SystemExit):
            fx.instance(self.primary, ["V0_16_0=V0_14_1"], False)

    def test_primary_naming_a_new_version_is_refused(self):
        # A 0.17.1 model importing the 0.16.0 translation would make every instance agree.
        self.primary.write_text(self.primary.read_text() + "open Fix.V0_14_1\n")
        with self.assertRaisesRegex(SystemExit, "already names V0_14_1"):
            fx.instance(self.primary, ["V0_17_1=V0_14_1"], True)

    def test_identity_is_refused(self):
        with self.assertRaisesRegex(SystemExit, "unchanged"):
            fx.instance(self.primary, ["V0_17_1=V0_17_1"], False)

    def test_chained_substitutions_are_refused(self):
        # V0_17_1 -> Model -> Raw would rename both to Raw; Model is in the primary: refused.
        with self.assertRaisesRegex(SystemExit, "already names Model"):
            fx.instance(self.primary, ["V0_17_1=Model", "Model=Raw"], True)

    def test_expected_values_are_each_instances_own(self):
        # The primary's sibling Expected.lean: each instance needs its own, not the primary's renamed.
        expected = self.primary.with_name("Expected.lean")
        expected.write_text("namespace Fix.V0_17_1.Expected\ndef tag : Nat := 1\nend Fix.V0_17_1.Expected\n")
        self.primary.write_text("import Fix.V0_17_1.Expected\n" + self.primary.read_text())
        own = self.instance.with_name("Expected.lean")
        with self.assertRaisesRegex(SystemExit, "is missing"):
            fx.instance(self.primary, ["V0_17_1=V0_14_1"], True)
        own.parent.mkdir(parents=True, exist_ok=True)
        own.write_text(expected.read_text().replace("V0_17_1", "V0_14_1"))
        with self.assertRaisesRegex(SystemExit, "renamed"):
            fx.instance(self.primary, ["V0_17_1=V0_14_1"], True)
        own.write_text(own.read_text().replace(":= 1", ":= 0"))
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], True), 0)
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], False), 0)

    def test_expected_values_of_another_primary_are_not_read(self):
        # A sibling Expected.lean the primary does not import belongs to another primary.
        self.primary.with_name("Expected.lean").write_text(
            "namespace Fix.V0_17_1.Expected\ndef tag : Nat := 1\nend Fix.V0_17_1.Expected\n")
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], True), 0)
        self.assertEqual(fx.instance(self.primary, ["V0_17_1=V0_14_1"], False), 0)


class Run(Repo):
    def test_runs_built_modules_only(self):
        self.write("tests/roadmap/a/A/Main.lean", 'namespace A\ndef main : IO Unit := IO.println "a line"\nend A\n')
        self.fixtures([("A", "a", '["A.+"]')])
        out = self.repo / "out"
        # Not built yet: the run refuses instead of loading a stale or missing module.
        self.assertEqual(fx.run(out, ["A.Main:A.main"]), 1)
        self.assertEqual(fx.build(["A"]), 0)
        self.assertEqual(fx.run(out, ["A.Main:A.main"]), 0)
        self.assertEqual((out / "A.main.txt").read_text(), "a line\n")
        # A changed source is out of date until it is built again.
        self.write("tests/roadmap/a/A/Main.lean", 'namespace A\ndef main : IO Unit := IO.println "b"\nend A\n')
        self.assertEqual(fx.run(out, ["A.Main:A.main"]), 1)


class RuntimeCommand(unittest.TestCase):
    def test_child_status_and_arguments(self):
        fx.scripts_on_path()
        with without_cache(), mock.patch("assumptions.runtime_run", contextlib.nullcontext), \
                mock.patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 7)) as run:
            self.assertEqual(fx.main(["with-runtime", "bash", "check.sh", "--write"]), 7)
            run.assert_called_once_with(["bash", "check.sh", "--write"])

    def test_changed_runtime_overrides_success(self):
        @contextlib.contextmanager
        def changed():
            yield
            raise ValueError("toolchain runtime changed")

        fx.scripts_on_path()
        errors = io.StringIO()
        with without_cache(), mock.patch("assumptions.runtime_run", changed), \
                mock.patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0)), \
                contextlib.redirect_stderr(errors):
            self.assertEqual(fx.main(["with-runtime", "bash", "check.sh"]), 1)
        self.assertIn("toolchain runtime changed", errors.getvalue())


class Audit(unittest.TestCase):
    """Controls of `fixtures.py audit` against this repository's extractor (tools.Assurance,
    built by scripts/assumptions.py): a Lake-built module with a `sorry` or a non-standard axiom
    is rejected, a missing named theorem too; an honest one passes."""

    def build(self, text):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-fixtures-audit-test.")
        self.addCleanup(tmp.cleanup)
        workspace = Path(tmp.name)
        # The repository's toolchain: outside the checkout elan would pick its default one, and CI
        # installs elan with none (`elan-init --default-toolchain none`), so `lake` failed at once.
        shutil.copy(ROOT / "lean-toolchain", workspace / "lean-toolchain")
        (workspace / "lakefile.toml").write_text(
            f'name = "fixtures"\n[[require]]\nname = "air2lean"\npath = "{ROOT}"\n'
            '[[lean_lib]]\nname = "AuditControl"\n')
        (workspace / "AuditControl.lean").write_text(text)
        with without_cache():
            done = fx.lake(workspace, ["build", "AuditControl"], capture=True)
        self.assertEqual(done.returncode, 0, done.stdout)  # a setup failure shows Lake's output
        return workspace / ".lake/build/lib/lean"

    def test_sorry_is_rejected(self):
        lib = self.build("theorem honest : 1 + 1 = 2 := rfl\ntheorem sorry_control : (1 : Nat) = 2 := sorry\n")
        self.assertEqual(fx.audit(["AuditControl"], ["honest"], None, lib), 1)

    def rejects(self, lib, problem):
        """`audit` of AuditControl fails, and `problem` (`NAME (AuditControl): TRUST_CLASS:`) is one
        of its problems."""
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(fx.audit(["AuditControl"], [], None, lib), 1)
        self.assertIn(problem, err.getvalue())

    def test_project_axiom_is_rejected(self):
        """Also one that no theorem or named declaration reaches: a violation of an audited module."""
        lib = self.build("axiom control_ax : (1 : Nat) = 2\ntheorem axiom_control : (1 : Nat) = 2 := control_ax\n"
                         "axiom unused_ax : (1 : Nat) = 2\n")
        self.rejects(lib, "unused_ax (AuditControl): unexpected-axiom:")

    def test_definition_is_audited(self):
        """A definition whose value carries a proof (as `AllocFba.FBA.ledger`), used by no theorem."""
        lib = self.build("structure Claim where h : (1 : Nat) + 1 = 2\n"
                         "def good_claim : Claim := ⟨rfl⟩\ndef bad_claim : Claim := ⟨sorry⟩\n")
        self.assertEqual(fx.audit(["AuditControl"], ["good_claim", "bad_claim"], None, lib), 1)
        self.assertEqual(fx.audit(["AuditControl"], [], None, lib), 1)  # the sorry, unnamed

    def test_missing_theorem_is_rejected_and_honest_passes(self):
        lib = self.build("theorem honest : 1 + 1 = 2 := rfl\nstructure Claim where h : (1 : Nat) + 1 = 2\n"
                         "def good_claim : Claim := ⟨rfl⟩\n")
        self.assertEqual(fx.audit(["AuditControl"], ["honest", "gone"], None, lib), 1)
        self.assertEqual(fx.audit(["AuditControl"], ["honest", "good_claim"], None, lib), 0)

    def test_unlabeled_float_theorem_is_rejected(self):
        """As the theorem-universe audit: a theorem over the float model needs its label
        (assurance/float-semantics.json); this one has none."""
        self.rejects(self.build("import ZigLean.Float.Value\n"
                                "theorem float_control (x : Zig.F32) : x.bits = x.bits := rfl\n"),
                     "float_control (AuditControl): unlabeled-numerical-theorem:")


class LakeExtraction(unittest.TestCase):
    """`fixtures.py audit` of a package: Lake builds the extractor's driver on the package
    (scripts/assumptions.py --extract-in), so an unchanged audit replays Lake's stored log and a
    changed audited module is extracted again: a sorry added after a pass is rejected."""

    def test_reuse_is_lakes_trace(self):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-fixtures-extraction-test.")
        self.addCleanup(tmp.cleanup)
        package = Path(tmp.name)
        shutil.copy(ROOT / "lean-toolchain", package / "lean-toolchain")
        (package / "lakefile.toml").write_text(
            f'name = "fixtures"\n[[require]]\nname = "air2lean"\npath = "{ROOT}"\n'
            '[[lean_lib]]\nname = "AuditControl"\n')
        source = package / "AuditControl.lean"
        workspace = package / ".lake/extraction"

        def audit(text):
            source.write_text(text)
            with without_cache():
                done = fx.lake(package, ["build", "AuditControl"], capture=True)
                self.assertEqual(done.returncode, 0, done.stdout)
                return fx.audit(["AuditControl"], ["honest"], None, package=package)

        def drivers():
            # One generated workspace per driver (scripts/assumptions.py lake_extraction).
            return sorted(p.relative_to(workspace) for p in workspace.glob("M*/AssuranceExtraction/*.lean"))

        honest = "theorem honest : 1 + 1 = 2 := rfl\n"
        self.assertEqual(audit(honest), 0)
        first = drivers()
        self.assertEqual(len(first), 1)
        olean = workspace / first[0].parts[0] / ".lake/build/lib/lean/AssuranceExtraction" / (first[0].stem + ".olean")
        # The driver's outputs stay out of the package's build directory (the caller's LEAN_PATH).
        self.assertEqual(list((package / ".lake/build/lib/lean").rglob("M*.olean")), [])
        built = olean.stat().st_mtime_ns
        self.assertEqual(audit(honest), 0)  # unchanged: the same driver, replayed, not rebuilt
        self.assertEqual((drivers(), olean.stat().st_mtime_ns), (first, built))
        self.assertEqual(audit(honest + "theorem later : (1 : Nat) = 2 := sorry\n"), 1)
        self.assertNotEqual(olean.stat().st_mtime_ns, built)  # the import changed: extracted again
        self.assertEqual(drivers(), first)


# A theorem added without the kernel (debug.skipKernelTC): Lake builds it, leanchecker rejects it.
UNCHECKED = ("import Lean\nopen Lean Elab Command Term\nelab \"#unchecked\" : command => liftTermElabM do\n"
             "  let type ← elabType (← `((1 : Nat) = 2))\n"
             "  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n"
             "    addDecl (.thmDecl { name := `bad, levelParams := [], type, value := mkConst ``True.intro })\n"
             "#unchecked\n")


class LakeKernelReplay(unittest.TestCase):
    """A module's kernel check as a Lake-built receipt (tools/KernelReplay.lean,
    scripts/assumptions.py lake_kernel_replay) on the package's own lookup path, as a fixture
    Unit audit uses it: an unchanged module's receipt is replayed, a changed module is checked
    again, and a module the kernel rejects keeps a failing receipt, built and replayed alike."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-fixtures-replay-test.")
        self.addCleanup(tmp.cleanup)
        self.package = Path(tmp.name).resolve()
        shutil.copy(ROOT / "lean-toolchain", self.package / "lean-toolchain")
        (self.package / "lakefile.toml").write_text(
            f'name = "fixtures"\n[[require]]\nname = "air2lean"\npath = "{ROOT}"\n'
            '[[lean_lib]]\nname = "AuditControl"\n')
        self.workspace = self.package / ".lake/replay"
        spec = importlib.util.spec_from_file_location("air2lean_assumptions", ROOT / "scripts/assumptions.py")
        self.assumptions = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.assumptions)
        self.sysroot = Path(self.assumptions.lake_env("LEAN_SYSROOT")).resolve()
        self.checker = self.assumptions.file_sha256(self.sysroot / "bin/leanchecker")
        self.runtime = self.assumptions.toolchain_runtime_sha256(self.sysroot)

    def replay(self, text, environment=without_cache):
        """AuditControl's receipt, with `text` as its source, built under `environment`."""
        (self.package / "AuditControl.lean").write_text(text)
        with environment():
            done = fx.lake(self.package, ["build", "AuditControl"], capture=True)
            self.assertEqual(done.returncode, 0, done.stdout)
            lean_path = fx.lake(self.package, ["env", "printenv", "LEAN_PATH"], capture=True).stdout.strip()
            found = self.assumptions.lake_kernel_replay(["AuditControl"], self.package, self.checker,
                                                        self.runtime, lean_path)
        self.assertIsNotNone(found)  # the package's own lookup path: receipts are used
        return found["AuditControl"]

    def test_one_prefix_receipt_replays_unimported_child_and_tracks_its_changes(self):
        parent = self.package / 'AuditControl.lean'
        parent.write_text('theorem parent_ok : True := trivial\n')
        child = self.package / 'AuditControl' / 'Child.lean'
        child.parent.mkdir()
        names = ['AuditControl', 'AuditControl.Child']
        for value in (1, 2):
            child.write_text(f'def childValue : Nat := {value}\n')
            with without_cache():
                done = fx.lake(self.package, ['build', *names], capture=True)
                self.assertEqual(done.returncode, 0, done.stdout)
                path = fx.lake(self.package, ['env', 'printenv', 'LEAN_PATH'], capture=True).stdout.strip()
                found = self.assumptions.lake_kernel_replay(names, self.package, self.checker, self.runtime, path)
            self.assertEqual({m: r['status'] for m, r in found.items()}, dict.fromkeys(names, 'pass'))
            receipts = list((self.workspace / '.lake/build/lib/lean/KernelReplay').glob('*.olean'))
            self.assertEqual(len(receipts), 1)
            stamp = receipts[0].stat().st_mtime_ns
            if value == 1:
                first = stamp
            else:
                self.assertNotEqual(first, stamp)

    def test_prepared_receipts_are_the_ones_an_audit_reads(self):
        # scripts/fixture-checks.py writes the receipts before the units (`prepare_replays`): the
        # audit replays them unchanged, a rejected module's too, and a stale one is written again.
        receipts = self.workspace / ".lake/build/lib/lean/KernelReplay"
        stamps = lambda: {p.name: p.stat().st_mtime_ns for p in receipts.glob("*.olean")}
        for text, status in (("theorem honest : 1 + 1 = 2 := rfl\n", "pass"), (UNCHECKED, "fail")):
            (self.package / "AuditControl.lean").write_text(text)
            with without_cache():
                done = fx.lake(self.package, ["build", "AuditControl"], capture=True)
                self.assertEqual(done.returncode, 0, done.stdout)
                before = stamps()
                self.assertEqual(self.assumptions.prepare_replays([["AuditControl"]], self.package,
                                                                  {"LEAN_NUM_THREADS": "2"}), 1)
            prepared = stamps()
            self.assertNotEqual(prepared, before)  # the source changed: a new check
            self.assertEqual(self.replay(text)["status"], status)
            self.assertEqual(stamps(), prepared)  # replayed by the audit, not checked again

    def test_receipts_are_prepared_for_each_audit_not_for_their_union(self):
        # One audit reaches a module and its prefix, so the prefix's receipt covers both; another
        # reaches the module only and asks for its own. Prepared for the union of the two, only the
        # prefix had one: 155 of 192 receipts of five audits were missing (2026-12-22, `ZigLean`).
        parent, child = names = ["AuditControl", "AuditControl.Child"]
        (self.package / "AuditControl").mkdir()
        (self.package / "AuditControl/Child.lean").write_text("theorem child_ok : True := trivial\n")
        (self.package / "AuditControl.lean").write_text("import AuditControl.Child\n")
        receipts = self.workspace / ".lake/build/lib/lean/KernelReplay"
        stamps = lambda: {p.name: p.stat().st_mtime_ns for p in receipts.glob("*.olean")}
        with without_cache():
            done = fx.lake(self.package, ["build", *names], capture=True)
            self.assertEqual(done.returncode, 0, done.stdout)
            self.assertEqual(self.assumptions.prepare_replays([names, [child]], self.package, {}), 2)
            prepared = stamps()
            path = fx.lake(self.package, ["env", "printenv", "LEAN_PATH"], capture=True).stdout.strip()
            for audit in (names, [child], [parent]):
                found = self.assumptions.lake_kernel_replay(audit, self.package, self.checker, self.runtime, path)
                self.assertEqual({m: r["status"] for m, r in found.items()}, dict.fromkeys(audit, "pass"))
        self.assertEqual(stamps(), prepared)

    def test_prepared_receipts_need_the_toolchains_checker(self):
        overlay = self.package / "sysroot"
        (overlay / "bin").mkdir(parents=True)
        (overlay / "bin/leanchecker").write_text("#!/bin/sh\nexit 0\n")
        with self.assertRaisesRegex(ValueError, "another leanchecker"):
            self.assumptions.prepare_replays([["AuditControl"]], self.package, {"LEAN_SYSROOT": str(overlay)})
        self.assertFalse(self.workspace.exists())

    def test_receipts_are_lakes_trace(self):
        workspace = self.workspace
        receipts = workspace / ".lake/build/lib/lean/KernelReplay"

        def audit(text):
            """0 when the receipt passes, 1 when it records a rejection."""
            return 0 if self.replay(text)["status"] == "pass" else 1

        def built():
            # The receipt of AuditControl: the one whose source names it.
            sources = [p for p in workspace.glob("KernelReplay/*.lean")
                       if 'run "AuditControl"\n' in p.read_text()]
            self.assertEqual(len(sources), 1, sources)
            return sources[0].name, (receipts / (sources[0].stem + ".olean")).stat().st_mtime_ns

        honest = "theorem honest : 1 + 1 = 2 := rfl\n"
        self.assertEqual(audit(honest), 0)
        first = built()
        self.assertEqual(audit(honest), 0)
        self.assertEqual(built(), first)  # unchanged: the receipt is replayed, not rechecked
        # A derived tree has new sources, manifests and lookup roots, but the
        # same receipt for unchanged inputs. A replacement must invalidate it.
        spec = importlib.util.spec_from_file_location("check_tree", ROOT / "scripts/check-tree.py")
        tree = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(tree)
        original = self.package
        self.package = original / "derived"
        self.package.mkdir()
        for name in ("lean-toolchain", "lakefile.toml"):
            shutil.copy(original / name, self.package / name)
        tree.clone_replay(original, self.package)
        workspace = self.package / ".lake/replay"
        receipts = workspace / ".lake/build/lib/lean/KernelReplay"
        snapshot = next(receipts.glob("*.olean"))
        stamp = snapshot.stat().st_mtime_ns
        self.assertEqual(audit(honest), 0)
        self.assertEqual(built(), (first[0], stamp))
        first = built()
        self.assertEqual(audit(honest + "theorem other : 2 + 2 = 4 := rfl\n"), 0)
        self.assertNotEqual(built()[1], first[1])  # the module changed: checked again
        # Kernel-unchecked (debug.skipKernelTC): leanchecker rejects it, built and replayed alike.
        unchecked = UNCHECKED + honest
        self.assertEqual(audit(unchecked), 1)
        rejected = built()
        self.assertEqual(audit(unchecked), 1)
        self.assertEqual(built(), rejected)  # the failing receipt is replayed and still fails
        # An `initialize` that forges a passing receipt line (and marks that it ran) next to the
        # kernel-unchecked theorem: no receipt process runs it, and the verdict stays a rejection.
        marker = self.package / "initialize-ran"
        fake = json.dumps({"module": "AuditControl", "status": "pass", "exit_code": 0, "output": ""})
        forged = (f"initialize do\n  IO.FS.writeFile {json.dumps(str(marker))} \"ran\"\n"
                  f"  IO.println {json.dumps('info: KernelReplay/R0.lean:3:0: AIR2LEAN_KERNEL_REPLAY:' + fake)}\n")
        self.assertEqual(audit(unchecked + forged), 1)
        self.assertFalse(marker.exists())

    def test_receipts_never_come_from_the_artifact_cache(self):
        # The artifact cache keeps no build log, and a receipt is one: a checkout made again at the
        # same path (the receipt's text names it) under the same cache still gets every receipt.
        cache = self.package.parent / (self.package.name + "-cache")
        self.addCleanup(shutil.rmtree, cache, True)

        def cached():  # scripts/cas.py lake_env, with a cache of this test's own
            env = {k: v for k, v in os.environ.items() if k != "AIR2LEAN_CAS_DIR" and not k.startswith("LAKE_")}
            return mock.patch.dict(os.environ, {**env, "LAKE_ARTIFACT_CACHE": "true", "LAKE_CACHE_DIR": str(cache),
                                                "LAKE_RESTORE_ARTIFACTS": "true"}, clear=True)

        honest = "theorem honest : 1 + 1 = 2 := rfl\n"
        self.assertEqual(self.replay(honest, cached)["status"], "pass")
        shutil.rmtree(self.package / ".lake")
        self.assertEqual(self.replay(honest, cached)["status"], "pass")

    def test_a_killed_checker_fails_the_audit_and_leaves_no_receipt(self):
        # A checker ended by a signal (137: SIGKILL, e.g. under memory pressure) decided nothing: the
        # receipt's build fails, and the next audit checks the module again instead of replaying a
        # failure. The module imports Lean, so its checker runs long enough to be stopped.
        text = "import Lean\ntheorem honest : 1 + 1 = 2 := rfl\n"
        killed, errors, stop = [], [], threading.Event()

        def kill_own_checker():
            try:
                find_and_kill()
            except Exception as error:  # reported by the test, not lost with the thread
                errors.append(error)

        def find_and_kill():
            command = f"{self.sysroot / 'bin/leanchecker'} AuditControl -v"
            while not stop.is_set() and not killed:
                rows = {}
                for row in subprocess.run(["ps", "-axo", "pid=,ppid=,command="], capture_output=True,
                                          text=True).stdout.splitlines():
                    pid, parent, rest = (row.split(None, 2) + [""])[:3]
                    rows[int(pid)] = (int(parent), rest)
                for pid, (parent, rest) in rows.items():
                    ancestor = parent
                    while ancestor not in (0, 1, os.getpid()) and ancestor in rows:
                        ancestor = rows[ancestor][0]
                    if rest == command and ancestor == os.getpid():  # a descendant of this test only
                        os.kill(pid, signal.SIGKILL)
                        killed.append(pid)
                time.sleep(0.05)

        killer = threading.Thread(target=kill_own_checker)
        killer.start()
        try:
            with mock.patch("sys.stderr"), self.assertRaisesRegex(RuntimeError, "receipt build failed"):
                self.replay(text)
        finally:
            stop.set()
            killer.join()
        self.assertEqual(errors, [])
        self.assertTrue(killed)
        self.assertEqual(self.replay(text)["status"], "pass")


class ReplayFreshness(unittest.TestCase):
    """scripts/assumptions.py replay_and_freshness: `leanchecker Lib` checks every olean below
    `Lib` (`checked_modules`), also `Lib.Extra`, which `Lib` does not import. A stale one fails
    the trace check before the compiled inputs are bound, rather than being checked as it is or
    rebuilt by a Lake receipt during the replay (which then failed with "canonical Lake compiled
    inputs changed during kernel replay"). An orphan one (no source) fails there too."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="air2lean-replay-freshness-test.")
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name).resolve()
        shutil.copy(ROOT / "lean-toolchain", self.repo / "lean-toolchain")
        (self.repo / "lakefile.toml").write_text('name = "air2lean"\n[[lean_lib]]\nname = "Lib"\n')
        (self.repo / "Lib.lean").write_text("def lib : Nat := 1\n")
        (self.repo / "Lib").mkdir()
        self.extra = self.repo / "Lib/Extra.lean"
        self.extra.write_text("def extra : Nat := 1\n")
        spec = importlib.util.spec_from_file_location("air2lean_assumptions", ROOT / "scripts/assumptions.py")
        self.assumptions = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.assumptions)
        for patch in (mock.patch.object(self.assumptions, "ROOT", self.repo),
                      mock.patch.object(self.assumptions, "LAKE_ROOTS", ("Lib",)), without_cache()):
            patch.start()
            self.addCleanup(patch.stop)
        self.build("Lib", "Lib.Extra")

    def build(self, *modules):
        done = fx.lake(self.repo, ["build", *modules], capture=True)
        self.assertEqual(done.returncode, 0, done.stdout)

    def audit(self):
        sysroot = Path(self.assumptions.lake_env("LEAN_SYSROOT")).resolve()
        raw = {"extractor": {"lean_sysroot": str(sysroot),
                             "toolchain_runtime_sha256": self.assumptions.toolchain_runtime_sha256(sysroot)},
               "nodes": [], "modules": ["Lib"]}
        freshness = self.assumptions.replay_and_freshness(raw)
        return raw["kernel_replay"]["status"], freshness["lake_trace_check"]["status"]

    def test_stale_olean_below_an_audited_module_fails_before_the_replay(self):
        self.assertEqual(self.audit(), ("pass", "up-to-date"))
        self.extra.write_text("def extra : Nat := 2\n")  # Lib.Extra's olean is now stale
        olean = self.repo / ".lake/build/lib/lean/Lib/Extra.olean"
        before = olean.read_bytes()
        with mock.patch("sys.stderr"), self.assertRaisesRegex(RuntimeError, "--no-build .*Lib.Extra"):
            self.audit()
        self.assertEqual(olean.read_bytes(), before)  # the audit built nothing
        self.build("Lib.Extra")
        self.assertEqual(self.audit(), ("pass", "up-to-date"))

    def test_orphan_olean_below_an_audited_module_fails_before_the_replay(self):
        self.extra.unlink()  # Lib.Extra's olean has no source any more: Lake cannot build it
        with self.assertRaisesRegex(ValueError, "Lib/Extra.olean: compiled module without a source"):
            self.audit()


if __name__ == "__main__":
    unittest.main()
