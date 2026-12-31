"""scripts/lean-deps.py --files / --elaborate: which Lean files the full build elaborates.

A tiny repository (one library `Lib` with `Lib/A.lean`) stands in for the real one: a file outside
the library that imports only Lean and `Lib` modules is standalone and elaborated; a file with a
fixture's own import is left to its check; an import of a `Lib` module that does not exist (a
renamed or split module, the break of the strength logs after #342) is an error for every file;
a stale cache entry is never hit (the key covers the transitive library sources).
"""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
import par  # noqa: E402  (the module lean-deps.py --elaborate imports)
spec = importlib.util.spec_from_file_location("lean_deps", ROOT / "scripts/lean-deps.py")
ld = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ld)


class TinyRepo(unittest.TestCase):
    """A one-library repository (`Lib/A.lean`, `Lib/B.lean`) that `lean-deps` is pointed at."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.saved = ld.ROOT
        ld.ROOT = self.repo
        self.addCleanup(setattr, ld, "ROOT", self.saved)
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Lib"\n')
        self.write("lean-toolchain", "leanprover/lean4:test\n")
        self.write("Lib/A.lean", "def a := 1\n")
        self.write("Lib/B.lean", "import Lib.A\ndef b := a\n")

    def write(self, name, text):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class Importers(TinyRepo):
    def test_multiple_roots_and_transitive_fixture_users(self):
        self.write("tests/roadmap/lakefile.toml",
                   '[[lean_lib]]\nname="Client"\nsrcDir="check"\nglobs=["Client.+"]\n')
        self.write("tests/roadmap/check/Client/Use.lean", "public import Lib.B\n")
        self.write("tests/roadmap/check/Client/Check.lean", "import Client.Use\n")
        self.write("Lib/Unrelated.lean", "import Lean\n")
        self.assertEqual(ld.importers(["Lib.A", "Lib.B"]),
                         ["Client.Check", "Client.Use", "Lib.A", "Lib.B"])
        self.assertEqual(ld.importers(["Client.Use"]), ["Client.Check", "Client.Use"])
        with self.assertRaisesRegex(ValueError, "Lib.Missing"):
            ld.importers(["Lib.A", "Lib.Missing"])


class Classify(TinyRepo):
    def classify(self):
        subprocess.run(["git", "init", "-q"], cwd=self.repo, check=True)
        subprocess.run(["git", "add", "-A"], cwd=self.repo, check=True)
        return ld.classify()

    def test_standalone_and_fixture(self):
        self.write("t/Log.lean", "import Lib.B\nimport Lean\n")
        self.write("t/Client.lean", "import Lib.A\nimport Fixture.Gen\n")
        self.write("t/NoImports.lean", "def x := 1\n")
        files, errors = self.classify()
        self.assertEqual(files, ["t/Log.lean"])
        self.assertEqual(errors, [])

    def test_missing_library_module_is_an_error_even_for_fixtures(self):
        self.write("t/Log.lean", "import Lib.Gone\n")
        self.write("t/Client.lean", "import Lib.Gone\nimport Fixture.Gen\n")
        files, errors = self.classify()
        self.assertEqual(files, [])
        self.assertEqual(len(errors), 2)
        self.assertTrue(all("Lib.Gone" in e for e in errors))

    def test_key_follows_transitive_library_sources(self):
        self.write("t/Log.lean", "import Lib.B\n")
        toolchain = b"tc"
        before = ld.input_key("t/Log.lean", toolchain, {})
        self.assertEqual(before, ld.input_key("t/Log.lean", toolchain, {}))
        self.write("Lib/A.lean", "def a := 2\n")  # imported by Lib.B, not by the file
        self.assertNotEqual(before, ld.input_key("t/Log.lean", toolchain, {}))
        self.assertNotEqual(before, ld.input_key("t/Log.lean", b"other", {}))

    def test_batch_reads_shared_library_once_and_rechecks_entry_imports(self):
        self.write("t/One.lean", "import Lib.B\n")
        self.write("t/Two.lean", "import Lib.A Lib.B\n")
        memo = {}
        with mock.patch.object(Path, "read_bytes", autospec=True, side_effect=Path.read_bytes) as read:
            for name in ("One", "Two"):
                self.assertEqual(ld.library_closure(f"t/{name}.lean", memo), {"Lib.A", "Lib.B"})
            for name in ("A", "B"):
                self.assertEqual(read.call_args_list.count(mock.call(self.repo / f"Lib/{name}.lean")), 1)
        self.write("t/One.lean", "import Lib.A\n")
        self.assertEqual(ld.library_closure("t/One.lean", memo), {"Lib.A"})

    def test_source_roots_include_explicit_roots_and_glob_prefixes(self):
        self.assertEqual(ld.lib_roots(), {'Lib'})
        self.assertEqual(ld.lib_roots(self.repo, strict_sources=True), {'Lib'})
        self.write('lakefile.toml', '[[lean_lib]]\nname = "OtherTarget"\nroots = ["Lib.B"]\n')
        self.assertEqual(ld.lib_roots(strict_sources=True), {'Lib'})
        self.write('lakefile.toml', '[[lean_lib]]\nname = "OtherTarget"\nroots = ["Lib.B"]\nglobs = ["Other.+"]\n')
        self.assertEqual(ld.lib_roots(strict_sources=True), {'Lib', 'Other'})

    def test_source_roots_reject_decoy_srcdir_and_unbounded_globs(self):
        self.write('external/Lib/A.lean', 'def state := 1\n')
        for config in ('srcDir = "external"\n[[lean_lib]]\nname = "Lib"\n',
                       '[[lean_lib]]\nname = "Lib"\nsrcDir = "external"\n'):
            self.write('lakefile.toml', config)
            with self.assertRaisesRegex(ValueError, 'unsupported Lake srcDir'):
                ld.lib_roots(strict_sources=True)
        self.write('lakefile.toml', '[[lean_lib]]\nname = "Lib"\nglobs = ["*"]\n')
        with self.assertRaisesRegex(ValueError, 'unsupported Lake source glob'):
            ld.lib_roots(strict_sources=True)

    def test_orphan_outputs_are_pruned_and_refused(self):
        # Outputs of a deleted module (Lib.Gone), also in a library with its own srcDir (Fix).
        self.write('lakefile.toml', 'name = "air2lean"\n[[lean_lib]]\nname = "Lib"\n'
                   '[[lean_lib]]\nname = "Fix"\nsrcDir = "fix"\n')
        self.write('fix/Fix/C.lean', 'def c := 1\n')
        self.write('tests/pkg/lakefile.toml', '[[lean_lib]]\nname = "P"\n')  # a second tracked package
        build = self.repo / '.lake/build/lib/lean'
        ir = self.repo / '.lake/build/ir'
        kept = [build / f'{m}{s}' for m in ('Lib/A', 'Lib/B', 'Fix/C') for s in ('.olean', '.trace')]
        kept += [ir / 'Lib.setup.json', ir / 'Lib/A.c.o.export']
        kept += [build / f'air2lean_Lib_A.dylib{s}' for s in ('', '.hash', '.trace')]  # a precompiled module
        gone = [build / f'Lib/Gone{s}' for s in ('.olean', '.olean.hash', '.ilean', '.trace')]
        gone += [ir / 'Lib/Gone.c', ir / 'Lib/Gone.c.o.export.hash']
        own = sorted(gone)
        gone.append(self.repo / 'tests/pkg/.lake/build/lib/lean/P/Gone.olean')
        self.write('Lib.lean', 'import Lib.A\n')
        for path in kept + gone:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b'')
        self.assertEqual(sorted(ld.orphan_outputs(self.repo)), own)
        spec = importlib.util.spec_from_file_location("air2lean_assumptions", ROOT / "scripts/assumptions.py")
        assumptions = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(assumptions)
        self.assertEqual(assumptions.module_needs(['Fix.C', 'Lib.A'], [build.resolve()], [self.repo]),
                         ['@air2lean/+Fix.C:olean', '@air2lean/+Fix.C:depTrace',
                          '@air2lean/+Lib.A:olean', '@air2lean/+Lib.A:depTrace'])
        with self.assertRaisesRegex(ValueError, 'Lib/Gone.olean: compiled module without a source'):
            assumptions.module_needs(['Lib.A', 'Lib.Gone'], [build.resolve()], [self.repo])
        self.classify()  # tracks both lakefiles
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(ld.main(['--prune-orphans']), 0)
        self.assertEqual(out.getvalue().count('removing'), len(gone))
        self.assertTrue(all(p.exists() for p in kept) and not any(p.exists() for p in gone))

    def test_elaborate_names_the_largest_peaks(self):
        # The guard samples the phase's whole tree; the per-file peaks name the file that sized it.
        self.write("t/Small.lean", "import Lib.A\n")
        self.write("t/Big.lean", "import Lib.B\n")
        self.write("assurance/lean-files.json", json.dumps({"reject": []}))
        peaks = {"t/Big.lean": 9770 * 1024, "t/Small.lean": 300 * 1024}

        def fake_run(jobs, workers, out=None, err=None, log_dir=None, stats=None):
            files = [job.argv[-1] for job in jobs]
            stats[:] = [{"status": 0, "elapsed_s": 2.5, "peak_rss_kib": peaks[f], "busy_s": {}} for f in files]
            return [0] * len(files)
        self.enterContext(mock.patch.object(ld, "REGISTRY", self.repo / "assurance/lean-files.json"))
        self.enterContext(mock.patch.object(par, "run", fake_run))
        self.enterContext(mock.patch.dict(os.environ, {"AIR2LEAN_CAS_DIR": str(self.repo / "cas")}))
        self.classify()
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertEqual(ld.elaborate(None, 4000), 0)
        self.assertIn("largest peaks (MiB, wall s): 9770 2.5 t/Big.lean, 300 2.5 t/Small.lean",
                      output.getvalue())
        output = io.StringIO()
        with contextlib.redirect_stdout(output):  # both passes remembered: nothing elaborated
            self.assertEqual(ld.elaborate(None, 4000), 0)
        self.assertNotIn("largest peaks", output.getvalue())

    def test_a_listed_file_must_be_rejected_and_a_fixtures_own_is_not_elaborated_here(self):
        self.write("t/Bad.lean", "import Lib.A\n")
        self.write("fix/Neg.lean", "import Fix.Client\n")
        self.enterContext(mock.patch.object(ld, "ROOT", self.repo))
        self.enterContext(mock.patch.object(ld, "REGISTRY", self.repo / "assurance/lean-files.json"))
        self.enterContext(mock.patch.dict(os.environ, {"AIR2LEAN_CAS_DIR": str(self.repo / "cas")}))
        fails = {"reason": "r", "fails": {"t": ["⊢ False"]}}
        for reject, status, errors in (
                ({"t/Bad.lean": "r", "fix/Neg.lean": fails}, 1, []),
                ({"t/Bad.lean": "r"}, 0, ["t/Bad.lean: checks, but is listed under reject"]),
                ({"t/Bad.lean": "r"}, 137, ["t/Bad.lean: exited 137, not rejected by Lean (listed under reject)"]),
                ({"fix/Neg.lean": "r"}, 0, ["fix/Neg.lean: listed under reject in assurance/lean-files.json but not a "
                                            "standalone file"]),
                ({"t/Bad.lean": fails}, 0, ["t/Bad.lean: a standalone file, so its entry under reject in "
                                            "assurance/lean-files.json is its reason alone"])):
            with self.subTest(reject=reject, status=status):
                shutil.rmtree(self.repo / "cas", ignore_errors=True)
                self.write("assurance/lean-files.json", json.dumps({"reject": reject}))
                ran = []

                def fake_run(jobs, workers, out=None, err=None, log_dir=None, stats=None):
                    ran.extend(job.argv[-1] for job in jobs)
                    return [status] * len(jobs)
                self.classify()
                with mock.patch.object(par, "run", fake_run), contextlib.redirect_stdout(io.StringIO()), \
                        contextlib.redirect_stderr(io.StringIO()) as log:
                    self.assertEqual(ld.elaborate(None, 4000), 1 if errors else 0)
                self.assertEqual(log.getvalue().splitlines(), [f"lean-deps: {e}" for e in errors])
                self.assertEqual(ran, ["t/Bad.lean"])

    def test_elaborate_loads_the_native_code_lake_loads(self):
        # Lib.B is precompiled (as fsym's engine is): a file whose import closure reaches it runs
        # with the libraries `lake setup-file` names for the closure's precompiled modules
        # (`native_code`); a file below it runs with none and asks nothing.
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Lib"\n\n[[lean_lib]]\nname = "Fast"\n'
                                    'roots = ["Lib.B"]\nglobs = ["Lib.B"]\nprecompileModules = true\n')
        self.write("Lib/C.lean", "import Lib.B\n")
        self.write("t/Below.lean", "import Lib.A\n")
        self.write("t/Direct.lean", "import Lib.B\n")
        self.write("t/Through.lean", "import Lib.C\nimport Lean\n")
        self.write("assurance/lean-files.json", json.dumps({"reject": []}))
        option = "--load-dynlib=/x/libFast.so"
        asked, commands = [], {}

        def fake_run(jobs, workers, out=None, err=None, log_dir=None, stats=None):
            commands.update({job.argv[-1]: job.argv for job in jobs})
            stats[:] = [None] * len(jobs)
            return [0] * len(jobs)
        self.enterContext(mock.patch.object(ld, "native_code", lambda mods: asked.append(mods) or [option]))
        self.enterContext(mock.patch.object(ld, "REGISTRY", self.repo / "assurance/lean-files.json"))
        self.enterContext(mock.patch.object(par, "run", fake_run))
        self.enterContext(mock.patch.dict(os.environ, {"AIR2LEAN_CAS_DIR": str(self.repo / "cas"), "LEAN": "lean"}))
        self.classify()
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ld.elaborate(None, 4000), 0)
        self.assertEqual(commands, {"t/Below.lean": ["lake", "env", "lean", "t/Below.lean"],
                                    "t/Direct.lean": ["lake", "env", "lean", option, "t/Direct.lean"],
                                    "t/Through.lean": ["lake", "env", "lean", option, "t/Through.lean"]})
        self.assertEqual(asked, [["Lib.B"], ["Lib.B"]])

    def test_lean_command_loads_the_native_code_of_the_file(self):
        # A check's `lean_cmd`: a work-directory import is not followed, a library import is.
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Lib"\n\n[[lean_lib]]\nname = "Fast"\n'
                                    'roots = ["Lib.B"]\nglobs = ["Lib.B"]\nprecompileModules = true\n')
        self.write("t/Proof.lean", "import Work.Gen\nimport Lib.B\n")
        self.write("t/Gen.lean", "import Lib.A\n")
        option = "--load-dynlib=/x/libFast.so"
        self.enterContext(mock.patch.object(ld, "native_code", lambda mods: [option]))
        self.enterContext(mock.patch.dict(os.environ, {"LEAN": "/g/lean"}))
        self.enterContext(contextlib.chdir(self.repo / "t"))  # paths are the caller's: from t/
        runs = []
        self.enterContext(mock.patch.object(ld.os, "execvp", lambda prog, argv: runs.append(argv)))
        for args in (["-R", "w", "-o", "w/P.olean", "Proof.lean"], ["Gen.lean"],
                     ["--run", "Proof.lean", "x.lean"]):
            ld.main(["--lean", *args])
        self.assertEqual(runs, [["lake", "env", "/g/lean", option, "-R", "w", "-o", "w/P.olean", "Proof.lean"],
                                ["lake", "env", "/g/lean", "Gen.lean"],
                                ["lake", "env", "/g/lean", "--run", "Proof.lean", "x.lean"]])
        self.assertEqual(ld.main(["--lean", "-v"]), 2)

    def fake_lake_query(self, targets):
        # Lake's answers in the tiny repo: transitive imports by the file headers, a library's
        # modules by its globs (as Lake assigns them when the lakefile is well-formed).
        libs = {lib["name"]: lib.get("globs", []) for lib in
                ld.tomllib.loads((self.repo / "lakefile.toml").read_text())["lean_lib"]}
        out = []
        for t in targets:
            name, facet = t.rsplit(":", 1)
            if facet == "modules":
                out.append(self.owned.get(name, libs[name]))
                continue
            seen, todo = set(), sorted(ld.imports(ld.module_file(name)))
            while todo:
                m = todo.pop()
                if m not in seen and ld.module_file(m).is_file():
                    seen.add(m)
                    todo += sorted(ld.imports(ld.module_file(m)))
            out.append(sorted(seen))
        return out

    def test_precompiled_deps_are_the_import_closure(self):
        # docs/build-cache.md#precompiled-fsym: `<P>Deps` holds what P's modules import.
        self.owned = {}
        saved = ld.lake_query
        ld.lake_query = self.fake_lake_query
        self.addCleanup(setattr, ld, "lake_query", saved)
        self.write("Lib/C.lean", "import Lib.B\ndef c := b\n")
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Lib"\n\n[[lean_lib]]\nname = "P"\n'
                   'roots = ["Lib.C"]\nglobs = ["Lib.C"]\nprecompileModules = true\n\n'
                   '[[lean_lib]]\nname = "PDeps"\nroots = ["Lib.C"]\nglobs = []\n')
        self.assertEqual(ld.precompiled_deps(ld.precompiled_libs()), {"PDeps": ["Lib.A", "Lib.B"]})
        self.assertEqual(ld.precompiled(write=False), 1)
        self.assertEqual(ld.precompiled(write=True), 0)
        self.assertEqual(ld.precompiled(write=False), 0)
        self.assertIn('name = "PDeps"\nroots = ["Lib.C"]\nglobs = [\n  "Lib.A",\n  "Lib.B",\n]',
                      (self.repo / "lakefile.toml").read_text())
        self.owned = {"PDeps": ["Lib.A"]}  # Lake hands Lib.B to another library (order, overlap)
        self.assertEqual(ld.precompiled(write=False), 1)
        self.owned = {}
        self.write("Lib/B.lean", "def b := 1\n")  # no longer imports Lib.A: the list is stale
        self.assertEqual(ld.precompiled(write=False), 1)
        text = (self.repo / "lakefile.toml").read_text()
        self.write("lakefile.toml", text.replace('[[lean_lib]]\nname = "PDeps"', '[[lean_lib]]\n# x\nname = "PDeps"'))
        with self.assertRaisesRegex(SystemExit, "needs a library PDeps"):
            ld.precompiled(write=True)  # a layout write cannot edit fails, not loops
        self.write("Lib/C.lean", "import Lib.Gone\n")
        self.write("lakefile.toml", '[[lean_lib]]\nname = "P"\nglobs = ["Lib.Gone"]\nprecompileModules = true\n')
        with self.assertRaisesRegex(SystemExit, "must name existing modules"):
            ld.precompiled_libs()


class RuntimeRoot(TinyRepo):
    """--runtime-root check: no root's closure holds a module above its theory floor."""

    def violations(self, **declaration):
        return ld.runtime_root_violations(
            {"roots": [{"root": "Lib.Root", "theory_floor": ["Lib.Lemmas"], **declaration}]})

    def setUp(self):
        super().setUp()
        self.write("Lib/Lemmas.lean", "import Lib.A\ntheorem t : True := trivial\n")
        self.write("Lib/Proofs.lean", "import Lib.Lemmas\n")
        self.write("Lib/Root.lean", "import Lib.B\nimport Lean\n")

    def test_runtime_closure_without_proof_modules_is_clean(self):
        self.assertEqual(self.violations(), [])

    def test_a_proof_only_module_in_the_closure_is_reported_with_its_chain(self):
        self.write("Lib/B.lean", "import Lib.A\nimport Lib.Proofs\n")
        self.assertEqual(self.violations(),
                         ["proof-only module Lib.Lemmas is reachable from the root Lib.Root: "
                          "Lib.Lemmas <- Lib.Proofs <- Lib.B <- Lib.Root"])

    def test_a_proof_only_module_outside_the_closure_is_fine(self):
        self.write("Lib/Other.lean", "import Lib.Proofs\nimport Lib.Root\n")  # proofs may import the root
        self.assertEqual(self.violations(), [])

    def test_each_root_is_held_to_its_own_floor(self):
        self.write("Lib/Tool.lean", "import Lib.Proofs\n")
        roots = [{"root": "Lib.Root", "theory_floor": ["Lib.Lemmas"]},
                 {"root": "Lib.Tool", "theory_floor": ["Lib.B"]}]
        self.assertEqual(ld.runtime_root_violations({"roots": roots}), [])
        roots[1]["theory_floor"] = ["Lib.Proofs"]
        self.assertEqual(ld.runtime_root_violations({"roots": roots}),
                         ["proof-only module Lib.Proofs is reachable from the root Lib.Tool: "
                          "Lib.Proofs <- Lib.Tool"])

    def test_the_second_root_reaches_its_floor_through_a_chain(self):
        self.write("Lib/Step.lean", "import Lib.A\nimport Lib.Proofs\n")
        self.write("Lib/Tool.lean", "import Lib.B\nimport Lib.Step\n")
        self.assertEqual(
            ld.runtime_root_violations({"roots": [{"root": "Lib.Root", "theory_floor": ["Lib.Lemmas"]},
                                                  {"root": "Lib.Tool", "theory_floor": ["Lib.Lemmas"]}]}),
            ["proof-only module Lib.Lemmas is reachable from the root Lib.Tool: "
             "Lib.Lemmas <- Lib.Proofs <- Lib.Step <- Lib.Tool"])

    def test_malformed_declarations_are_errors(self):
        for roots in (None, [], ["Lib.Root"]):
            self.assertEqual(len(ld.runtime_root_violations({"roots": roots})), 1)
        self.assertEqual(len(self.violations(theory_floor=[])), 1)
        self.assertEqual(len(self.violations(theory_floor=["Lib.Gone"])), 1)
        self.assertEqual(len(self.violations(root="Lib.Gone")), 1)


if __name__ == "__main__":
    unittest.main()
