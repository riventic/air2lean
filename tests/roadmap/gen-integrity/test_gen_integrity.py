#!/usr/bin/env python3
"""Generated-module integrity gate: synthetic fail-closed fixtures with a stub translator. The
real repository is checked by `scripts/gen-integrity.py check` itself (CI, scripts/preflight.sh)."""
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("gen_integrity", ROOT / "scripts/gen-integrity.py")
gi = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(gi)

# Stub translator: the output is `def <name> := 0` per AIR function, in name order, after a
# profile record whose zig_version is the input's; it prints errors as the real one does.
STUB = """\
import json, sys
from pathlib import Path
air, out = Path(sys.argv[1]), Path(sys.argv[3])
docs = [json.loads(p.read_text()) for p in sorted(air.glob('*.json'))]
if len({d['zig_version'] for d in docs}) > 1:
    sys.exit("mixed AIR profiles: field 'zig_version' differs")
header = '-- air2lean-profile: {}\\n'.format(json.dumps(dict(stub=docs[0]['zig_version']))) if docs else ''
namespace = sys.argv[sys.argv.index('--namespace') + 1] if '--namespace' in sys.argv else ''
output = header + 'import ZigLean\\n' + (f'namespace {namespace}\\n' if namespace else '')
output += ''.join(f"def {d['name'].replace('.', '_')} := 0\\n" for d in sorted(docs, key=lambda d: d['name']))
output += f'end {namespace}\\n' if namespace else ''
if '--canon-certificate-with-source' in sys.argv:
    print(json.dumps(dict(kind='canon-debug-native-binding', version=1, functions=len(docs), changed=True)))
    sys.stdout.write(output)
else:
    out.write_text(output)
if '--canon-trace-json' in sys.argv:
    # Every function is changed by every rewrite except $STUB_UNFIRED.
    import os
    rewrites = ['sinkPastChecks', 'renumber']
    fired = [r for r in rewrites if r != os.environ.get('STUB_UNFIRED')]
    trace = dict(rewrites=rewrites, functions=[dict(name=d['name'], fired=fired) for d in docs])
    Path(sys.argv[sys.argv.index('--canon-trace-json') + 1]).write_text(json.dumps(trace))
"""


def air(name, version="0.16.0", schema=11):
    return json.dumps(dict(schema=schema, zig_version=version, name=name, body=[]))


def profile(version, target="x86_64-linux-gnu"):
    """A toy profile that `profile_for_air` accepts: the features are the ones it requires of the
    architecture, read from its own table."""
    arch = target.split("-", 1)[0]
    return dict(name="abi64-le-v1", zig_version=version, target_triple=target,
                pointer_bits=64, endian="little", abi=target.rsplit("-", 1)[1],
                backend="stage2_llvm", cpu=arch,
                features=list(gi.generated_helpers()["REQUIRED_FEATURES"].get(arch, ())),
                build_mode="ReleaseSafe", float_mode="per-instruction", error_set_bits=16,
                error_layout="type-table", error_tracing=False, export_stage="analyzed-air")


def exported(name, version, target="x86_64-linux-gnu"):
    """A function of one schema-12 export of `version` on `target`."""
    return json.dumps(dict(schema=12, zig_version=version, name=name, body=[], profile=profile(version, target)))


class Fixture:
    def __init__(self, base):
        self.root = base / "repo"
        self.translator = base / "air2lean"
        self.translator.write_text(f"#!{sys.executable}\n{STUB}")
        self.translator.chmod(0o755)
        # Every example is a case family: each golden is one schema-12 export of its version (the
        # 0.16.0 overlay replaces every function of the shared directory, the anonymous ones by
        # their normalized identity), as its namespaced case requires.
        self.files = {
            "compatibility.json": json.dumps({"zig": {"versions": [{"version": "0.16.0"}, {"version": "0.15.2"}]}}),
            "examples/demo/demo.zig": "",
            "tests/golden/demo/air/demo.f.json": exported("demo.f", "0.15.2"),
            "tests/golden/demo/air/math.sub__anon_7.json": exported("math.sub__anon_7", "0.15.2"),
            "tests/golden/demo/air/math.sub__anon_9.json": exported("math.sub__anon_9", "0.15.2"),
            "tests/golden/0.16.0/demo/air-linux/demo.f.json": exported("demo.f", "0.16.0"),
            "tests/golden/0.16.0/demo/air-linux/math.sub__anon_12.json": exported("math.sub__anon_12", "0.16.0"),
            "Proofs/Demo/Gen.lean": "import ZigLean\ndef demo_f := 0\ndef math_sub__anon_12 := 0\n",
            "tests/golden/0.15.2/demo/Gen.lean":
                "import ZigLean\ndef demo_f := 0\ndef math_sub__anon_7 := 0\ndef math_sub__anon_9 := 0\n",
        }
        for rel, text in self.files.items():
            self.write(rel, text)
        self.git("init", "-q")
        self.git("add", "-A")

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)

    def run(self, *argv):
        err, out = io.StringIO(), io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(out):
            status = gi.main([*argv, "--translator", str(self.translator)] if argv[0] != "list" else list(argv))
        return status, out.getvalue(), err.getvalue()


class SyntheticTests(unittest.TestCase):
    def test_os_flags_replace_default_admissions_without_leaking_to_other_hosts(self):
        shutil.rmtree(self.fx.root / "tests/golden")
        for rel, text in {
            "examples/demo/zig-versions": "0.17.1",
            "examples/demo/translate.args": "--float-semantics compiler-rt --assume-no-libc",
            "examples/demo/translate-darwin.args": "--float-semantics compiler-rt",
            "tests/golden/0.17.1/demo/air-darwin/one.json": "",
            "tests/golden/0.17.1/demo/air-darwin-arm64/one.json": "",
            "tests/golden/0.17.1/demo/air-linux-aarch64/one.json": "",
        }.items():
            self.fx.write(rel, text)
        cases = {host: args[4:] for _, _, host, args in gi.golden_profiles()}
        common = ["--float-semantics", "compiler-rt"]
        linux = common + ["--assume-no-libc"]
        self.assertEqual(cases, {"darwin": common, "darwin-arm64": common,
                                 "linux": linux, "linux-aarch64": linux})

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.temp.name))
        self.saved = gi.ROOT, gi.FIXTURES, gi.EXCEPTIONS
        gi.ROOT, gi.FIXTURES, gi.EXCEPTIONS = self.fx.root, [], {}
        status, _, err = self.fx.run("write")
        self.assertEqual(status, 0, err)
        self.fx.git("add", "-A")

    def tearDown(self):
        gi.ROOT, gi.FIXTURES, gi.EXCEPTIONS = self.saved
        self.temp.cleanup()

    def assertFails(self, fragment, *argv):
        status, _, err = self.fx.run(*(argv or ("check",)))
        self.assertEqual(status, 1, err)
        self.assertIn(fragment, err)

    def test_overlays_replace_every_instance_and_pass(self):
        status, _, err = self.fx.run("check")
        self.assertEqual(status, 0, err)
        self.assertIn("ok demo 0.16.0 linux: Proofs/Demo/Gen.lean", err)
        self.assertIn("ok demo 0.15.2 linux: tests/golden/0.15.2/demo/Gen.lean", err)

    def test_parallel_write_translates_once_per_index_and_rechecks_in_order(self):
        cases = gi.all_cases()
        barrier = threading.Barrier(2, timeout=15)
        seen = []
        output = gi.Translator.output

        def measure(translator, index, case):
            if index not in translator.done:
                seen.append(index)
                if index < 2:
                    barrier.wait()
            return output(translator, index, case)

        (self.fx.root / cases[0].path).write_text("stale")
        with mock.patch.dict(os.environ, AIR2LEAN_JOBS="2"), mock.patch.object(gi.Translator, "output", measure):
            status, _, log = self.fx.run("write")
        self.assertEqual(status, 0, log)
        self.assertEqual(sorted(seen), list(range(len(cases))))
        self.assertEqual([line for line in log.splitlines() if line.startswith("ok ")],
                         [f"ok {case.label}: {case.path}" for case in cases])

    def test_parallel_failure_cannot_publish_a_partial_translation(self):
        case = gi.all_cases()[0]
        path = self.fx.root / case.path
        before = path.read_bytes()
        output = gi.Translator.output

        def fail(translator, index, selected):
            if index == 0 and index not in translator.done:
                raise ValueError("invalid translation trace")
            return output(translator, index, selected)

        with mock.patch.dict(os.environ, AIR2LEAN_JOBS="3"), mock.patch.object(gi.Translator, "output", fail):
            self.assertFails("invalid translation trace", "write")
        self.assertEqual(path.read_bytes(), before)

    def host_cases(self):
        """Zig 0.15.2 alone, with an export for each of three hosts: its namespaced cases."""
        self.fx.write("examples/demo/zig-versions", "0.15.2\n")
        shutil.rmtree(self.fx.root / "tests/golden/0.16.0/demo")
        (self.fx.root / "tests/golden/0.15.2/demo/Gen.lean").unlink()
        # A complete toy export for each host, rather than a legacy mixed-profile overlay.
        for path in (self.fx.root / "tests/golden/demo/air").glob("*.json"):
            doc = json.loads(path.read_text())
            doc.update(schema=12, zig_version="0.15.2", profile=profile("0.15.2"))
            path.write_text(json.dumps(doc))
            for host, target in (("darwin", "aarch64-macos-none"), ("linux-aarch64", "aarch64-linux-gnu")):
                other = dict(doc, profile=profile("0.15.2", target))
                self.fx.write(f"tests/golden/0.15.2/demo/air-{host}/{path.name}", json.dumps(other))
        for stale in (self.fx.root / "Proofs/Demo/Gen").glob("V0_16_0"):
            shutil.rmtree(stale)  # 0.16.0 is no longer supported: its case goes with it
        status, _, err = self.fx.run("write")
        self.assertEqual(status, 0, err)
        self.fx.git("add", "-A")
        return [case for case in gi.all_cases() if case.namespaced]

    def test_open_fixture_cases_cover_supported_versions_using_the_public_options(self):
        goldens = self.host_cases()
        public = "Proofs/Demo/Open.lean"
        self.fx.write(public, "")
        args = ["--namespace", "Demo.Open", "--prefix", "demo.", "--allocator-model", "translated"]
        gi.FIXTURES.append((public, "tests/roadmap/interfaces/air/0.16.0/demo", args, "exact"))
        for version in ("0.15.2", "0.16.0"):
            directory = f"tests/roadmap/interfaces/air/{version}/demo"
            doc = dict(schema=12, zig_version=version, name="demo.f", profile=profile(version))
            self.fx.write(f"{directory}/f.json", json.dumps(doc))
        status, _, err = self.fx.run("write")
        self.assertEqual(status, 0, err)
        cases = [c for c in gi.all_cases() if c.namespaced and c.stream == "Open"]
        self.assertEqual({c.version for c in cases}, {"0.15.2", "0.16.0"})
        aggregate = (self.fx.root / "Proofs/Demo/Cases.lean").read_text()
        for case in cases + goldens:
            self.assertIn("import " + case.path[:-5].replace("/", "."), aggregate)
        for case in cases:
            self.assertEqual(case.args[2:], args[2:])
            self.assertTrue(case.args[1].startswith("Demo.Open.V"))
        self.assertEqual(self.fx.run("case-check")[0], 0)
        (cases[0].dirs[0] / "f.json").write_text(air("demo.f"))
        self.assertFails("legacy downgrade refused", "case-check")
        shutil.rmtree(cases[0].dirs[0])
        self.assertFails("AIR input missing", "case-coverage")
        # Without its public module the interface cases are not expected: their outputs are extra.
        (self.fx.root / public).unlink()
        self.assertFails("Proofs/Demo/Open/V0_16_0/H_6c696e7578/Gen.lean: orphan or extra case-family output",
                         "case-coverage")

    def test_complete_family_outputs_have_disjoint_namespaces_and_duplicate_short_names(self):
        cases = self.host_cases()
        self.assertEqual({(c.version, c.host) for c in cases}, {
            ("0.15.2", "linux"), ("0.15.2", "darwin"), ("0.15.2", "linux-aarch64")})
        namespaces = {c.args[c.args.index("--namespace") + 1] for c in cases}
        self.assertEqual(len(namespaces), 3)
        for case in cases:
            text = (self.fx.root / case.path).read_text()
            namespace = case.args[case.args.index("--namespace") + 1]
            self.assertIn(f"namespace {namespace}\n", text)
            self.assertIn("def demo_f := 0\n", text)  # the same short name in every separate API
            self.assertEqual(case.args[case.args.index("--prefix") + 1], "demo.")
        aggregate = (self.fx.root / "Proofs/Demo/Cases.lean").read_text()
        self.assertEqual(sum(line.startswith("import ") for line in aggregate.splitlines()), 3)
        status, out, err = self.fx.run("case-check")
        self.assertEqual(status, 0, err)
        self.assertEqual(out, "Proofs.Demo.Cases\n")

    def test_missing_case_and_aggregate_import_fail_with_case_identity(self):
        case = self.host_cases()[0]
        (self.fx.root / case.path).unlink()
        self.assertFails(case.path, "case-coverage")
        self.assertEqual(self.fx.run("write")[0], 0)
        path = self.fx.root / "Proofs/Demo/Cases.lean"
        path.write_text(path.read_text().splitlines()[0] + "\n")
        status, _, err = self.fx.run("case-targets")
        self.assertEqual(status, 1, err)
        self.assertIn("missing or changed complete case imports", err)
        self.assertIn(case.label, err)

    def test_inactive_case_body_and_profile_are_checked_without_a_selector(self):
        case = next(c for c in self.host_cases() if c.host == "darwin")
        path = self.fx.root / case.path
        original = path.read_bytes()
        path.write_bytes(original + b"def extra := 1\n")
        self.assertFails(case.label, "case-check")
        path.write_bytes(original.replace(b'"0.15.2"', b'"0.17.1"', 1))
        self.assertFails(case.label, "case-check")
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            gi.main(["case-check", "--only", "linux"])
        self.assertEqual(error.exception.code, 2)

    def test_deleting_generation_entry_and_its_output_cannot_delete_golden_expectation(self):
        cases = self.host_cases()
        omitted = next(case for case in cases if case.host == "darwin")
        remaining = [case for case in cases if case != omitted]
        (self.fx.root / omitted.path).unlink()
        aggregate = self.fx.root / "Proofs/Demo/Cases.lean"
        omitted_import = "import " + omitted.path[:-5].replace("/", ".")
        aggregate.write_text("\n".join(line for line in aggregate.read_text().splitlines()
                                       if line != omitted_import) + "\n")
        # Simulate removal from the producer mapping, without changing the golden universe.
        with mock.patch.object(gi, "namespaced_cases", return_value=remaining):
            status, _, err = self.fx.run("case-coverage")
        self.assertEqual(status, 1, err)
        self.assertIn(omitted.label, err)
        self.assertIn("supported golden case has no namespaced retranslation rule", err)
        self.assertIn("missing or changed complete case imports", err)

    def test_changed_inactive_air_and_new_older_version_cannot_disappear(self):
        self.host_cases()
        self.fx.write("tests/golden/0.15.2/demo/air-darwin/demo.new.json", air("demo.new", "0.15.2"))
        self.assertFails("demo 0.15.2 darwin namespaced", "case-check")
        self.fx.write("examples/demo/zig-versions", "0.15.2\n0.14.1\n")
        self.assertFails("demo 0.14.1 linux namespaced", "case-coverage")

    def test_recorded_older_golden_survives_deleted_version_selection(self):
        self.host_cases()
        self.fx.write("tests/golden/0.14.1/demo/air-linux/demo.f.json", air("demo.f", "0.14.1"))
        self.assertFails("demo 0.14.1 linux namespaced", "case-coverage")

    def test_inconsistent_case_profile_cannot_downgrade_to_legacy_during_write(self):
        case = next(c for c in self.host_cases() if c.host == "darwin")
        path = self.fx.root / case.path
        before = path.read_bytes()
        air_path = self.fx.root / "tests/golden/0.15.2/demo/air-darwin/demo.f.json"
        doc = json.loads(air_path.read_text())
        doc["profile"]["target_triple"] = "x86_64-linux"
        air_path.write_text(json.dumps(doc))
        self.assertFails("legacy downgrade refused", "write")
        self.assertEqual(path.read_bytes(), before)

    def test_uniform_wrong_host_refuses_translation_and_preserves_case(self):
        case = next(c for c in self.host_cases() if c.host == "darwin")
        path = self.fx.root / case.path
        before = path.read_bytes()
        for air_path in (self.fx.root / "tests/golden/0.15.2/demo/air-darwin").glob("*.json"):
            doc = json.loads(air_path.read_text())
            doc["profile"] = profile("0.15.2")
            air_path.write_text(json.dumps(doc))
        with tempfile.TemporaryDirectory() as work:
            translator = gi.Translator(str(self.fx.translator), work)
            with mock.patch.object(gi.subprocess, "run") as run:
                with self.assertRaisesRegex(ValueError, "0.15.2 darwin.*does not match golden host"):
                    translator.output(0, case)
                run.assert_not_called()
        self.assertFails("0.15.2 darwin", "write", "--only", case.label)
        self.assertEqual(path.read_bytes(), before)

    def test_uniform_wrong_arch_refuses_namespaced_write(self):
        case = next(c for c in self.host_cases() if c.host == "linux-aarch64")
        path = self.fx.root / case.path
        before = path.read_bytes()
        for air_path in (self.fx.root / "tests/golden/0.15.2/demo/air-linux-aarch64").glob("*.json"):
            doc = json.loads(air_path.read_text())
            doc["profile"] = profile("0.15.2")
            air_path.write_text(json.dumps(doc))
        self.assertFails("linux-aarch64: actual profile x86_64-linux-gnu", "write", "--only", case.label)
        self.assertEqual(path.read_bytes(), before)

    def test_namespaced_profile_uses_existing_full_profile_validation(self):
        self.host_cases()
        for field, value, error in (("backend", None, "exactly the supported profile fields"),
                                    ("pointer_bits", 32, "incompatible target profile"),
                                    ("abi", "none", "outside the supported model ABI scope")):
            with self.subTest(field=field):
                for air_path in (self.fx.root / "tests/golden/demo/air").glob("*.json"):
                    doc = json.loads(air_path.read_text())
                    doc["profile"] = profile("0.15.2")
                    if value is None:
                        del doc["profile"][field]
                    else:
                        doc["profile"][field] = value
                    air_path.write_text(json.dumps(doc))
                self.assertFails(error, "case-check")

    def test_namespaced_composition_preserves_actual_profile_for_host_spellings(self):
        for host, target in (("linux", "x86_64-linux-gnu"),
                             ("linux-aarch64", "aarch64-linux-gnu"),
                             ("linux-amd64", "x86_64-linux-gnu"),
                             ("darwin", "aarch64-macos-none"),
                             ("darwin-arm64", "aarch64-macos-none")):
            with self.subTest(host=host), tempfile.TemporaryDirectory() as work:
                source, output = Path(work) / "air", Path(work) / "output"
                source.mkdir()
                output.mkdir()
                doc = json.loads(air("demo.f", "0.17.1", 12))
                doc["profile"] = profile("0.17.1", target)
                (source / "demo.f.json").write_text(json.dumps(doc))
                gi.compose([source], output, "0.17.1", require_profile=True, host=host)
                self.assertEqual(json.loads((output / "demo.f.json").read_text()), doc)

    def test_kept_profile_must_be_the_golden_hosts_target(self):
        # A bare `linux` host is x86_64-linux and `darwin` aarch64-macos
        # (docs/architecture-audit/golden-host.md: a Mac export filed as the linux golden).
        for host, target, namespaced in (("linux", "aarch64-macos-none", False),
                                         ("linux", "aarch64-macos-none", True),
                                         ("linux", "aarch64-linux-gnu", False),
                                         ("linux", "aarch64-linux-gnu", True),
                                         ("darwin", "x86_64-linux-gnu", False),
                                         ("linux-aarch64", "x86_64-linux-gnu", False)):
            with self.subTest(host=host, target=target, namespaced=namespaced), \
                    tempfile.TemporaryDirectory() as work:
                source, output = Path(work) / "air", Path(work) / "output"
                source.mkdir()
                output.mkdir()
                doc = json.loads(air("demo.f", "0.17.1", 12))
                doc["profile"] = profile("0.17.1", target)
                (source / "demo.f.json").write_text(json.dumps(doc))
                with self.assertRaisesRegex(ValueError, f"actual profile {target} does not match golden host {host} "):
                    gi.compose([source], output, "0.17.1", require_profile=namespaced, host=host)
                self.assertEqual(list(output.iterdir()), [])

    def test_golden_check_refuses_another_hosts_export_filed_as_linux(self):
        for path in (self.fx.root / "tests/golden/demo/air").glob("*.json"):
            doc = json.loads(path.read_text())
            doc.update(schema=12, zig_version="0.15.2", profile=profile("0.15.2", "aarch64-macos-none"))
            path.write_text(json.dumps(doc))
        self.assertFails("0.15.2 linux: actual profile aarch64-macos-none does not match golden host linux "
                         "(x86_64-linux)", "check")

    def test_profile_record_names_the_translated_target(self):
        def generated(target):
            record = dict(correspondence="model", float_semantics="ieee",
                          profile=dict(profile("0.17.1", target), schema=12))
            return gi.PROFILE_PREFIX + json.dumps(record).encode() + b"\nimport ZigLean\n"
        self.assertIsNone(gi.header_error(generated("x86_64-linux-gnu"), generated("x86_64-linux-gnu")))
        self.assertIn("translation used aarch64-macos-none",
                      gi.header_error(generated("x86_64-linux-gnu"), generated("aarch64-macos-none")))
        # A darwin case whose body equals the linux one shares the linux module and its record.
        self.assertIsNone(gi.header_error(generated("x86_64-linux-gnu"), generated("aarch64-macos-none"), own=False))

        # The CPU features a qualification condition names (wasm32: `atomics`) are the
        # translation's; the others may differ (the binding does not read them).
        def wasm(*features):
            record = dict(correspondence="model", float_semantics="ieee",
                          profile=dict(profile("0.17.1", "wasm32-freestanding-none"), schema=12,
                                       pointer_bits=32, features=list(features)))
            return gi.PROFILE_PREFIX + json.dumps(record).encode() + b"\nimport ZigLean\n"
        self.assertIsNone(gi.header_error(wasm("sign_ext"), wasm("sign_ext", "simd128")))
        self.assertIn("in a feature a qualification condition names",
                      gi.header_error(wasm("sign_ext"), wasm("atomics", "sign_ext")))
        golden = lambda host: gi.Case("p", [], [], "golden", "l", host=host)
        self.assertTrue(gi.owns_record(golden("linux"), "Proofs/Demo/Gen.lean"))
        self.assertTrue(gi.owns_record(golden("linux"), "tests/golden/0.17.1/demo/Gen.lean"))
        self.assertFalse(gi.owns_record(golden("darwin"), "Proofs/Demo/Gen.lean"))
        self.assertTrue(gi.owns_record(golden("darwin"), "tests/golden/0.17.1/demo/Gen-darwin.lean"))
        self.assertFalse(gi.owns_record(golden("linux-aarch64"), "tests/golden/0.17.1/demo/Gen-linux.lean"))

    def test_namespaced_composition_requires_explicit_valid_host(self):
        source = self.fx.write("single-air/demo.f.json", json.dumps(dict(
            schema=12, zig_version="0.17.1", name="demo.f", body=[], profile=profile("0.17.1")))).parent
        output = self.fx.root / "single-output"
        output.mkdir()
        for host in (None, "", "linux-", "Linux", "linux/aarch64"):
            with self.subTest(host=host), self.assertRaisesRegex(ValueError, "explicit valid golden host identity"):
                gi.compose([source], output, "0.17.1", require_profile=True, host=host)
        self.assertEqual(list(output.iterdir()), [])

    def test_selected_write_does_not_rewrite_an_unselected_aggregate(self):
        self.host_cases()
        path = self.fx.root / "Proofs/Demo/Cases.lean"
        path.write_text("-- deliberately stale aggregate\n")
        before = path.read_bytes()
        self.assertFails("missing or changed complete case imports", "write", "--only", "unrelated-fixture")
        self.assertEqual(path.read_bytes(), before)

    def test_case_coverage_rejects_an_empty_air_input_set(self):
        self.host_cases()
        shutil.rmtree(self.fx.root / "tests/golden/demo/air")
        shutil.rmtree(self.fx.root / "tests/golden/0.15.2/demo")
        self.assertFails("namespaced case or AIR input missing", "case-coverage")

    def test_new_host_and_duplicate_case_identity_fail_closed(self):
        self.host_cases()
        self.fx.write("tests/golden/0.15.2/demo/air-freebsd/demo.f.json", air("demo.f", "0.15.2"))
        self.assertFails("demo 0.15.2 freebsd namespaced", "case-coverage")
        self.fx.write("examples/demo/zig-versions", "0.15.2\n0.15.2\n")
        self.assertFails("duplicate namespaced case output", "case-coverage")

    def test_extra_output_and_withdrawn_example_are_not_silent_coverage(self):
        self.host_cases()
        self.assertEqual(self.fx.run("case-coverage")[0], 0)
        extra = self.fx.write("Proofs/Demo/Gen/V9_9_9/H_6c696e7578/Gen.lean", "import ZigLean\n")
        self.assertFails("orphan or extra case-family output", "case-coverage")
        extra.unlink()
        # The cases are derived from the goldens alone: without its example a family's committed
        # case modules are extra, never silently unchecked.
        (self.fx.root / "examples/demo/demo.zig").unlink()
        self.assertFails("orphan or extra case-family output", "case-coverage")

    def test_case_family_namespace_collisions_fail_before_generation(self):
        self.host_cases()
        self.fx.write("examples/Demo/Demo.zig", "")
        # Spell both paths explicitly: a case-insensitive filesystem cannot enumerate both.
        sources = [self.fx.root / f"examples/{name}/{name}.zig" for name in ("demo", "Demo")]
        with mock.patch.object(Path, "glob", return_value=sources):
            with self.assertRaisesRegex(ValueError, "share namespace Demo"):
                gi.case_families()
        self.fx.write("examples/my-demo/my-demo.zig", "")
        with mock.patch.object(Path, "glob", return_value=[self.fx.root / "examples/my-demo/my-demo.zig"]):
            with self.assertRaisesRegex(ValueError, "needs an identifier name"):
                gi.case_families()

    def test_hand_added_definition_fails(self):
        path = self.fx.root / "Proofs/Demo/Gen.lean"
        path.write_text(path.read_text() + "def handWritten := 1\n")
        self.assertFails("Proofs/Demo/Gen.lean [demo 0.16.0 linux]: not the fresh translation")

    def test_a_canon_rewrite_no_case_exercises_fails(self):
        with mock.patch.dict(os.environ, STUB_UNFIRED="sinkPastChecks"):
            self.assertFails("Canon rewrite sinkPastChecks changes no function of a retranslated case")
            # A selection is not the whole set of cases: no coverage claim.
            status, _, err = self.fx.run("check", "--only", "Proofs/Demo")
            self.assertEqual(status, 0, err)

    def test_canon_coverage_needs_one_rewrite_list_and_a_translation(self):
        self.assertIn("different Canon rewrites", gi.canon_coverage_errors(
            [(("a", "renumber"), {"a", "renumber"}), (("renumber",), {"renumber"})])[0])
        self.assertIn("coverage unknown", gi.canon_coverage_errors([])[0])
        self.assertEqual(gi.canon_coverage_errors([(("a", "b"), {"a"}), (("a", "b"), {"b"})]), [])

    def test_absent_translator_certificate_fails_closed(self):
        self.fx.translator.write_text(self.fx.translator.read_text().replace(
            "if '--canon-certificate-with-source' in sys.argv:", "if False:"))
        self.assertFails("translator did not emit native canonicalization binding evidence", "certify")

    def test_certificate_stdout_keeps_original_arguments_and_program(self):
        case = gi.all_cases()[0]
        # A future option accepted by the translator needs no Python option-grammar update.
        case.args += ["--future-semantic-option", "--timing-json"]
        work = Path(self.temp.name) / "translation"
        work.mkdir()
        translator = gi.Translator(str(self.fx.translator), work, certify=True)
        with mock.patch.object(gi.subprocess, "run", wraps=subprocess.run) as run:
            program = translator.output(0, case)
            certificate = translator.certificate(0, case)
        run.assert_called_once()
        self.assertEqual(run.call_args.args[0][-len(case.args)-1:], [*case.args, "--canon-certificate-with-source"])
        self.assertTrue(program.startswith(b"-- air2lean-profile:"))
        self.assertEqual((work / "Gen0.lean").read_bytes(), program)
        self.assertEqual(json.loads(certificate), dict(kind='canon-debug-native-binding', version=1,
                                                    functions=2, changed=True))

    def test_certificate_rejects_missing_program(self):
        self.fx.translator.write_text(self.fx.translator.read_text().replace("sys.stdout.write(output)", "pass"))
        self.assertFails("translator did not emit native canonicalization binding evidence and source", "certify")

    def test_shared_module_certification_requires_every_case(self):
        path = "Proofs/Demo/Gen.lean"
        self.fx.write("tests/roadmap/shared/air/demo.f.json", air("demo.f"))
        self.fx.write("tests/roadmap/shared/air/math.sub__anon_12.json", air("math.sub__anon_12"))
        gi.FIXTURES = [(path, "tests/roadmap/shared/air", ["--namespace", "Demo"], "body")]
        self.assertEqual(self.fx.run("write")[0], 0)
        self.fx.git("add", "-A")
        expected = [(index, case.label) for index, case in enumerate(gi.all_cases())]
        with mock.patch.object(gi.canon_certification, "certify") as certify:
            status, _, err = self.fx.run("certify")
        self.assertEqual(status, 0, err)
        self.assertEqual([(index, case.label) for index, case in certify.call_args.args[1]], expected)
        self.assertEqual(sum(case.path == path for _, case in certify.call_args.args[1]), 2)

    def test_invalid_certificate_propagates_from_certifier(self):
        with mock.patch.object(gi.canon_certification, "certify", side_effect=ValueError("bad actual proof")):
            self.assertFails("bad actual proof", "certify")

    def test_missing_overlay_input_fails(self):
        (self.fx.root / "tests/golden/0.16.0/demo/air-linux/math.sub__anon_12.json").unlink()
        self.assertFails("Proofs/Demo/Gen.lean [demo 0.16.0 linux]: not the fresh translation")

    def test_uncovered_generated_module_fails(self):
        self.fx.write("tests/roadmap/x/X/Gen.lean", "import ZigLean\n")
        self.fx.git("add", "-A")
        self.assertFails("tests/roadmap/x/X/Gen.lean: tracked generated module with no retranslation rule")

    def test_profile_record_marks_a_generated_module(self):
        self.fx.write("tests/roadmap/x/Other.lean", '-- air2lean-profile: {}\nimport ZigLean\n')
        self.fx.git("add", "-A")
        self.assertFails("tests/roadmap/x/Other.lean: tracked generated module with no retranslation rule")

    def test_malformed_profile_record_is_not_ignored(self):
        path = self.fx.root / "Proofs/Demo/Gen.lean"
        path.write_text('-- air2lean-profile: {"bogus": 1}\n' + path.read_text())
        self.assertFails("unsupported generated profile record")

    def test_exact_fixture_compares_the_profile_record(self):
        self.fx.write("tests/roadmap/x/air/x.f.json", air("x.f"))
        self.fx.write("tests/roadmap/x/X/Gen.lean", "import ZigLean\ndef x_f := 0\n")
        self.fx.git("add", "-A")
        gi.FIXTURES = [("tests/roadmap/x/X/Gen.lean", "tests/roadmap/x/air", [], "exact")]
        self.assertFails("tests/roadmap/x/X/Gen.lean [tests/roadmap/x/X/Gen.lean]: not the fresh translation")
        gi.FIXTURES = [("tests/roadmap/x/X/Gen.lean", "tests/roadmap/x/air", [], "body")]
        self.assertEqual(self.fx.run("write")[0], 0)
        self.assertEqual(self.fx.run("check")[0], 0)

    def test_exception_needs_its_file_and_no_importer(self):
        gi.EXCEPTIONS = {"tests/roadmap/x/old/X/Gen.lean": "historical"}
        self.assertFails("listed exception no longer exists")
        self.fx.write("tests/roadmap/x/old/X/Gen.lean", "import ZigLean\n")
        self.fx.write("tests/roadmap/x/old/X/Proofs.lean", "import ZigLean\nimport X.Gen\n")
        self.fx.git("add", "-A")
        self.assertFails("tests/roadmap/x/old/X/Proofs.lean: imports the non-generated exception")
        (self.fx.root / "tests/roadmap/x/old/X/Proofs.lean").unlink()
        self.fx.git("add", "-A")
        self.assertEqual(self.fx.run("check")[0], 0)

    def test_attest_accepts_only_the_files_own_translation(self):
        status, out, err = self.fx.run("attest", "Proofs/Demo/Gen.lean")
        self.assertEqual(status, 0, err)
        record, = json.loads(out)["files"]
        self.assertEqual(record["fresh_translation_of"], ["demo 0.16.0 linux"])
        # Verification never swaps another version's translation in: that is not this file's.
        (self.fx.root / "Proofs/Demo/Gen.lean").write_text(
            (self.fx.root / "tests/golden/0.15.2/demo/Gen.lean").read_text())
        self.assertFails("Proofs/Demo/Gen.lean: not a fresh translation", "attest")
        (self.fx.root / "Proofs/Demo/Gen.lean").write_text("import ZigLean\ndef handWritten := 1\n")
        self.assertFails("Proofs/Demo/Gen.lean: not a fresh translation", "attest")


class ListsOpenTests(unittest.TestCase):
    def test_the_proofs_modules_are_part_of_the_differentials(self):
        """The lists differential runs the example's translation (`Proofs/Lists/Gen`); the proofs
        are over `Proofs/Lists/Open`, which exports fewer functions. Each block of an Open case is
        in the Gen case of its version, except the profile, the namespace and the error numbering
        (which differs by host and is not used: the Gen cases have none)."""
        cases = 0
        for version in ("V0_17_1", "V0_16_0", "V0_15_2"):
            text = {name: (ROOT / f"Proofs/Lists/{name}/{version}/H_6c696e7578/Gen.lean").read_text()
                    for name in ("Open", "Gen")}
            self.assertEqual(text["Open"].count("errorTable"), text["Open"].count("def errorTable") * 2)
            known = set(text["Gen"].split("\n\n"))
            for block in text["Open"].split("\n\n"):
                block = block.strip("\n")
                if not block.startswith(("-- air2lean-profile:", "namespace ", "end ",
                                         "/-- The compilation's error numbering ")):
                    self.assertTrue(block in known, f"{version}: {block[:200]}")
                    cases += 1
        self.assertGreater(cases, 400)


class CaseInstanceTests(unittest.TestCase):
    def setUp(self):
        # The Threadsync scenarios below run without the checkout's other families.
        for table in ("VERBATIM_INSTANCES", "RENAMED_INSTANCES", "COMPLETE_FAMILY_INSTANCES"):
            patcher = mock.patch.object(gi, table, {})
            patcher.start()
            self.addCleanup(patcher.stop)

    @staticmethod
    def case_block(ns, role, body):
        return (f"namespace Threadsync.CaseContracts.{ns}\n-- BEGIN case instances {role}\n"
                f"{body}\n-- END case instances\nend\n")

    def test_complete_instance_profiles_follow_golden_inputs(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Event": {"resetEvent": "event"}}):
            example = Path(tmp) / "examples/threadsync"
            example.mkdir(parents=True)
            (example / "threadsync.zig").touch()
            (example / "zig-versions").write_text("0.14.1 0.15.2")
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            block = "-- BEGIN case instances\ndef resetEvent := 1\n-- END case instances\n"
            (root / "Event.lean").write_text(block)
            dst = root / "EventCases.lean"
            def case(version):
                ns = gi.case_api("threadsync", version, "linux", "CaseContracts")[1]
                gen = gi.case_api("threadsync", version, "linux")[1]
                return f"namespace {ns}\nopen {gen}\n{block}end {ns}\n"
            first, second = case("0.14.1"), case("0.15.2")
            dst.write_text(first + second)
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(gi.case_instances(), [])
            for bad, reason in ((second, "missing case"), (second + second, "duplicate"),
                                (first + second.replace("Gen.V0_15_2", "Gen.V0_14_1"), "must open")):
                dst.write_text(bad)
                with self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), bad)

    def test_open_instances_require_every_open_case(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {}), mock.patch.object(gi, "VERBATIM_INSTANCES", {}), \
                mock.patch.object(gi, "OPEN_INSTANCES", {"lists": ("OpenContracts", {
                    "Linked": (".Linked", ()), "Append": (".Append", ("0.14.1",))})}):
            example = Path(tmp) / "examples/lists"
            example.mkdir(parents=True)
            (example / "lists.zig").touch()
            (Path(tmp) / "compatibility.json").write_text(json.dumps(
                {"zig": {"versions": [{"version": "0.14.1"}, {"version": "0.15.2"}]}}))
            root = Path(tmp) / "Proofs/Lists"
            root.mkdir(parents=True)
            (root / "Open.lean").touch()
            block = "-- BEGIN case instances\ntheorem walk : True := trivial\n-- END case instances\n"
            (root / "Linked.lean").write_text(f"namespace Lists.Linked\n{block}end Lists.Linked\n")
            dst = root / "LinkedCases.lean"

            def case(version, body="stale\n", suffix=".Linked"):
                ns = gi.case_api("lists", version, "linux", "OpenContracts")[1] + suffix
                gen = gi.case_api("lists", version, "linux", "Open")[1]
                return (f"namespace {ns}\nopen {gen}\n-- BEGIN case instances\n{body}"
                        f"-- END case instances\nend {ns}\n")

            # A module without the API on 0.14.1 has no case there, and one there is refused.
            (root / "Append.lean").write_text(f"namespace Lists.Append\n{block}end Lists.Append\n")
            appended = root / "AppendCases.lean"
            body = block.split("\n", 1)[1].removesuffix("-- END case instances\n")
            appended.write_text(case("0.15.2", body, ".Append"))
            first, second = case("0.14.1"), case("0.15.2")
            dst.write_text(first + second)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(dst.read_text(), (first + second).replace("stale\n", block.split("\n", 1)[1]
                                                                        .removesuffix("-- END case instances\n")))
            self.assertEqual(gi.case_instances(), [])
            good = dst.read_text()
            # Removing one Open case, repeating one or opening another case's translation fails.
            for bad, reason in ((good.split("end Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked\n")[1],
                                 "missing case"),
                                (good + good, "duplicate"),
                                (good.replace("open Lists.Open.V0_15_2", "open Lists.Open.V0_14_1"), "must open")):
                dst.write_text(bad)
                with self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), bad)
            dst.write_text(good)
            appended.write_text(case("0.14.1", body, ".Append") + case("0.15.2", body, ".Append"))
            with self.assertRaisesRegex(ValueError, "unsupported case Lists.OpenContracts.V0_14_1"):
                gi.case_instances(write=True)
            # A version named without an Open case fails closed.
            appended.write_text(case("0.15.2", body, ".Append"))
            with mock.patch.dict(gi.OPEN_INSTANCES["lists"][1], {"Append": (".Append", ("0.13.0",))}), \
                    self.assertRaisesRegex(ValueError, "no Lists Open case for Zig 0.13.0"):
                gi.case_instances()

    def test_a_versions_own_std_names_are_renamed(self):
        def translation(name, *names):
            return gi.Translation(gi.ROOT / name, set(names), {}, {})

        source = translation("New", "list_Aligned", "list_Aligned_append", "list_AlignedOther")
        target = translation("Old", "list_ArrayListAligned", "list_ArrayListAligned_append",
                             "list_ArrayListAlignedOther")
        std = {"list_Aligned": "list_ArrayListAligned"}
        self.assertEqual(gi.derive_names("(list_Aligned_append : list_Aligned)", source, target, "case", std),
                         "(list_ArrayListAligned_append : list_ArrayListAligned)")
        # Without the table, for a name that only starts like one of it, and when the target lacks
        # the renamed one too: an error, never a guess.
        for block, names in (("list_Aligned_append", {}), ("list_AlignedOther", std),
                             ("list_Aligned_append", {"list_Aligned": "list_Gone"})):
            with self.subTest(block=block, names=names), self.assertRaisesRegex(ValueError, "Old has no"):
                gi.derive_names(block, source, target, "case", names)

    def test_mutex_clients_require_every_namespace(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Mutex": {}}), \
                mock.patch.object(gi, "CASE_SOURCES", {"Mutex": {"lock", "counter"}}), \
                mock.patch.object(gi, "golden_profiles", return_value=[
                    ("threadsync", "0.15.2", host, []) for host in ("linux", "linux-aarch64", "darwin")]):
            dst = Path(tmp) / "Proofs/Threadsync/MutexCases.lean"
            dst.parent.mkdir(parents=True)

            def cases(host, role):
                ns = gi.case_api("threadsync", "0.15.2", host, "CaseContracts")[1]
                gen = gi.case_api("threadsync", "0.15.2", host)[1]
                return [f"namespace {ns}{suffix}\nopen {gen}\n-- BEGIN case instances {role} {name}\n"
                        f"def code := 1\n-- END case instances\nend {ns}{suffix}\n"
                        for suffix, name in (("", "lock"), (".MutexCounter", "counter"))]

            blocks = cases("linux", "source") + cases("linux-aarch64", "from") + cases("darwin", "from")
            dst.write_text("".join(blocks))
            self.assertEqual(gi.case_instances(), [])
            for missing in (2, 3, 4, 5):
                dst.write_text("".join(blocks[:missing] + blocks[missing+1:]))
                with self.assertRaisesRegex(ValueError, "missing case"):
                    gi.case_instances(write=True)

    def test_public_and_older_case_sources(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"older"}}), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"wake": "Futex.wake"}}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            (root / "Demo.lean").write_text(
                "-- BEGIN case instances source current\ndef wake := 1\n-- END case instances\n")
            dst = root / "DemoCases.lean"

            block = self.case_block
            old = block("A", "source older", "def wake := 2")
            current = block("B", "from current", "stale")
            dst.write_text(old + current + block("C", "from older", "stale"))
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(dst.read_text(), old + current.replace("stale", "def Futex.wake := 1") +
                             block("C", "from older", "def wake := 2"))
            # A case-owned source is itself an instance (the only macOS profile has no `from`).
            dst.write_text(old + current)
            self.assertEqual(gi.case_instances(write=True), [])
            # A public source still needs a case; a repeated or unknown source fails.
            for bad in (old, old.replace("source older", "source current") + current,
                        current + block("C", "from older", "stale")):
                dst.write_text(bad)
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), bad)

            # Complete families must still reject a missing target when their sources mix.
            example = Path(tmp) / "examples/threadsync"
            example.mkdir(parents=True)
            (example / "threadsync.zig").touch()
            (example / "zig-versions").write_text("0.14.1 0.15.2 0.16.0")

            def profile(text, version):
                ns = gi.case_api("threadsync", version, "linux", "CaseContracts")[1]
                gen = gi.case_api("threadsync", version, "linux")[1]
                return f"namespace {ns}\nopen {gen}\n" + text.partition("\n")[2]

            with mock.patch.object(gi, "COMPLETE_INSTANCES", {"Demo"}):
                pair = profile(old, "0.14.1") + profile(current, "0.15.2")
                dst.write_text(pair + profile(block("C", "from older", "stale"), "0.16.0"))
                self.assertEqual(gi.case_instances(write=True), [])
                dst.write_text(pair)
                with self.assertRaisesRegex(ValueError, "missing case"):
                    gi.case_instances(write=True)

    def test_public_variants(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"wake": "Futex.wake"}}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            src, dst = root / "Demo.lean", root / "DemoCases.lean"
            def public(name, value):
                return f"-- BEGIN case instances source {name}\ndef wake := {value}\n-- END case instances\n"
            def case(name):
                return (f"namespace Threadsync.CaseContracts.{name}\n"
                        f"-- BEGIN case instances from {name}\nstale\n-- END case instances\nend\n")
            source = public("a", 1) + public("b", 2)
            cases = case("b") + case("a")
            src.write_text(source)
            dst.write_text(cases)
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(dst.read_text(), case("b").replace("stale", "def Futex.wake := 2") +
                             case("a").replace("stale", "def Futex.wake := 1"))
            detached = self.case_block("C", "source detached", "def wake := 3")
            for bad, targets in ((source, cases + detached + case("detached")),
                                 (source, case("a")), (source, case("unknown")),
                                 ("x -- BEGIN case instances\n" + source, cases),
                                 (source + public("a", 3), cases),
                                 (source.replace(" source b", ""), cases),
                                 (source.replace("source a", "from a"), cases)):
                src.write_text(bad)
                dst.write_text(targets)
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), targets)

    def test_validate_all_markers_before_writing(self):
        names = {"Early": {"lock": "mutex"}, "Late": {"lock": "mutex"}}
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", names):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            block = "-- BEGIN case instances\ndef code := lock\n-- END case instances\n"
            for name in names:
                (root / f"{name}.lean").write_text(block)
            stale = f"namespace Threadsync.CaseContracts.A\n{block}end\n"
            early, late = root / "EarlyCases.lean", root / "LateCases.lean"
            early.write_text(stale)
            end = "-- END case instances"
            client = "theorem client : True := trivial"
            for marker in ("", f"{client} {end}", f"{end} \n{client}\n{end}"):
                with self.subTest(marker=marker):
                    broken = stale.replace(end, marker)
                    late.write_text(broken)
                    with self.assertRaisesRegex(ValueError, "LateCases"):
                        gi.case_instances(write=True)
                    self.assertEqual(early.read_text(), stale)
                    self.assertEqual(late.read_text(), broken)

    def test_named_case_sources(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"first", "second"}}), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {}}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            cases = root / "DemoCases.lean"

            def block(ns, role, value):
                return self.case_block(ns, role, f"def code := {value}")

            sources = block("A", "source first", 1) + block("B", "source second", 2)
            cases.write_text(sources + block("C", "from second", 0))
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(cases.read_text(), sources + block("C", "from second", 2))
            for role in ("source first", "from missing", "invalid"):
                cases.write_text(sources + block("C", role, 0))
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)

    def test_case_variant_owns_only_its_fields(self):
        public = ("/-- The code. -/\ndef code : Code where\n  M := lock\n  pay _ := pure ()\n"
                  "  pay_ok := rfl\n  wait_eq := by\n    simp only [x]\n\n/-- Its contract. -/\ndef impl := code")
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"lock": "mutex"}}), \
                mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"older"}}), \
                mock.patch.object(gi, "CASE_VARIANTS", {"Demo": {"older": ("current", ("pay", "wait_eq"))}}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            (root / "Demo.lean").write_text(f"-- BEGIN case instances source current\n{public}\n-- END case instances\n")
            dst = root / "DemoCases.lean"
            own = "  pay x := callRC (unwrapPayload x)\n  wait_eq := by\n    simp only [y]\n    rfl\n"
            # The case's text outside its fields is drifted; it owns `pay` and `wait_eq`.
            drifted = ("/-- An old comment. -/\ndef code : Code where\n  M := lock\n" + own +
                       "  pay_ok := rfl\n\ndef impl := code")
            renamed = public.replace("M := lock", "M := mutex")
            expected = renamed.replace("  pay _ := pure ()\n", own.split("  wait_eq")[0]) \
                              .replace("  wait_eq := by\n    simp only [x]\n", "  wait_eq" + own.split("  wait_eq")[1])
            older, current = self.case_block("A", "source older", drifted), self.case_block("B", "from current", "stale")
            taker = self.case_block("C", "from older", "stale")
            dst.write_text(older + current + taker)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(dst.read_text(), self.case_block("A", "source older", expected) +
                             self.case_block("B", "from current", renamed) + self.case_block("C", "from older", expected))
            self.assertEqual(gi.case_instances(), [])
            # Fail closed: an owned field equal to the public one, missing, or repeated; a missing public block.
            for bad, reason in ((drifted.replace(own.split("  wait_eq")[0], "  pay _ := pure ()\n"), "public block's"),
                                (drifted.replace(own.split("  wait_eq")[0], ""), "one field pay, found 0"),
                                (drifted + "\n  pay y := 1", "one field pay, found 2")):
                dst.write_text(self.case_block("A", "source older", bad) + current)
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
            with mock.patch.object(gi, "CASE_VARIANTS", {"Demo": {"older": ("gone", ("pay",))}}), \
                    self.assertRaisesRegex(ValueError, "no public block gone"):
                dst.write_text(older + current)
                gi.case_instances(write=True)

    def test_complete_family_with_several_blocks_per_case(self):
        # Floatops/Proofs: a public `common` source, and a case-owned one an earlier case takes.
        def ns(version, contracts="CaseContracts"):
            return gi.case_api("demo", version, "linux", *([contracts] if contracts else []))[1]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {}), \
                mock.patch.object(gi, "COMPLETE_FAMILY_INSTANCES", {"Demo": {"Proofs": {"a64"}}}), \
                mock.patch.object(gi, "golden_profiles", return_value=[
                    ("demo", version, "linux", []) for version in ("0.14.1", "0.15.2")]):
            root = Path(tmp) / "Proofs/Demo"
            root.mkdir(parents=True)
            (root / "Proofs.lean").write_text(
                "-- BEGIN case instances source common\ndef code := 1\n-- END case instances\n")
            dst = root / "ProofsCases.lean"

            def case(version, a64_role, a64_body):
                return (f"namespace {ns(version)}\nopen {ns(version, None)}\n"
                        f"-- BEGIN case instances {a64_role} a64\n{a64_body}\n-- END case instances\n"
                        f"-- BEGIN case instances from common\nstale\n-- END case instances\nend {ns(version)}\n")

            first, second = case("0.14.1", "from", "stale"), case("0.15.2", "source", "def f80 := 2")
            dst.write_text(first + second)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(dst.read_text(), (first.replace("from a64\nstale", "from a64\ndef f80 := 2") + second)
                             .replace("stale", "def code := 1"))
            # Every case is required, each block at most once per case, and a case opens its own Gen.
            for bad, reason in ((second, "missing case"), (first + first + second, "repeated|duplicate"),
                                (first.replace("from common", "from a64") + second, "repeated"),
                                (first.replace(ns("0.14.1", None), ns("0.15.2", None)) + second, "must open")):
                dst.write_text(bad)
                with self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), bad)

    def test_arena_instances(self):
        # A case module's `from KEY` blocks are the public blocks derived onto its translation; it
        # owns a block only where ARENA_INSTANCES says so, and never one equal to the public one.
        config = {"fix": (("Spec", "Pub.lean"), {"SpecB": ("B.lean", ()), "SpecC": ("C.lean", ("own",))},
                          ("", "/Part"))}
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {}), \
                mock.patch.object(gi, "ARENA_INSTANCES", config):
            root = Path(tmp) / "fix"
            for module in ("Spec", "SpecB", "SpecC"):
                (root / module).mkdir(parents=True)
            for gen in ("Pub.lean", "B.lean", "C.lean"):
                (root / gen).write_text("def foo := 1\ndef bar := 2\n")

            def block(role, body):
                return f"-- BEGIN case instances {role}\n{body}\n-- END case instances\n"

            for part in ("", "/Part"):
                (root / f"Spec{part}.lean").write_text(
                    "head\n" + block("source shared", "theorem t := foo") + block("source own", "def o := bar"))
                (root / f"SpecB{part}.lean").write_text("b\n" + block("from shared", "stale") + block("from own", "stale"))
                (root / f"SpecC{part}.lean").write_text("c\n" + block("from shared", "stale") + block("source own", "def o := 3"))
            self.assertEqual(len(gi.case_instances()), 4)
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(gi.case_instances(), [])
            self.assertEqual((root / "SpecB.lean").read_text(),
                             "b\n" + block("from shared", "theorem t := foo") + block("from own", "def o := bar"))
            self.assertEqual((root / "SpecC/Part.lean").read_text(),
                             "c\n" + block("from shared", "theorem t := foo") + block("source own", "def o := 3"))
            # Fail closed: an owned block equal to the public one, a block the case does not own,
            # the owned block taken from the public one, a missing or reordered block, a name the
            # case's translation lacks.
            good = (root / "SpecC.lean").read_text()
            for path, bad, reason in (
                    ("SpecC.lean", good.replace("def o := 3", "def o := bar"), "is the public one"),
                    ("SpecB.lean", "b\n" + block("from shared", "x") + block("source own", "def o := 4"), "not one"),
                    ("SpecC.lean", good.replace("source own\ndef o := 3", "from own\nx"), "owns block own"),
                    ("SpecB.lean", "b\n" + block("from shared", "x"), "expected"),
                    ("SpecB.lean", "b\n" + block("from own", "x") + block("from shared", "x"), "expected")):
                saved = (root / path).read_text()
                (root / path).write_text(bad)
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
                (root / path).write_text(saved)
            (root / "B.lean").write_text("def foo := 1\n")
            with self.assertRaisesRegex(ValueError, "has no bar"):
                gi.case_instances(write=True)

    def test_derivation_and_drift(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"lock": "mutex"}}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            source = root / "Demo.lean"
            cases = root / "DemoCases.lean"
            block = "-- BEGIN case instances\ndef lockOf := lock lock' lock?\n-- END case instances\n"
            source.write_text(block)
            original = "".join(f"namespace Threadsync.CaseContracts.{ns}\n{block}end\n" for ns in "AB")
            cases.write_text(original)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(cases.read_text(), original.replace(":= lock ", ":= mutex "))
            self.assertEqual(gi.case_instances(), [])
            source.write_text(block.replace("lockOf", "unlock"))
            self.assertTrue(gi.case_instances())
            for broken in (original.replace(block, "", 1), original + block, block + original, ""):
                cases.write_text(broken)
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)
                self.assertEqual(cases.read_text(), broken)

    def test_renamed_family_with_several_public_sources(self):
        renamed = {"Other": {"Demo": ({"lockImpl": "lock"}, ("Lock", "Demo"))}}
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {}), \
                mock.patch.object(gi, "OPEN_INSTANCES", {}), \
                mock.patch.object(gi, "RENAMED_INSTANCES", renamed):
            root = Path(tmp) / "Proofs/Other"
            root.mkdir(parents=True)

            def public(key, body):
                return f"-- BEGIN case instances source {key}\n{body}\n-- END case instances\n"

            (root / "Lock.lean").write_text(public("lock", "def lockImpl := 1"))
            (root / "Demo.lean").write_text(public("client", "def client := lockImpl"))
            cases = root / "DemoCases.lean"

            def case(ns, key, body="stale"):
                return (f"namespace Other.CaseContracts.{ns}\n-- BEGIN case instances from {key}\n"
                        f"{body}\n-- END case instances\nend\n")

            stale = case("A", "lock") + case("A.Client", "client")
            cases.write_text(stale)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(cases.read_text(), case("A", "lock", "def lock := 1") +
                             case("A.Client", "client", "def client := lock"))
            self.assertEqual(gi.case_instances(), [])
            # Another family's namespace is no case of this one; a source must be used; the public
            # blocks of several modules need distinct keys.
            for bad in (stale.replace("Other.CaseContracts", "Threadsync.CaseContracts"),
                        case("A", "lock"), stale.replace("from lock", "from client")):
                cases.write_text(bad)
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)
                self.assertEqual(cases.read_text(), bad)
            cases.write_text(stale)
            (root / "Demo.lean").write_text(public("lock", "def client := lockImpl"))
            with self.assertRaisesRegex(ValueError, "distinct public instance sources"):
                gi.case_instances(write=True)

    def test_verbatim_family(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {}), \
                mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"lock"}}), \
                mock.patch.object(gi, "VERBATIM_INSTANCES", {"Other": ("Demo",)}):
            root = Path(tmp) / "Proofs/Other"
            root.mkdir(parents=True)
            source = root / "Demo.lean"
            cases = root / "DemoCases.lean"
            block = "-- BEGIN case instances\ndef lockOf := lock\n-- END case instances\n"
            source.write_text(block)
            stale = block.replace(":= lock", ":= old")
            original = "".join(f"namespace Other.CaseContracts.{ns}\n{stale}end\n" for ns in "AB")
            cases.write_text(original)
            self.assertTrue(gi.case_instances())
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(cases.read_text(), original.replace(stale, block))
            # Names are copied as they are, and Threadsync's tables do not apply.
            for broken in ("", "namespace Threadsync.CaseContracts.A\n" + block + "end\n",
                           "namespace Other.CaseContracts.A\n-- BEGIN case instances source lock\n"
                           "def lockOf := 1\n-- END case instances\nend\n"):
                cases.write_text(broken)
                with self.assertRaises(ValueError):
                    gi.case_instances(write=True)
                self.assertEqual(cases.read_text(), broken)

    def test_code_publics_keep_their_names(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"lock": "mutex"}}), \
                mock.patch.object(gi, "CODE_PUBLICS", {"Demo": ("Code",)}):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            for name, key in (("Demo", "client"), ("Code", "code")):
                (root / f"{name}.lean").write_text(
                    f"-- BEGIN case instances source {key}\ndef {key} := lock\n-- END case instances\n")
            dst = root / "DemoCases.lean"
            dst.write_text(self.case_block("A", "from client", "stale") + self.case_block("B", "from code", "stale"))
            self.assertEqual(gi.case_instances(write=True), [])
            # The module's renames apply to its own blocks only, whichever public module is read last.
            self.assertEqual(dst.read_text(), self.case_block("A", "from client", "def client := mutex") +
                             self.case_block("B", "from code", "def code := lock"))

    def test_generated_names_follow_each_translation(self):
        def translation(n, extra=""):
            return (f"namespace X\ninductive workExit where\n  | ret\n  | br{n} (v : BitVec 32)\n  | rep{n + 1}\n"
                    f"{extra}\ninductive otherExit where\n  | ret\n  | br3\n\n"
                    f"def work.again{n + 1} : workExit → Bool\n  | _ => false\n"
                    f"def work.loop{n + 1} (p0 : Zig.Ptr) : Unit := ()\n"
                    f"def work (p0 : Zig.Ptr) : Unit := ()\ndef lock := 1\n")

        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"lock": "mutex"}}):
            root = Path(tmp) / "Proofs/Threadsync"
            gen = Path(tmp) / gi.case_api("threadsync", "0.15.2", "linux")[0]
            gen.parent.mkdir(parents=True)
            (root / "Gen.lean").write_text(translation(3))
            body = "def code := (lock, work work.loop4 work.again4, (.br3 : workExit), workExit.rep4, s.local1)"
            (root / "Demo.lean").write_text(f"-- BEGIN case instances\n{body}\n-- END case instances\n")
            dst = root / "DemoCases.lean"
            ns = gi.case_api("threadsync", "0.15.2", "linux", "CaseContracts")[1]
            opened = f"namespace {ns}\nopen {gi.case_api('threadsync', '0.15.2', 'linux')[1]}\n"
            stale = f"{opened}-- BEGIN case instances\nstale\n-- END case instances\nend\n"
            dst.write_text(stale)
            # The numbered exits and helpers are this translation's; every other name is kept.
            gen.write_text(translation(13))
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertIn("def code := (mutex, work work.loop14 work.again14, (.br13 : workExit), "
                          "workExit.rep14, s.local1)", dst.read_text())
            # Fail closed: another exit shape, a missing name, another number of loops, an exit
            # whose type is not named or named with different counterparts.
            for case_gen, public in ((translation(13, "  | br9"), body),
                                     (translation(13).replace("def lock := 1", ""), body),
                                     (translation(13) + "def work.loop9 (p0 : Zig.Ptr) : Unit := ()\n", body),
                                     (translation(13), "def code := (.br3 : _)"),
                                     (translation(13), body + " otherExit")):
                gen.write_text(case_gen)
                (root / "Demo.lean").write_text(f"-- BEGIN case instances\n{public}\n-- END case instances\n")
                dst.write_text(stale)
                with self.subTest(case_gen=case_gen, public=public), \
                        self.assertRaisesRegex(ValueError, "own source|exit type"):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), stale)
            # A case-owned source is checked over its own case's translation.
            (root / "Demo.lean").write_text(f"-- BEGIN case instances\n{body}\n-- END case instances\n")
            older = Path(tmp) / gi.case_api("threadsync", "0.14.1", "linux")[0]
            older.parent.mkdir(parents=True)
            older.write_text(translation(23))
            older_ns = gi.case_api("threadsync", "0.14.1", "linux", "CaseContracts")[1]
            own = body.replace("lock", "mutex").replace("4", "24").replace("br3", "br23")
            owned = (f"namespace {older_ns}\nopen {gi.case_api('threadsync', '0.14.1', 'linux')[1]}\n"
                     f"-- BEGIN case instances source older\n{own}\n-- END case instances\nend\n")
            with mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"older"}}):
                dst.write_text(owned + stale.replace("-- BEGIN case instances\n", "-- BEGIN case instances from older\n")
                               + stale.replace("V0_15_2", "V0_16_0").replace("-- BEGIN case instances\n",
                                                                               "-- BEGIN case instances from public\n"))
                (Path(tmp) / gi.case_api("threadsync", "0.16.0", "linux")[0]).parent.mkdir(parents=True)
                (root / "Demo.lean").write_text(f"-- BEGIN case instances source public\n{body}\n-- END case instances\n")
                (Path(tmp) / gi.case_api("threadsync", "0.16.0", "linux")[0]).write_text(translation(3))
                self.assertEqual(gi.case_instances(write=True), [])
                self.assertIn("from older\ndef code := (mutex, work work.loop14 work.again14, (.br13 : workExit), "
                              "workExit.rep14, s.local1)", dst.read_text())
            # Without the case's translation the block is copied as it is (Lean checks it).
            dst.write_text(stale)
            gen.unlink()
            (root / "Demo.lean").write_text(f"-- BEGIN case instances\n{body}\n-- END case instances\n")
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertIn("work.loop4", dst.read_text())

    def test_missing_section_from_a_fitting_section(self):
        def translation(n, extra=""):
            return (f"def work.loop{n} (p0 : Zig.Ptr) : Unit := ()\ndef lock := 1\n{extra}")

        profiles = [("0.14.1", "linux"), ("0.15.2", "linux"), ("0.15.2", "darwin"),
                    ("0.16.0", "linux"), ("0.16.0", "darwin")]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gi, "ROOT", Path(tmp)), \
                mock.patch.object(gi, "INSTANCE_NAMES", {"Demo": {"lock": "mutex"}}), \
                mock.patch.object(gi, "COMPLETE_INSTANCES", {"Demo"}), \
                mock.patch.object(gi, "CASE_SOURCES", {"Demo": {"darwin"}}), \
                mock.patch.object(gi, "case_families", return_value={"threadsync"}), \
                mock.patch.object(gi, "golden_profiles", return_value=[
                    ("threadsync", version, host, []) for version, host in profiles]):
            root = Path(tmp) / "Proofs/Threadsync"
            root.mkdir(parents=True)
            (root / "Gen.lean").write_text(translation(3))
            (root / "Demo.lean").write_text(
                "-- BEGIN case instances\ndef code := (lock, work.loop3)\n-- END case instances\n")
            gens = {}
            for index, (version, host) in enumerate(profiles):
                gens[version, host] = Path(tmp) / gi.case_api("threadsync", version, host)[0]
                gens[version, host].parent.mkdir(parents=True)
                gens[version, host].write_text(translation(10 + index, "def ulock := 1\n" * (host == "darwin")))

            def section(version, host, role="", body="stale"):
                ns = gi.case_api("threadsync", version, host, "CaseContracts")[1]
                return (f"namespace {ns}\n\nopen {gi.case_api('threadsync', version, host)[1]}\nopen Zig.X\n\n"
                        f"-- BEGIN case instances{role}\n{body}\n-- END case instances\n\nend {ns}\n")

            darwin = section("0.15.2", "darwin", " source darwin", "def code := (ulock, work.loop12)")
            present = section("0.14.1", "linux") + "\n" + section("0.15.2", "linux") + "\n" + darwin
            dst = root / "DemoCases.lean"
            dst.write_text(present)
            # The check names the missing cases; the writer adds each section next to the fitting one.
            with self.assertRaisesRegex(ValueError, r"missing cases \['Threadsync.CaseContracts.V0_16_0"):
                gi.case_instances()
            self.assertEqual(gi.case_instances(write=True), [])
            self.assertEqual(gi.case_instances(), [])
            self.assertEqual(dst.read_text(), "\n".join((
                section("0.14.1", "linux", body="def code := (mutex, work.loop10)"),
                section("0.15.2", "linux", body="def code := (mutex, work.loop11)"),
                section("0.16.0", "linux", body="def code := (mutex, work.loop13)"),
                darwin,
                section("0.16.0", "darwin", " from darwin", "def code := (ulock, work.loop14)"))))
            # Fail closed: no translation, a case-owned declaration in a head, no section that derives.
            for bad, reason in ((lambda: gens["0.16.0", "linux"].unlink(), "no translation"),
                                (lambda: dst.write_text(present.replace("open Zig.X\n", "def own := 1\n", 1)),
                                 "differ outside their blocks"),
                                (lambda: gens["0.16.0", "darwin"].write_text(
                                    translation(14).replace("def lock := 1\n", "")),
                                 "no section's blocks derive.*has no ulock.*has no lock")):
                dst.write_text(present)
                for version, host in profiles:
                    if not gens[version, host].exists():
                        gens[version, host].write_text(translation(9))
                bad()
                text = dst.read_text()
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    gi.case_instances(write=True)
                self.assertEqual(dst.read_text(), text)
            # A deleted case-owned source is not replaced by a generated section; nor is a kind with
            # no section left.
            gens["0.16.0", "darwin"].write_text(translation(14, "def ulock := 1\n"))
            dst.write_text(present.replace(darwin, ""))
            with self.assertRaisesRegex(ValueError, r"missing case sources \['darwin'\]"):
                gi.case_instances(write=True)
            dst.write_text(present)
            with mock.patch.object(gi, "MUTEX_INSTANCES", {"Demo": ("", ".Extra")}), \
                    self.assertRaisesRegex(ValueError, "no section of its kind"):
                gi.case_instances(write=True)


class InvgenRecordTests(unittest.TestCase):
    """`invgen`: an `Inv.lean` record against the checkout's generator and inputs."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n")
        (self.root / "Air2Lean").mkdir()
        (self.root / "Air2Lean/InvGen.lean").write_text("-- generator\n")
        (self.root / "Air2Lean/InvGenMain.lean").write_text("-- generator main\n")
        (self.root / "Fx/Fx").mkdir(parents=True)
        (self.root / "Fx/Fx/Gen.lean").write_text("-- translation\n")
        self.write_record()
        self.tracked = ["Fx/Fx/Gen.lean", "Fx/Fx/Inv.lean"]
        for patch in (mock.patch.object(gi, "ROOT", self.root),
                      mock.patch.object(gi, "git_files", side_effect=lambda *_: self.tracked)):
            patch.start()
            self.addCleanup(patch.stop)

    TARGETS = [("Fx/Fx/Inv.lean", "Fx", "Fx.Gen", "Fx")]
    REVISION = staticmethod(runpy.run_path(str(ROOT / "scripts/semantic-fingerprints.py"))["translator_revision"])

    def digest(self, rel):
        return hashlib.sha256((self.root / rel).read_bytes()).hexdigest()

    def write_record(self, path="Fx/Fx/Inv.lean", revision=None, body="import Fx.Gen\n",
                     modules=("Air2Lean.InvGen", "Air2Lean.InvGenMain"), **changes):
        generator = {"lean": "4.34.0", "modules": [[m, self.digest(m.replace(".", "/") + ".lean")] for m in modules]}
        generator["revision"] = revision or self.REVISION(generator)
        record = {"version": 3, "generator": generator, "inputs": [["Fx/Fx/Gen.lean", self.digest("Fx/Fx/Gen.lean")]],
                  "module": "Fx.Gen", "namespace": "Fx",
                  "loops": [{"loop": "f.loop5", "function": "f", "fingerprint": "ab" * 32, "none": "a call"}],
                  "output": hashlib.sha256(body.encode()).hexdigest(), **changes}
        (self.root / path).write_text(f"-- air2lean-invgen: {json.dumps(record)}\n{body}")

    def errors(self):
        return gi.invgen_errors(self.TARGETS)

    def test_current_record_passes_and_other_files_are_ignored(self):
        self.assertEqual(self.errors(), [])

    def test_changed_input_generator_or_toolchain_is_stale(self):
        (self.root / "Fx/Fx/Gen.lean").write_text("-- changed translation\n")
        (self.root / "Air2Lean/InvGen.lean").write_text("-- changed generator\n")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        error, = self.errors()
        self.assertIn("Fx/Fx/Inv.lean is stale", error)
        for what in ("Lean 4.34.0 (lean-toolchain leanprover/lean4:v4.35.0)", "generator module Air2Lean.InvGen",
                     "input Fx/Fx/Gen.lean"):
            self.assertIn(what, error)

    def test_hand_edit_below_the_record_fails(self):
        with open(self.root / "Fx/Fx/Inv.lean", "a") as f:
            f.write("def handWritten := 1\n")
        error, = self.errors()
        self.assertIn("not the generator's output", error)

    def test_inconsistent_old_foreign_or_missing_record_fails_closed(self):
        for changes, why in (({"revision": "0" * 64}, "consistent generator revision"),
                             ({"inputs": [[1, "x"]]}, "not the record of Fx.Gen"),
                             ({"inputs": [["/etc/hosts", "x"]]}, "not the record of Fx.Gen"),
                             ({"namespace": "Other"}, "not the record of Fx.Gen"),
                             ({"version": 2}, "not a version 3 record"),
                             ({"loops": [{"loop": "f.loop5", "none": "a call"}]}, "semantic fingerprint"),
                             ({"loops": [{"loop": "f.loop5", "function": "f", "fingerprint": "x"}]},
                              "semantic fingerprint"),
                             ({"modules": ("Air2Lean.InvGen",)}, "not the generator's")):
            self.write_record(**changes)
            error, = self.errors()
            self.assertIn("no valid air2lean-invgen record", error)
            self.assertIn(why, error)
        (self.root / "Fx/Fx/Inv.lean").write_text("import Fx.Gen\n")
        error, = self.errors()
        self.assertIn("no air2lean-invgen record on its first line", error)
        (self.root / "Fx/Fx/Inv.lean").unlink()
        error, = self.errors()
        self.assertIn("Fx/Fx/Inv.lean: no valid air2lean-invgen record", error)

    def test_target_with_contracts_records_its_specification(self):
        """A target generated with contracts (scripts/invgen.py CONTRACTS): the record names the
        specification module and the rules, and the module's source is an input: a module of the
        repository's package (`Fx.Spec` is `Fx/Spec.lean`), not of the target's fixture root, so
        that a variant of the target reads the same hand-written file."""
        (self.root / "Fx/Spec.lean").write_text("-- contracts\n")
        contracts = {"Fx/Fx/Inv.lean": ("Fx.Spec", ["Fx.rule"])}
        inputs = [[p, self.digest(p)] for p in ("Fx/Fx/Gen.lean", "Fx/Spec.lean")]
        self.write_record(inputs=inputs, specs=["Fx.Spec"], contracts=["Fx.rule"])
        self.assertEqual(gi.invgen_errors(self.TARGETS, contracts), [])
        # a record without them is not this target's, nor is one of other rules
        self.assertIn("not the record of Fx.Gen", gi.invgen_errors(self.TARGETS, {})[0])
        self.write_record(inputs=inputs, specs=["Fx.Spec"], contracts=["Fx.other"])
        self.assertIn("not the record of the contracts", gi.invgen_errors(self.TARGETS, contracts)[0])
        self.write_record()
        self.assertIn("not the record of Fx.Gen", gi.invgen_errors(self.TARGETS, contracts)[0])
        # a changed specification makes the file stale
        self.write_record(inputs=inputs, specs=["Fx.Spec"], contracts=["Fx.rule"])
        (self.root / "Fx/Spec.lean").write_text("-- changed contracts\n")
        error, = gi.invgen_errors(self.TARGETS, contracts)
        self.assertIn("is stale (input Fx/Spec.lean changed)", error)

    def test_record_outside_the_targets_fails(self):
        self.write_record(path="Fx/Fx/Other.lean")
        self.tracked = self.tracked + ["Fx/Fx/Other.lean", "Fx/Fx/Deleted.lean"]
        error, = self.errors()
        self.assertIn("Fx/Fx/Other.lean: an air2lean-invgen record that is not a target", error)


if __name__ == "__main__":
    unittest.main()
