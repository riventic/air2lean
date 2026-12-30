#!/usr/bin/env python3
"""Offline perf-budget gate tests: synthetic measurements and fake tools only.

No Lean, Lake or Zig process starts; the record test uses a Python stand-in for
`air2lean --timing-json` and skips elaboration/proof builds.
"""

import argparse
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from example_args import example_args  # noqa: E402
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("perf_budgets", ROOT / "scripts/perf-budgets.py")
perf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(perf)

TOLERANCE = {
    "translator": {"time_ratio": 2.0, "time_slack_seconds": 0.25, "rss_ratio": 1.5, "rss_slack_kib": 65536},
    "lean": {"time_ratio": 1.5, "time_slack_seconds": 10.0, "rss_ratio": 1.3, "rss_slack_kib": 262144},
}
PORTABLE = {
    "translator": {"time_ratio": 10.0, "time_slack_seconds": 1.0, "rss_ratio": 3.0, "rss_slack_kib": 131072},
    "lean": {"time_ratio": 6.0, "time_slack_seconds": 30.0, "rss_ratio": 2.0, "rss_slack_kib": 524288},
}
PLATFORM = {"system": "Linux", "machine": "x86_64"}


def measured_workload(scale=1.0, rss=100_000, sha="a" * 64):
    phases = {phase: {"seconds": 0.01 * scale} for phase in perf.INTERNAL_PHASES}
    phases["translate.cold"] = {"seconds": 0.08 * scale, "peak_rss_kib": rss}
    phases["translate.warm"] = {"seconds": 0.05 * scale, "peak_rss_kib": rss}
    phases["elaborate"] = {"seconds": 20.0 * scale, "peak_rss_kib": rss * 10}
    phases["proof.cold"] = {"seconds": 60.0 * scale, "peak_rss_kib": rss * 20}
    phases["proof.warm"] = {"seconds": 1.0 * scale, "peak_rss_kib": rss * 2}
    return {"status": "ok", "phases": phases,
            "output": {"bytes": 1234, "sha256": sha, "matches_reference": True}}


def measurement(**workloads):
    return {"schema": perf.MEASUREMENT_SCHEMA, "platform": dict(PLATFORM),
            "lean_num_threads": "1", "recorded_at": "2026-10-07T00:00:00+00:00",
            "revision": {"head": "0" * 40, "tracked_dirty": False},
            "translator": {"sha256": "f" * 64},
            "workloads": workloads or {"basic": measured_workload(), "layout": measured_workload()}}


AIR_VERSIONS = {"basic": "0.15.2", "layout": "0.16.0"}
# `basic` has a shared golden set; `layout` has one export per version.
AIR_DIRS = {"basic": "tests/golden/basic/air", "layout": "tests/golden/0.16.0/layout/air"}


def pending_budgets(ids=("basic", "layout")):
    return {"schema": perf.BUDGETS_SCHEMA, "status": "pending", "reference_platform": None,
            "tolerance": copy.deepcopy(TOLERANCE), "portable_tolerance": copy.deepcopy(PORTABLE),
            "workloads": [{"id": ident, "air": [AIR_DIRS[ident]],
                           "air_zig_version": AIR_VERSIONS[ident],
                           "namespace": ident.capitalize(), "prefix": ident + ".",
                           "translate_args": [], "reference_gen": f"Proofs/{ident.capitalize()}/Gen.lean",
                           "proof_modules": [], "budget": None} for ident in ids]}


def recorded_budgets():
    return perf.derive(pending_budgets(), measurement())


def kinds(findings):
    return sorted({item["kind"] for item in findings})


class CommittedBudgets(unittest.TestCase):
    def test_committed_file_is_valid(self):
        data = perf.load_json(perf.BUDGETS)
        self.assertEqual(perf.validate_budgets(data), [])
        ids = [workload["id"] for workload in data["workloads"]]
        self.assertGreaterEqual(len(ids), 5)
        # The proof phases build the committed Proofs/<Ex> modules, which are the same for every
        # Zig version: a workload of another version of an example whose proofs a workload
        # already measures lists none.
        proved = {workload["namespace"] for workload in data["workloads"] if workload["proof_modules"]}
        for workload in data["workloads"]:
            self.assertTrue((ROOT / workload["reference_gen"]).is_file(), workload["id"])
            self.assertIn(workload["namespace"], proved, workload["id"])
        # The default Zig version's translations are measured (Zig 0.17 first).
        default = json.loads((ROOT / "compatibility.json").read_text())["zig"]["default"]
        self.assertIn(default, {workload["air_zig_version"] for workload in data["workloads"]})

    def test_fixture_exports_follow_the_examples(self):
        # The 0.17.1 workloads translate the perf-budgets fixture's exports (exports.json,
        # scripts/fixture-exports.py); no export declares a filter of its own: it is the example's,
        # as scripts/check.sh builds it from examples/<x>/filter[-<version>].
        manifest = json.loads((ROOT / "tests/roadmap/perf-budgets/exports.json").read_text())
        spec = importlib.util.spec_from_file_location("fixture_exports", ROOT / "scripts/fixture-exports.py")
        fixture_exports = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fixture_exports)
        fixture_exports.manifest("perf-budgets")  # every entry is an example without a filter
        for entry in manifest["exports"]:
            self.assertNotIn("filter", entry, entry["out"])
            example = Path(entry["source"]).stem
            for version in entry["versions"]:
                derived = fixture_exports.entry_filter("perf-budgets", entry, version)
                self.assertTrue(derived.startswith(example + "."))
                extra = ROOT / "examples" / example
                for name in ("filter", "filter-" + version):
                    if (extra / name).is_file():
                        for line in (extra / name).read_text().splitlines():
                            self.assertIn(line.strip(), derived, (example, name))
        outs = {"tests/roadmap/perf-budgets/" + entry["out"].format(version=version)
                for entry in manifest["exports"] for version in entry["versions"]}
        data = perf.load_json(perf.BUDGETS)
        for workload in data["workloads"]:
            if any(directory.startswith("tests/roadmap/perf-budgets/") for directory in workload["air"]):
                self.assertTrue(set(workload["air"]) <= outs, workload["id"])
                example = workload["prefix"].rstrip(".")
                self.assertEqual(workload["translate_args"], example_args(ROOT, example),
                                 workload["id"])
        if data["status"] == "pending":
            self.assertTrue(any(workload["budget"] is None for workload in data["workloads"]))
        for workload in data["workloads"]:
            if workload["budget"] is not None:
                self.assertIs(perf.expected_output(workload["budget"])["matches_reference"], True, workload["id"])

    def test_validation_rejects_bad_documents(self):
        data = pending_budgets()
        data["workloads"].append(copy.deepcopy(data["workloads"][0]))
        self.assertTrue(any("duplicated" in error for error in perf.validate_budgets(data)))
        data = pending_budgets()
        data["workloads"][0]["air"] = ["tests/golden/no-such-example/air"]
        self.assertTrue(any("missing AIR" in error for error in perf.validate_budgets(data)))
        # Two golden folders of different Zig versions with different file names mix versions
        # (built explicitly, so it does not depend on which versions the shared goldens hold).
        data = pending_budgets()
        data["workloads"][0]["air"] = ["tests/golden/0.16.0/layout/air", "tests/golden/0.15.2/threads/air"]
        self.assertTrue(any("mixed AIR" in error for error in perf.validate_budgets(data)))
        data = pending_budgets()
        data["workloads"][0]["air_zig_version"] = "0.16.0"
        self.assertTrue(any("expected 0.16.0" in error for error in perf.validate_budgets(data)))
        # A `--profile` other than the AIR's own: the translator refuses it, so the workload is dead.
        data = pending_budgets()
        data["workloads"][0]["translate_args"] = ["--profile", "legacy-abi64-le"]
        self.assertTrue(any("select profile ['legacy-abi64-le']" in error for error in perf.validate_budgets(data)))
        data = pending_budgets()
        data["status"] = "recorded"
        self.assertTrue(any("pending" in error for error in perf.validate_budgets(data)))
        data = pending_budgets()
        data["tolerance"]["lean"]["time_ratio"] = 0.5
        self.assertTrue(any("at least 1" in error for error in perf.validate_budgets(data)))
        data = recorded_budgets()
        del data["workloads"][0]["budget"]["phases"]["elaborate"]["portable_max_seconds"]
        self.assertTrue(any("portable_max_seconds" in error for error in perf.validate_budgets(data)))
        self.assertEqual(perf.validate_budgets(recorded_budgets()), [])


class Gate(unittest.TestCase):
    def test_pass_within_tolerance(self):
        code, findings = perf.gate(recorded_budgets(), measurement(
            basic=measured_workload(scale=1.4, rss=125_000), layout=measured_workload()))
        self.assertEqual((code, findings), (0, []))

    def test_time_regression(self):
        code, findings = perf.gate(recorded_budgets(), measurement(
            basic=measured_workload(scale=3.0), layout=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["time-regression"])
        self.assertIn("proof.cold", {item["phase"] for item in findings})
        self.assertEqual({item["workload"] for item in findings}, {"basic"})

    def test_small_translator_noise_is_absorbed_by_slack(self):
        # 0.05s -> 0.25s is 5x but within the 0.25s absolute slack (limit 0.30s).
        budgets = recorded_budgets()
        self.assertEqual(budgets["workloads"][0]["budget"]["phases"]["translate.warm"]["max_seconds"], 0.3)
        noisy = measured_workload()
        noisy["phases"]["translate.warm"]["seconds"] = 0.25
        self.assertEqual(perf.gate(budgets, measurement(basic=noisy, layout=measured_workload()))[0], 0)

    def test_memory_regression(self):
        code, findings = perf.gate(recorded_budgets(), measurement(
            basic=measured_workload(rss=1_000_000), layout=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["memory-regression"])

    def test_missing_workload(self):
        code, findings = perf.gate(recorded_budgets(), measurement(basic=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual(findings[0]["kind"], "missing-workload")
        self.assertEqual(findings[0]["workload"], "layout")

    def test_missing_phase(self):
        partial = measured_workload()
        del partial["phases"]["proof.cold"]
        code, findings = perf.gate(recorded_budgets(), measurement(basic=partial, layout=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual([(item["kind"], item.get("phase")) for item in findings],
                         [("missing-phase", "proof.cold")])

    def test_failed_and_unbudgeted_workloads(self):
        code, findings = perf.gate(recorded_budgets(), measurement(
            basic={"status": "failed", "error": "translator exited 1"},
            layout=measured_workload(), vectors=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["failed-workload", "unbudgeted-workload"])

    def test_output_change_is_a_preservation_failure(self):
        code, findings = perf.gate(recorded_budgets(), measurement(
            basic=measured_workload(sha="b" * 64), layout=measured_workload()))
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["output-changed"])

    def test_output_and_limits_are_gated_apart(self):
        slow = measurement(basic=measured_workload(scale=100.0, sha="b" * 64), layout=measured_workload())
        for only, kind in (("output", "output-changed"), ("limits", "time-regression")):
            code, findings = perf.gate(recorded_budgets(), slow, portable=True, only=only)
            self.assertEqual((code, kinds(findings)), (1, [kind]))
            # Neither half hides a workload that was not measured.
            missing = measurement(basic=measured_workload())
            self.assertEqual(kinds(perf.gate(recorded_budgets(), missing, only=only)[1]), ["missing-workload"])

    def test_pending_budgets(self):
        code, findings = perf.gate(pending_budgets(), measurement())
        self.assertEqual(code, perf.EXIT_PENDING)
        self.assertEqual(kinds(findings), ["pending"])
        code, _ = perf.gate(pending_budgets(), measurement(), allow_pending=True)
        self.assertEqual(code, 0)
        # Pending never hides a real failure.
        code, findings = perf.gate(pending_budgets(), measurement(basic=measured_workload()),
                                   allow_pending=True)
        self.assertEqual((code, kinds(findings)), (1, ["missing-workload", "pending"]))

    def test_platform_and_serialization(self):
        other = measurement()
        other["platform"] = {"system": "Darwin", "machine": "arm64"}
        code, findings = perf.gate(recorded_budgets(), other)
        self.assertEqual((code, kinds(findings)), (1, ["platform-mismatch"]))
        self.assertEqual(perf.gate(recorded_budgets(), other, allow_platform_mismatch=True)[0], 0)
        parallel = measurement()
        parallel["lean_num_threads"] = None
        self.assertEqual(kinds(perf.gate(recorded_budgets(), parallel)[1]), ["unserialized-measurement"])
        self.assertEqual(perf.gate(recorded_budgets(), {"schema": "other"})[0], 1)


class PortableGate(unittest.TestCase):
    def other_platform(self, **workloads):
        data = measurement(**workloads)
        data["platform"] = {"system": "Darwin", "machine": "arm64"}  # not the reference platform
        return data

    def test_ignores_platform_and_absorbs_runner_noise(self):
        budgets = recorded_budgets()
        noisy = self.other_platform(basic=measured_workload(scale=4.0, rss=150_000),
                                    layout=measured_workload())
        # Reference limits fail on the wrong platform and on the 4x slowdown ...
        self.assertEqual(perf.gate(budgets, noisy)[0], 1)
        # ... the portable limits (10x translator, 6x lean + slack) accept it.
        self.assertEqual(perf.gate(budgets, noisy, portable=True), (0, []))

    def test_catches_gross_regression(self):
        code, findings = perf.gate(recorded_budgets(), self.other_platform(
            basic=measured_workload(scale=100.0), layout=measured_workload()), portable=True)
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["time-regression"])
        self.assertEqual({item["workload"] for item in findings}, {"basic"})
        self.assertNotIn("proof.cold", {item["phase"] for item in findings})  # not a portable phase

    def test_catches_memory_blowup_and_output_change(self):
        code, findings = perf.gate(recorded_budgets(), self.other_platform(
            basic=measured_workload(rss=10_000_000, sha="b" * 64), layout=measured_workload()), portable=True)
        self.assertEqual(code, 1)
        self.assertEqual(kinds(findings), ["memory-regression", "output-changed"])

    def test_missing_portable_phase_fails_but_skipped_proofs_do_not(self):
        lean_only = measured_workload()
        del lean_only["phases"]["proof.cold"], lean_only["phases"]["proof.warm"]
        self.assertEqual(perf.gate(recorded_budgets(), self.other_platform(
            basic=lean_only, layout=measured_workload()), portable=True)[0], 0)
        broken = measured_workload()
        del broken["phases"]["elaborate"]
        code, findings = perf.gate(recorded_budgets(), self.other_platform(
            basic=broken, layout=measured_workload()), portable=True)
        self.assertEqual((code, kinds(findings)), (1, ["missing-phase"]))

    def test_portable_limits_are_looser_than_reference_limits(self):
        for workload in recorded_budgets()["workloads"]:
            for limits in workload["budget"]["phases"].values():
                self.assertGreaterEqual(limits["portable_max_seconds"], limits["max_seconds"])
                if "max_peak_rss_kib" in limits:
                    self.assertGreaterEqual(limits["portable_max_peak_rss_kib"], limits["max_peak_rss_kib"])


CALIBRATION_SHA = perf.digest(ROOT / perf.CALIBRATION)


def calibrated_measurement(scale=1.0, unit=5.0, proof_scale=None, modules=None, **overrides):
    """A measurement whose every Lean time is `scale` times the reference one, calibration included."""
    def workload(factor):
        data = measured_workload(scale=factor)
        if modules is not None:
            data["modules"] = {name: {"seconds": seconds * factor, "peak_rss_kib": 1000} for name, seconds in modules.items()}
        return data
    data = measurement(basic=workload(scale), layout=workload(scale))
    data["workloads"]["basic"]["proof_modules"] = perf.module_closure(ROOT, modules or ())
    data["platform"] = {"system": "Linux", "machine": "aarch64"}  # not the reference platform
    data["calibration"] = {"file": perf.CALIBRATION, "sha256": CALIBRATION_SHA, "runs": [unit * scale] * 3,
                           "seconds": unit * scale}
    for name, value in overrides.items():
        data[name] = value
    if proof_scale is not None:
        for result in data["workloads"].values():
            for phase in ("proof.cold", "proof.warm"):
                result["phases"][phase]["seconds"] *= proof_scale
    return data


def calibrated_budgets(modules=None):
    base = calibrated_measurement(modules=modules)
    base["platform"] = dict(PLATFORM)
    pending = pending_budgets()
    pending["workloads"][0]["proof_modules"] = base["workloads"]["basic"]["proof_modules"]
    base["workloads"]["layout"].pop("modules", None)  # its proof modules are not listed here
    return perf.derive(pending, base)


class NormalizedGate(unittest.TestCase):
    """Proof time on any machine, as a multiple of the calibration run of the same measurement."""

    def test_derive_records_calibration_ratios_and_hotspot_modules(self):
        budgets = calibrated_budgets({"Proofs.Basic.Proofs": 30.0, "Proofs.Basic.Gen": 0.5})
        self.assertEqual(perf.validate_budgets(budgets), [])
        self.assertEqual(budgets["calibration"]["baseline_seconds"], 5.0)
        self.assertEqual(budgets["calibration"]["sha256"], CALIBRATION_SHA)
        phases = budgets["workloads"][0]["budget"]["phases"]
        self.assertEqual(phases["proof.cold"]["baseline_ratio"], 12.0)          # 60 s / 5 s
        self.assertEqual(phases["proof.cold"]["max_ratio"], 24.0)               # x2
        self.assertEqual(phases["proof.warm"]["max_ratio"], 2.2)                # 0.2 + 2 slack units (> 0.2 x 2)
        self.assertNotIn("max_ratio", phases["parse"])
        modules = budgets["workloads"][0]["budget"]["modules"]
        self.assertEqual(list(modules), ["Proofs.Basic.Proofs"])               # only hotspots, >= 2 s
        self.assertEqual(modules["Proofs.Basic.Proofs"]["max_ratio"], 12.0)    # 6 units x2

    def test_a_uniformly_slower_machine_passes_and_a_proof_regression_fails(self):
        budgets = calibrated_budgets({"Proofs.Basic.Proofs": 30.0})
        slow = calibrated_measurement(scale=4.0, modules={"Proofs.Basic.Proofs": 30.0})
        self.assertEqual(perf.gate(budgets, slow, normalized=True), (0, []))
        self.assertEqual(perf.gate(budgets, slow)[0], 1)                         # the reference limits are for the reference machine
        code, findings = perf.gate(budgets, calibrated_measurement(scale=4.0, proof_scale=3.5, modules={"Proofs.Basic.Proofs": 30.0}), normalized=True)
        self.assertEqual((code, kinds(findings)), (1, ["time-regression"]))
        self.assertEqual({item["phase"] for item in findings}, {"proof.cold"})
        self.assertIn("calibration units", findings[0]["message"])

    def test_a_hotspot_module_regression_fails_on_its_own(self):
        budgets = calibrated_budgets({"Proofs.Basic.Proofs": 30.0})
        worse = calibrated_measurement(modules={"Proofs.Basic.Proofs": 100.0})
        code, findings = perf.gate(budgets, worse, normalized=True)
        self.assertEqual((code, kinds(findings)), (1, ["time-regression"]))
        self.assertTrue(all("Proofs.Basic.Proofs" in item["message"] for item in findings))
        absent = calibrated_measurement(modules={"Proofs.Basic.Gen": 1.0})
        self.assertEqual(perf.gate(budgets, absent, normalized=True)[0], 1)    # a budgeted hotspot is not silently dropped
        self.assertEqual(perf.gate(budgets, calibrated_measurement(), normalized=True)[0], 1)  # no per-module run: fail closed

    def test_a_partial_measurement_gates_only_its_workloads(self):
        budgets = calibrated_budgets({"Proofs.Basic.Proofs": 30.0})
        data = calibrated_measurement(modules={"Proofs.Basic.Proofs": 30.0})
        del data["workloads"]["layout"]
        self.assertEqual(kinds(perf.gate(budgets, data, normalized=True)[1]), ["missing-workload"])
        self.assertEqual(perf.gate(budgets, data, normalized=True, only_workloads=["basic"]), (0, []))
        code, findings = perf.gate(budgets, data, normalized=True, only_workloads=["nope"])
        self.assertEqual((code, kinds(findings)), (1, ["missing-workload"]))

    def test_a_missing_or_foreign_calibration_fails_closed(self):
        budgets = calibrated_budgets()
        none = calibrated_measurement(); del none["calibration"]
        foreign = calibrated_measurement(); foreign["calibration"]["sha256"] = "0" * 64
        zero = calibrated_measurement(); zero["calibration"]["seconds"] = 0
        for bad in (none, foreign, zero):
            code, findings = perf.gate(budgets, bad, normalized=True)
            self.assertEqual((code, kinds(findings)), (1, ["missing-calibration"]))
        uncalibrated = recorded_budgets()
        self.assertEqual(kinds(perf.gate(uncalibrated, calibrated_measurement(), normalized=True)[1]), ["missing-calibration"])

    def test_the_translator_and_output_checks_still_apply(self):
        budgets = calibrated_budgets()
        data = calibrated_measurement()
        data["workloads"]["basic"]["output"]["sha256"] = "b" * 64
        data["workloads"]["basic"]["phases"]["parse"]["seconds"] = 100.0
        self.assertEqual(kinds(perf.gate(budgets, data, normalized=True)[1]), ["output-changed", "time-regression"])

    def test_validation_requires_ratios_and_the_recorded_calibration_file(self):
        budgets = calibrated_budgets()
        broken = copy.deepcopy(budgets)
        del broken["workloads"][0]["budget"]["phases"]["proof.cold"]["max_ratio"]
        self.assertTrue(any("max_ratio" in error for error in perf.validate_budgets(broken)))
        changed = copy.deepcopy(budgets)
        changed["calibration"]["sha256"] = "0" * 64
        self.assertTrue(any("calibration file changed" in error for error in perf.validate_budgets(changed)))
        loose = copy.deepcopy(budgets)
        loose["normalized_tolerance"]["lean"]["time_ratio"] = 0.5
        self.assertTrue(any("normalized_tolerance" in error for error in perf.validate_budgets(loose)))

    def test_derive_refuses_a_measurement_of_another_calibration_file(self):
        data = calibrated_measurement(); data["platform"] = dict(PLATFORM)
        data["calibration"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "calibration"):
            perf.derive(pending_budgets(), data)

    def test_calibration_workload_needs_no_imports(self):
        text = (ROOT / perf.CALIBRATION).read_text()
        self.assertFalse([line for line in text.splitlines() if line.startswith("import ")])
        self.assertGreater(text.count("theorem "), 500)


REFERENCE = "Proofs/Basic/Gen.lean"
CHANGE = {"since": "0" * 40, "change": "#1", "effect": "a new line after each definition",
          "commits": ["c" * 40], "workloads": ["basic"]}


class AcceptedOutput(unittest.TestCase):
    """A changed output is expected once it equals the reference and each change has evidence."""

    NEW = {"sha256": "b" * 64, "bytes": 1, "matches_reference": True, "revision": "d" * 40,
           "record": "-- p1"}

    def accept(self, output=NEW, evidence=(CHANGE,), commits=("c" * 40,)):
        budgets = recorded_budgets()
        budgets["output_evidence"] = copy.deepcopy(list(evidence))
        perf.accept(budgets, budgets["workloads"][0], dict(output), lambda *_: list(commits))
        return budgets

    def test_an_accepted_output_passes_and_leaves_the_limits_alone(self):
        budgets = self.accept()
        self.assertEqual(perf.validate_budgets(budgets), [])
        self.assertEqual(budgets["workloads"][0]["budget"]["phases"],
                         recorded_budgets()["workloads"][0]["budget"]["phases"])
        new = measurement(basic=measured_workload(sha="b" * 64), layout=measured_workload())
        self.assertEqual(perf.gate(budgets, new), (0, []))
        # The next change is again a failure, also one back to the baseline's output.
        for sha in ("a" * 64, "e" * 64):
            other = measurement(basic=measured_workload(sha=sha), layout=measured_workload())
            self.assertEqual(kinds(perf.gate(budgets, other)[1]), ["output-changed"])

    def test_an_output_that_is_not_the_reference_is_refused(self):
        for matches in (False, None):
            with self.assertRaisesRegex(ValueError, "differs from its reference"):
                self.accept({**self.NEW, "matches_reference": matches})

    def test_a_change_without_evidence_is_refused(self):
        with self.assertRaisesRegex(ValueError, "no evidence for cccccccccc"):
            self.accept(evidence=())
        with self.assertRaisesRegex(ValueError, "no evidence for cccccccccc"):
            self.accept(evidence=({**CHANGE, "effect": " "},))
        with self.assertRaisesRegex(ValueError, "no evidence for cccccccccc"):
            self.accept(evidence=({**CHANGE, "since": "1" * 40},))  # evidence for an older baseline
        with self.assertRaisesRegex(ValueError, "no evidence for ffffffffff"):
            self.accept(commits=("c" * 40, "f" * 40))
        with self.assertRaisesRegex(ValueError, "explains the change"):
            self.accept(commits=())

    def test_a_written_effect_does_not_speak_for_a_later_commit(self):
        budgets = self.accept()
        workload = budgets["workloads"][0]
        with mock.patch.object(perf, "change_of", lambda commit: "#1"):
            perf.write_evidence(budgets, workload, ["c" * 40, "f" * 40, "e" * 40])
        self.assertEqual([(row["commits"], row["effect"]) for row in budgets["output_evidence"]],
                         [(["c" * 40], CHANGE["effect"]), (["f" * 40, "e" * 40], "")])
        self.assertEqual(perf.missing_evidence(budgets, workload, ["c" * 40, "f" * 40]), ["f" * 40])
        self.assertTrue(perf.validate_budgets(budgets))

    def test_the_baseline_output_needs_no_acceptance(self):
        budgets = self.accept({**self.NEW, "sha256": "a" * 64, "matches_reference": False}, evidence=())
        self.assertNotIn("accepted_output", budgets["workloads"][0]["budget"])

    def test_another_first_line_needs_its_own_evidence(self):
        budgets = self.accept()
        workload = budgets["workloads"][0]
        changed = {**self.NEW, "sha256": "e" * 64, "record": "-- p2"}
        for effect in ("", "the first line names the profile p2"):
            if effect:
                budgets["output_evidence"][-1]["effect"] = effect
                perf.accept(budgets, workload, changed, lambda *_: ["c" * 40])
            else:
                with self.assertRaisesRegex(ValueError, "no evidence for record:"):
                    perf.accept(budgets, workload, changed, lambda *_: ["c" * 40])
                self.assertEqual(workload["budget"]["accepted_output"], self.NEW)
        self.assertEqual(workload["budget"]["accepted_output"], changed)
        self.assertEqual(len(budgets["output_evidence"]), 2)
        self.assertEqual(perf.validate_budgets(budgets), [])

    def test_validation_refuses_an_acceptance_without_evidence_rows(self):
        """The hash and the commits need the history: Attribution.test_a_hand_written_acceptance_is_refused."""
        for broken in (lambda b: b.update(output_evidence=[]),
                       lambda b: b["output_evidence"][0].update(effect=""),
                       lambda b: b["output_evidence"][0].update(since="1" * 40),
                       lambda b: b["workloads"][0]["budget"]["accepted_output"].update(matches_reference=False)):
            budgets = self.accept()
            broken(budgets)
            self.assertTrue(any("accepted_output" in error for error in perf.validate_budgets(budgets)))
        budgets = self.accept()
        budgets["output_evidence"][0]["workloads"] = ["nope"]
        self.assertTrue(any("unknown workload" in error for error in perf.validate_budgets(budgets)))

    def test_a_rebaseline_needs_the_evidence_too(self):
        new = measurement(basic=measured_workload(sha="b" * 64), layout=measured_workload())
        with self.assertRaisesRegex(ValueError, "accept-output first"):
            perf.derive(recorded_budgets(), new)
        budget = perf.derive(self.accept(), new)["workloads"][0]["budget"]
        self.assertEqual(budget["output"]["sha256"], "b" * 64)
        self.assertNotIn("accepted_output", budget)


class Attribution(unittest.TestCase):
    """`output_changes` on a real repository with one workload, whose reference is Gen.lean."""

    WORKLOAD = {"id": "w", "air": ["air"], "namespace": "W", "prefix": "w.", "translate_args": [],
                "reference_gen": "Gen.lean"}

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.addCleanup(self.clear)
        self.clear()
        for name, value in (("ROOT", self.root), ("BUDGETS", self.root / "budgets.json")):
            patched = mock.patch.object(perf, name, value)
            patched.start()
            self.addCleanup(patched.stop)
        self.git("init", "-q", "-b", "main")
        self.entry()
        self.air("p1")
        self.commit("root", "a", "b", "c")
        self.base = self.commit("base", "a", "b", "c", "d")

    @staticmethod
    def clear():
        if perf.object_reader.cache_info().currsize:
            perf.object_reader().communicate()
        for value in vars(perf).values():
            if hasattr(value, "cache_clear"):
                value.cache_clear()

    def git(self, *args, check=True):
        identity = ("-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false",
                    "-c", "core.hooksPath=/dev/null")
        return subprocess.run(["git", "-C", str(self.root), *identity, *args], check=check,
                              capture_output=True, text=True).stdout.strip()

    def entry(self, **changed):
        perf.write_json(self.root / "budgets.json", {"workloads": [{**self.WORKLOAD, **changed}]})

    def air(self, profile):
        (self.root / "air").mkdir(exist_ok=True)
        (self.root / "air/f.json").write_text(json.dumps({"profile": {"name": profile}}))

    def commit(self, message, *lines, path="Gen.lean"):
        if lines:
            (self.root / path).write_text("\n".join(lines) + "\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def budgets(self, **changed):
        return {"workloads": [{**self.WORKLOAD, **changed,
                               "budget": {"recorded": {"revision": self.base}, "output": {}}}]}

    def changes(self, **changed):
        self.clear()
        budgets = self.budgets(**changed)
        return set(perf.output_changes(budgets, budgets["workloads"][0]))

    def test_each_change_is_attributed_to_its_commit_and_pull_request(self):
        self.git("switch", "-q", "-c", "one")
        one = self.commit("change a", "A", "b", "c", "d")
        self.git("switch", "-q", "main")
        tried = self.commit("try x", "a", "b", "c", "d", "x")
        undone = self.commit("undo x", "a", "b", "c", "d")
        self.git("merge", "-q", "--no-ff", "-m", "Merge PR #7 (one)", "one")
        direct = self.commit("drop d", "A", "b", "c")
        self.assertEqual(self.changes(), {one, tried, undone, direct})
        self.assertEqual(perf.change_of(one), "#7")
        self.assertEqual(perf.change_of(direct), direct[:10])

    def test_changes_that_cancel_as_a_multiset_of_lines_are_listed(self):
        """`f` adds and `g` subtracts; afterwards it is the other way round."""
        self.base = self.commit("functions", "f", "add", "g", "sub")
        first = self.commit("f subtracts", "f", "sub", "g", "sub")
        second = self.commit("g adds", "f", "sub", "g", "add")
        self.assertEqual(self.changes(), {first, second})

    def test_a_swap_made_in_a_merge_is_listed(self):
        lines = ("f", "add", "1", "2", "3", "4", "g", "sub")
        self.base = self.commit("functions", *lines)
        self.git("switch", "-q", "-c", "one")
        (self.root / "other").write_text("x")
        self.commit("elsewhere")
        self.git("switch", "-q", "main")
        ours = self.commit("a line", *lines, "h")
        self.git("merge", "-q", "--no-ff", "--no-commit", "one")
        merge = self.commit("Merge PR #8 (one)", "f", "sub", "1", "2", "3", "4", "g", "add", "h")
        self.assertEqual(self.changes(), {ours, merge})

    def test_an_edit_made_in_a_merge_is_the_merge_s(self):
        lines = tuple("abcdefgh")
        self.base = self.commit("lines", *lines)
        self.git("switch", "-q", "-c", "one")
        one = self.commit("change a", "A", *lines[1:])
        self.git("switch", "-q", "main")
        other = self.commit("change h", *lines[:-1], "H")
        self.git("merge", "-q", "--no-ff", "-m", "Merge PR #8 (one)", "one")
        self.assertEqual(self.changes(), {one, other})  # git's own merge changes nothing itself
        (self.root / "Gen.lean").write_text("\n".join(("A", *lines[1:4], "E", *lines[5:-1], "H")) + "\n")
        self.git("commit", "-q", "-a", "--amend", "--no-edit")
        self.assertEqual(self.changes(), {one, other, self.git("rev-parse", "HEAD")})

    def test_a_change_that_a_merge_dropped_is_the_merge_s(self):
        self.git("switch", "-q", "-c", "old", self.base + "^")
        (self.root / "other").write_text("x")
        self.commit("other")
        self.git("merge", "-q", "-s", "ours", "-m", "Merge PR #9", "main")
        self.assertEqual(self.changes(), {self.git("rev-parse", "HEAD")})

    def test_a_merge_of_three_parents(self):
        for name, path in (("one", "x"), ("two", "y")):
            self.git("switch", "-q", "-c", name, self.base)
            (self.root / path).write_text("x")
            self.commit(name)
        self.git("switch", "-q", "main")
        change = self.commit("change a", "A", "b", "c", "d")
        self.git("merge", "-q", "-m", "octopus", "one", "two")
        self.assertEqual(len(self.git("log", "-1", "--format=%P").split()), 3)
        self.assertEqual(self.changes(), {change})
        (self.root / "Gen.lean").write_text("A\nb\nC\nd\n")
        self.git("commit", "-q", "-a", "--amend", "--no-edit")
        self.assertEqual(self.changes(), {change, self.git("rev-parse", "HEAD")})

    def test_the_profile_and_the_entry_count(self):
        self.air("p2")
        profile = self.commit("another target")
        self.entry(translate_args=["--x"])
        entry = self.commit("another flag")
        self.assertEqual(self.changes(translate_args=["--x"]), {profile, entry})
        with self.assertRaisesRegex(RuntimeError, "commit the changed workload entry first"):
            self.changes()

    def test_the_paths_are_those_of_each_revision(self):
        """A change of the old reference counts after the entry moved to another one."""
        old = self.commit("change a", "A", "b", "c", "d")
        new = self.commit("a second reference", "A", "b", "c", "d", path="New.lean")
        self.entry(reference_gen="New.lean")
        moved = self.commit("take it")
        self.assertEqual(self.changes(reference_gen="New.lean"), {old, new, moved})

    def test_a_history_cut_after_the_baseline_is_refused(self):
        self.commit("new", "a", "b", "c", "d", "e")
        head = self.commit("newer", "a", "b", "c", "d", "e", "f")
        (self.root / ".git/shallow").write_text(head + "\n")
        with self.assertRaisesRegex(perf.Unfetched, "incomplete"):
            self.changes()
        self.base = "1" * 40
        with self.assertRaisesRegex(perf.Unfetched, "incomplete"):
            self.changes()

    def test_no_change_has_no_commits(self):
        (self.root / "other").write_text("x")
        self.commit("other")
        self.assertEqual(self.changes(), set())

    def command(self, budgets, *options):
        """(exit code, error lines) of `output-changes`."""
        self.clear()
        path = self.root / ".git/checked.json"
        path.write_text(json.dumps(budgets))
        output = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            code = perf.main(["output-changes", "--budgets", str(path), *options])
        return code, [line for line in output.getvalue().splitlines() if line.startswith("error: ")]

    def accepted(self):
        change = self.commit("change a", "A", "b", "c", "d")
        budgets = self.budgets()
        generated = b"-- air2lean-profile: p1\nA\nb\nc\nd\n"
        budgets["workloads"][0]["budget"]["accepted_output"] = {
            "sha256": hashlib.sha256(generated).hexdigest(), "bytes": len(generated), "matches_reference": True,
            "revision": change, "record": "-- air2lean-profile: p1"}
        budgets["output_evidence"] = [{"since": self.base, "change": "#1", "effect": "a is A",
                                       "commits": [change], "workloads": ["w"]}]
        return budgets

    def test_a_hand_written_acceptance_is_refused(self):
        budgets = self.accepted()
        self.assertEqual(self.command(budgets), (0, []))
        accepted = budgets["workloads"][0]["budget"]["accepted_output"]
        row = budgets["output_evidence"][0]
        for place, key, value, message in (
                (accepted, "sha256", "f" * 64, "the output the gate expects is not Gen.lean"),
                (accepted, "record", "-- air2lean-profile: p2", "the output the gate expects is not Gen.lean"),
                (accepted, "record", None, "its first line is not recorded"),
                (row, "commits", ["e" * 40], "eeeeeeeeee changed no output"),
                (row, "commits", [*row["commits"], "e" * 40], "eeeeeeeeee changed no output"),
                (row, "commits", [self.base], "none of its commits changed w"),
                (row, "effect", "", "no evidence for")):
            with self.subTest(key=key, value=value), mock.patch.dict(place, {key: value}):
                code, errors = self.command(budgets)
                self.assertEqual(code, 1)
                self.assertTrue(any(message in error for error in errors), errors)

    def test_the_rows_of_an_older_baseline_stay(self):
        budgets = self.accepted()
        old = budgets["output_evidence"]
        budget = budgets["workloads"][0]["budget"]
        self.base = budget["recorded"]["revision"] = self.git("rev-parse", "HEAD")
        budget["output"] = budget.pop("accepted_output")
        self.assertEqual(self.command(budgets), (0, []))
        old[0]["commits"].append("e" * 40)
        self.assertEqual(self.command(budgets)[0], 1)

    def test_a_reference_changed_after_the_acceptance_is_refused(self):
        budgets = self.accepted()
        later = self.commit("change b", "A", "B", "c", "d")
        code, errors = self.command(budgets)
        self.assertEqual(code, 1)
        self.assertEqual(len(errors), 2, errors)
        self.assertIn(f"no evidence for {later[:10]}", errors[0])
        self.assertIn("is not Gen.lean", errors[1])

    def test_only_a_missing_history_passes_as_unfetched(self):
        budgets = self.accepted()
        budgets["workloads"][0]["budget"]["accepted_output"]["sha256"] = "f" * 64
        self.assertEqual(self.command(budgets, "--allow-unfetched")[0], 1)
        (self.root / ".git/shallow").write_text(self.git("rev-parse", "HEAD") + "\n")
        self.assertEqual(self.command(budgets, "--allow-unfetched"), (0, []))
        self.assertEqual(self.command(budgets)[0], 1)

    def test_the_waiting_modules_never_rise_again(self):
        budgets = self.budgets()
        for count in (5, 3):
            perf.write_json(self.root / "budgets.json", {"workloads": [self.WORKLOAD], perf.WAITING: count})
            self.commit(f"{count} modules wait")
        self.clear()
        for count, errors in ((2, []), (3, []), (4, [f"{perf.WAITING} rose from 3 to 4"])):
            self.assertEqual(perf.waiting_errors({**budgets, perf.WAITING: count}), errors)

    def test_accept_output_needs_committed_inputs(self):
        budgets = self.budgets()
        args = argparse.Namespace(workload=None, air2lean="/nonexistent", budgets=None)
        for path in ("air/new.json", "Gen.lean", "Air2Lean/Emit.lean", "ZigLean/Prim.lean", "lakefile.toml"):
            target = self.root / path
            before = target.read_bytes() if target.exists() else None
            target.parent.mkdir(exist_ok=True)
            target.write_text("changed\n")
            with self.subTest(path=path), self.assertRaisesRegex(RuntimeError, path):
                perf.accept_output(args, budgets)
            target.unlink() if before is None else target.write_bytes(before)


class ProofModules(unittest.TestCase):
    def test_validation_refuses_an_imported_module_that_no_workload_lists(self):
        data = perf.load_json(perf.BUDGETS)
        workload = next(w for w in data["workloads"] if w["id"] == "basic")
        workload["proof_modules"].remove("Proofs.Basic.Inv")
        self.assertTrue(any("basic: proof module Proofs.Basic.Inv is imported but not listed" in error
                            for error in perf.validate_budgets(data)))

    def test_a_shared_module_has_one_owner(self):
        data = perf.load_json(perf.BUDGETS)
        shared = "Proofs.Shared.Handoff.Protocol"
        owners = [w for w in data["workloads"] if shared in w["proof_modules"]]
        self.assertEqual(len(owners), 1)
        other = next(w for w in data["workloads"] if w["id"] == "sync")
        self.assertIsNot(owners[0], other)
        self.assertIn(shared, perf.module_closure(ROOT, other["proof_modules"]))
        other["proof_modules"].append(shared)
        self.assertTrue(any(f"{shared} is already measured by" in error for error in perf.validate_budgets(data)))

    def test_the_number_of_waiting_modules_only_falls(self):
        data = perf.load_json(perf.BUDGETS)
        workload = next(w for w in data["workloads"] if w["id"] == "basic")
        count = data[perf.WAITING]
        self.assertEqual(count, sum(len(perf.unbudgeted_modules(w)) for w in data["workloads"]))
        workload["budget"]["proof_modules"].pop()  # one more module without a limit
        self.assertTrue(any(f"{count + 1} proof modules have no limit" in error
                            for error in perf.validate_budgets(data)))
        # The recording that gives the module its limit starts from this document; a count that is too high stays wrong.
        self.assertEqual(perf.validate_budgets(data, rebaseline=True), [])
        self.assertTrue(any("proof modules have no limit" in error for error in
                            perf.validate_budgets({**data, perf.WAITING: count + 2}, rebaseline=True)))
        with tempfile.TemporaryDirectory() as temporary, contextlib.redirect_stdout(io.StringIO()):
            path = Path(temporary) / "budgets.json"
            for before, after in ((count, count), (count + 5, count + 1)):
                path.write_text(json.dumps({**data, perf.WAITING: before}))
                perf.main(["modules", "--budgets", str(path), "--write"])
                self.assertEqual(perf.load_json(path)[perf.WAITING], after)

    def test_a_baseline_without_timed_modules_is_refused(self):
        for value in ([], None):
            data = perf.load_json(perf.BUDGETS)
            workload = next(w for w in data["workloads"] if w["id"] == "basic")
            workload["budget"]["proof_modules"] = value
            data[perf.WAITING] = sum(len(perf.unbudgeted_modules(w)) for w in data["workloads"])
            self.assertTrue(any("basic: budget.proof_modules must list" in error
                                for error in perf.validate_budgets(data)))

    def test_modules_writes_the_closure_that_validation_demands(self):
        data = perf.load_json(perf.BUDGETS)
        wanted = {w["id"]: w["proof_modules"] for w in data["workloads"]}
        for workload in data["workloads"]:  # keep the modules the baseline timed
            workload["proof_modules"] = perf.gated_modules(workload)
        with tempfile.TemporaryDirectory() as temporary, contextlib.redirect_stdout(io.StringIO()):
            path = Path(temporary) / "budgets.json"
            path.write_text(json.dumps(data))
            self.assertEqual(perf.main(["modules", "--budgets", str(path)]), 1)
            self.assertEqual(perf.main(["modules", "--budgets", str(path), "--write"]), 0)
            written = perf.load_json(path)
        self.assertEqual(perf.validate_budgets(written), [])
        self.assertEqual({w["id"]: w["proof_modules"] for w in written["workloads"]}, wanted)

    def test_a_module_listed_after_the_baseline_waits_for_the_rebaseline(self):
        budgets = calibrated_budgets({"Proofs.Basic.Proofs": 30.0})
        basic = budgets["workloads"][0]
        timed = list(basic["proof_modules"])
        basic["budget"]["proof_modules"] = [m for m in timed if m != "Proofs.Basic.Inv"]
        self.assertEqual(perf.unbudgeted_modules(basic), ["Proofs.Basic.Inv"])
        self.assertEqual(perf.gated_modules(basic), basic["budget"]["proof_modules"])
        # A measurement of every module is held against no limit of the fewer ones ...
        data = calibrated_measurement(modules={"Proofs.Basic.Proofs": 30.0})
        self.assertEqual(kinds(perf.gate(budgets, data, normalized=True)[1]), ["other-modules"])
        # ... and a baseline needs every module.
        data["platform"] = dict(PLATFORM)
        data["workloads"]["basic"]["proof_modules"] = perf.gated_modules(basic)
        with self.assertRaisesRegex(ValueError, "--rebaseline"):
            perf.derive(budgets, data)


class CiSteps(unittest.TestCase):
    """The three gates of the CI job are apart: none hides what another one finds."""

    def test_the_output_gate_runs_last_and_a_failure_skips_no_gate(self):
        text = (ROOT / ".github/workflows/ci.yml").read_text()
        steps = {part.split("\n", 1)[0]: part for part in text.split("\n      - name: ")[1:]}
        prefix = "Performance budget regression gate "
        names = [name for name in steps if name.startswith(prefix)]
        self.assertEqual(names, [prefix + "(portable)", prefix + "(normalized proofs)", prefix + "(emitted Lean)"])
        for name, only in zip(names, ("limits", "limits", "output")):
            self.assertIn(f"--only {only}", steps[name])
        for name in names:
            condition = next(line for line in steps[name].splitlines() if line.strip().startswith("if: "))
            self.assertIn("!cancelled()", condition)
        # A failed workload ends `record` with 1: the gate still runs, and the step fails.
        for name in names[:2]:
            record, _, rest = steps[name].partition("perf-budgets.py gate ")
            self.assertRegex(record, r"perf-budgets\.py record [^|]*\|\| recorded=\$\?\n")
            self.assertIn('exit "$recorded"', rest)


class Baseline(unittest.TestCase):
    def test_limits_use_larger_of_ratio_and_slack(self):
        budgets = recorded_budgets()
        self.assertEqual(budgets["status"], "recorded")
        self.assertEqual(budgets["reference_platform"], PLATFORM)
        phases = budgets["workloads"][0]["budget"]["phases"]
        self.assertEqual(phases["proof.cold"]["max_seconds"], 90.0)  # 60 * 1.5
        self.assertEqual(phases["proof.warm"]["max_seconds"], 11.0)  # 1 + 10
        self.assertEqual(phases["proof.cold"]["max_peak_rss_kib"], 2_600_000)
        self.assertEqual(phases["translate.warm"]["max_peak_rss_kib"], 165_536)
        self.assertNotIn("max_peak_rss_kib", phases["parse"])
        self.assertEqual(budgets["workloads"][0]["budget"]["output"]["sha256"], "a" * 64)

    def test_refuses_unusable_measurements(self):
        dirty = measurement()
        dirty["revision"]["tracked_dirty"] = True
        with self.assertRaisesRegex(ValueError, "clean"):
            perf.derive(pending_budgets(), dirty)
        self.assertEqual(perf.derive(pending_budgets(), dirty, allow_dirty=True)["status"], "recorded")
        failed = measurement(basic={"status": "failed", "error": "x"}, layout=measured_workload())
        with self.assertRaisesRegex(ValueError, "basic"):
            perf.derive(pending_budgets(), failed)
        with self.assertRaisesRegex(ValueError, "unknown"):
            perf.derive(pending_budgets(), measurement(), only=["nope"])
        skipped = measured_workload()
        del skipped["phases"]["elaborate"]
        with self.assertRaisesRegex(ValueError, "elaborate"):
            perf.derive(pending_budgets(), measurement(basic=skipped, layout=measured_workload()))
        partial = perf.derive(pending_budgets(), measurement(), only=["basic"])
        self.assertEqual(partial["status"], "pending")
        self.assertIsNone(partial["workloads"][1]["budget"])

    def test_a_partial_baseline_does_not_raise_the_number_of_waiting_modules(self):
        budgets = perf.derive(pending_budgets(), measurement())
        basic = budgets["workloads"][0]
        basic["budget"]["proof_modules"] = ["Proofs.Old"]  # its listed modules are new
        new = len(perf.unbudgeted_modules(basic))
        self.assertGreater(new, 0)
        with self.assertRaisesRegex(ValueError, f"{new} proof modules would have no limit"):
            perf.derive(budgets, measurement(), only=["layout"])
        self.assertEqual(perf.derive(budgets, measurement(), only=["basic"])[perf.WAITING], 0)

    def test_cli_baseline_then_gate(self):
        with tempfile.TemporaryDirectory() as temporary:
            budgets = Path(temporary) / "budgets.json"
            measured = Path(temporary) / "measurement.json"
            report = Path(temporary) / "findings.json"
            budgets.write_text(json.dumps(pending_budgets()))
            measured.write_text(json.dumps(measurement()))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(perf.main(["gate", "--measurement", str(measured),
                                            "--budgets", str(budgets)]), perf.EXIT_PENDING)
                self.assertEqual(perf.main(["baseline", "--measurement", str(measured),
                                            "--budgets", str(budgets)]), 0)
                self.assertEqual(perf.main(["gate", "--measurement", str(measured),
                                            "--budgets", str(budgets), "--json", str(report)]), 0)
                measured.write_text(json.dumps(measurement(basic=measured_workload(scale=4),
                                                           layout=measured_workload())))
                self.assertEqual(perf.main(["gate", "--measurement", str(measured),
                                            "--budgets", str(budgets), "--json", str(report)]), 1)
            self.assertEqual(json.loads(report.read_text())["exit_code"], 1)


class RecordHelpers(unittest.TestCase):
    def test_stage_air_overlays_later_directories(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "shared").mkdir()
            (root / "version").mkdir()
            def air(path, version, tag):
                (root / path).write_text(json.dumps({"schema": 11, "zig_version": version, "tag": tag}))
            air("shared/a.json", "0.15.2", "shared-a")
            air("shared/b.json", "0.16.0", "shared-b")
            air("version/b.json", "0.15.2", "version-b")
            (root / "shared/notes.txt").write_text("ignored")
            out = perf.stage_air(root, ["shared", "version"], root / "out", "0.15.2")
            self.assertEqual(sorted(path.name for path in out.iterdir()), ["a.json", "b.json"])
            self.assertEqual(json.loads((out / "b.json").read_text())["tag"], "version-b")
            with self.assertRaisesRegex(RuntimeError, "mixed AIR"):
                perf.stage_air(root, ["shared"], root / "mixed")
            self.assertFalse((root / "mixed").exists())
            with self.assertRaisesRegex(RuntimeError, "expected 0.16.0"):
                perf.stage_air(root, ["shared", "version"], root / "other", "0.16.0")
            (root / "empty").mkdir()
            with self.assertRaises(RuntimeError):
                perf.stage_air(root, ["empty"], root / "x")

    def test_reference_comparison_ignores_only_the_profile_record(self):
        body = b"import ZigLean\n\ndef f := 1\n"
        header = b'-- air2lean-profile: {"profile":{}}\n'
        self.assertEqual(perf.lean_body(header + body), body)
        self.assertEqual(perf.lean_body(body), body)
        self.assertEqual(perf.lean_body(b"-- other\n" + body), b"-- other\n" + body)

    def test_cold_removal_is_module_local(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            lib = root / ".lake/build/lib/lean/Proofs/Basic"
            ir = root / ".lake/build/ir/Proofs/Basic"
            lib.mkdir(parents=True)
            ir.mkdir(parents=True)
            for name in ("Gen.olean", "Gen.ilean", "Gen.trace", "Gen.olean.hash",
                         "GenExtra.olean", "Proofs.olean"):
                (lib / name).write_text("x")
            (ir / "Gen.c").write_text("x")
            removed = perf.remove_module_artifacts(root, ["Proofs.Basic.Gen", "Proofs.Missing.X"])
            self.assertEqual(removed, 5)
            self.assertEqual(sorted(path.name for path in lib.iterdir()), ["GenExtra.olean", "Proofs.olean"])

    def test_cold_builds_bypass_the_artifact_cache(self):
        with mock.patch.dict(os.environ, {"LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true"}):
            env = perf.uncached_env()
        self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "false")
        self.assertNotIn("LAKE_RESTORE_ARTIFACTS", env)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            lib = root / ".lake/build/lib/lean/Proofs/Basic"
            lib.mkdir(parents=True)
            olean = lib / "Gen.olean"
            olean.write_text("x")
            since = olean.stat().st_mtime
            perf.require_rebuilt(root, ["Proofs.Basic.Gen"], since)
            # Older than the build, a hard link into a cache, or missing: not rebuilt.
            with self.assertRaisesRegex(RuntimeError, "did not rebuild Proofs.Basic.Gen"):
                perf.require_rebuilt(root, ["Proofs.Basic.Gen"], since + 60)
            os.link(olean, root / "cached.olean")
            with self.assertRaisesRegex(RuntimeError, "did not rebuild"):
                perf.require_rebuilt(root, ["Proofs.Basic.Gen"], since)
            with self.assertRaisesRegex(RuntimeError, "Proofs.Basic.Missing"):
                perf.require_rebuilt(root, ["Proofs.Basic.Missing"], 0)

    def test_measure_reports_time_rss_and_exit(self):
        with tempfile.TemporaryDirectory() as temporary:
            log = Path(temporary) / "log"
            step = perf.measure([sys.executable, "-c", "x = bytearray(48 << 20); raise SystemExit(3)"],
                                temporary, log, timeout=30)
            self.assertEqual(step["exit_code"], 3)
            self.assertFalse(step["timed_out"])
            self.assertGreaterEqual(step["peak_rss_kib"], 48 * 1024)
            step = perf.measure([sys.executable, "-c", "import time; time.sleep(30)"],
                                temporary, log, timeout=0.5)
            self.assertTrue(step["timed_out"])
            self.assertLess(step["seconds"], 10)

    def test_measure_survives_eperm_from_the_timeout_kill(self):
        # macOS answers EPERM to killpg for a group that only zombies are left in.
        real = os.killpg
        def eperm(pid, sig):
            real(pid, sig)
            raise PermissionError(1, "Operation not permitted")
        with tempfile.TemporaryDirectory() as temporary, mock.patch.object(os, "killpg", side_effect=eperm), \
                mock.patch.object(threading, "excepthook") as hook:  # the kill runs in a timer thread
            step = perf.measure([sys.executable, "-c", "import time; time.sleep(30)"],
                                temporary, Path(temporary) / "log", timeout=0.5)
        self.assertTrue(step["timed_out"])
        hook.assert_not_called()


FAKE_AIR2LEAN = r'''#!/usr/bin/env python3
import json, sys
from pathlib import Path
args = sys.argv[1:]
air, out, timing = Path(args[0]), Path(args[args.index("-o") + 1]), args[args.index("--timing-json") + 1]
names = sorted(path.name for path in air.glob("*.json"))
out.write_text("-- fake\n" + "\n".join(names) + "\n")
phases = {"read": 1, "renumber": 1, "parse": 2000, "normalize": 3000, "check": 4000, "emit": 5000, "write": 1}
Path(timing).write_text(json.dumps({"schema": "air2lean-timing/1", "files": len(names),
    "functions": len(names), "input_bytes": 1, "output_bytes": out.stat().st_size, "phases_ns": phases}))
'''


class Record(unittest.TestCase):
    def test_record_with_fake_translator(self):
        with tempfile.TemporaryDirectory() as temporary:
            temporary = Path(temporary)
            fake = temporary / "air2lean"
            fake.write_text(FAKE_AIR2LEAN)
            fake.chmod(0o755)
            out = temporary / "measurement.json"
            # The guard exports AIR2LEAN_GUARD_MODE=shared for non-exclusive runs, and record
            # then refuses; this test stands for the exclusive timing run.
            with mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "1", "AIR2LEAN_GUARD_MODE": "exclusive"}), \
                    contextlib.redirect_stderr(io.StringIO()):
                code = perf.main(["record", "--out", str(out), "--air2lean", str(fake),
                                  "--lake", "/nonexistent/lake", "--no-build", "--skip-elaborate",
                                  "--skip-proof", "--workload", "basic", "--repeat", "2"])
            self.assertEqual(code, 0)
            data = json.loads(out.read_text())
            result = data["workloads"]["basic"]
            self.assertEqual(result["status"], "ok", result)
            self.assertEqual(set(result["phases"]),
                             {"translate.cold", "translate.warm", *perf.INTERNAL_PHASES})
            self.assertEqual(result["phases"]["emit"]["seconds"], 5e-06)
            self.assertIs(result["output"]["matches_reference"], False)
            # Same platform as the committed baseline, so only the reference check can refuse.
            committed = perf.load_json(perf.BUDGETS)
            committed["reference_platform"] = data["platform"]
            committed.pop("calibration", None)  # this measurement is translator-only, uncalibrated
            with self.assertRaisesRegex(ValueError, "differ from"):
                perf.derive(committed, data, only=["basic"], allow_dirty=True)
            self.assertEqual(data["lean_num_threads"], "1")
            self.assertTrue(out.with_suffix(".log").is_file())
            # One measured workload: the gate reports the missing ones.
            code, findings = perf.gate(perf.load_json(perf.BUDGETS), data, allow_pending=True)
            self.assertEqual(code, 1)
            self.assertIn("missing-workload", kinds(findings))

    def test_record_builds_the_modules_the_budget_timed_or_all_for_a_rebaseline(self):
        workload = next(w for w in perf.load_json(perf.BUDGETS)["workloads"] if w["id"] == "options")
        workload["proof_modules"] = ["Proofs.Options.Gen", "Proofs.Options.Inv", "Proofs.Options.Proofs"]
        workload["budget"]["proof_modules"] = ["Proofs.Options.Gen", "Proofs.Options.Proofs"]
        real = perf.measure

        def measure(command, *rest):
            if command[0] != "lake":
                return real(command, *rest)
            built.append(command[2:])
            return {"seconds": 1.0, "peak_rss_kib": 1, "exit_code": 0, "timed_out": False}

        for rebaseline, modules in ((False, workload["budget"]["proof_modules"]), (True, workload["proof_modules"])):
            built = []
            with tempfile.TemporaryDirectory() as temporary, mock.patch.object(perf, "measure", measure), \
                    mock.patch.object(perf, "remove_module_artifacts", return_value=0) as removed, \
                    mock.patch.object(perf, "require_rebuilt"):
                fake = Path(temporary) / "air2lean"
                fake.write_text(FAKE_AIR2LEAN)
                fake.chmod(0o755)
                args = mock.Mock(air2lean=str(fake), lake="lake", repeat=1, timeout=60, skip_elaborate=True,
                                 skip_proof=False, per_module=True, rebaseline=rebaseline)
                result = perf.run_workload(workload, args, Path(temporary), Path(temporary) / "log")
            self.assertEqual(result["proof_modules"], modules)
            self.assertEqual(list(result["modules"]), modules)
            self.assertEqual(built, [modules] * 3 + [[module] for module in modules])
            self.assertEqual(removed.call_args_list[0].args[1], modules)

    def test_record_refuses_unserialized_runs(self):
        with tempfile.TemporaryDirectory() as temporary, \
                mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "4"}):
            with self.assertRaisesRegex(SystemExit, "build-guard"):
                out = Path(temporary) / "m.json"
                out.write_text("{}")
                perf.main(["record", "--out", str(out), "--no-build"])
            self.assertFalse(out.exists())  # nothing old is left for a gate to read
        # Under a shared admission other guarded workloads run meanwhile: not a timing run.
        with tempfile.TemporaryDirectory() as temporary, \
                mock.patch.dict(os.environ, {"LEAN_NUM_THREADS": "1", "AIR2LEAN_GUARD_MODE": "shared"}):
            with self.assertRaisesRegex(SystemExit, "--exclusive"):
                perf.main(["record", "--out", str(Path(temporary) / "m.json"), "--no-build"])


class Stale(unittest.TestCase):
    """`stale`: static, from the revision each baseline recorded (no measurement, no translator)."""

    def budgets(self):
        budgets = recorded_budgets()
        for workload in budgets["workloads"]:
            workload["budget"]["recorded"]["revision"] = "abc123def"
            workload["proof_modules"] = [f"Proofs.{workload['id'].capitalize()}.Gen"]
        return budgets

    def test_inputs_are_air_reference_and_proof_modules(self):
        workload = self.budgets()["workloads"][0]
        self.assertEqual(perf.workload_inputs(workload),
                         [AIR_DIRS["basic"], "Proofs/Basic/Gen.lean", "Proofs/Basic/Gen.lean"])

    def test_only_workloads_with_changed_inputs_are_stale(self):
        seen = []

        def changed(revision, paths):
            seen.append(revision)
            return ["Proofs/Layout/Gen.lean"] if "Proofs/Layout/Gen.lean" in paths else []

        self.assertEqual(perf.stale_workloads(self.budgets(), changed),
                         {"layout": ("abc123def", ["Proofs/Layout/Gen.lean"])})
        self.assertEqual(seen, ["abc123def", "abc123def"])

    def test_a_pending_workload_has_no_revision_to_compare(self):
        budgets = self.budgets()
        budgets["workloads"][0]["budget"] = None
        self.assertEqual(perf.stale_workloads(budgets, lambda r, p: ["x"]), {"layout": ("abc123def", ["x"])})

    def test_command_prints_the_rebaseline_for_stale_workloads_and_can_fail(self):
        budgets = self.budgets()
        args = mock.Mock(fail_on_stale=False)
        with mock.patch.object(perf, "git_changed", lambda r, p: ["a"] if p[1].endswith("Layout/Gen.lean") else []), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(perf.stale(args, budgets), 0)
            args.fail_on_stale = True
            self.assertEqual(perf.stale(args, budgets), 1)
        text = out.getvalue()
        self.assertIn("1 of 2 workloads", text)
        self.assertIn("baseline --measurement M.json --workload layout\n", text)
        self.assertNotIn("--workload basic", text)

    def test_nothing_stale_is_success_without_commands(self):
        args = mock.Mock(fail_on_stale=True)
        with mock.patch.object(perf, "git_changed", lambda r, p: []), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(perf.stale(args, self.budgets()), 0)
        self.assertNotIn("rebaseline", out.getvalue())

    def test_an_unknown_revision_fails_closed(self):
        with mock.patch.object(perf, "git", lambda *a: None), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(perf.stale(mock.Mock(fail_on_stale=False), self.budgets()), 1)


if __name__ == "__main__":
    unittest.main()
