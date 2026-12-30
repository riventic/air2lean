#!/usr/bin/env python3
"""Record, baseline and gate translation/proof performance budgets on real modules.

Subcommands (docs/perf-budgets.md):
  record    run the workload suite serially and write a measurement JSON
  baseline  derive per-phase limits from a measurement into the budgets file
  gate      compare a measurement against the budgets; nonzero on a regression
            (--portable: any platform, translator and elaboration; --normalized: also proofs;
            --only output|limits: only the emitted Lean, or only the times and memory)
  stale     static: the workloads whose AIR, reference translation or proof modules changed since
            their baseline revision, and the rebaseline commands for them (--fail-on-stale)
  modules   the workloads' proof modules against the import closure `validate` demands (--write)
  output-changes
            static: attribute the change of each workload's output since its baseline to the
            merged commits that made it, and check the recorded evidence (`output_evidence`; --write
            adds the missing rows, their `effect` is written by hand) and that each expected output
            is the reference translation; needs the history since the baselines
  accept-output
            record a changed output that equals its reference translation and whose every
            commit has evidence as the output the gate expects; needs the built translator, no
            quiet host, and leaves the time and memory budgets alone
  heartbeats check|record FILE… [--tree DIR]…|show
            the heartbeat budgets of proofs that raise `maxHeartbeats` (the budgets file's
            `heartbeats` section): `check` (static, preflight) that every raise of a gated file is
            exactly its recorded budget; `record` elaborates a measuring copy of each file (run it
            under scripts/build-guard.py), also in each check tree `--tree` of a proof that is
            built over several versions' translations (the worst counts), and rewrites its
            entries; `show` lists them, worst first

`record` starts the translator and Lake; run it once under scripts/build-guard.py so
the whole suite holds the shared build lock with LEAN_NUM_THREADS=1. `baseline`
and `gate` only read JSON and never start a process.
"""

import argparse
import copy
import datetime
import functools
import hashlib
import importlib.util
import json
import math
import os
import platform
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUDGETS = ROOT / "assurance/perf-budgets.json"
BUDGETS_SCHEMA = "air2lean-perf-budgets/1"
MEASUREMENT_SCHEMA = "air2lean-perf-measurement/1"
TIMING_SCHEMA = "air2lean-timing/1"
# Phases reported by `air2lean --timing-json` that carry a budget.
INTERNAL_PHASES = ("parse", "normalize", "check", "emit")
LEAN_PHASES = ("elaborate", "proof.cold", "proof.warm")
EXIT_PENDING = 3
LEGACY_PROFILE = "legacy-abi64-le"  # Air2Lean/Air/Profile.lean `legacyName`: AIR schemas 1-11
# Phases a portable (any-platform) gate checks by default: everything that needs no cold Lake build.
PORTABLE_PHASES = ("translate.cold", "translate.warm", *INTERNAL_PHASES, "elaborate")
# The calibration workload (pure Lean, no imports) and the phases a normalized gate compares as
# multiples of it: Lean time, unlike translator time, differs between machines by far more than
# any fixed slack can absorb, and proofs take minutes.
CALIBRATION = "tests/roadmap/perf-budgets/Calibration.lean"
CALIBRATION_RUNS = 3
NORMALIZED_PHASES = LEAN_PHASES
HOTSPOT_SECONDS = 2.0
# Budgets-file key: how many listed proof modules have no limit yet (`unbudgeted_modules`).
WAITING = "waiting_proof_modules"
# An evidence row's "commit" for a change of an output's first line, which no commit is named for.
RECORD = "record:"


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def load_json(path):
    with open(path, encoding="utf-8") as stream:
        return json.load(stream)


def write_json(path, data):
    path = Path(path)
    temporary = path.with_name(f".{path.name}.tmp-{os.getpid()}")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(temporary, path)


def platform_key():
    return {"system": platform.system(), "machine": platform.machine()}


def phase_class(phase):
    return "lean" if phase in LEAN_PHASES else "translator"


@functools.lru_cache(maxsize=None)
def lean_deps():
    """scripts/lean-deps.py, the one parser of `import` lines."""
    spec = importlib.util.spec_from_file_location("perf_lean_deps", ROOT / "scripts/lean-deps.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def module_file(module):
    return "/".join(module.split(".")) + ".lean"


def module_closure(root, modules):
    """The `Proofs` modules the given ones import, with themselves; one without a source file is
    left out (`validate` reports a listed one)."""
    seen, todo = set(), list(modules)
    while todo:
        module = todo.pop()
        path = root / module_file(module)
        if module in seen or not path.is_file():
            continue
        seen.add(module)
        todo += [name for name in lean_deps().imports(path) if name.startswith("Proofs.")]
    return sorted(seen)


def closed_modules(root, workloads):
    """{id: proof modules}: each workload's import closure. A module of several closures belongs
    to the workload that lists it, else to the first one."""
    owner = {module: workload["id"] for workload in reversed(workloads)
             for module in workload.get("proof_modules", [])}
    out = {}
    for workload in workloads:
        out[workload["id"]] = [module for module in module_closure(root, workload.get("proof_modules", []))
                               if owner.setdefault(module, workload["id"]) == workload["id"]]
    return out


def gated_modules(workload):
    """The proof modules whose build the recorded budget timed. Modules listed after the baseline are
    measured by the next rebaseline (`record --rebaseline`), not held against the older limits."""
    listed = workload.get("proof_modules", [])
    budget = workload.get("budget") or {}
    return [module for module in budget.get("proof_modules", listed) or () if module in listed]


def unbudgeted_modules(workload):
    return sorted(set(workload.get("proof_modules", [])) - set(gated_modules(workload)))


def evidence_of(data, workload):
    """The evidence rows of a workload's output changes since its recorded baseline."""
    since = ((workload.get("budget") or {}).get("recorded") or {}).get("revision")
    return [entry for entry in data.get("output_evidence", [])
            if entry.get("since") == since and workload["id"] in entry.get("workloads", [])]


def validate_evidence(data):
    errors, seen = [], set()
    idents = {workload.get("id") for workload in data["workloads"]}
    for entry in data.get("output_evidence", []):
        name = f"output_evidence {entry.get('change')!r}"
        if not all(isinstance(entry.get(key), str) for key in ("since", "change", "effect")) \
                or not all(isinstance(entry.get(key), list) and entry[key] for key in ("commits", "workloads")):
            errors.append(f"{name} needs since, change, effect, commits and workloads")
            continue
        commits = {(entry["since"], commit) for commit in entry["commits"]}
        if commits & seen:
            errors.append(f"{name} lists a commit of another row")
        seen |= commits
        if set(entry["workloads"]) - idents:
            errors.append(f"{name} names an unknown workload")
    return errors


def validate_accepted(data, workload):
    """An accepted output is recorded as a reference translation and has evidence rows. That its hash is
    the reference's, and that the rows name the commits behind it, needs the history: `output-changes`."""
    accepted = workload["budget"].get("accepted_output")
    if accepted is None:
        return []
    errors = []
    if not isinstance(accepted.get("sha256"), str):
        errors.append("accepted_output.sha256 is required")
    if workload.get("reference_gen") is None or accepted.get("matches_reference") is not True:
        errors.append("accepted_output must equal the reference translation")
    evidence = evidence_of(data, workload)
    if not evidence or not all(entry["effect"].strip() for entry in evidence):
        errors.append("accepted_output needs an evidence row with an effect for each change (output_evidence)")
    return errors


def validate_budgets(data, root=ROOT, rebaseline=False):
    """Return a list of structural errors in a budgets document. `rebaseline`: new modules may be without a limit,
    since the recording that gives them one starts from this document."""
    errors = []
    if data.get("schema") != BUDGETS_SCHEMA:
        return [f"budgets schema must be {BUDGETS_SCHEMA}"]
    if data.get("status") not in ("pending", "recorded"):
        errors.append("status must be 'pending' or 'recorded'")
    for name in ("translator", "lean"):
        tolerance = data.get("tolerance", {}).get(name)
        if not isinstance(tolerance, dict) or not all(
                isinstance(tolerance.get(key), (int, float)) and tolerance[key] >= 0 for key in
                ("time_ratio", "time_slack_seconds", "rss_ratio", "rss_slack_kib")):
            errors.append(f"tolerance.{name} needs nonnegative time/rss ratio and slack")
        elif tolerance["time_ratio"] < 1 or tolerance["rss_ratio"] < 1:
            errors.append(f"tolerance.{name} ratios must be at least 1")
    for name in ("translator", "lean"):
        portable = data.get("portable_tolerance", {}).get(name)
        if not isinstance(portable, dict) or not all(
                isinstance(portable.get(key), (int, float)) and portable[key] >= 0 for key in
                ("time_ratio", "time_slack_seconds", "rss_ratio", "rss_slack_kib")):
            errors.append(f"portable_tolerance.{name} needs nonnegative time/rss ratio and slack")
        elif portable["time_ratio"] < 1 or portable["rss_ratio"] < 1:
            errors.append(f"portable_tolerance.{name} ratios must be at least 1")
        elif isinstance(data.get("tolerance", {}).get(name), dict) and any(
                portable[key] < data["tolerance"][name].get(key, 0) for key in portable):
            errors.append(f"portable_tolerance.{name} must be at least as loose as tolerance.{name}")
    calibration = data.get("calibration")
    if calibration is not None:
        normalized = data.get("normalized_tolerance", {}).get("lean")
        if not isinstance(normalized, dict) or not all(
                isinstance(normalized.get(key), (int, float)) and normalized[key] >= 0 for key in
                ("time_ratio", "time_slack_units", "module_slack_units")) or normalized.get("time_ratio", 0) < 1:
            errors.append("normalized_tolerance.lean needs time_ratio >= 1 and nonnegative time_slack_units "
                          "and module_slack_units")
        if not (isinstance(calibration, dict) and calibration.get("file") == CALIBRATION
                and isinstance(calibration.get("sha256"), str)
                and isinstance(calibration.get("baseline_seconds"), (int, float)) and calibration["baseline_seconds"] > 0):
            errors.append(f"calibration needs file {CALIBRATION}, its sha256 and a positive baseline_seconds")
        elif (root / CALIBRATION).is_file() and digest(root / CALIBRATION) != calibration["sha256"]:
            errors.append("calibration file changed since the baseline was recorded; rebaseline")
    seen = set()
    workloads = data.get("workloads")
    if not isinstance(workloads, list) or not workloads:
        return errors + ["workloads must be a nonempty list"]
    evidence_errors = validate_evidence(data)
    errors += evidence_errors
    measured_by = {}
    for workload in workloads:
        ident = workload.get("id")
        if not isinstance(ident, str) or not ident or ident in seen:
            errors.append(f"workload id {ident!r} is missing or duplicated")
            continue
        seen.add(ident)
        air = workload.get("air")
        if not isinstance(air, list) or not air:
            errors.append(f"{ident}: air must list golden directories")
        elif not all((root / directory).is_dir() for directory in air):
            errors.append(f"{ident}: missing AIR directory in {air}")
        else:
            try:
                files = air_set(root, air, workload.get("air_zig_version"))
                errors += [f"{ident}: {error}" for error in
                           profile_errors(next(iter(files.values())), workload.get("translate_args"))]
            except RuntimeError as error:
                errors.append(f"{ident}: {error}")
        for key in ("namespace", "prefix", "air_zig_version"):
            if not isinstance(workload.get(key), str):
                errors.append(f"{ident}: {key} must be a string")
        reference = workload.get("reference_gen", "")
        if reference is not None and not (isinstance(reference, str) and (root / reference).is_file()):
            errors.append(f"{ident}: reference_gen must be null or an existing file")
        if not isinstance(workload.get("translate_args"), list):
            errors.append(f"{ident}: translate_args must be a list")
        for module in workload.get("proof_modules", []):
            if not (root / module_file(module)).is_file():
                errors.append(f"{ident}: missing proof module {module}")
            if measured_by.setdefault(module, ident) != ident:
                errors.append(f"{ident}: proof module {module} is already measured by {measured_by[module]}")
        budget = workload.get("budget")
        if budget is None:
            if data.get("status") == "recorded":
                errors.append(f"{ident}: status is 'recorded' but the budget is pending")
            continue
        if not isinstance(budget.get("phases"), dict) or not budget["phases"]:
            errors.append(f"{ident}: budget.phases must be a nonempty object")
        for phase, limits in sorted(budget["phases"].items()) if isinstance(budget.get("phases"), dict) else ():
            for key in ("max_seconds", "max_peak_rss_kib"):
                if key in limits and "portable_" + key not in limits:
                    errors.append(f"{ident}: phase {phase} has {key} but no portable_{key}; "
                                  "rebaseline it so the portable gate cannot skip it")
            if calibration is not None and phase in NORMALIZED_PHASES and "max_ratio" not in limits:
                errors.append(f"{ident}: phase {phase} has no max_ratio although the budgets are calibrated; "
                              "rebaseline it so the normalized gate cannot skip it")
        modules = budget.get("modules")
        for module, limits in sorted(modules.items()) if isinstance(modules, dict) else ():
            if module not in workload.get("proof_modules", []) or not isinstance(limits.get("max_ratio"), (int, float)):
                errors.append(f"{ident}: module budget {module} must name a proof module and carry max_ratio")
        if workload.get("proof_modules") and not (isinstance(budget.get("proof_modules"), list)
                                                  and budget["proof_modules"]):  # empty: nothing has a limit
            errors.append(f"{ident}: budget.proof_modules must list the modules its proof phases timed")
        output = budget.get("output", {})
        if not isinstance(output.get("sha256"), str):
            errors.append(f"{ident}: budget.output.sha256 is required")
        if not evidence_errors:
            errors += [f"{ident}: {error}" for error in validate_accepted(data, workload)]
    waiting = sum(len(unbudgeted_modules(workload)) for workload in workloads)
    if waiting != data.get(WAITING, 0) and not (rebaseline and waiting > data.get(WAITING, 0)):
        errors.append(f"{waiting} proof modules have no limit, but {WAITING} is {data.get(WAITING, 0)}: "
                      + ("lower it (scripts/perf-budgets.py modules --write)" if waiting < data.get(WAITING, 0) else
                         "rebaseline the workloads of the new modules (docs/perf-budgets.md)"))
    if len(seen) == len(workloads):
        for ident, modules in closed_modules(root, workloads).items():
            for module in modules:
                if module not in measured_by:
                    errors.append(f"{ident}: proof module {module} is imported but not listed, so its time is "
                                  "not measured (scripts/perf-budgets.py modules --write)")
    if data.get("status") == "recorded" and not data.get("reference_platform"):
        errors.append("a recorded budget needs reference_platform")
    return errors


# ---------------------------------------------------------------------------
# Gate


def gate(budgets, measurement, allow_pending=False, allow_platform_mismatch=False,
         portable=False, only_phases=None, normalized=False, only_workloads=None, only=None):
    """Compare one measurement with the budgets.

    `portable` checks the generous `portable_*` limits instead of the reference-platform
    ones, on any platform (CI runners), over `only_phases` (default PORTABLE_PHASES).

    `normalized` is `portable` plus the Lean phases (elaboration and proofs) and the budgeted
    hotspot proof modules, whose time is compared as a multiple of the calibration workload
    measured in the same run (`max_ratio`), so a slower or faster machine cancels. The
    measurement must carry the budgets' calibration file; memory uses the portable limits.

    `only` is "output" (the emitted Lean) or "limits" (times and memory): CI gates them in
    separate steps, so a changed output does not hide a regression.

    Returns (exit_code, findings). Each finding is a dict with `kind`, `workload`,
    optional `phase` and a `message`. Every kind except `pending` is a failure.
    """
    findings = []

    def add(kind, workload, message, phase=None):
        item = {"kind": kind, "workload": workload, "message": message}
        if phase is not None:
            item["phase"] = phase
        findings.append(item)

    if measurement.get("schema") != MEASUREMENT_SCHEMA:
        add("invalid-measurement", None, f"measurement schema must be {MEASUREMENT_SCHEMA}")
        return 1, findings
    if measurement.get("lean_num_threads") != "1":
        add("unserialized-measurement", None,
            "measurement was not taken with LEAN_NUM_THREADS=1; record it under build-guard.py")
    reference = budgets.get("reference_platform")
    measured_platform = measurement.get("platform", {})
    portable = portable or normalized
    unit = None
    if normalized:
        only_phases = set(only_phases or (*PORTABLE_PHASES, *NORMALIZED_PHASES))
        expected = budgets.get("calibration")
        calibration = measurement.get("calibration")
        if not expected:
            add("missing-calibration", None, "the budgets file has no calibration; record and rebaseline with it")
        elif not isinstance(calibration, dict) or not isinstance(calibration.get("seconds"), (int, float)) \
                or calibration["seconds"] <= 0:
            add("missing-calibration", None, "the measurement has no calibration run (record it again)")
        elif calibration.get("sha256") != expected["sha256"]:
            add("missing-calibration", None, "the measurement ran another calibration file than the budgets")
        else:
            unit = calibration["seconds"]
        if unit is None:
            return 1, findings
    elif portable:
        only_phases = set(only_phases or PORTABLE_PHASES)
    prefix = "portable_" if portable else ""
    time_key, rss_key = prefix + "max_seconds", prefix + "max_peak_rss_kib"
    if reference and not portable and not allow_platform_mismatch and any(
            measured_platform.get(key) != value for key, value in reference.items()):
        add("platform-mismatch", None,
            f"budgets were recorded on {reference}, measurement is from "
            f"{ {key: measured_platform.get(key) for key in reference} }")
    measured = measurement.get("workloads", {})
    budgeted = {workload["id"]: workload for workload in budgets.get("workloads", [])}
    if only_workloads:
        unknown = set(only_workloads) - set(budgeted)
        if unknown:
            add("missing-workload", ", ".join(sorted(unknown)), "gated workload is not in the budgets file")
        budgeted = {ident: workload for ident, workload in budgeted.items() if ident in only_workloads}
        measured = {ident: result for ident, result in measured.items() if ident in only_workloads}
    for ident in sorted(set(measured) - set(budgeted)):
        add("unbudgeted-workload", ident, "measured workload has no entry in the budgets file")
    for ident, workload in budgeted.items():
        result = measured.get(ident)
        if result is None:
            add("missing-workload", ident, "budgeted workload is absent from the measurement")
            continue
        if result.get("status") != "ok":
            add("failed-workload", ident, f"workload failed: {result.get('error', 'unknown error')}")
            continue
        budget = workload.get("budget")
        if budget is None:
            add("pending", ident, "no baseline recorded; budget pending")
            continue
        expected = expected_output(budget)
        actual = result.get("output", {})
        if only != "limits" and expected.get("sha256") != actual.get("sha256"):
            add("output-changed", ident,
                f"emitted Lean changed ({expected.get('sha256', '?')[:12]} -> "
                f"{str(actual.get('sha256', '?'))[:12]}); definitions are not preserved. "
                "Accept it only with preservation evidence (docs/perf-budgets.md).")
        if only == "output":
            continue
        phases = result.get("phases", {})
        if "proof.cold" in phases and result.get("proof_modules", []) != gated_modules(workload):
            add("other-modules", ident, "the proof phases timed other modules than the budget "
                "(a `record --rebaseline` measurement, or an older list)")
        for phase, limits in sorted(budget.get("phases", {}).items()):
            if only_phases is not None and phase not in only_phases:
                continue
            got = phases.get(phase)
            if got is None:
                add("missing-phase", ident, "budgeted phase is absent from the measurement", phase)
                continue
            if normalized and phase in NORMALIZED_PHASES:
                seconds = got.get("seconds")
                if not isinstance(seconds, (int, float)):
                    add("missing-phase", ident, "phase has no wall time", phase)
                elif "max_ratio" not in limits:
                    add("missing-phase", ident, "phase has no calibrated budget (rebaseline)", phase)
                elif seconds / unit > limits["max_ratio"]:
                    add("time-regression", ident,
                        f"{seconds / unit:.2f} calibration units ({seconds:.2f}s) exceed budget "
                        f"{limits['max_ratio']:.2f} (baseline {limits.get('baseline_ratio', 0):.2f}); "
                        f"1 unit = {unit:.2f}s on this machine", phase)
            elif time_key in limits:
                seconds = got.get("seconds")
                if not isinstance(seconds, (int, float)):
                    add("missing-phase", ident, "phase has no wall time", phase)
                elif seconds > limits[time_key]:
                    add("time-regression", ident,
                        f"{seconds:.3f}s exceeds budget {limits[time_key]:.3f}s "
                        f"(baseline {limits.get('baseline_seconds', 0):.3f}s)", phase)
            if rss_key in limits:
                rss = got.get("peak_rss_kib")
                if not isinstance(rss, int):
                    add("missing-phase", ident, "phase has no peak RSS", phase)
                elif rss > limits[rss_key]:
                    add("memory-regression", ident,
                        f"peak RSS {rss} KiB exceeds budget {limits[rss_key]} KiB "
                        f"(baseline {limits.get('baseline_peak_rss_kib', 0)} KiB)", phase)
        if normalized:
            for module, limits in sorted((budget.get("modules") or {}).items()):
                got = (result.get("modules") or {}).get(module)
                if got is None:
                    add("missing-phase", ident, f"hotspot module {module} has no timing "
                        "(record with --per-module)")
                    continue
                seconds = got.get("seconds")
                if not isinstance(seconds, (int, float)):
                    add("missing-phase", ident, f"module {module} has no wall time")
                elif seconds / unit > limits["max_ratio"]:
                    add("time-regression", ident,
                        f"module {module}: {seconds / unit:.2f} calibration units ({seconds:.2f}s) exceed "
                        f"budget {limits['max_ratio']:.2f} (baseline {limits.get('baseline_ratio', 0):.2f})")
    failures = [item for item in findings if item["kind"] != "pending"]
    if failures:
        return 1, findings
    if any(item["kind"] == "pending" for item in findings) and not allow_pending:
        return EXIT_PENDING, findings
    return 0, findings


# ---------------------------------------------------------------------------
# Baseline


def expected_output(budget):
    """The output the gate expects: the accepted one, else the baseline's."""
    return budget.get("accepted_output") or budget.get("output", {})


def required_phases(workload):
    """Phases a full `record` run measures for one workload."""
    phases = ["translate.cold", "translate.warm", *INTERNAL_PHASES, "elaborate"]
    if workload.get("proof_modules"):
        phases += ["proof.cold", "proof.warm"]
    return phases


def limit(value, ratio, slack):
    return max(value * ratio, value + slack)


def derive(budgets, measurement, only=None, allow_dirty=False):
    """Return new budgets with limits derived from a successful measurement."""
    problems = []
    if measurement.get("schema") != MEASUREMENT_SCHEMA:
        problems.append(f"measurement schema must be {MEASUREMENT_SCHEMA}")
    if measurement.get("lean_num_threads") != "1":
        problems.append("baseline requires a LEAN_NUM_THREADS=1 measurement")
    revision = measurement.get("revision", {})
    if not allow_dirty and (revision.get("tracked_dirty") or "head" not in revision):
        problems.append("baseline requires a clean tracked tree (or --allow-dirty)")
    reference = budgets.get("reference_platform")
    if reference and reference != measurement.get("platform", {}) and only:
        problems.append("a partial rebaseline must use the reference platform")
    if problems:
        raise ValueError("; ".join(problems))
    updated = copy.deepcopy(budgets)
    selected = set(only) if only else {workload["id"] for workload in updated["workloads"]}
    unknown = selected - {workload["id"] for workload in updated["workloads"]}
    if unknown:
        raise ValueError(f"unknown workloads: {', '.join(sorted(unknown))}")
    calibration = measurement.get("calibration")
    unit = None
    if calibration is not None:
        if not isinstance(calibration.get("seconds"), (int, float)) or calibration["seconds"] <= 0 \
                or calibration.get("sha256") != digest(ROOT / CALIBRATION):
            raise ValueError("the measurement's calibration is invalid or ran another calibration file")
        unit = calibration["seconds"]
        # A partial rebaseline keeps the recorded unit of the other workloads (same reference platform).
        kept = updated.get("calibration") if only else None
        updated["calibration"] = kept or {"file": CALIBRATION, "sha256": calibration["sha256"],
                                          "baseline_seconds": unit, "runs": calibration.get("runs")}
        updated.setdefault("normalized_tolerance", {"lean": {"time_ratio": 2.0, "time_slack_units": 2.0,
                                                             "module_slack_units": 1.0}})
    elif updated.get("calibration") and only:
        # A partial rebaseline keeps its unit: ratios of different units would not be comparable.
        raise ValueError("a calibrated budgets file needs a measurement with a calibration run")
    recorded = {"revision": revision.get("head"), "recorded_at": measurement.get("recorded_at"),
                "translator_sha256": measurement.get("translator", {}).get("sha256")}
    for workload in updated["workloads"]:
        if workload["id"] not in selected:
            continue
        result = measurement.get("workloads", {}).get(workload["id"])
        if not result or result.get("status") != "ok":
            raise ValueError(f"{workload['id']}: no successful measurement to baseline")
        if result.get("output", {}).get("matches_reference") is False:
            raise ValueError(f"{workload['id']}: emitted definitions differ from "
                             f"{workload.get('reference_gen')}; refusing to baseline them")
        missing = sorted(set(required_phases(workload)) - set(result["phases"]))
        if missing:
            raise ValueError(f"{workload['id']}: measurement lacks phases {', '.join(missing)} "
                             "(recorded with --skip-elaborate/--skip-proof?)")
        modules = workload.get("proof_modules", [])
        if modules and result.get("proof_modules") != modules:
            raise ValueError(f"{workload['id']}: the measurement timed other proof modules than the listed "
                             "ones (record with --rebaseline)")
        budget = workload.get("budget")
        if budget and result["output"]["sha256"] not in (budget["output"]["sha256"],
                                                         expected_output(budget)["sha256"]):
            raise ValueError(f"{workload['id']}: the output changed since the baseline without recorded "
                             "evidence (accept-output first)")
        phases = {}
        for phase, got in sorted(result["phases"].items()):
            tolerance = budgets["tolerance"][phase_class(phase)]
            portable = budgets["portable_tolerance"][phase_class(phase)]
            entry = {}
            if isinstance(got.get("seconds"), (int, float)):
                entry["baseline_seconds"] = got["seconds"]
                entry["max_seconds"] = round(limit(got["seconds"], tolerance["time_ratio"],
                                                   tolerance["time_slack_seconds"]), 3)
                entry["portable_max_seconds"] = round(limit(got["seconds"], portable["time_ratio"],
                                                            portable["time_slack_seconds"]), 3)
            if isinstance(got.get("peak_rss_kib"), int):
                entry["baseline_peak_rss_kib"] = got["peak_rss_kib"]
                entry["max_peak_rss_kib"] = int(limit(got["peak_rss_kib"], tolerance["rss_ratio"],
                                                      tolerance["rss_slack_kib"]))
                entry["portable_max_peak_rss_kib"] = int(limit(got["peak_rss_kib"], portable["rss_ratio"],
                                                               portable["rss_slack_kib"]))
            if unit is not None and phase in NORMALIZED_PHASES and "baseline_seconds" in entry:
                normalized = updated["normalized_tolerance"]["lean"]
                entry["baseline_ratio"] = round(got["seconds"] / unit, 3)
                entry["max_ratio"] = round(limit(got["seconds"] / unit, normalized["time_ratio"],
                                                 normalized["time_slack_units"]), 3)
            if entry:
                phases[phase] = entry
        workload["budget"] = {"recorded": recorded, "output": result["output"], "phases": phases}
        if modules:
            workload["budget"]["proof_modules"] = list(modules)
        # Hotspot proof modules (module-local cold builds, `record --per-module`) keep their own limit.
        if unit is not None and result.get("modules"):
            normalized = updated["normalized_tolerance"]["lean"]
            workload["budget"]["modules"] = {
                module: {"baseline_seconds": got["seconds"], "baseline_ratio": round(got["seconds"] / unit, 3),
                         "max_ratio": round(limit(got["seconds"] / unit, normalized["time_ratio"],
                                                  normalized["module_slack_units"]), 3)}
                for module, got in sorted(result["modules"].items())
                if isinstance(got.get("seconds"), (int, float)) and got["seconds"] >= HOTSPOT_SECONDS}
    updated["reference_platform"] = measurement.get("platform")
    updated[WAITING] = sum(len(unbudgeted_modules(workload)) for workload in updated["workloads"])
    if updated[WAITING] > budgets.get(WAITING, 0):
        raise ValueError(f"{updated[WAITING]} proof modules would have no limit, more than {WAITING} "
                         f"{budgets.get(WAITING, 0)}: measure the workloads of the new modules")
    if all(workload.get("budget") for workload in updated["workloads"]):
        updated["status"] = "recorded"
        updated.pop("note", None)
    return updated


# ---------------------------------------------------------------------------
# Record


def air_identity(path):
    """Version/schema/profile fields that the translator requires to agree across files."""
    try:
        doc = load_json(path)
    except (OSError, ValueError) as error:
        raise RuntimeError(f"unreadable AIR {path.name}: {error}") from error
    if not isinstance(doc, dict):
        raise RuntimeError(f"AIR {path.name} is not a JSON object")
    return (doc.get("zig_version"), doc.get("schema"),
            json.dumps(doc.get("profile"), sort_keys=True))


def profile_errors(path, arguments):
    """Why the translator would refuse the AIR of `path` under a `--profile` in `arguments`: a
    selected profile must be the one the AIR records (Air2Lean/Air/Profile.lean `admit`). AIR
    without a recorded profile (schemas 1-11) is translated only behind the legacy opt-in."""
    recorded = (load_json(path).get("profile") or {}).get("name", LEGACY_PROFILE)
    arguments = arguments if isinstance(arguments, list) else []
    selected = [arguments[i + 1] for i, word in enumerate(arguments[:-1]) if word == "--profile"]
    if any(name != recorded for name in selected) or (recorded == LEGACY_PROFILE and not selected):
        return [f"translate_args select profile {selected or 'none'}, but the AIR's profile is {recorded!r}"]
    return []


def air_set(root, directories, expected_version=None):
    """Overlay AIR directories in order (later names replace earlier ones).

    Golden directories are comparison artifacts (scripts/check.sh compares fresh dumps
    against them after normalization), so a shared folder plus a version overlay can
    mix Zig versions or profiles. Only a uniform set is a valid translation input.
    Returns {file name: source path}.
    """
    files = {}
    for directory in directories:
        for path in sorted((root / directory).glob("*.json")):
            files[path.name] = path
    if not files:
        raise RuntimeError(f"no AIR JSON in {directories}")
    identities = {}
    for name, path in sorted(files.items()):
        identities.setdefault(air_identity(path), []).append(name)
    if len(identities) != 1:
        summary = "; ".join(f"zig {version} schema {schema}: {len(names)} files (e.g. {names[0]})"
                            for (version, schema, _), names in identities.items())
        raise RuntimeError(f"mixed AIR versions/profiles in {directories}: {summary}")
    version = next(iter(identities))[0]
    if expected_version is not None and version != expected_version:
        raise RuntimeError(f"AIR in {directories} is Zig {version}, expected {expected_version}")
    return files


def stage_air(root, directories, destination, expected_version=None):
    """Copy one uniform AIR set (`air_set`) into `destination`."""
    files = air_set(root, directories, expected_version)
    destination.mkdir(parents=True, exist_ok=True)
    for name, path in files.items():
        shutil.copyfile(path, destination / name)
    return destination


def lean_body(data):
    """Generated Lean without its first-line profile record (scripts/normalize-generated.py)."""
    first, newline, body = data.partition(b"\n")
    return body if newline and first.startswith(b"-- air2lean-profile: ") else data


def matches_reference(generated, reference):
    """Definitions equal to the reference translation, ignoring only the profile record."""
    if reference is None:
        return None
    path = ROOT / reference
    return path.is_file() and lean_body(generated.read_bytes()) == lean_body(path.read_bytes())


def output_of(workload, generated):
    """The recorded facts of an emitted file. `record` is its first line, the profile record."""
    data = generated.read_bytes()
    body = lean_body(data)
    return {"bytes": len(data), "sha256": digest(generated),
            "matches_reference": matches_reference(generated, workload.get("reference_gen")),
            "record": data[:len(data) - len(body)].decode().rstrip("\n")}


def maxrss_kib(usage):
    # ru_maxrss is bytes on macOS and KiB on Linux.
    return usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss


def measure(command, cwd, log, timeout, env=None):
    """Run one step to completion; wall seconds and the kernel peak RSS (KiB).

    `wait4` reports the largest single-process high-water mark among the step and its
    reaped descendants, not a sum across processes.
    """
    with open(log, "ab") as stream:
        stream.write(("$ " + " ".join(map(str, command)) + "\n").encode())
        stream.flush()
        start = time.monotonic()
        child = subprocess.Popen([str(part) for part in command], cwd=cwd, env=env,
                                 stdin=subprocess.DEVNULL, stdout=stream, stderr=stream,
                                 start_new_session=True)
        expired = threading.Event()

        def expire():
            expired.set()
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass  # gone, or only zombies (macOS EPERM); wait4 below reaps the leader
        timer = threading.Timer(timeout, expire)
        timer.start()
        try:
            _, status, usage = os.wait4(child.pid, 0)
        finally:
            timer.cancel()
        child.returncode = os.waitstatus_to_exitcode(status)
        seconds = time.monotonic() - start
    return {"seconds": round(seconds, 4), "peak_rss_kib": maxrss_kib(usage),
            "exit_code": child.returncode, "timed_out": expired.is_set()}


def require_success(step, what):
    if step["timed_out"]:
        raise RuntimeError(f"{what} timed out")
    if step["exit_code"] != 0:
        raise RuntimeError(f"{what} exited {step['exit_code']}")


def wall_and_rss(step):
    return {"seconds": step["seconds"], "peak_rss_kib": step["peak_rss_kib"]}


def remove_module_artifacts(root, modules):
    """Delete build outputs of the given modules only (module-local cold build)."""
    removed = 0
    for module in modules:
        parts = module.split(".")
        for base in (root / ".lake/build/lib/lean", root / ".lake/build/ir"):
            directory = base.joinpath(*parts[:-1])
            if not directory.is_dir():
                continue
            for path in directory.iterdir():
                if path.is_file() and path.name.startswith(parts[-1] + "."):
                    path.unlink()
                    removed += 1
    return removed


def uncached_env():
    """The environment of a measured proof build: Lake's artifact cache off. With it on
    (`scripts/cas.py lake_env`, which build-guard.py applies under AIR2LEAN_CAS_DIR) a "cold"
    build restores the deleted outputs from the cache instead of elaborating the modules."""
    env = {key: value for key, value in os.environ.items() if key != "LAKE_RESTORE_ARTIFACTS"}
    env["LAKE_ARTIFACT_CACHE"] = "false"
    return env


def require_rebuilt(root, modules, since):
    """Fail closed unless the cold build wrote each module's .olean anew (after `since`, not a
    hard link into an artifact cache): a restored output would time the cache, not the proof.
    The mtime is compared to the second, for file systems that store coarser times."""
    stale = []
    for module in modules:
        olean = (root / ".lake/build/lib/lean").joinpath(*module.split(".")).with_suffix(".olean")
        if not olean.is_file() or olean.stat().st_mtime < math.floor(since) - 1 or olean.stat().st_nlink != 1:
            stale.append(module)
    if stale:
        raise RuntimeError(f"cold proof build did not rebuild {', '.join(stale)} (artifact cache?)")


def translation(workload, air2lean, work):
    """The translator command of a workload, without its output, over the AIR staged in `work`."""
    staged = stage_air(ROOT, workload["air"], work / workload["id"] / "air", workload["air_zig_version"])
    return [air2lean, staged, "--namespace", workload["namespace"],
            "--prefix", workload["prefix"], *workload["translate_args"]]


def run_workload(workload, args, work, log):
    ident = workload["id"]
    phases = {}
    command_base = translation(workload, args.air2lean, work)
    outputs = []
    runs = []
    for attempt in range(args.repeat + 1):
        output = work / ident / f"Gen-{attempt}.lean"
        timing = work / ident / f"timing-{attempt}.json"
        step = measure([*command_base, "-o", output, "--timing-json", timing], ROOT, log, args.timeout)
        require_success(step, f"translator (attempt {attempt})")
        report = load_json(timing)
        if report.get("schema") != TIMING_SCHEMA:
            raise RuntimeError("translator timing report has an unexpected schema")
        outputs.append(output)
        runs.append((step, report))
    hashes = {digest(path) for path in outputs}
    if len(hashes) != 1:
        raise RuntimeError("translator output differs between repeated runs")
    cold, warm = runs[0], runs[1:]
    phases["translate.cold"] = wall_and_rss(cold[0])
    phases["translate.warm"] = {
        "seconds": round(statistics.median(step["seconds"] for step, _ in warm), 4),
        "peak_rss_kib": max(step["peak_rss_kib"] for step, _ in warm)}
    for phase in INTERNAL_PHASES:
        phases[phase] = {"seconds": round(statistics.median(
            report["phases_ns"][phase] for _, report in warm) / 1e9, 6)}
    generated = outputs[0]
    output = {**output_of(workload, generated), "functions": runs[0][1].get("functions"),
              "input_bytes": runs[0][1].get("input_bytes")}
    if not args.skip_elaborate:
        step = measure([args.lake, "env", "lean", generated], ROOT, log, args.timeout)
        require_success(step, "elaboration of the generated Lean")
        phases["elaborate"] = wall_and_rss(step)
    result = {"status": "ok", "phases": phases, "output": output}
    modules = workload.get("proof_modules", []) if args.rebaseline else gated_modules(workload)
    if modules and not args.skip_proof:
        result["proof_modules"] = modules
        env = uncached_env()
        # Bring the modules and every dependency up to date first (not measured): the cold build
        # then elaborates only the selected modules, not a stale dependency of theirs.
        require_success(measure([args.lake, "build", *modules], ROOT, log, args.timeout, env),
                        "proof build (dependencies)")
        removed = remove_module_artifacts(ROOT, modules)
        since = time.time()
        for cache in ("cold", "warm"):
            step = measure([args.lake, "build", *modules], ROOT, log, args.timeout, env)
            require_success(step, f"proof build ({cache})")
            phases[f"proof.{cache}"] = wall_and_rss(step)
            if cache == "cold":
                require_rebuilt(ROOT, modules, since)
        phases["proof.cold"]["artifacts_removed"] = removed
        if args.per_module:
            result["modules"] = {}
            for module in modules:
                remove_module_artifacts(ROOT, [module])
                since = time.time()
                step = measure([args.lake, "build", module], ROOT, log, args.timeout, env)
                require_success(step, f"cold build of {module}")
                require_rebuilt(ROOT, [module], since)
                result["modules"][module] = wall_and_rss(step)
    return result


def run_calibration(args, log):
    """Median wall time of a fixed pure-Lean elaboration (`CALIBRATION`): the unit of the normalized gate."""
    file = ROOT / CALIBRATION
    times = []
    for _ in range(CALIBRATION_RUNS):
        step = measure([args.lake, "env", "lean", file], ROOT, log, args.timeout)
        require_success(step, "calibration run")
        times.append(step["seconds"])
    return {"file": CALIBRATION, "sha256": digest(file), "runs": times, "seconds": statistics.median(times)}


def git(*args):
    try:
        return subprocess.run(["git", "-C", str(ROOT), *args], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, text=True, timeout=10,
                              check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return None


def record(args):
    args.out.unlink(missing_ok=True)  # a gate after a failed run must not read an older measurement
    budgets = load_json(args.budgets)
    errors = validate_budgets(budgets, rebaseline=args.rebaseline)
    if errors:
        raise SystemExit("invalid budgets:\n  " + "\n  ".join(errors))
    if os.environ.get("LEAN_NUM_THREADS") != "1" and not args.allow_unserialized:
        raise SystemExit("record must run under scripts/build-guard.py (LEAN_NUM_THREADS=1); "
                         "see docs/perf-budgets.md")
    # The guard admits several workloads at once; a timing run must hold it alone.
    if os.environ.get("AIR2LEAN_GUARD_MODE", "exclusive") != "exclusive" and not args.allow_unserialized:
        raise SystemExit("record must run alone: scripts/build-guard.py --exclusive; see docs/perf-budgets.md")
    selected = [workload for workload in budgets["workloads"]
                if not args.workload or workload["id"] in args.workload]
    missing = set(args.workload or ()) - {workload["id"] for workload in selected}
    if missing:
        raise SystemExit(f"unknown workloads: {', '.join(sorted(missing))}")
    work = Path(tempfile.mkdtemp(prefix="air2lean-perf-"))
    log = Path(args.log) if args.log else work / "record.log"
    head = git("rev-parse", "HEAD")
    dirty = git("status", "--porcelain", "--untracked-files=no")
    measurement = {
        "schema": MEASUREMENT_SCHEMA,
        "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "platform": platform_key(), "host": platform.node(),
        "revision": {"head": head, "tracked_dirty": bool(dirty)} if head else {"unavailable": True},
        "lean_num_threads": os.environ.get("LEAN_NUM_THREADS"),
        "budgets_sha256": digest(args.budgets), "repeat": args.repeat,
        "workloads": {}}
    try:
        if not args.no_build:
            step = measure([args.lake, "build", "ZigLean", "air2lean"], ROOT, log, args.timeout)
            measurement["setup_build"] = step
            if step["exit_code"] != 0:
                raise SystemExit(f"setup build failed (exit {step['exit_code']}); log: {log}")
        if not args.skip_calibration and not args.skip_proof:
            measurement["calibration"] = run_calibration(args, log)
        translator = Path(args.air2lean)
        measurement["translator"] = {"path": str(translator),
                                     "sha256": digest(translator) if translator.is_file() else None}
        for workload in selected:
            print(f"== {workload['id']} ==", file=sys.stderr, flush=True)
            try:
                result = run_workload(workload, args, work, log)
            except (RuntimeError, OSError, KeyError, ValueError) as error:
                result = {"status": "failed", "error": str(error)}
            measurement["workloads"][workload["id"]] = result
        write_json(args.out, measurement)
    finally:
        if args.keep:
            print(f"kept work directory {work}", file=sys.stderr)
        else:
            if args.log is None and log.exists():
                shutil.copyfile(log, Path(args.out).with_suffix(".log"))
            shutil.rmtree(work, ignore_errors=True)
    failed = [ident for ident, result in measurement["workloads"].items() if result["status"] != "ok"]
    for ident in failed:
        print(f"error: {ident}: {measurement['workloads'][ident]['error']}", file=sys.stderr)
    return 1 if failed else 0


def print_findings(code, findings):
    for item in findings:
        where = item["workload"] or "*"
        if item.get("phase"):
            where += f" [{item['phase']}]"
        print(f"{item['kind']}: {where}: {item['message']}")
    verdict = {0: "pass", 1: "FAIL", EXIT_PENDING: "pending (no recorded baseline)"}[code]
    print(f"perf-budgets gate: {verdict}")


# Heartbeat budgets (`heartbeats`): Lean's heartbeats count elaboration work deterministically, so
# a proof's budget is an exact gate. Every `set_option maxHeartbeats N in` of a gated file is the
# recorded budget of the declaration it precedes, `N = ceil(measured * tolerance / step) * step`
# (Lean's units of 1000 heartbeats).
HB_RAISE = re.compile(r"^set_option maxHeartbeats (\d+) in\s*$")
HB_DECL = re.compile(r"^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)")
# Lines between a raise and its declaration: other `… in` prefixes, docstrings, attributes.
HB_PREFIX = re.compile(r"^(?:set_option \S+ \S+ in|omit .* in|attribute \[.*\] .* in|include .* in|@\[.*\]|/--.*|.*-/|\s*)$")
HB_MEASURE = '''
set_option Elab.async false
open Lean Elab Command in
elab "air2lean_count_heartbeats " n:str " in " cmd:command : command => do
  let h0 ← IO.getNumHeartbeats
  elabCommand cmd
  logInfo m!"AIR2LEAN_HEARTBEATS {n.getString} {(← IO.getNumHeartbeats) - h0}"
'''


def hb_section(budgets):
    section = budgets.get("heartbeats")
    if not isinstance(section, dict) or not all(key in section for key in ("policy", "files", "budgets")):
        raise ValueError(f"{BUDGETS.relative_to(ROOT)}: no `heartbeats` section with policy, files, budgets")
    return section


def hb_budget_of(measured, policy):
    """The budget of a declaration measured at `measured` (units of 1000 heartbeats)."""
    step = policy["step"]
    return max(policy["default"], math.ceil(measured * policy["tolerance"] / step) * step)


def hb_declarations(text):
    """(declaration, its raise or None, line of its first prefix) for every declaration, in order.
    Inside a docstring, only its last line (`-/`) ends it."""
    out, start, raise_, in_doc = [], None, None, False
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if in_doc:
            in_doc = "-/" not in stripped
            continue
        if stripped.startswith("/--") and "-/" not in stripped:
            in_doc = True
            start = start or number
            continue
        m = HB_RAISE.match(line)
        if m:
            raise_, start = int(m.group(1)), start or number
            continue
        d = HB_DECL.match(line)
        if d:
            out.append((d.group(1), raise_, start or number))
            start, raise_ = None, None
            continue
        if stripped and HB_PREFIX.match(line):
            start = start or number
        else:
            start, raise_ = None, None
    return out


def hb_check(root, section):
    policy, errors = section["policy"], []
    listed = {(e["file"], e["declaration"]): e for e in section["budgets"]}
    for name in section["files"]:
        path = root / name
        if not path.is_file():
            errors.append(f"{name}: gated file is missing")
            continue
        seen = set()
        for decl, raised, _ in hb_declarations(path.read_text()):
            entry = listed.get((name, decl))
            if raised is None:
                if entry:
                    errors.append(f"{name}: `{decl}` is listed but does not raise maxHeartbeats")
                continue
            seen.add(decl)
            if entry is None:
                errors.append(f"{name}: `{decl}` raises maxHeartbeats to {raised} without a recorded "
                              f"budget (scripts/perf-budgets.py heartbeats record {name})")
            elif raised != entry["budget"]:
                errors.append(f"{name}: `{decl}` raises maxHeartbeats to {raised}, its budget is "
                              f"{entry['budget']}")
        errors += [f"{name}: `{decl}` is listed but has no raise in the file"
                   for file, decl in listed if file == name and decl not in seen]
    for entry in section["budgets"]:
        if entry["file"] not in section["files"]:
            errors.append(f"{entry['file']}: listed but not a gated file")
        if entry["budget"] != hb_budget_of(entry["measured"], policy):
            errors.append(f"{entry['file']}: `{entry['declaration']}` budget {entry['budget']} does not "
                          f"follow the policy for {entry['measured']} measured "
                          f"({hb_budget_of(entry['measured'], policy)})")
        if entry["budget"] <= policy["default"]:
            errors.append(f"{entry['file']}: `{entry['declaration']}` fits the default budget; drop the raise")
    return sorted(set(errors))


def hb_measure(root, name):
    """{declaration: measured} for every declaration of a gated file (units of 1000)."""
    text = (root / name).read_text()
    lines = text.splitlines()
    starts = {start: decl for decl, _, start in hb_declarations(text)}
    first = next(i for i, line in enumerate(lines) if not line.startswith(("import", "--")) and line.strip())
    body = list(lines[:first]) + HB_MEASURE.splitlines()
    for number, line in enumerate(lines[first:], first + 1):
        if number in starts:
            body.append(f"air2lean_count_heartbeats {json.dumps(starts[number])} in")
        body.append(HB_RAISE.sub("set_option maxHeartbeats 0 in", line))
    with tempfile.TemporaryDirectory(dir=root / ".lake") as work:
        measuring = Path(work) / Path(name).name
        measuring.write_text("\n".join(body) + "\n")
        run = subprocess.run(["lake", "env", "lean", str(measuring)], cwd=root, text=True,
                             capture_output=True)
    if run.returncode != 0:
        raise RuntimeError(f"{name}: the measuring copy does not elaborate:\n{run.stdout}{run.stderr}")
    found = {m.group(1): int(m.group(2)) // 1000
             for m in re.finditer(r"AIR2LEAN_HEARTBEATS (\S+) (\d+)", run.stdout)}
    if set(found) != set(starts.values()):
        raise RuntimeError(f"{name}: measured {sorted(found)}, expected {sorted(starts.values())}")
    return found


def hb_record(root, budgets, names, trees=()):
    """Measure each file in the checkout and in every check tree (`scripts/check-tree.py`: the
    same proofs over another version's translation); a declaration's budget is its worst."""
    section = hb_section(budgets)
    policy = section["policy"]
    for name in names:
        if name not in section["files"]:
            raise ValueError(f"{name} is not a gated file of the heartbeats section")
        found = hb_measure(root, name)
        for tree in trees:
            if (Path(tree) / name).read_text() != (root / name).read_text():
                raise ValueError(f"{tree}: {name} differs from the checkout's; recreate the check tree")
            for decl, hb in hb_measure(Path(tree), name).items():
                found[decl] = max(found.get(decl, 0), hb)
        section["budgets"] = [e for e in section["budgets"] if e["file"] != name] + [
            {"file": name, "declaration": decl, "measured": hb, "budget": hb_budget_of(hb, policy)}
            for decl, hb in found.items() if hb > policy["default"] / policy["tolerance"]]
    section["budgets"].sort(key=lambda e: (e["file"], e["declaration"]))


def heartbeats(args):
    budgets = load_json(args.budgets)
    try:
        section = hb_section(budgets)
        if args.action == "check":
            errors = hb_check(ROOT, section)
            for error in errors:
                print(f"error: {error}")
            return 1 if errors else 0
        if args.action == "record":
            hb_record(ROOT, budgets, args.files, args.tree)
            write_json(args.budgets, budgets)
            return 0
    except (ValueError, RuntimeError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    for e in sorted(section["budgets"], key=lambda e: -e["measured"]):
        print(f"{e['measured']:>9}  budget {e['budget']:>8}  {e['file']}  {e['declaration']}")
    return 0


def workload_inputs(workload):
    """Repository paths whose change since the baseline can change a workload's measurement."""
    paths = list(workload.get("air", []))
    if workload.get("reference_gen"):
        paths.append(workload["reference_gen"])
    paths += [module_file(module) for module in workload.get("proof_modules", [])]
    return paths


def stale_workloads(budgets, changed):
    """{id: (revision, paths)} of budgeted workloads with inputs changed after their recorded revision,
    or with proof modules its baseline did not time.

    `changed(revision, paths)` lists the paths among `paths` that differ between `revision` and HEAD.
    """
    result = {}
    for workload in budgets["workloads"]:
        recorded = (workload.get("budget") or {}).get("recorded") or {}
        revision = recorded.get("revision")
        if not revision:
            continue
        paths = changed(revision, workload_inputs(workload))
        paths += [path for path in map(module_file, unbudgeted_modules(workload)) if path not in paths]
        if paths:
            result[workload["id"]] = (revision, paths)
    return result


def git_changed(revision, paths):
    out = git("diff", "--name-only", revision, "HEAD", "--", *paths)
    if out is None:
        raise RuntimeError(f"cannot diff {revision}..HEAD (is the revision fetched?)")
    return out.splitlines()


def stale(args, budgets):
    """Static (no measurement): the workloads whose inputs changed since their baseline, and the rebaseline commands."""
    try:
        found = stale_workloads(budgets, git_changed)
    except RuntimeError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    for ident, (revision, paths) in found.items():
        print(f"{ident}: {len(paths)} input file(s) changed since {revision[:9]}: {', '.join(paths[:3])}"
              + (", ..." if len(paths) > 3 else ""))
    print(f"{len(found)} of {len(budgets['workloads'])} workloads have changed inputs")
    if found:
        # The commands of docs/perf-budgets.md "Rebaseline procedure", for these workloads only.
        flags = " ".join(f"--workload {ident}" for ident in found)
        print("rebaseline on the reference host after the calibration check (docs/perf-budgets.md):")
        print("  python3 scripts/build-guard.py --cwd \"$PWD\" --profile perf-budgets --phase proof --exclusive "
              "--lock-wait 7200 --cache unspecified --timeout 14400 --rss-mib 12288 "
              f"-- python3 scripts/perf-budgets.py record --rebaseline --per-module {flags} --out M.json")
        print(f"  python3 scripts/perf-budgets.py baseline --measurement M.json {flags}")
        print(f"  python3 scripts/perf-budgets.py gate --measurement M.json {flags}")
    return 1 if found and args.fail_on_stale else 0


# ---------------------------------------------------------------------------
# Output changes: what changed an output since its baseline, and the evidence for it


@functools.lru_cache(maxsize=None)
def object_reader():
    return subprocess.Popen(["git", "-C", str(ROOT), "cat-file", "--batch"], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE)


@functools.lru_cache(maxsize=None)
def shared(data):
    """One copy of equal contents: most revisions hold the same file."""
    return data


@functools.lru_cache(maxsize=None)
def git_object(revision, path=None):
    """The bytes of the file or tree `path` at `revision`, or of the object `revision`; empty when it
    does not exist."""
    reader = object_reader()
    reader.stdin.write((f"{revision}:{path}\n" if path else f"{revision}\n").encode())
    reader.stdin.flush()
    header = reader.stdout.readline().split()
    if not header:
        raise RuntimeError("git cat-file ended early")
    if header[-1] == b"missing":
        return b""
    data = reader.stdout.read(int(header[2]))
    reader.stdout.read(1)
    return shared(data)


def git_lines(*args):
    run = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=600)
    if run.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:3])} ...: {run.stderr.strip()} (a full clone is needed)")
    return run.stdout.splitlines()


@functools.lru_cache(maxsize=None)
def parsed(data):
    return json.loads(data or b"{}")


@functools.lru_cache(maxsize=None)
def budgets_path():
    return BUDGETS.relative_to(ROOT).as_posix()


@functools.lru_cache(maxsize=None)
def entries_of(data):
    return {workload["id"]: workload for workload in parsed(data).get("workloads", [])}


@functools.lru_cache(maxsize=None)
def entry_at(revision, ident):
    """The workload `ident` in the budgets file at a revision, or None."""
    return entries_of(git_object(revision, budgets_path())).get(ident)


def request(entry):
    """What a workload's entry asks the translator for."""
    return tuple(f"{key}={json.dumps(entry.get(key))}" for key in
                 ("air", "namespace", "prefix", "translate_args", "reference_gen")) if entry else ()


def definitions(entry, revision):
    """The reference translation that `entry` names, without its profile record."""
    reference = (entry or {}).get("reference_gen")
    return lean_body(git_object(revision, reference)) if reference else b""


@functools.lru_cache(maxsize=None)
def tree_profile(tree):
    """The target profile that the first AIR file of a directory records, without the linkage fields,
    which the output's first line omits (Air2Lean/Air/Profile.lean `toJson`)."""
    # A tree object: "<mode> <name>\0<20-byte id>" per entry.
    for name, blob in re.findall(rb"\d+ ([^\0]+)\0(.{20})", tree, re.S):
        if name.endswith(b".json"):
            record = parsed(git_object(blob.hex())).get("profile") or {}
            return json.dumps({key: value for key, value in record.items()
                               if key not in ("link_libc", "link_mode")}, sort_keys=True)
    return ""


def air_profile(entry, revision):
    return tuple(tree_profile(git_object(revision, path)) for path in (entry or {}).get("air", []))


@functools.lru_cache(maxsize=None)
def touching(base, paths):
    """[(commit, parents, files)] of the commits since `base` that touch `paths`: the changed files
    and their directories."""
    out, files = {}, set()
    for kind in (("--no-merges",), ("--merges", "-m")):
        for line in git_lines("log", "--full-history", *kind, "--name-only", "--format=@%H %P",
                              f"{base}..HEAD", "--", *paths):
            if line.startswith("@"):
                commit, *parents = line[1:].split()
                files = out.setdefault(commit, (commit, tuple(parents), set()))[2]
            elif line:
                files.update((line, line.rpartition("/")[0]))
    return list(out.values())


@functools.lru_cache(maxsize=None)
def merge_bases(parents):
    return git_lines("merge-base", "--all", *(["--octopus"] if len(parents) > 2 else []), *parents)


@functools.lru_cache(maxsize=None)
def merge_edits(commit, paths):
    """Whether a merge of two parents differs in `paths` from git's own merge of them."""
    return bool(git_lines("show", "--remerge-diff", "--name-only", "--format=", commit, "--", *paths))


def changed_part(part, paths, commit, parents):
    """Whether a commit changed `part`, a function of a revision's `paths`. A merge did when it has
    another value than the one the parents and their merge base give, and, where two sides changed it,
    than git's own merge has (which cannot merge more than two parents)."""
    value, values = part(commit), {part(parent) for parent in parents}
    if values == {value}:
        return False
    if len(parents) == 1:
        return True
    bases = {part(base) for base in merge_bases(parents)}
    if len(bases) == 1 and values - bases == {value}:
        return False
    return len(parents) > 2 or merge_edits(commit, paths)


def changed_output(workload, change):
    """Whether a commit (`touching`) made a change of its own to what determines a workload's output:
    its entry, its reference translation (in order) and its AIR's profile. Both paths count: those the
    entry had at the commit, and the ones it has now."""
    commit, parents, _ = change
    then = functools.partial(entry_at, ident=workload["id"])
    if changed_part(lambda revision: request(then(revision)), (budgets_path(),), commit, parents):
        return True
    for entry in then, lambda _: workload:
        named = [entry(revision) or {} for revision in (commit, *parents)]
        references = {listed["reference_gen"] for listed in named if listed.get("reference_gen")}
        air = {path for listed in named for path in listed.get("air", [])}
        if (changed_part(lambda revision: definitions(entry(revision), revision), tuple(sorted(references)),
                         commit, parents)
                or changed_part(lambda revision: air_profile(entry(revision), revision), tuple(sorted(air)),
                                commit, parents)):
            return True
    return False


@functools.lru_cache(maxsize=None)
def change_of(commit):
    """The merged change a commit came with: the pull requests named by the first merge that brought
    it in, else the commit itself."""
    if commit.startswith(RECORD):
        return commit
    for line in git_lines("log", "--merges", "--ancestry-path", "--topo-order", "--reverse",
                          "--format=%P%x09%s", f"{commit}..HEAD"):
        parents, _, subject = line.partition("\t")
        numbers = re.findall(r"#\d+", subject)
        if numbers and subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", commit,
                                       parents.split()[0]], timeout=60).returncode == 1:
            return ", ".join(dict.fromkeys(numbers))
    return commit[:10]


class Unfetched(RuntimeError):
    """This clone lacks a part of the history."""


@functools.lru_cache(maxsize=None)
def require_history(base):
    """Refuse a history in which some change since `base` is out of sight."""
    # A shallow clone cuts the history at commits without parents: such a commit would look like one
    # that added every line.
    if not git_object(base) or git_lines("rev-list", "--max-parents=0", f"{base}..HEAD"):
        raise Unfetched(f"the history since {base[:10]} is incomplete (git fetch --unshallow)")
    git_lines("merge-base", "--is-ancestor", base, "HEAD")


def output_changes(budgets, workload):
    """The commits since a workload's baseline that changed what determines its output, each one,
    also when another commit undid the change. An automatic merge changes nothing of its own."""
    base = workload["budget"]["recorded"]["revision"]
    require_history(base)
    if request(workload) != request(entry_at("HEAD", workload["id"])):
        raise RuntimeError(f"{workload['id']}: commit the changed workload entry first")
    revisions = [base, *(change[0] for change in touching(base, (budgets_path(),)))]
    past = {revision: parsed(git_object(revision, budgets_path())).get("workloads", []) for revision in revisions}
    listed = [entry for entries in (*past.values(), budgets["workloads"]) for entry in entries]

    def paths(ident=None):
        """The files and directories that the entries of a workload (of all) ever named."""
        return {path for entry in listed if ident in (None, entry["id"])
                for path in (entry.get("reference_gen"), *entry["air"]) if path} | {budgets_path()}

    own = paths(workload["id"])
    return [change[0] for change in touching(base, tuple(sorted(paths())))
            if not own.isdisjoint(change[2]) and changed_output(workload, change)]


def missing_evidence(budgets, workload, commits):
    """The commits of `commits` (`output_changes`) without an evidence row that states their effect."""
    covered = {commit for entry in evidence_of(budgets, workload) if entry["effect"].strip()
               for commit in entry["commits"]}
    return [commit for commit in commits if commit not in covered]


def write_evidence(budgets, workload, commits):
    """Add a workload's commits to the evidence rows. A new commit goes into a row without an effect:
    an effect that is already written does not speak for it."""
    rows = budgets.setdefault("output_evidence", [])
    since = workload["budget"]["recorded"]["revision"]
    for commit in commits:
        change = change_of(commit)
        row = next((row for row in rows if row["since"] == since
                    and (commit in row["commits"] or row["change"] == change and not row["effect"])), None)
        if row is None:
            row = {"since": since, "change": change, "effect": "", "commits": [], "workloads": []}
            rows.append(row)
        for key, value in (("commits", commit), ("workloads", workload["id"])):
            if value not in row[key]:
                row[key].append(value)


def evidence_errors(budgets, found):
    """Evidence rows that name something `found` ({workload id: commits}) does not have. A workload
    rebaselined since is no longer in `found` with the commits of its old rows."""
    errors, current = [], {}
    for workload in budgets["workloads"]:
        commits = found.get(workload["id"], [])
        for row in evidence_of(budgets, workload):
            current.setdefault(id(row), set()).add(workload["id"])
            if not any(commit in commits or commit.startswith(RECORD) for commit in row["commits"]):
                errors.append(f"output_evidence {row['change']}: none of its commits changed {workload['id']}")
    known = {commit for commits in found.values() for commit in commits}
    return errors + [f"output_evidence {row['change']}: {commit[:10]} changed no output"
                     for row in budgets.get("output_evidence", []) for commit in row["commits"]
                     if commit not in known and not commit.startswith(RECORD)
                     and (current.get(id(row)) == set(row["workloads"]) or not git_object(commit))]


def output_errors(workload, reference):
    """Why the output the gate expects is not the reference translation (its bytes): the hash is that of
    the recorded first line and the reference's definitions."""
    expected = expected_output(workload["budget"])
    if not isinstance(expected.get("record"), str):
        return ["its first line is not recorded (accept-output)"]
    first = expected["record"].encode() + b"\n" if expected["record"] else b""
    if hashlib.sha256(first + lean_body(reference)).hexdigest() != expected["sha256"]:
        return [f"the output the gate expects is not {workload['reference_gen']} (accept-output)"]
    return []


def waiting_errors(budgets):
    """The recorded number of proof modules without a limit never rises, on any branch merged since."""
    before = [parsed(git_object(change[0], budgets_path())).get(WAITING)
              for base in {workload["budget"]["recorded"]["revision"] for workload in budgets["workloads"]
                           if workload.get("budget")}
              for change in touching(base, (budgets_path(),))]
    least = min((count for count in before if count is not None), default=None)
    count = budgets.get(WAITING, 0)
    return [f"{WAITING} rose from {least} to {count}"] if least is not None and count > least else []


def output_changes_command(args, budgets):
    comparable = [workload for workload in budgets["workloads"] if workload.get("budget")]
    if args.allow_unfetched:
        try:
            for workload in comparable:
                require_history(workload["budget"]["recorded"]["revision"])
        except Unfetched as error:
            print(f"output changes not checked: {error}")
            return 0
    found = {workload["id"]: output_changes(budgets, workload) for workload in comparable}
    errors = []
    for workload in comparable:
        ident, commits = workload["id"], found[workload["id"]]
        if args.write:
            write_evidence(budgets, workload, commits)
        missing = missing_evidence(budgets, workload, commits)
        print(f"{ident}: {len(commits)} commit(s) changed the output")
        for commit in commits:
            print(f"  {commit[:10]} {change_of(commit)}" + (" (no evidence)" if commit in missing else ""))
        errors += [f"{ident}: no evidence for {commit[:10]}" for commit in missing]
        errors += [f"{ident}: {error}" for error in
                   output_errors(workload, git_object("HEAD", workload["reference_gen"]))]
    errors += evidence_errors(budgets, found) + waiting_errors(budgets)
    if args.write:
        write_json(args.budgets, budgets)
    for error in errors:
        print(f"error: {error}")
    return 1 if errors else 0


def accept(budgets, workload, output, explain=output_changes):
    """Make `output` the one the gate expects of `workload`; ValueError unless it is the reference
    translation and every commit that changed it since the baseline has evidence. The budgets stay.

    The reference comparison ignores the first line (the profile record), so a first line that differs
    from the expected output's is a change of its own, with its own evidence row."""
    budget = workload["budget"]
    if output["sha256"] == budget["output"]["sha256"]:
        budget.pop("accepted_output", None)
        budget["output"].setdefault("record", output["record"])
        return
    if output["matches_reference"] is not True:
        raise ValueError(f"the output differs from its reference translation {workload.get('reference_gen')}")
    expected = expected_output(budget)
    if output["sha256"] == expected["sha256"]:
        expected.setdefault("record", output["record"])
    changes = list(explain(budgets, workload))
    if expected.get("record", output["record"]) != output["record"]:
        changes.append(RECORD + hashlib.sha256(output["record"].encode()).hexdigest()[:16])
        write_evidence(budgets, workload, changes[-1:])
    if not changes:
        raise ValueError("no commit since the baseline explains the change (output-changes)")
    if missing := missing_evidence(budgets, workload, changes):
        names = ", ".join(change if change.startswith(RECORD) else change[:10] for change in missing)
        raise ValueError(f"no evidence for {names} (output-changes --write, then state each effect)")
    if output["sha256"] != expected["sha256"]:
        budget["accepted_output"] = output


# What `air2lean` is built from (lakefile.toml).
TRANSLATOR_SOURCES = ("Air2Lean", "Air2Lean.lean", "ZigLean", "ZigLean.lean", "lakefile.toml",
                      "lake-manifest.json", "lean-toolchain")


def accept_output(args, budgets):
    selected = [workload for workload in budgets["workloads"]
                if workload.get("budget") and (not args.workload or workload["id"] in args.workload)]
    if unknown := set(args.workload or ()) - {workload["id"] for workload in selected}:
        raise RuntimeError(f"unknown workloads: {', '.join(sorted(unknown))}")
    inputs = {path for workload in selected for path in (workload["reference_gen"], *workload["air"])}
    if dirty := git_lines("status", "--porcelain", "--untracked-files=all", "--", *sorted(inputs),
                          *TRANSLATOR_SOURCES):
        raise RuntimeError(f"commit the references, AIR and translator sources first: {', '.join(dirty)}")
    refused = 0
    with tempfile.TemporaryDirectory(prefix="air2lean-accept-") as work:
        for workload in selected:
            generated = Path(work) / f"{workload['id']}.lean"
            command = [*translation(workload, args.air2lean, Path(work)), "-o", generated]
            try:
                run = subprocess.run([str(part) for part in command], capture_output=True, text=True, timeout=600)
                if run.returncode != 0:
                    raise ValueError(f"the translator exited {run.returncode}: {run.stderr.strip()}")
                accept(budgets, workload, {**output_of(workload, generated), "revision": git("rev-parse", "HEAD")})
            except ValueError as error:
                refused += 1
                print(f"refused: {workload['id']}: {error}")
    write_json(args.budgets, budgets)
    print(f"{len(selected) - refused} of {len(selected)} workloads have the expected output")
    return 1 if refused else 0


def modules_command(args, budgets):
    closed = closed_modules(ROOT, budgets["workloads"])
    changed = 0
    for workload in budgets["workloads"]:
        listed, wanted = workload.get("proof_modules", []), closed[workload["id"]]
        for sign, names in (("+", set(wanted) - set(listed)), ("-", set(listed) - set(wanted))):
            for name in sorted(names):
                changed += 1
                print(f"{workload['id']}: {sign} {name}")
        workload["proof_modules"] = wanted
    # It only falls: a new module needs a limit, not a higher count.
    budgets[WAITING] = min(budgets.get(WAITING, 0), sum(len(unbudgeted_modules(w)) for w in budgets["workloads"]))
    if args.write:
        write_json(args.budgets, budgets)
        return 0
    return 1 if changed else 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    rec = sub.add_parser("record", help="measure the workload suite (heavy; run serially)")
    rec.add_argument("--out", type=Path, required=True)
    rec.add_argument("--budgets", type=Path, default=BUDGETS)
    rec.add_argument("--workload", action="append")
    rec.add_argument("--repeat", type=int, default=3, help="warm translator runs (median)")
    rec.add_argument("--timeout", type=float, default=1800, help="per step, seconds")
    rec.add_argument("--air2lean", default=str(ROOT / ".lake/build/bin/air2lean"))
    rec.add_argument("--lake", default="lake")
    rec.add_argument("--log", type=Path)
    rec.add_argument("--no-build", action="store_true")
    rec.add_argument("--skip-elaborate", action="store_true")
    rec.add_argument("--skip-proof", action="store_true")
    rec.add_argument("--skip-calibration", action="store_true",
                     help="no calibration run (implied by --skip-proof); such a measurement cannot pass the normalized gate")
    rec.add_argument("--per-module", action="store_true",
                     help="also time each proof module's module-local cold build (informational)")
    rec.add_argument("--rebaseline", action="store_true",
                     help="build every listed proof module, also those the recorded budget did not time")
    rec.add_argument("--keep", action="store_true")
    rec.add_argument("--allow-unserialized", action="store_true", help=argparse.SUPPRESS)
    base = sub.add_parser("baseline", help="write limits derived from a measurement")
    base.add_argument("--measurement", type=Path, required=True)
    base.add_argument("--budgets", type=Path, default=BUDGETS)
    base.add_argument("--workload", action="append")
    base.add_argument("--allow-dirty", action="store_true")
    gat = sub.add_parser("gate", help="compare a measurement with the budgets")
    gat.add_argument("--measurement", type=Path, required=True)
    gat.add_argument("--budgets", type=Path, default=BUDGETS)
    gat.add_argument("--allow-pending", action="store_true")
    gat.add_argument("--allow-platform-mismatch", action="store_true")
    gat.add_argument("--portable", action="store_true",
                     help="check the generous platform-independent limits (CI runners)")
    gat.add_argument("--normalized", action="store_true",
                     help="like --portable, plus elaboration, proofs and hotspot modules as multiples of the "
                          "calibration run of the same measurement (any machine; needs `record` with calibration)")
    gat.add_argument("--phase", action="append",
                     help="with --portable/--normalized: restrict to these phases (default: translator and elaborate)")
    gat.add_argument("--workload", action="append",
                     help="gate only these workloads (a partial `record --workload` measurement)")
    gat.add_argument("--only", choices=("output", "limits"),
                     help="only the emitted Lean, or only times and memory (default: both)")
    gat.add_argument("--json", type=Path, help="also write findings as JSON")
    val = sub.add_parser("validate", help="check the budgets file structure")
    val.add_argument("--budgets", type=Path, default=BUDGETS)
    sta = sub.add_parser("stale", help="static: workloads whose inputs changed since their baseline revision")
    sta.add_argument("--budgets", type=Path, default=BUDGETS)
    sta.add_argument("--fail-on-stale", action="store_true")
    mod = sub.add_parser("modules", help="proof modules missing from the workloads' import closures")
    mod.add_argument("--budgets", type=Path, default=BUDGETS)
    mod.add_argument("--write", action="store_true", help="list them")
    cha = sub.add_parser("output-changes", help="static: the merged commits behind each changed output")
    cha.add_argument("--budgets", type=Path, default=BUDGETS)
    cha.add_argument("--write", action="store_true", help="add the missing evidence rows (output_evidence)")
    cha.add_argument("--allow-unfetched", action="store_true",
                     help="report and pass in a clone without the history since the baselines (CI)")
    acc = sub.add_parser("accept-output", help="expect a changed output that has evidence")
    acc.add_argument("--budgets", type=Path, default=BUDGETS)
    acc.add_argument("--air2lean", default=str(ROOT / ".lake/build/bin/air2lean"))
    acc.add_argument("--workload", action="append")
    hb = sub.add_parser("heartbeats", help="heartbeat budgets of proofs that raise maxHeartbeats")
    hb.add_argument("--budgets", type=Path, default=BUDGETS)
    hb_sub = hb.add_subparsers(dest="action", required=True)
    hb_sub.add_parser("check", help="static: every raise of a gated file is its recorded budget")
    hb_rec = hb_sub.add_parser("record", help="measure the gated FILEs and rewrite their entries")
    hb_rec.add_argument("files", nargs="+")
    hb_rec.add_argument("--tree", action="append", default=[],
                        help="also measure in this check tree (another version's translation); "
                             "the worst measurement is the budget")
    hb_sub.add_parser("show", help="the recorded entries, worst first")
    args = parser.parse_args(argv)
    if args.command == "heartbeats":
        return heartbeats(args)
    if args.command == "record":
        if args.repeat < 1:
            parser.error("--repeat must be at least 1")
        return record(args)
    budgets = load_json(args.budgets)
    if args.command == "modules":  # before `validate`, which demands what it writes
        return modules_command(args, budgets)
    if args.command != "output-changes":  # it also shows the rows whose effect is still to be written
        # `baseline` gives new modules their limit; `derive` refuses a result with more of them waiting than before.
        errors = validate_budgets(budgets, rebaseline=args.command == "baseline")
        if errors:
            print("invalid budgets:\n  " + "\n  ".join(errors), file=sys.stderr)
            return 1
    if args.command == "validate":
        pending = sum(workload.get("budget") is None for workload in budgets["workloads"])
        print(f"{len(budgets['workloads'])} workloads, {pending} pending; status {budgets['status']}; "
              f"{budgets.get(WAITING, 0)} proof modules wait for the next rebaseline")
        return 0
    if args.command in ("output-changes", "accept-output"):
        try:
            return (accept_output if args.command == "accept-output" else output_changes_command)(args, budgets)
        except RuntimeError as error:
            print(f"error: {error}", file=sys.stderr)
            return 1
    if args.command == "stale":
        return stale(args, budgets)
    measurement = load_json(args.measurement)
    if args.command == "baseline":
        try:
            updated = derive(budgets, measurement, args.workload, args.allow_dirty)
        except ValueError as error:
            print(f"error: {error}", file=sys.stderr)
            return 1
        write_json(args.budgets, updated)
        print(f"wrote {args.budgets} (status {updated['status']})")
        return 0
    code, findings = gate(budgets, measurement, args.allow_pending, args.allow_platform_mismatch,
                          args.portable, args.phase, args.normalized, args.workload, args.only)
    if args.json:
        write_json(args.json, {"exit_code": code, "findings": findings})
    print_findings(code, findings)
    return code


if __name__ == "__main__":
    sys.exit(main())
