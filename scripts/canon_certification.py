"""Check native debug-ID bindings and audit the generic semantics theorems separately.

gen-integrity supplies every actual translation. Its compact native reports remain
TRU-02 evidence: they are never per-case kernel proofs. The generic Canon theorems
(`CanonSem`: debug-definition IDs; `Renumber`: instruction-ID renaming) are checked once
through the existing fresh Assurance replay, without a success cache.
"""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import assurance_report  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
PARSE_JSON = runpy.run_path(str(Path(__file__).with_name("normalize-generated.py")))["parse_json"]
# Each generic module with the theorem roots the certificates rely on.
GENERIC_ROOTS = {
    "Air2Lean.CanonSem": frozenset(f"Air2Lean.DebugIds.{name}" for name in (
        "execFunc_mapDebugArray", "erase_mapDebugArray", "execFunc_of_body_erase_eq", "execFunc_erase")),
    "Air2Lean.Renumber": frozenset(f"Air2Lean.Renumber.{name}" for name in (
        "execFunc_rename", "run_cellFree", "runOn_cellFree", "zipRen_inj",
        "execFunc_rename_run", "execFunc_rename_runOn")),
    # The whole-program lift of a body rewrite, shared by both (`SemRewrite`), and its
    # instance for `renumber` (`RenumberProgram`).
    "Air2Lean.SemRewrite": frozenset(f"Air2Lean.Sem.{name}" for name in (
        "execFunc_of_body", "execFunc_prog", "tickPolicy_map", "run_map", "runOn_map")),
    "Air2Lean.RenumberProgram": frozenset(f"Air2Lean.Renumber.{name}" for name in (
        "tickPolicy_renumber", "run_renumber", "runOn_renumber")),
    # Dropping and folding instructions (`SemDrop`): the equality for debug information, and `≼` for a
    # folded item read and a pointer that nothing reads.
    "Air2Lean.SemDrop": frozenset(f"Air2Lean.Drop.{name}" for name in (
        "execFunc_dropDebug", "execFunc_drop_ub", "execFunc_drop_ub_eq")),
    # A rewrite relates two functions as it relates them without their debug information.
    "Air2Lean.CanonDebug": frozenset({"Air2Lean.Drop.execFunc_noDebug"}),
    # The refinement that admits illegal behaviour before (`SemUb`): the rules a body
    # simulation uses, and the step of `itemReads` in it (`SemItem`).
    "Air2Lean.SemUb": frozenset(f"Air2Lean.Sem.{name}" for name in (
        "UbR.of_le", "UbM.absorb", "Ub.trans", "Ub.of_le", "Ub.bind", "Ub.bind_pair", "Ub.ite",
        "Ub.liftMem", "Ub.absorb", "Ub.silent", "Ub.loop")),
    "Air2Lean.SemItem": frozenset(f"Air2Lean.Sem.{name}" for name in (
        "projectTo_ub", "itemRead_ptr_ub", "itemRead_slice_ub", "evalMem_silent",
        "evalMem_ptrCast_silent", "evalMem_makesPtr")),
    # A body runs the same in environments that differ at an ID it does not name (`SemFree`).
    "Air2Lean.SemFree": frozenset({"Air2Lean.Sem.execBody_off"}),
    # A list rewrite in every body (`Walk`), in each of the three relations, with or without an
    # invariant of the environment, and a pointer formation moved past instructions that leave
    # the state alone (`Sink`), in `≼`; the steps that read no memory (`Lifted`) and the rest of
    # a list after an instruction (`execInst_congr`).
    "Air2Lean.SemSink": frozenset({
        "Air2Lean.Walk.execFunc_walk_inv", "Air2Lean.Walk.execFunc_walk",
        "Air2Lean.Walk.keeps_of_count", "Air2Lean.Walk.everyBody_both",
        "Air2Lean.Sem.Lifted.run_ok", "Air2Lean.Sem.execInst_congr",
        "Air2Lean.Sink.execBody_sinkHead", "Air2Lean.Sink.execFunc_sink",
        "Air2Lean.Sink.execFunc_sink_eq"}),
    # A safety check of a true condition goes (`TrueCheck`): the step for a condition bound to
    # `true`, the rewrite for a comparison that is true in every environment (`⊑`), and its
    # instance `0 <= x`.
    "Air2Lean.SemCheck": frozenset(f"Air2Lean.TrueCheck.{name}" for name in (
        "execBody_dropCheck", "execBody_trueHead", "execFunc_trueCheck", "evalMem_zeroLe",
        "execFunc_zeroLe")),
    # A read-only copy goes with its loads (`Copies`, `⊑`): the simulation of a body and the rewrite.
    "Air2Lean.SemCopies": frozenset(f"Air2Lean.Copies.{name}" for name in (
        "execBody_forward", "execFunc_forward_le")),
    # A comparison that repeats an earlier checked one with only still instructions between, or
    # with an operand that is no pointer past any instruction (it reads no memory), goes with its
    # check (`DupCheck`, `=`); the walk carries the environment's typing for an instruction
    # operand (`execFunc_dupTyped`, which `dupBound` binds), and so does `x <= x + y` after its
    # `add` at `x`'s unsigned static type (`evalMem_addLe`, `execBody_addHead`). `0 <= x` checks
    # and these in one function compose in `⊑` (`execFunc_trueChecks`).
    "Air2Lean.CanonDupCheck": frozenset(f"Air2Lean.DupCheck.{name}" for name in (
        "evalMem_stillOp", "execInst_stillOp", "checkOf_cases", "evalMem_cmp_lifted_of",
        "evalMem_cmp_lifted",
        "ptrVal_noPtr", "execBody_dupTail", "execBody_dupHeadW", "execBody_dupHead",
        "evalMem_addLe", "execBody_addHead",
        "execFunc_dup", "execFunc_dupTyped", "execFunc_trueChecks")),
    # Zig 0.17.1's `bit_and`/`bit_or` of `bool` type as `bool_and`/`bool_or` (`BoolOps`), in `=`.
    "Air2Lean.CanonBoolOps": frozenset(f"Air2Lean.BoolOps.{name}" for name in (
        "execInst_boolOp", "execBody_boolHead", "execFunc_boolOps")),
    # Zig 0.17.1's cast to a lane pointer as `ptr_elem_ptr` (`Lanes`), in `=`.
    "Air2Lean.CanonLanes": frozenset(f"Air2Lean.Lanes.{name}" for name in (
        "execInst_laneOp", "execBody_laneHead", "execFunc_lanes")),
    # The rewrites of a function composed (`Step.bound_of_chain`), and two programs with bound functions
    # run in the same relation (`run_linked`, `runConc_linked`): a certificate's `<f>_raw` theorems.
    "Air2Lean.CanonChain": frozenset(f"Air2Lean.Sem.{name}" for name in (
        "execBody_oracle", "execFunc_oracle", "samePolicy_of_tables", "Alike.of_shells", "openCall_of_shells",
        "closed_of_calls", "runOn_linked", "run_linked", "runConc_linked", "runConc_names_le", "Step.bound",
        "Step.chain_bound", "Step.bound_of_chain")),
}
MODULES = tuple(GENERIC_ROOTS)


def native_binding(data):
    """Validate the exact native protocol, without promoting it to kernel evidence."""
    if not isinstance(data, bytes):
        raise ValueError("native binding must be UTF-8 JSON bytes")
    try:
        report = PARSE_JSON(data.decode("utf-8"))
    except (UnicodeError, ValueError) as error:
        raise ValueError(f"invalid native binding JSON: {error}") from error
    if (not isinstance(report, dict) or set(report) != {"kind", "version", "functions", "changed"}
            or report["kind"] != "canon-debug-native-binding"
            or type(report["version"]) is not int or report["version"] != 1
            or type(report["functions"]) is not int or report["functions"] < 0
            or type(report["changed"]) is not bool):
        raise ValueError("invalid native binding schema or unsupported version")
    return report


def generic_artifact(module):
    path = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return dict(olean=str(path.resolve()), olean_sha256=digest)


def generic_artifacts():
    return {module: generic_artifact(module) for module in MODULES}


def check_audit(report, artifacts):
    """Require the actual generic roots and the freshly replayed artifact of every generic module."""
    replay = report.get("kernel_replay", {})
    freshness = report.get("freshness", {})
    # The auditor lists its modules in its own (sorted) order: the scope is the exact multiset.
    modules = report.get("modules")
    if (report.get("status") != "pass" or report.get("violations") != []
            or not isinstance(modules, list) or sorted(map(str, modules)) != sorted(MODULES)
            or replay.get("status") != "pass"
            or replay.get("rejected") != [] or replay.get("reused") != []
            or freshness.get("lake_trace_check", {}).get("status") != "up-to-date"):
        raise ValueError("generic canonicalization audit did not freshly accept its complete scope")
    theorems = report.get("theorems", [])
    if any(theorem.get("allowed") is not True or theorem.get("module") not in GENERIC_ROOTS
           for theorem in theorems):
        raise ValueError("generic canonicalization audit contains a rejected or out-of-scope theorem")
    for module, names in GENERIC_ROOTS.items():
        for name in sorted(names):
            roots = [theorem for theorem in theorems if theorem.get("name") == name]
            nodes = [node for node in report.get("nodes", []) if node.get("name") == name]
            if (len(roots) != 1 or roots[0].get("module") != module
                    or len(nodes) != 1 or nodes[0].get("module") != module
                    or nodes[0].get("kind") != "theorem"):
                raise ValueError(f"missing actual generic canonicalization root: {name}")
    for module in MODULES:
        rows = [row for row in freshness.get("artifacts", []) if row.get("module") == module]
        if len(rows) != 1:
            raise ValueError("generic canonicalization replay did not bind its actual artifact")
        recorded = Path(rows[0].get("olean", ""))
        if not recorded.is_absolute():
            recorded = ROOT / recorded
        if (recorded.resolve() != Path(artifacts[module]["olean"])
                or rows[0].get("olean_sha256") != artifacts[module]["olean_sha256"]):
            raise ValueError("generic canonicalization replay did not bind its actual artifact")


def audit_certificates(work):
    artifacts = generic_artifacts()
    environment = dict(os.environ)
    environment["AIR2LEAN_REPLAY_JOBS"] = environment.get("AIR2LEAN_JOBS", "1")
    path = work / "audit.json"
    arguments = [str(ROOT / "scripts/assumptions.sh"), "--no-build",
                 *(argument for module in MODULES for argument in ("--module", module)),
                 "--output", str(path)]
    start = time.monotonic()
    # No --replay-cache: the generic artifacts and their non-toolchain closure replay now.
    result = subprocess.run(arguments, cwd=ROOT, env=environment, capture_output=True,
                            text=True, timeout=7200)
    if result.returncode != 0:
        raise ValueError("generic canonicalization Assurance audit failed\n" + result.stdout + result.stderr)
    check_audit(assurance_report.load(path), artifacts)
    if generic_artifacts() != artifacts:
        raise ValueError("generic canonicalization artifact changed during its audit")
    print(f"canonicalization: generic CanonSem/Renumber fresh Assurance audit/replay "
          f"{time.monotonic() - start:.3f}s", flush=True)


def certify_case(translator, index, case):
    difference = translator.matches(index, case, case.path)
    if difference is not None:
        raise ValueError(f"{case.label}: generated module changed ({difference})")
    try:
        report = native_binding(translator.certificate(index, case))
    except ValueError as error:
        raise ValueError(f"{case.label}: {error}") from error
    (translator.work / f"NativeBinding{index}.json").write_text(json.dumps(report, sort_keys=True) + "\n")
    print(f"{case.label}: TRU-02 native binding checked ({report['functions']} functions)", flush=True)
    return report


def certify(translator, indexed_cases):
    """Cases are independent (each index owns its work files), so they run on AIR2LEAN_JOBS
    workers. The generic audit still starts only after every case has passed."""
    from concurrent.futures import ThreadPoolExecutor  # Lazy import, like assumptions.py.
    import threading
    failed = threading.Event()  # Fail fast: no case starts after one has failed.

    def run_case(item):
        if failed.is_set():
            return None
        try:
            return certify_case(translator, *item)
        except BaseException:
            failed.set()
            raise

    jobs = max(1, int(os.environ.get("AIR2LEAN_JOBS") or 1))
    with ThreadPoolExecutor(jobs) as pool:
        reports = list(pool.map(run_case, indexed_cases))
    cases = len(reports)
    functions = sum(report["functions"] for report in reports)
    changed = any(report["changed"] and report["functions"] > 0 for report in reports)
    if not cases:
        raise ValueError("no translation cases selected for canonicalization certification")
    if not functions:
        raise ValueError("selected cases did not contain any actual function")
    if not changed:
        raise ValueError("selected cases did not change any actual debug definition ID")
    audit_certificates(translator.work)
    print(f"canonicalization: {cases} TRU-02 native bindings, {functions} functions; "
          "generic CanonSem/Renumber kernel replay checked separately", flush=True)
