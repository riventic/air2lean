"""The translator's caller-obligation markers (W1; docs/premises.md IOM-01).

`Air2Lean/Emit.lean` (`interfacePremiseMarker`) writes `-- air2lean-premises: {"IOM-01":[0]}`
on the line before each generated `def` with a parameter that contains a `std.Io` (IOM-01),
with the indices of those parameters. scripts/premises.py
derives the premises from them per theorem; proof receipts and scripts/claims.py list them per
audited theorem (`caller_obligations`). It also reads the translator's metadata of a generated
module (`generated_module`: namespace and model bindings), from which scripts/assumptions.py
classifies generated axioms and opaques by premise. Kept small and dependency-free: the
proof-receipt suite runs under a memory budget (tests/roadmap/proof-receipts/rss_budget.py
`GROWTH_BUDGET`, 40 MiB).
"""
from __future__ import annotations

import json
from pathlib import Path
import re
from typing import NamedTuple

MARKER = "-- air2lean-premises:"
MARKER_RE = re.compile(r"^-- air2lean-premises: (\{.*\})$")
ID_RE = re.compile(r"[A-Z]{3}-\d{2}")
DEF_RE = re.compile(r"^def\s+([^\s(:]+)")
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)")


def markers(raw: str, rel: str) -> tuple[dict[int, dict], list[str]]:
    """`{line of the marked declaration: {premise: parameters}}` and malformed-marker errors."""
    found, errors = {}, []
    for number, line in enumerate(raw.split("\n"), 1):
        if not line.startswith(MARKER):
            continue
        match = MARKER_RE.match(line)
        try:
            record = json.loads(match.group(1)) if match else None
        except json.JSONDecodeError:
            record = None
        if (not isinstance(record, dict) or not record or
                not all(ID_RE.fullmatch(k) and isinstance(v, list) and v and
                        all(type(i) is int and i >= 0 for i in v) for k, v in record.items())):
            errors.append(f"{rel}:{number}: malformed air2lean-premises marker")
            continue
        found[number + 1] = record
    return found, errors


def definitions(raw: str, rel: str) -> tuple[dict[str, dict], list[str]]:
    """`{namespaced def name: marker}` of one generated module (one top-level `namespace`)."""
    found, errors = markers(raw, rel)
    lines = raw.split("\n")
    namespace = next((m.group(1) for line in lines if (m := NAMESPACE_RE.match(line))), "")
    named = {}
    for number, record in found.items():
        match = DEF_RE.match(lines[number - 1]) if number <= len(lines) else None
        if match is None:
            errors.append(f"{rel}:{number - 1}: air2lean-premises marker does not precede a def")
            continue
        # A keyword name is escaped (`def «at»`); its kernel name is `at`.
        name = match.group(1).replace("«", "").replace("»", "")
        named[f"{namespace}.{name}" if namespace else name] = record
    return named, errors


def module_path(root: Path, module: str, *, source_files: dict[str, str] | None = None) -> Path:
    if source_files is not None and module in source_files:
        return root / source_files[module]
    return root / Path(*module.split(".")).with_suffix(".lean")


def shown_path(root: Path, path: Path) -> str:
    """`path` from `root`; the whole path of a module that a gate made outside it."""
    return path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)


class GeneratedMarkers:
    """The markers of generated modules, read once per module."""

    def __init__(self, root: Path, *, source_files: dict[str, str] | None = None):
        self.root, self.errors, self.by_module = root, [], {}
        self.source_files = source_files
        self.translations: dict[str, bool] = {}

    def generated(self, module: str) -> bool:
        """Whether `module` is a translation (`is_translation` of its source). A module without
        a source in the repository (compiled at gate time) is one when it is named `Gen`."""
        if module not in self.translations:
            # A declaration without a module (a kernel primitive) has no source.
            path = module_path(self.root, module, source_files=self.source_files) if module else None
            if path is not None and path.is_file():
                with path.open(encoding="utf-8", errors="replace") as stream:
                    self.translations[module] = is_translation(path.name, stream.readline())
            else:
                self.translations[module] = module.split(".")[-1] == "Gen"
        return self.translations[module]

    def of(self, module: str, name: str) -> dict:
        if module not in self.by_module:
            path = module_path(self.root, module, source_files=self.source_files)
            named, errors = definitions(path.read_text(), shown_path(self.root, path)) \
                if self.generated(module) and path.is_file() else ({}, [])
            self.errors += errors
            self.by_module[module] = named
        return self.by_module[module].get(name, {})


# ----------------------------------------------------------------------------- generated modules

PROFILE_PREFIX = "-- air2lean-profile: "
MODELS_MARKER = "-- air2lean-models: "
INTERFACES_MARKER = "-- air2lean-interfaces: "
GEN_NAME = re.compile(r"Gen(-[a-z]+(-[a-z0-9_]+)?)?\.lean")
# Architecture-audit counterexamples (docs/architecture-audit): hand-written stand-ins for
# translations, untrusted by design.
AUDIT_FIXTURES = "tests/roadmap/architecture-audit/"
ASSUMED_RE = re.compile(r"^(axiom|opaque)\s+([^\s(:{\[⦃]+)")


def is_translation(name: str, first_line: str) -> bool:
    """A file that is, or presents itself as, translator output: named `Gen.lean`/`Gen-<os>.lean`,
    or its first line is an `-- air2lean-profile:` record. Whatever a theorem derives from one
    carries the translation's premises (scripts/premises.py: translator, profile, admissions,
    caller-obligation markers), under any file name and in any directory. The record counts
    with or without the space after its colon: scripts/premises.py reads it either way
    (`profile_header`)."""
    return bool(GEN_NAME.fullmatch(name) or first_line.startswith(PROFILE_PREFIX.rstrip()))


def is_generated(rel: str, first_line: str) -> bool:
    """A generated module: a translation (`is_translation`) outside the architecture-audit
    fixtures. scripts/gen-integrity.py requires every tracked one to equal fresh translator
    output, so its declarations are the translator's."""
    return not rel.startswith(AUDIT_FIXTURES) and is_translation(Path(rel).name, first_line)


class Binding(NamedTuple):
    """What one row of a model registry binds. The registry and the record of a translation both state
    it; a row's signature and profile, which belong to one target, are left out."""
    symbol: str                      # an interface row: the interface, its opened type and its contract
    declarations: tuple[str, ...]    # what the translation names: implementation, contract, evidence
    premise: str | None              # `extern.premise`, or an interface's premise
    assumed: bool = False            # `trust: "assumed"`: its evidence is an axiom of the translation


def model_binding(row: dict) -> Binding:
    declarations = (row["implementation"], row["contract"], row.get("proof"))
    return Binding(row["symbol"], tuple(d for d in declarations if d), (row.get("extern") or {}).get("premise"),
                   row["trust"] == "assumed")


def interface_binding(row: dict) -> Binding:
    opened = row.get("struct") or row.get("function")
    return Binding(f"{row['interface']} ({opened}, contract {row['contract']})", (), row["premise"])


def record_rows(lines: list[str], rel: str) -> tuple[tuple, tuple]:
    """The rows of a translation's models and interfaces records: its leading comment lines, before
    `import`. A malformed record is an error, never an empty one."""
    bindings: tuple = ()
    interfaces: tuple = ()
    for line in lines:
        if not line.startswith("--"):
            break
        if line.startswith(MODELS_MARKER):
            record = json.loads(line[len(MODELS_MARKER):])
            if (not isinstance(record, dict) or record.get("schema") != 1
                    or not isinstance(record.get("bindings"), list)
                    or not all(isinstance(b, dict) for b in record["bindings"])):
                raise ValueError(f"{rel}: unsupported air2lean-models record")
            bindings = tuple(record["bindings"])
        elif line.startswith(INTERFACES_MARKER):
            record = json.loads(line[len(INTERFACES_MARKER):])
            if (not isinstance(record, dict) or not isinstance(record.get("interfaces"), list)
                    or not all(isinstance(i, dict) for i in record["interfaces"])):
                raise ValueError(f"{rel}: unsupported air2lean-interfaces record")
            interfaces = tuple(record["interfaces"])
    return bindings, interfaces


class GeneratedModule:
    """The translator metadata of one generated module: its namespace, the model bindings of
    its `-- air2lean-models:` record (Air2Lean/Emit.lean `emitModel`; docs/external-models.md)
    and the `(kind, name)` of each `axiom` and `opaque` it declares (top level, namespace-relative)."""
    __slots__ = ("namespace", "bindings", "declared")

    def __init__(self, namespace: str, bindings: tuple, declared: frozenset):
        self.namespace, self.bindings, self.declared = namespace, bindings, declared


def generated_module(root: Path, rel: str) -> GeneratedModule | None:
    """The metadata of the generated module at `rel`; None for any other file. A malformed
    models record is an error, never an empty one."""
    path = root / rel
    if not path.is_file():
        return None
    with path.open(encoding="utf-8", errors="replace") as stream:
        if not is_generated(rel, stream.readline()):
            return None
    lines = path.read_text().split("\n")
    namespace = next((m.group(1) for line in lines if (m := NAMESPACE_RE.match(line))), "")
    declared = frozenset((m.group(1), m.group(2).replace("«", "").replace("»", ""))
                         for line in lines if (m := ASSUMED_RE.match(line)))
    return GeneratedModule(namespace, record_rows(lines, rel)[0], declared)


def compiled_source_files(report: dict, root: Path) -> dict[str, str]:
    """Join only owner-validated compiled modules to their indexed source identities."""
    freshness = report.get('freshness')
    context = freshness.get('compiled_units') if isinstance(freshness, dict) else None
    if context is None:
        return {}
    from theorem_universe import ROOT as owner_root, compilation_plan, verify_compiled_report
    if root.resolve() != owner_root.resolve():
        raise ValueError('source comparison root differs from compiler owner root')
    verify_compiled_report(report)
    return {unit.module: unit.file for unit in compilation_plan(context)}


def caller_obligations(report: dict, root: Path) -> dict[str, list[str]]:
    """Per audited theorem, the caller-obligation premises of the marked generated definitions
    its kernel dependency graph reaches. Theorems with none are omitted."""
    nodes = {n["name"]: n for n in report["nodes"]}
    generated = GeneratedMarkers(root, source_files=compiled_source_files(report, root))
    reverse: dict[str, set[str]] = {}
    pending: list[tuple[str, str]] = []
    for name, node in nodes.items():
        for dep in node["dependencies"]:
            reverse.setdefault(dep, set()).add(name)
        if generated.generated(node["module"]):
            pending += [(name, p) for p in generated.of(node["module"], node.get("user_name", name))]
    if generated.errors:
        raise ValueError("; ".join(generated.errors))
    # Propagate each marked premise backwards along dependency edges.
    reached: dict[str, set[str]] = {}
    while pending:
        name, premise = pending.pop()
        if premise in reached.setdefault(name, set()):
            continue
        reached[name].add(premise)
        pending += [(user, premise) for user in reverse.get(name, ())]
    return {t["name"]: sorted(reached[t["name"]]) for t in report["theorems"] if reached.get(t["name"])}
