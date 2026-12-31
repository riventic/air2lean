#!/usr/bin/env python3
"""Map every shipped theorem and roadmap client theorem to the premise IDs of docs/premises.md.

`check` (default) derives the per-theorem premise index from source and fails when the
committed index is stale, a premise ID is undefined or unused, a runtime module or import
has no premise mapping, or the catalogue is malformed. `write` regenerates the index.
`explain` prints the derivation of one theorem. `compiled` applies the same tables to the
kernel dependency graph written by scripts/assumptions.py. Both fail when a concurrency theorem
or report omits the memory-model adequacy premise (`memory_model`, C12), or a theorem carries a
target-qualified premise (`target_qualified`) over a translation whose target has no
qualification entry. See docs/premises.md.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from functools import cached_property
import itertools
import json
import os
from pathlib import Path
import re
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import assurance_report  # noqa: E402
from assumptions import STANDARD_AXIOMS, write_report  # noqa: E402
from example_args import example_args  # noqa: E402
from premise_markers import (Binding, GeneratedMarkers, compiled_source_files, generated_module,  # noqa: E402
                             interface_binding, is_translation, markers as premise_markers, model_binding,
                             module_path as generated_path, record_rows, shown_path)

ROOT = Path(__file__).resolve().parents[1]
CONFIG = Path("assurance/premises.json")
REJECTED = Path("assurance/lean-files.json")
ID_RE = re.compile(r"\b[A-Z]{3}-\d{2}\b")
HEADING_RE = re.compile(r"^### ([A-Z]{3}-\d{2}) — (\S.*)$")
KINDS = {"environment", "trusted", "meaning"}
FIELDS = ("Kind", "Statement", "Derived from", "Sources")
EXTERNAL_IMPORTS = ("Lean", "Init", "Std", "Lake")
DECL_KW = {"def", "theorem", "lemma", "abbrev", "instance", "structure", "inductive",
           "class", "opaque", "axiom", "example"}
# `nonvacuity_witness T := proof` declares the theorem `T.nonvacuous` (ZigLean/Witness.lean).
WITNESSES = {"nonvacuity_witness": "nonvacuous", "liveness_witness": "returns", "reachability_witness": "reachable"}
CMD_KW = DECL_KW | WITNESSES.keys() | {"namespace", "section", "end", "open", "variable", "universe", "set_option",
                    "attribute", "mutual", "macro", "macro_rules", "syntax", "elab", "elab_rules",
                    "notation", "infix", "infixl", "infixr", "prefix", "postfix", "import",
                    "register_simp_attr", "initialize", "builtin_initialize", "deriving", "export",
                    "declare_syntax_cat", "add_decl_doc", "termination_by"}
MODIFIERS = r"(?:(?:private|protected|public|meta|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
ATTRS = r"(?:@\[[^\]]*\]\s*)*"
COMMAND_RE = re.compile(r"^" + ATTRS + MODIFIERS + r"([#A-Za-z_][A-Za-z_0-9]*)")
IMPORT_RE = re.compile(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)
# `attribute [air_sem high] a b`, and the attributes before a declaration.
ATTRIBUTE_RE = re.compile(r"attribute\s*\[([^\]]*)\]\s*")
LEADING_ATTRS_RE = re.compile(r"^\s*" + ATTRS)
ATTR_ONLY_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+$")
IDENT = r"[A-Za-z_À-ɏͰ-Ͽἀ-῿][A-Za-z_0-9'!?À-ɏͰ-Ͽἀ-῿₀-ₜ]*"
TOKEN_RE = re.compile(IDENT + r"(?:\." + IDENT + r")*")
QUOTED_RE = re.compile("«(" + IDENT + ")»")  # a keyword as a name, `def «until»`: its kernel name is `until`


def name_tokens(text: str) -> set[str]:
    """The identifiers of `text`. `_root_.x` names the root `x`: the prefix goes, so the name
    resolves (a same-named local declaration can only add premises, never drop them)."""
    return {token.removeprefix("_root_.") for token in TOKEN_RE.findall(text)}


NAME_RE = re.compile(r"\s*(" + IDENT + r"(?:\." + IDENT + r")*)")
CTOR_RE = re.compile(r"\|\s*(" + IDENT + r")")
# `.ctor` with an expected type (`throw .unspecified`), not a field access on a term (nor on
# the anonymous-function argument `·`).
DOT_CTOR_RE = re.compile(r"(?<![\w.'!?)\]}⟩·])\.(" + IDENT + r")")
# `(·.f …)`: field notation on the argument of an anonymous function. In this repository it is
# the projection argument `Ptr → Ptr` of pointer formation (`ptrProject p (·.add 8)`,
# `ptrProjectDevice`, `BlkAt.proj (f := ·.elem …)`), so `f` elaborates to `Zig.Ptr.f`.
DOT_FIELD_RE = re.compile(r"·\.(" + IDENT + r")")
# `{ x with f := v }`, and a field of the structure that it copies.
UPDATE_RE = re.compile(r"\{\s*(" + IDENT + r"(?:\." + IDENT + r")*)\s+with\b")
FIELD_RE = re.compile(r"^\s+(" + IDENT + r"(?:\s+" + IDENT + r")*)[^:\n]*:", re.M)
# `(c x).f`: a parenthesis, the head of what it holds, and the fields after it (`applied_fields`).
PAREN_RE = re.compile(r"[()]")
HEAD_RE = re.compile(r"[\s@]*(" + IDENT + r"(?:\." + IDENT + r")*)?")
APPLIED_RE = re.compile(r"\)((?:\." + IDENT + r")+)")
# `[Enc α]`, `[h : Enc α]`: the class of an instance argument.
CLASS_ARG_RE = re.compile(r"\[\s*(?:" + IDENT + r"\s*:\s*)?@?(" + IDENT + r"(?:\." + IDENT + r")*)")
# `notation "State" => body`, `notation "sum[" m "; " T "]" => body`: a name that stands for its body.
NOTATION_RE = re.compile(r'"\s*(' + IDENT + r')[^"]*"')
# `syntax "fsym_fact" : tactic`, `elab "fsym_arith" : tactic => ...`: a tactic.
TACTIC_RE = re.compile(r'"\s*(' + IDENT + r')\s*"[^=]*?:\s*tactic\b')
# The clause `deriving Repr, DecidableEq` that ends a structure or an inductive.
DERIVING_RE = re.compile(r"\sderiving\s+([^\n]+)\s*\Z")
# `(a b : T ...)`, `{a : T}`, `[a : T]`, `⦃a : T⦄`: bound names and the head token of their type.
BINDER_RE = re.compile(r"[(\[{⦃]\s*((?:" + IDENT + r"\s+)*" + IDENT + r")\s*:(?!=)\s*@?("
                       + IDENT + r"(?:\." + IDENT + r")*)")
PROFILE_MARKER = "-- air2lean-profile:"
# The keys of a target entry's `condition` in a target-qualified record (`condition_problem`).
CONDITION_KEYS = {"absent_cpu_features", "reason"}


# ----------------------------------------------------------------------------- catalogue

def load_catalog(path: Path) -> tuple[dict, dict, list[str]]:
    """Return (premises, reports, errors) parsed from docs/premises.md."""
    premises: dict[str, dict] = {}
    reports: dict[str, list[str]] = {}
    errors: list[str] = []
    lines = path.read_text().splitlines()
    current = None
    section = None
    for number, line in enumerate(lines, 1):
        heading = HEADING_RE.match(line)
        if heading:
            pid = heading.group(1)
            if pid in premises:
                errors.append(f"{path}:{number}: duplicate premise {pid}")
            anchor = f'<a id="{pid.lower()}"></a>'
            previous = next((l for l in reversed(lines[:number - 1]) if l.strip()), "")
            if previous.strip() != anchor:
                errors.append(f"{path}:{number}: premise {pid} lacks anchor {anchor}")
            current = premises.setdefault(pid, {"title": heading.group(2), "fields": {}, "line": number})
            continue
        if line.startswith("#"):
            current = None
            section = line.lstrip("#").strip()
            continue
        if current is not None:
            match = re.match(r"^- ([A-Za-z ]+): (.*)$", line)
            if match:
                current["fields"][match.group(1)] = match.group(2)
                last = match.group(1)
            elif line.startswith("  ") and current["fields"]:
                current["fields"][last] += " " + line.strip()
        if section == "Reports" and line.startswith("|") and not re.match(r"^\|\s*(Report|-+)\s*\|", line):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            ids = ID_RE.findall(cells[-1]) if len(cells) >= 2 else []
            if not ids:
                errors.append(f"{path}:{number}: report row has no premise IDs")
            reports[cells[0]] = ids
    for pid, entry in premises.items():
        for name in FIELDS:
            if not entry["fields"].get(name, "").strip():
                errors.append(f"{path}:{entry['line']}: premise {pid} lacks '- {name}:'")
        kind = entry["fields"].get("Kind", "").rstrip(".")
        if kind and kind not in KINDS:
            errors.append(f"{path}:{entry['line']}: premise {pid} has unknown kind {kind!r}")
        sources = entry["fields"].get("Sources", "")
        if sources and "](" not in sources and "`" not in sources:
            errors.append(f"{path}:{entry['line']}: premise {pid} sources name no document or file")
    for number, line in enumerate(lines, 1):
        for pid in ID_RE.findall(line):
            if pid not in premises:
                errors.append(f"{path}:{number}: undefined premise ID {pid}")
    if not premises:
        errors.append(f"{path}: no premises defined")
    return premises, reports, errors


def load_config(path: Path) -> dict:
    config = json.loads(path.read_text())
    if config.get("schema_version") != 1:
        raise ValueError("unsupported premise configuration schema")
    for key in ("catalog", "index", "universal", "theorem_roots", "import_roots", "excluded", "generated_imports",
                "generated_premises", "generated_markers", "profiles", "float_semantics", "source_axiom",
                "runtime_modules", "rules", "implies", "memory_model", "fairness"):
        if key not in config:
            raise ValueError(f"premise configuration lacks {key}")
    for module, entry in config["generated_imports"].items():
        fields = entry if isinstance(entry, dict) else {"source": entry}
        like = fields.get("like", ["-"])
        texts = [v for k, v in fields.items() if k != "like"] + (like if isinstance(like, list) and like else [None])
        if ("source" not in fields or fields.keys() - GATE_FIELDS or fields is entry and len(fields) == 1
                or not all(isinstance(t, str) and t for t in texts)):
            raise ValueError(f"generated_imports.{module} needs its source: a text, or an object with the source and "
                             "some of like (a list of files), no_record and registry")
    model = config["memory_model"]
    if (not isinstance(model, dict) or not isinstance(model.get("premise"), str)
            or not isinstance(model.get("concurrency"), list) or not model["concurrency"]
            or not isinstance(model.get("targets"), dict) or not isinstance(model.get("unqualified"), dict)):
        raise ValueError("memory_model needs a premise, concurrency premises, targets and unqualified targets")
    qualified = config.get("target_qualified")
    if not isinstance(qualified, list) or "memory_model" not in qualified:
        raise ValueError("target_qualified must list the target-qualified records, memory_model among them")
    for key in qualified:
        record = config.get(key)
        if (not isinstance(record, dict) or not isinstance(record.get("premise"), str)
                or not isinstance(record.get("targets"), dict) or not isinstance(record.get("unqualified"), dict)
                or not isinstance(record.get("unrecorded", ""), str)):
            raise ValueError(f"target-qualified record {key} needs a premise, targets and unqualified targets")
        syntax = record.get("syntax", [])
        if not isinstance(syntax, list) or any(config["runtime_modules"].get(m) != [] for m in syntax):
            raise ValueError(f"{key}.syntax must list runtime modules that map to no premise")
        for target, entry in record["targets"].items():
            if not isinstance(entry, dict) or "condition" not in entry:
                continue
            condition = entry["condition"]
            if (not isinstance(condition, dict) or set(condition) != CONDITION_KEYS
                    or not isinstance(condition["absent_cpu_features"], list) or not condition["absent_cpu_features"]
                    or not all(isinstance(f, str) and f for f in condition["absent_cpu_features"])
                    or not isinstance(condition["reason"], str) or not condition["reason"]):
                raise ValueError(f"{key}.targets.{target}.condition needs exactly a non-empty "
                                 "absent_cpu_features list and a reason")
    for rule in config["rules"]:
        if set(rule) != {"premise", "scope", "pattern"} or rule["scope"] not in RULE_SCOPES:
            raise ValueError(f"invalid premise rule: {rule}")
        rule["regex"] = re.compile(rule["pattern"])
    return config


# The names that a rule reads: every name of the closure, those of the theorem's own statement, or those
# in the generated definitions that the closure reaches.
RULE_SCOPES = {"closure", "statement", "generated"}
# An entry of `generated_imports`: who makes the module; the registry it is translated with; the
# committed files that show what its body brings (a translation of the same source, or the files that
# the script copies or assembles it from); why it, or a module that the script makes for it, has no
# `-- air2lean-profile:` record.
GATE_FIELDS = {"source", "registry", "like", "no_record"}


class Registry(NamedTuple):
    """What the translation behind a gate-time import binds. The module is not in the repository, so
    its `-- air2lean-models:` and `-- air2lean-interfaces:` records are not either: the premises
    come from the rows that its gate translates with, and the gate compares the records with them
    (`gate_binding_errors`)."""
    path: str | None               # None: the translation binds nothing
    imports: frozenset[str]        # the modules of the rows' declarations
    bindings: frozenset[Binding]
    like: tuple[str, ...] = ()     # the committed files that stand in for its body


def gate_registry(root: Path, config: dict, module: str) -> Registry:
    """The registry that `generated_imports` declares for the gate-time `module`."""
    entry = config["generated_imports"][module]
    fields = entry if isinstance(entry, dict) else {}
    path, like = fields.get("registry"), tuple(fields.get("like", ()))
    if path is None:
        return Registry(None, frozenset(), frozenset(), like)
    registry = json.loads((root / path).read_text())
    models, interfaces = registry.get("models"), registry.get("interfaces", [])
    if registry.get("schema") != 1 or not isinstance(models, list) or not isinstance(interfaces, list):
        raise ValueError(f"{path}: not a model registry (generated_imports.{module})")
    if not models and not interfaces:
        raise ValueError(f"{path}: binds nothing (generated_imports.{module})")
    return Registry(path, frozenset(row["import"] for row in models),
                    frozenset([*map(model_binding, models), *map(interface_binding, interfaces)]), like)


def gate_binding_errors(root: Path, config: dict, module: str, sources: Path) -> list[str]:
    """How the translations that the gate-time `module` is or imports differ from the registry that
    `generated_imports` declares for it. `sources` holds the modules that the gate made; those of
    `Proofs` are the repository's, and the library and the translator are no translations. A
    binding that is not declared would be a premise that no theorem lists, and a declared one that
    the translation does not have a premise that no theorem needs. The translator writes a profile
    record into everything that it translates, so a module without one says nothing about what it
    binds: a `Gen` is an error, any other module needs the reason `no_record`."""
    registry = gate_registry(root, config, module)
    declared = registry.path or "no registry"
    entry = config["generated_imports"][module]
    exempt = isinstance(entry, dict) and "no_record" in entry
    unrecorded: list[str] = []
    errors: list[str] = []
    imports: set[str] = set()
    bound: set[Binding] = set()
    pending, seen = [module], set()
    while pending:
        current = pending.pop()
        top = current.split(".")[0]
        if current in seen or top in ("ZigLean", "Air2Lean", *EXTERNAL_IMPORTS):
            continue
        seen.add(current)
        path = generated_path(root if top == "Proofs" else sources, current)
        if not path.is_file():
            if current not in registry.imports:
                errors.append(f"{module}: no source of {current} in {sources}, so what it binds is unknown")
            continue
        text = path.read_text()
        if top != "Proofs" and not text.startswith(PROFILE_MARKER):
            unrecorded.append(current)
        models, interfaces = record_rows(text.split("\n"), str(path))
        bound |= {*map(model_binding, models), *map(interface_binding, interfaces)}
        found = IMPORT_RE.findall(strip_comments(text))
        imports.update(found)
        pending += found

    def described(binding: Binding) -> str:
        return " ".join([*(["assumed"] if binding.assumed else []), binding.symbol,
                         *(["to", ", ".join(binding.declarations)] if binding.declarations else []),
                         *(["under", binding.premise] if binding.premise else [])])

    where = f"generated_imports.{module} ({declared})"
    errors += [f"{module}: {m} has no air2lean-profile record, so what it binds is unknown"
               for m in sorted(unrecorded) if not exempt or m.split(".")[-1] == "Gen"]
    if exempt and not unrecorded:
        errors.append(f"generated_imports.{module}: every module that the script makes has a profile record; "
                      "drop no_record")
    errors += [f"{where} lacks a binding of the translation: {described(b)}"
               for b in sorted(bound - registry.bindings, key=str)]
    errors += [f"{where} declares a binding that the translation does not have: {described(b)}"
               for b in sorted(registry.bindings - bound, key=str)]
    errors += [f"{where} names the model module {m}, which the translation does not import"
               for m in sorted(registry.imports - imports)]
    return errors


def config_ids(config: dict) -> list[tuple[str, str]]:
    """Every (location, premise ID) mentioned by the configuration."""
    found = [("universal", p) for p in config["universal"]]
    found += [("generated_premises", p) for p in config["generated_premises"]]
    found += [("generated_markers", p) for p in config["generated_markers"]]
    found += [(f"profiles.{k}", p) for k, p in config["profiles"].items()]
    found += [(f"float_semantics.{k}", p) for k, ps in config["float_semantics"].items() for p in ps]
    found += [(f"admissions.{k}", p) for k, ps in config.get("admissions", {}).items() for p in ps]
    found += [("admission_only", p) for p in config.get("admission_only", {})]
    found += [("source_axiom", p) for p in config["source_axiom"]]
    found += [(f"runtime_modules.{m}", p) for m, ps in config["runtime_modules"].items() for p in ps]
    found += [(f"rules[{i}]", r["premise"]) for i, r in enumerate(config["rules"])]
    found += [(f"implies.{k}", p) for k, ps in config["implies"].items() for p in [k, *ps]]
    model = config["memory_model"]
    found += [(f"{key}.premise", config[key]["premise"]) for key in config["target_qualified"]]
    found += [("memory_model.concurrency", p) for p in model["concurrency"]]
    found += [("fairness.premises", p) for p in config["fairness"]["premises"]]
    return found


def base_id(pid: str) -> str:
    """The catalogue ID of a premise: `ASM-07/aarch64` is the aarch64 half of ASM-07, a premise
    that the catalogue states per architecture."""
    return pid.split("/", 1)[0]


def architecture_errors(config: dict, entries, where) -> list[str]:
    """Every entry that uses a premise stated per architecture (the premise of a target-qualified
    record is `<ID>/<architecture>`) names the architecture that it relies on."""
    stated = stated_per_architecture(config)
    return [f"{where(e)} lists {pid} without the architecture that it relies on"
            for e in entries for pid in e["premises"] if pid in stated]


def stated_per_architecture(config: dict) -> set[str]:
    return {base_id(p) for key in config["target_qualified"] if (p := config[key]["premise"]) != base_id(p)}


def model_without_block_errors(config: dict, name: str, via: dict) -> list[str]:
    """A theorem over a translation rests on the model of an architecture only through a block of
    that translation, which a closure rule names (`airIsa_<n>`). One that reaches a mapped module
    with no such name got there by a definition or lemma that belongs in an unmapped module
    (docs/generated-code.md, "Syntax and semantics"): it would claim a premise it does not need."""
    errors = []
    named = {rule["premise"] for rule in config["rules"] if rule["scope"] == "closure"}
    for base in sorted(stated_per_architecture(config) & named):
        reached = [r for p in sorted(via) if base_id(p) == base for r in via[p]]
        if reached and not any(r.startswith("closure token ") for r in reached):
            errors.append(f"{name} reaches the model of {base} ({reached[0]}) over a translation without a "
                          "block of it")
    return errors


def memory_model_errors(config: dict, entries, where) -> list[str]:
    """C12: every entry whose premises contain a concurrency premise lists the memory-model
    adequacy premise. `where(entry)` names the entry in the message."""
    model = config["memory_model"]
    return [f"{where(e)} makes a concurrency claim without the memory-model adequacy premise "
            f"{model['premise']}" for e in entries
            if set(model["concurrency"]) & set(e["premises"]) and model["premise"] not in e["premises"]]


def profile_target(header: str) -> str | None:
    """`<arch>-<os>` of the target triple a generated module's profile header records
    (`s390x-linux.5.10...7.2-musl` is `s390x-linux`). None when it records no target: no
    header, the legacy profile (`unverified`), a gate-time module."""
    if not header:
        return None
    triple = json.loads(header[len(PROFILE_MARKER):]).get("profile", {}).get("target_triple")
    parts = triple.split("-") if isinstance(triple, str) else []
    if len(parts) < 2 or not parts[0] or not parts[1].split(".")[0]:
        return None
    return f"{parts[0]}-{parts[1].split('.')[0]}"


class RecordedTarget(NamedTuple):
    """What a generated module's profile header records about its target: `<arch>-<os>`
    (`profile_target`) and the CPU features of the export (`profile.features`; None when the
    header lists none). A target entry's `condition` is checked against these features."""
    name: str
    features: frozenset[str] | None


def recorded_target(header: str) -> RecordedTarget | None:
    """The `RecordedTarget` of a profile header; None when it records no target."""
    name = profile_target(header)
    if name is None:
        return None
    features = json.loads(header[len(PROFILE_MARKER):]).get("profile", {}).get("features")
    ok = isinstance(features, list) and all(isinstance(f, str) for f in features)
    return RecordedTarget(name, frozenset(features) if ok else None)


def condition_features(config: dict) -> frozenset[str]:
    """Every CPU feature a target entry's condition names: the part of a recorded feature set
    the target binding reads (scripts/gen-integrity.py compares it with the translation's)."""
    return frozenset(f for key in config["target_qualified"] for entry in config[key]["targets"].values()
                     if isinstance(entry, dict)
                     for f in (entry.get("condition") or {}).get("absent_cpu_features", ()))


def condition_problem(condition: dict | None, target: RecordedTarget) -> str | None:
    """Why a translation for `target` falls outside its qualification entry's `condition`
    (`absent_cpu_features`: the export's CPU has none of them), or None. A translation that
    records no CPU features cannot show the condition: fail closed."""
    if not condition:
        return None
    head = (f"whose qualification holds only without the CPU features "
            f"{', '.join(condition['absent_cpu_features'])}, and the translation")
    if target.features is None:
        return f"{head} records no CPU features"
    present = sorted(set(condition["absent_cpu_features"]) & target.features)
    return f"{head}'s CPU has {', '.join(present)} ({condition['reason']})" if present else None


def target_binding_problems(config: dict, premises, targets) -> list[str]:
    """The target binding of every target-qualified premise (`target_qualified`): a theorem or
    claim that carries such a premise and is about translations of `targets` (`RecordedTarget`s,
    or None for a module that records no target) has each of them in the premise's qualification
    record, within the entry's `condition`. A target outside `targets`, or a translation outside
    the entry's condition, is not covered by the record's argument and evidence, so the premise
    cannot be claimed for it. A module without a recorded target is admitted only when the record
    says what the premise then means (`unrecorded`)."""
    problems = []
    for key in config["target_qualified"]:
        record = config[key]
        if record["premise"] not in premises:
            continue
        for target in sorted(set(targets), key=lambda t: (t.name, sorted(t.features or ())) if t else ("", [])):
            if target is None:
                if not record.get("unrecorded"):
                    problems.append(f"carries {record['premise']} over a translation that records no target, "
                                    f"and {key} admits none")
            elif target.name not in record["targets"]:
                reason = record["unqualified"].get(target.name)
                problems.append(f"carries {record['premise']} for target {target.name}, which has no qualification "
                                f"entry in {key}.targets" + (f" (unqualified: {reason})" if reason else ""))
            else:
                problem = condition_problem(record["targets"].get(target.name, {}).get("condition"), target)
                if problem:
                    problems.append(f"carries {record['premise']} for target {target.name} in {key}.targets, "
                                    + problem)
    return problems


def target_binding_errors(config: dict, entries, where) -> list[str]:
    """`target_binding_problems` of every entry's `binding` (`premises`, `targets`), named by
    `where`."""
    return [f"{where(e)} {problem}" for e in entries
            for problem in target_binding_problems(config, e["binding"]["premises"], e["binding"]["targets"])]


def target_record_errors(config: dict, root: Path) -> list[str]:
    """Every target-qualified record names existing evidence for each qualified target, and no
    target is both qualified and unqualified."""
    errors = []
    for key in config["target_qualified"]:
        record = config[key]
        for target, entry in sorted(record["targets"].items()):
            if not isinstance(entry, dict) or not entry.get("evidence"):
                errors.append(f"{key}.targets.{target} needs evidence")
                continue
            for path in entry["evidence"]:
                if not (root / path).exists():
                    errors.append(f"{key}.targets.{target}: evidence {path} does not exist")
        for target in sorted(set(record["targets"]) & set(record["unqualified"])):
            errors.append(f"{key}: {target} is both qualified and unqualified")
    return errors


def memory_model_record_errors(config: dict, reports: dict, root: Path) -> list[str]:
    """The adequacy qualification record names its hardware model and argument, and every
    concurrency report of docs/premises.md lists the premise itself (not only through
    `implies`)."""
    model, errors = config["memory_model"], []
    for target, entry in sorted(model["targets"].items()):
        if not entry.get("hardware") or not entry.get("argument") or not entry.get("evidence"):
            errors.append(f"memory_model.targets.{target} needs hardware, argument and evidence")
    for name, ids in sorted(reports.items()):
        reached = close(config, {p: [] for p in ids})
        if set(model["concurrency"]) & set(reached) and model["premise"] not in ids:
            errors.append(f"report {name!r} rests on a concurrency premise but does not list {model['premise']}")
    return errors


# ----------------------------------------------------------------------------- Lean source

def is_runtime(module: str) -> bool:
    return module == "ZigLean" or module.startswith("ZigLean.")


def profile_header(text: str) -> str:
    first = text.split("\n", 1)[0]
    return first if first.startswith(PROFILE_MARKER) else ""


# The characters that can start a comment, string or character token (outside a block comment),
# and a block comment's delimiters (inside one): every other run is copied or blanked at once.
_TOKEN_START = re.compile(r"[/\-\"']")
_DELIMITER_START = re.compile(r"[/\-]")
_NOT_NEWLINE = re.compile(r"[^\n]")


def strip_comments(text: str) -> str:
    """Blank comments and string contents, preserving line structure."""
    out = []
    i, n, depth = 0, len(text), 0
    owed = 0  # the line breaks of a string literal, which follow at the next one after it
    while i < n:
        # A run of characters that start no token is copied (blanked in a comment) unchanged.
        found = (_DELIMITER_START if depth else _TOKEN_START).search(text, i)
        k = found.start() if found else n
        if k > i:
            out.append(_NOT_NEWLINE.sub(" ", text[i:k]) if depth else text[i:k])
            if owed and "\n" in out[-1]:
                out[-1], owed = out[-1].replace("\n", "\n" * (owed + 1), 1), 0
            i = k
            continue
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            out.append("  ")
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(" " * (end - i))
            i = end
            continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            owed += text.count("\n", i, j)
            i = j + 1
            continue
        if c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            match = re.match(r"'(?:\\.|[^\\'\n])'", text[i:i + 8])
            if match:
                out.append(" " * len(match.group(0)))
                i += len(match.group(0))
                continue
        out.append(c)
        i += 1
    return "".join(out)


def top_level(text: str, sep: str) -> int:
    """Index of the first `sep` outside brackets, or -1."""
    depth = 0
    for i, c in enumerate(text):
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(sep, i):
            return i
    return -1


def leading_group(text: str) -> tuple[str, str] | None:
    """The bracket group `text` starts with and the text after it."""
    if not text or text[0] not in "([{⦃":
        return None
    depth = 0
    for i, c in enumerate(text):
        depth += c in "([{⟨⦃"
        depth -= c in ")]}⟩⦄"
        if depth == 0:
            return text[1:i], text[i + 1:].lstrip()
    return None


def statement_of(text: str) -> str:
    """Text of a declaration before its first top-level `:=`."""
    end = top_level(text, ":=")
    return text if end < 0 else text[:end]


@dataclass
class Decl:
    name: str
    kind: str
    file: "LeanFile"
    line: int
    text: str
    namespaces: tuple[str, ...]
    opens: tuple[str, ...]
    statement: str = ""
    tokens: set = field(default_factory=set)
    binders: dict = field(default_factory=dict)
    dot_ctors: set = field(default_factory=set)
    dot_fields: set = field(default_factory=set)
    targets: list | None = None
    guesses: set = field(default_factory=set)  # the runtime modules that it may name (`resolve`)
    markers: dict = field(default_factory=dict)  # premise ID -> parameter indices
    variables: str = ""  # the binders of the `variable` commands in scope
    derived: set = field(default_factory=set)  # the instances that its `deriving` clause makes
    witness: str = ""  # a witness command: the theorem that it names, as written
    applied: set = field(default_factory=set)  # (c, f, ...) of each `(c x).f...` (`applied_fields`)

    @cached_property
    def class_arguments(self) -> set[str]:
        """The last names of the classes of its instance arguments, `{Enc}` for `def load [Enc α]`."""
        return {name.rsplit(".", 1)[-1] for name in CLASS_ARG_RE.findall(f"{self.variables} {statement_of(self.text)}")}


@dataclass
class LeanFile:
    path: Path
    rel: str
    module: str
    imports: list[str]
    header: str
    decls: list[Decl] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    resolved_imports: list["LeanFile"] = field(default_factory=list)
    # The gate-time modules it imports, each with what its translation binds.
    gate_imports: dict[str, Registry] = field(default_factory=dict)
    # The simp sets that it registers, and what it tags with an attribute: a `Decl` with the
    # attribute's name whose tokens are the tagged names.
    simp_sets: set[str] = field(default_factory=set)
    tagged: list[Decl] = field(default_factory=list)
    tactics: set[str] = field(default_factory=set)  # the tactics that it declares
    notations: list[Decl] = field(default_factory=list)  # each with the names of its body as tokens

    @cached_property
    def runtime(self) -> bool:
        return is_runtime(self.module)

    @cached_property
    def generated(self) -> bool:
        """A translation by its own record, not by where it is or what it is called."""
        return is_translation(self.path.name, self.header)


def module_name(rel: Path) -> str:
    return ".".join(rel.with_suffix("").parts)


def binders(text: str) -> list[tuple[str, str]]:
    """(name, type head) of every explicit binder group in `text`."""
    return [(name, match.group(2)) for match in BINDER_RE.finditer(text) for name in match.group(1).split()]


def returned_types(text: str, name: str) -> list[str]:
    """The heads of what a bound function returns: `(G : ThreadId → Gh)` gives `Gh` for `G`."""
    heads = []
    inside = r"[^:()\[\]{}⦃⦄]*"
    for match in re.finditer(r"[(\[{⦃]" + inside + r"(?<![\w.'])" + re.escape(name) + r"(?![\w.'])" + inside
                             + r":(?!=)", text):
        kind = (leading_group(text[match.start():]) or ("", ""))[0].partition(":")[2]
        while (arrow := top_level(kind, "→")) >= 0:
            kind = kind[arrow + 1:]
        heads += [head.group(0) for head in [TOKEN_RE.search(kind)] if head]
    return heads


def applied_fields(text: str) -> set[tuple[str, ...]]:
    """`(c, f, ...)` for each field access on an application in parentheses: `(c x).f`, and
    `((c x).f y).g`, which gives `(c, f, g)`."""
    if not APPLIED_RE.search(text):
        return set()
    found, opened, paths = set(), [], {}  # `paths`: by the index of the `(` that starts the access
    for match in PAREN_RE.finditer(text):
        if match.group() == "(":
            opened.append(match.start())
        elif opened:
            start = opened.pop()
            head = HEAD_RE.match(text, start + 1)
            path = paths.get(head.end()) if head.group(1) is None else (head.group(1),)
            access = APPLIED_RE.match(text, match.start())
            if path and access:
                path += tuple(access.group(1)[1:].split("."))
                found.add(path)
            if path:
                paths[start] = path
    return found


def derived_instance(class_name: str, type_name: str, namespaces: tuple[str, ...]) -> str:
    """The name that Lean gives the instance of `deriving class_name` for `type_name`, in the namespace
    of the clause: `NS.instReprPage_layout` for `Repr` and `NS.page_layout`."""
    last = type_name.rsplit(".", 1)[-1]
    return ".".join([*namespaces, f"inst{class_name.rsplit('.', 1)[-1]}{last[:1].upper()}{last[1:]}"])


def type_head(decl: Decl, allow_parameters: bool = False) -> str:
    """The head name of a binder-free constant's declared type, `def S : Sem Ph where` -> `Sem`."""
    text = re.split(r":=|\bwhere\b", statement_of(decl.text), maxsplit=1)[0]
    colon = top_level(text, ":")
    if colon < 0 or (not allow_parameters and binders(text[:colon])):
        return ""
    match = TOKEN_RE.search(text[colon + 1:])
    return match.group(0).removeprefix("_root_.") if match else ""


def instance_type(decl: Decl) -> frozenset:
    """Names in an instance's type, `instance [Enc α] : Enc (Array α) where` -> {Enc, Array}.
    Binder names, those of the `variable` commands in scope and single-letter (auto-bound) variables
    are dropped."""
    text = re.split(r"\bwhere\b", statement_of(decl.text), maxsplit=1)[0]
    colon = top_level(text, ":")
    if colon < 0:
        return frozenset()
    text = text[colon + 1:]
    bound = {name for name, _ in binders(f"{decl.variables} {decl.text}")}
    names = {t.rsplit(".", 1)[-1] for t in TOKEN_RE.findall(text)}
    return frozenset(n for n in names - bound - {"Type", "Prop", "Sort"} if len(n.rstrip("'₀₁₂₃₄₅₆₇₈₉")) > 1)


def parse_file(path: Path, root: Path) -> LeanFile:
    return _parse_file(path, root, references=True)


def _parse_file(path: Path, root: Path, *, references: bool) -> LeanFile:
    raw = path.read_text()
    text = QUOTED_RE.sub(r"\1", strip_comments(raw))
    rel = path.relative_to(root)
    lean = LeanFile(path, rel.as_posix(), module_name(rel),
                    [m.group(1) for m in IMPORT_RE.finditer(text)],
                    profile_header(raw))
    markers, lean.errors = premise_markers(raw, lean.rel)
    items: list[list] = []  # [keyword, first line, lines]
    for number, line in enumerate(text.split("\n"), 1):
        if line and not line[0].isspace():
            if ATTR_ONLY_RE.match(line.strip()):
                items.append(["@attr", number, [line]])
                continue
            match = COMMAND_RE.match(line)
            keyword = match.group(1) if match else ""
            if keyword in CMD_KW or keyword.startswith("#"):
                if items and items[-1][0] == "@attr" and keyword in DECL_KW:
                    items[-1][0] = keyword
                    items[-1][2].append(line)
                else:
                    items.append([keyword, number, [line]])
                continue
        if items:
            items[-1][2].append(line)
    scopes: list[list] = []  # [kind, name parts, opens, variable binders]
    file_opens: list[str] = []
    file_vars: list[tuple[str, str]] = []
    ambient_vars: list[tuple[int, set[str], set[str], str]] = []
    raw_lines = raw.split("\n")

    def written(number: int, lines: list[str]) -> str:
        """An item with its string literals, which `strip_comments` empties."""
        return "\n".join(raw_lines[number - 1:number - 1 + len(lines)])

    for keyword, number, lines in items:
        body = "\n".join(lines) if references else ""
        head = lines[0]
        rest = COMMAND_RE.sub("", head, count=1)
        namespaces = tuple(p for s in scopes if s[0] == "namespace" for p in s[1])
        if keyword == "namespace":
            scopes.append(["namespace", rest.split()[0].split("."), [], []])
        elif keyword in {"section", "mutual"}:
            scopes.append([keyword, [], [], []])
        elif keyword == "variable" and references:
            bindings = binders(body)
            (scopes[-1][3] if scopes else file_vars).extend(bindings)
            names = {n for n, _ in bindings}
            ambient_vars.append((len(scopes), names, name_tokens(body) - names - {"variable"},
                                 " ".join(body.split()).removeprefix("variable ")))
        elif keyword == "register_simp_attr":
            lean.simp_sets.add(rest.split()[0])
        elif keyword in {"syntax", "macro", "elab"} and (match := TACTIC_RE.search(written(number, lines))):
            lean.tactics.add(match.group(1))
        elif keyword == "notation" and references and (match := NOTATION_RE.search(written(number, lines))):
            opens = tuple(file_opens + [o for s in scopes for o in s[2]])
            lean.notations.append(Decl(match.group(1), "notation", lean, number, body, namespaces, opens,
                                       tokens=name_tokens(body.partition("=>")[2])))
        elif keyword == "attribute" and references and (match := ATTRIBUTE_RE.search(body)):
            opens = tuple(file_opens + [o for s in scopes for o in s[2]])
            lean.tagged += [Decl(name, "attribute", lean, number, body, namespaces, opens,
                                 tokens=name_tokens(body[match.end():])) for name in sorted(name_tokens(match.group(1)))]
        elif keyword == "deriving":
            classes, _, types = rest.strip().removeprefix("instance ").partition(" for ")
            if types:  # `deriving instance C for T`: a declaration of its own
                opens = tuple(file_opens + [o for s in scopes for o in s[2]])
                lean.decls += [Decl(derived_instance(c, t, namespaces), "instance", lean, number, body, namespaces,
                                    opens, tokens=name_tokens(body)) for c in TOKEN_RE.findall(classes)
                               for t in TOKEN_RE.findall(types)]
            elif lean.decls:  # the clause of the type above, on a line of its own
                lean.decls[-1].derived |= {derived_instance(c, lean.decls[-1].name, namespaces)
                                           for c in TOKEN_RE.findall(classes)}
        elif keyword == "end":
            if scopes:
                scopes.pop()
                ambient_vars = [v for v in ambient_vars if v[0] <= len(scopes)]
        elif keyword == "open":
            names = []
            more = itertools.takewhile(lambda line: line[:1].isspace(), lines[1:])  # the lines that go on
            for word in " ".join([rest, *more]).replace("(", " ( ").split():
                if word in {"in", "(", "hiding", "renaming"}:
                    break
                if word != "scoped":
                    names.append(word)
            (scopes[-1][2] if scopes else file_opens).extend(names)
        elif keyword in DECL_KW or keyword in WITNESSES:
            opens = tuple(file_opens + [o for s in scopes for o in s[2]])
            name = ""
            if keyword != "example":
                after = rest
                if keyword == "instance":
                    after = re.sub(r"^\s*\(priority\s*:=[^)]*\)", "", after)
                match = NAME_RE.match(after)
                if match and match.group(1) not in {"where", "extends"}:
                    name = match.group(1)
            if name.startswith("_root_."):
                full = name.removeprefix("_root_.")
            else:
                full = ".".join([*namespaces, name]) if name else ""
            decl = Decl(full, keyword, lean, number, body, namespaces, opens)
            if keyword in WITNESSES:  # `name_witnesses` completes it
                decl.name, decl.kind, decl.witness = f"{name}.{WITNESSES[keyword]}", "theorem", name
            if keyword == "def" and number in markers:
                decl.markers = markers.pop(number)
            lean.decls.append(decl)
            if not references:
                continue
            decl.tokens = name_tokens(body)
            if full:
                lean.tagged += [Decl(name, "attribute", lean, number, "", (), (), tokens={full}) for name in
                                sorted(name_tokens(LEADING_ATTRS_RE.match(body).group()))]
            decl.variables = " ".join(binder for _, _, _, binder in ambient_vars)
            # A used section variable carries its whole declared type, including concrete
            # generated target parameters absent from this theorem's explicit telescope.
            while ambient_vars:
                used = {token.split(".", 1)[0] for token in decl.tokens}
                extra = {t for _, names, types, _ in ambient_vars if names & used for t in types}
                if extra <= decl.tokens:
                    break
                decl.tokens |= extra
            decl.dot_ctors = set(DOT_CTOR_RE.findall(body))
            decl.dot_fields = set(DOT_FIELD_RE.findall(body))
            decl.applied = applied_fields(body)
            for name, head in [*file_vars, *(b for s in scopes for b in s[3]), *binders(body)]:
                decl.binders.setdefault(name, set()).add(head)
            if keyword in {"theorem", "lemma", "example"}:
                decl.statement = statement_of(body)
            elif keyword in {"structure", "class", "inductive"} and (match := DERIVING_RE.search(body)):
                decl.derived = {derived_instance(c, full, namespaces) for c in TOKEN_RE.findall(match.group(1))}
    # A marker that does not sit directly above a `def` would silently drop its premise.
    lean.errors += [f"{lean.rel}:{number - 1}: air2lean-premises marker does not precede a def"
                    for number in markers]
    return lean


# ----------------------------------------------------------------------------- repository

@dataclass
class Repository:
    root: Path
    config: dict
    files: dict[str, LeanFile]
    table: dict[str, list[Decl]]
    errors: list[str]
    ctors: dict[str, list[Decl]] = field(default_factory=dict)  # constructor short name -> inductives
    _visible: dict[str, set[str]] = field(default_factory=dict)
    _gate_scope: dict[str, tuple] = field(default_factory=dict)
    _instances: list | None = None
    _instances_in: dict[str, list] = field(default_factory=dict)
    _runtime_rules: dict[str, tuple] = field(default_factory=dict)

    @cached_property
    def spaces(self) -> set[str]:
        return name_spaces(self.table)

    @cached_property
    def members(self) -> dict[str, list[Decl]]:
        """The declarations by the last component of their name."""
        found: dict[str, list[Decl]] = {}
        for name, decls in self.table.items():
            found.setdefault(name.rsplit(".", 1)[-1], []).extend(d for d in decls if d.name == name)
        return found

    @cached_property
    def simp_lemmas(self) -> dict[str, dict[str, set[frozenset]]]:
        """For each simp set and each runtime file that tags a lemma with it: the files of the runtime
        declarations that a lemma states something about. (A tagged definition unfolds where it is named.)"""
        found: dict[str, dict[str, set[frozenset]]] = {}
        sets = {name for lean in self.files.values() for name in lean.simp_sets}
        for lean in self.files.values():
            for tag in lean.tagged if lean.runtime else ():
                if tag.name in sets:
                    for lemma in {id(d): d for d in tagged_lemmas(self, tag)}.values():
                        stated = {t.rsplit(".", 1)[-1] for t in name_tokens(lemma.statement)}
                        about = {t.file.rel for t in resolve(self, lemma) if t.name.rsplit(".", 1)[-1] in stated}
                        found.setdefault(tag.name, {}).setdefault(lean.rel, set()).add(frozenset(about))
        return found

    def runtime_rules(self, lean: LeanFile) -> tuple[tuple[str, tuple[str, ...]], ...]:
        """Existing closure rules over one parsed runtime module, once per repository."""
        if lean.rel not in self._runtime_rules:
            tokens = {t for d in lean.decls for t in d.tokens | {d.name}}
            via: dict[str, list[str]] = {}
            apply_rules(self.config, via, tokens, "closure")
            self._runtime_rules[lean.rel] = tuple((p, tuple(reasons)) for p, reasons in via.items())
        return self._runtime_rules[lean.rel]

    def instances(self) -> list[tuple[Decl, frozenset]]:
        """Every instance with the last name components of its instance type (cached)."""
        if self._instances is None:
            # An instance type with no recognisable names would match every closure: skip it.
            self._instances = [(d, need) for lean in self.files.values() for d in lean.decls
                               if d.kind == "instance" and (need := instance_type(d))]
        return self._instances

    def instances_in(self, lean: LeanFile) -> list[tuple[Decl, frozenset]]:
        """The instances that `lean` sees (cached per file)."""
        if lean.rel not in self._instances_in:
            scope = self.gate_scope(lean)[1]
            self._instances_in[lean.rel] = [(d, need) for d, need in self.instances() if d.file.rel in scope]
        return self._instances_in[lean.rel]

    def visible(self, lean: LeanFile) -> set[str]:
        """Files reachable through `lean`'s transitive imports (cached per file)."""
        if lean.rel not in self._visible:
            seen, pending = set(), [lean]
            while pending:
                current = pending.pop()
                if current.rel not in seen:
                    seen.add(current.rel)
                    pending.extend(current.resolved_imports)
            self._visible[lean.rel] = seen
        return self._visible[lean.rel]

    def gate_scope(self, lean: LeanFile) -> tuple[dict[str, Registry], set[str]]:
        """The gate-time modules that `lean` sees, also through the files that stand in for one, and
        the files that it and these stand-ins see (cached per file)."""
        if lean.rel in self._gate_scope:
            return self._gate_scope[lean.rel]
        gates: dict[str, Registry] = {}
        scope, pending = set(), [lean]
        while pending:
            seen = self.visible(pending.pop())
            for rel in seen - scope:
                gates |= self.files[rel].gate_imports
            scope |= seen
            pending += [self.files[rel] for registry in gates.values() for rel in registry.like
                        if rel in self.files and rel not in scope]
        self._gate_scope[lean.rel] = gates, scope
        return gates, scope


def lean_files(directory: Path):
    for dirpath, dirnames, filenames in os.walk(directory):
        dirnames[:] = sorted(d for d in dirnames if not d.startswith("."))
        for name in sorted(filenames):
            if name.endswith(".lean"):
                yield Path(dirpath) / name


def resolve_import(module: str, lean: LeanFile, root: Path, extra: list[str] = ()) -> Path | None:
    relative = Path(*module.split(".")).with_suffix(".lean")
    base = lean.path.parent
    while True:
        candidate = base / relative
        if candidate.is_file():
            return candidate
        if base == root or root not in base.parents:
            break
        base = base.parent
    for base in [root, *(root / e for e in extra)]:
        if (base / relative).is_file():
            return base / relative
    return None


@dataclass
class SourceInventory:
    """Names and imports for compilation planning. Only Repository supports premise resolution."""
    root: Path
    config: dict
    files: dict[str, LeanFile]
    errors: list[str]


def source_inventory(root: Path, config: dict) -> SourceInventory:
    return _load_sources(root, config, references=False)


def _load_sources(root: Path, config: dict, *, references: bool) -> SourceInventory:
    errors: list[str] = []
    files: dict[str, LeanFile] = {}
    pending = []
    for top in ["ZigLean", *config["theorem_roots"]]:
        if not (root / top).is_dir():
            errors.append(f"theorem root {top}/ is missing")
            continue
        pending.extend(lean_files(root / top))
    if (root / "ZigLean.lean").is_file():
        pending.append(root / "ZigLean.lean")
    gates: dict[str, Registry] = {}

    def imported(lean: LeanFile) -> list[Path]:
        """What `lean` imports, a gate-time module standing for the model modules that its
        translation imports."""
        found = []
        for module in lean.imports:
            target = resolve_import(module, lean, root, config["import_roots"])
            if target is not None:
                found.append(target)
            elif module in config["generated_imports"]:
                if module not in gates:
                    gates[module] = gate_registry(root, config, module)
                lean.gate_imports[module] = gates[module]
                for model in sorted(gates[module].imports):
                    target = resolve_import(model, lean, root, config["import_roots"])
                    if target is not None:
                        found.append(target)
                    else:
                        errors.append(f"{gates[module].path}: import {model} is unresolved from {lean.rel}")
            elif module.split(".")[0] not in EXTERNAL_IMPORTS:
                errors.append(f"{lean.rel}: import {module} is unresolved and not an allowed generated import")
        return found

    targets: dict[str, list[Path]] = {}
    while pending:
        path = pending.pop()
        rel = path.relative_to(root).as_posix()
        if rel in files:
            continue
        lean = files[rel] = _parse_file(path, root, references=references)
        errors += lean.errors
        errors += [f"{rel}: air2lean-premises marker names {p}, not a generated_markers premise"
                   for d in lean.decls for p in d.markers if p not in config["generated_markers"]]
        # Only a translation's premises reach the theorems over it (`derive`); a marker elsewhere
        # would be read as a caller obligation of code that carries no translation premise.
        if not lean.generated and any(d.markers for d in lean.decls):
            errors.append(f"{rel}: air2lean-premises marker outside a generated module "
                          "(Gen.lean or an air2lean-profile record on the first line)")
        targets[rel] = imported(lean)
        pending += targets[rel]
    for rel, lean in files.items():
        lean.resolved_imports += [files[target.relative_to(root).as_posix()] for target in targets[rel]]
    errors += name_witnesses(files)
    errors += [f"generated_imports names {module}, which no file imports as a gate-time module"
               for module in sorted(set(config["generated_imports"]) - set(gates))]
    errors += [f"generated_imports.{module}: {rel} is no committed Lean file"
               for module, registry in sorted(gates.items()) for rel in registry.like if rel not in files]
    return SourceInventory(root, config, files, errors)


def name_witnesses(files: dict[str, LeanFile]) -> list[str]:
    """Complete each witness `T.nonvacuous`: `T` is the theorem that its command's scope sees, and what
    the witness states is computed from the statement of `T`. A `T` that Lean made for a declaration
    `d` (a field `S.f`, `d.eq_1`) states no more than the text of `d`."""
    table: dict[str, Decl] = {}
    for lean in files.values():
        table |= {d.name: d for d in lean.decls if not d.witness}
    spaces, errors = name_spaces(table), []

    def named(decl: Decl) -> tuple[Decl, str] | None:
        root = decl.witness.startswith("_root_.")
        parts = decl.witness.removeprefix("_root_.").split(".")
        for n in range(len(parts), 0, -1):
            for base in [""] if root else scope_bases(decl, spaces):
                if found := table.get(".".join([*([base] if base else []), *parts[:n]])):
                    return found, ".".join([found.name, *parts[n:]])
        return None

    for decl in [d for lean in files.values() for d in lean.decls if d.witness]:
        if (found := named(decl)) is None:
            errors.append(f"{decl.file.rel}:{decl.line}: a witness command names {decl.witness}, which no file declares")
            continue
        theorem, name = found
        decl.name = f"{name}.{decl.name.rsplit('.', 1)[-1]}"
        decl.statement, decl.variables = theorem.statement or theorem.text, theorem.variables
        decl.binders = {**theorem.binders, **decl.binders}
    return errors


def load_repository(root: Path, config: dict) -> Repository:
    sources = _load_sources(root, config, references=True)
    files, errors = sources.files, sources.errors
    table: dict[str, list[Decl]] = {}
    ctors: dict[str, list[Decl]] = {}
    # `simp [air_sem]` uses the lemmas that a visible file has tagged with this set. Being in the set is no
    # use. What a runtime module tags is the library's own: its module's premises and the import
    # fallback stand for it, as for the lemmas that a tactic applies.
    simp_sets = {name for lean in files.values() for name in lean.simp_sets}
    for lean in files.values():
        for tag in () if lean.runtime else lean.tagged:
            if tag.name in simp_sets:
                table.setdefault(tag.name, []).append(tag)
        for decl in lean.decls:
            for name in decl.tokens & simp_sets:
                if name not in name_tokens(LEADING_ATTRS_RE.sub("", decl.text)):
                    decl.tokens.discard(name)
        for decl in lean.decls:
            if decl.name:
                for name in (decl.name, *sorted(decl.derived)):
                    table.setdefault(name, []).append(decl)
                if decl.kind == "inductive":
                    first, _, rest = decl.text.partition("\n")
                    for line in [first.partition(" where")[2], *rest.split("\n")]:
                        # `| a | b`: every constructor of the line, including `inductive T where | a | b`.
                        for ctor in CTOR_RE.findall(line) if line.lstrip().startswith("|") else ():
                            table.setdefault(f"{decl.name}.{ctor}", []).append(decl)
                            ctors.setdefault(ctor, []).append(decl)
                elif decl.kind in {"structure", "class"}:
                    table.setdefault(f"{decl.name}.mk", []).append(decl)
    errors += [f"{registry.path}: {binding.symbol} is bound to {name}, which no file declares"
               for registry in sorted({r for lean in files.values() for r in lean.gate_imports.values() if r.path},
                                      key=lambda r: r.path)
               for binding in sorted(registry.bindings, key=str) for name in binding.declarations if name not in table]
    return Repository(root, config, files, table, errors, ctors)


def prefixes(parts: tuple[str, ...]) -> list[str]:
    return [".".join(parts[:i]) for i in range(len(parts), -1, -1)]


def name_spaces(names) -> set[str]:
    """The namespaces of `names`."""
    return {name[:dot.start()] for name in names for dot in re.finditer(r"\.", name)}


def scope_bases(d: Decl, spaces: set[str]) -> list[str]:
    """The prefixes a name in `d` resolves under: its namespaces and its opens. An `open` sees what the ones
    before it opened: `open Zig Witness` opens `Zig.Witness`. `spaces`: the namespaces that exist."""
    bases = prefixes(d.namespaces)
    for name in d.opens:
        bases += [full for b in bases if (full := f"{b}.{name}" if b else name) in spaces and full not in bases]
    return bases


def tagged_lemmas(repo: Repository, tag: Decl) -> list[Decl]:
    """The theorems that an attribute command or prefix tags."""
    return [d for name in tag.tokens for base in scope_bases(tag, repo.spaces)
            for d in repo.table.get(f"{base}.{name}" if base else name, ()) if d.kind in {"theorem", "lemma"}]


def resolve(repo: Repository, decl: Decl) -> list[Decl]:
    """Declarations named by `decl`, resolved against its own file's imports and, for a gate-time
    one, against what the files that stand in for it see."""
    if decl.targets is not None:
        return decl.targets
    visible = repo.gate_scope(decl.file)[1]
    bases = scope_bases(decl, repo.spaces)

    def lookup(name: str, scope: Decl | None = None) -> list[Decl]:
        """`name` in `decl`'s scope, or in `scope`'s (its namespaces, opens and imports)."""
        names, vis = (bases, visible) if scope is None else (
            scope_bases(scope, repo.spaces), repo.gate_scope(scope.file)[1])
        return [t for base in names for t in repo.table.get(f"{base}.{name}" if base else name, ())
                if t.file.rel in vis]

    def typed(token: str, depth: int = 0) -> list[Decl]:
        """`x.f` on a bound `x : T ...` is generalized field notation for `T.f x`."""
        local, _, rest = token.partition(".")
        if not rest or local not in decl.binders or depth > 2:
            return []
        owners = [t for head in decl.binders[local] for t in typed(head, depth + 1) or lookup(head)]
        return projected(owners, rest.split("."))

    def projected(owners: list[Decl], parts: list[str]) -> list[Decl]:
        """`f`, then `g`, of `x.f.g` on an `x` whose type is one of `owners`."""
        hits = []
        for number, field_name in enumerate(parts):
            fields = [t for owner in owners for t in repo.table.get(f"{owner.name}.{field_name}", ())
                      if t.file.rel in visible]
            hits += fields
            if number + 1 < len(parts):
                owners = [owner for target in fields if (head := type_head(target, allow_parameters=True))
                          for owner in lookup(head, target)] + \
                    [t for owner in owners for t in field_type(owner, field_name)]
        return hits

    def field_type(owner: Decl, name: str) -> list[Decl]:
        """The type of the field `name` of the structure `owner`: `T` for `f : T ...`, and `T.g` for
        `f : x.g ...` on a parameter `x : T`."""
        text = structure_fields(owner).get(name, "") if owner.kind in {"structure", "class"} else ""
        if not (head := TOKEN_RE.search(text[top_level(text, ":") + 1:])):
            return []
        local, _, rest = head.group().partition(".")
        if rest and local in owner.binders:
            return [t for kind in owner.binders[local] for of in lookup(kind, owner)
                    for t in repo.table.get(f"{of.name}.{rest}", ()) if t.file.rel in visible]
        return lookup(head.group(), owner)

    found: dict[int, Decl] = {}
    untyped: set[str] = set()
    for name in decl.dot_ctors:
        # The expected type is unknown in source: resolve only a constructor name that exactly one
        # visible inductive declares. Ambiguous names (generated exits, phases) are left out.
        owners = {id(t): t for t in repo.ctors.get(name, ()) if t.file.rel in visible}
        if len(owners) == 1 and decl not in owners.values():
            found.update(owners)
    for notation in decl.file.notations:
        if any(token.split(".", 1)[0] == notation.name for token in decl.tokens):
            found[id(notation)] = notation

    for name in decl.dot_fields:
        # The elaborated constant of `·.f`: the `Ptr` operation `f`; nothing if there is none
        # (the receiver type is unknown in source; `compiled` sees the elaborated constant).
        found.update((id(t), t) for t in repo.table.get(f"Zig.Ptr.{name}", ())
                     if t.file.rel in visible and t is not decl)
    for head, *path in decl.applied:
        # `(c x).f`: `T.f`, for the type `T` that the declaration or the bound function `c` returns.
        owners = [owner for hit in typed(head) or lookup(head) if (name := type_head(hit, allow_parameters=True))
                  for owner in lookup(name, hit)]
        if head in decl.binders:
            owners = [t for name in returned_types(f"{decl.variables} {decl.text}", head) for t in lookup(name)]
        found.update((id(t), t) for t in projected(owners, path) if t is not decl)
    for token in decl.tokens:
        found.update((id(t), t) for t in typed(token) if t is not decl)
        # An unresolved dotted name may be a field or projection: retry its owner.
        parts = token.split(".")
        while parts:
            hits = lookup(".".join(parts))
            if hits:
                found.update((id(t), t) for t in hits if t is not decl)
                rest = token.split(".")[len(parts):]
                if rest:
                    # `c.f` on a constant `c : T ...` is generalized field notation for `T.f c`;
                    # `T` is named in the constant's own scope, not the referencing one.
                    for hit in hits:
                        head = type_head(hit)
                        for owner in lookup(head, hit) if head else ():
                            found.update((id(t), t) for t in repo.table.get(f"{owner.name}.{rest[0]}", ())
                                         if t.file.rel in visible and t is not decl)
                break
            parts.pop()
        if not parts and "." in token and token.split(".", 1)[0] not in decl.binders:
            untyped.add(token.split(".")[1])
    for name in decl.dot_ctors:
        # `.f` with an expected type `T` is any `T.f`, not only a constructor: `T` is one that `decl` names.
        hits = [t for owner in list(found.values()) for t in repo.table.get(f"{owner.name}.{name}", ())
                if t.file.rel in visible and t is not decl]
        found.update((id(t), t) for t in hits)
    if untyped:
        # `x.f` on a variable whose type the source leaves out (`fun x => x.f`) may be any `T.f` of the
        # library for a type `T` that `decl`, or a declaration that it names, mentions.
        members = {}  # by the last name of the type
        for t in (t for name in untyped for t in repo.members.get(name, ())
                  if t.file.runtime and t.file.rel in visible and "." in t.name):
            members.setdefault(t.name.split(".")[-2], []).append(t)
        types = {t.name for d in (decl, *found.values()) for token in d.tokens
                 if token.rsplit(".", 1)[-1] in members for t in lookup(token, d)}
        decl.guesses = {t.file.module for ts in members.values() for t in ts if t.name.rsplit(".", 1)[0] in types}
    for name in UPDATE_RE.findall(decl.text):
        # The update copies the other fields, so its term names their projections.
        owners = [owner for head in decl.binders.get(name, ()) for owner in lookup(head)] or \
            [owner for hit in lookup(name) if (head := type_head(hit)) for owner in lookup(head, hit)]
        decl.tokens |= {f"{owner.name}.{field_name}" for owner in owners if owner.kind in {"structure", "class"}
                        for group in FIELD_RE.findall(owner.text) for field_name in group.split()}
    decl.targets = sorted(found.values(), key=lambda d: (d.file.rel, d.line))
    return decl.targets


# Translator flags that are admission opt-ins, by the name the header records (`admission`).
ADMISSION_FLAGS = {"--allow-unqualified-build-mode": "unqualified-build-mode", "--assume-no-libc": "no-libc",
                   "--assume-asm-cpu-features": "asm-cpu-features",
                   "--assume-weak-exports": "weak-exports",
                   "--assume-platform-libm": "platform-libm"}


def example_admissions(lean: LeanFile) -> list[str]:
    """A committed example translation (`Proofs/<Ex>/Gen.lean`) is a canonical body without a
    header. Its admissions follow the Linux translation options, including OS overrides."""
    parts = lean.rel.split("/")
    if len(parts) != 3 or parts[0] != "Proofs" or parts[2] != "Gen.lean":
        return []
    tokens = example_args(lean.path.parents[2], parts[1].lower())
    return [ADMISSION_FLAGS[t] for t in tokens if t in ADMISSION_FLAGS]


def admission_premises(config: dict, lean: LeanFile, admissions: list[str]) -> list[str]:
    mapped = config.get("admissions", {})
    for admission in admissions:
        if admission not in mapped:
            raise ValueError(f"{lean.rel}: admission {admission!r} has no premise mapping")
    return [p for a in admissions for p in mapped[a]]


def profile_premises(config: dict, lean: LeanFile) -> tuple[list[str], str]:
    if not lean.header:
        admissions = example_admissions(lean)
        why = "no profile header" + (f", translate.args admission {','.join(admissions)}" if admissions else "")
        return [config["profiles"]["absent"], *admission_premises(config, lean, admissions)], why
    record = json.loads(lean.header[len(PROFILE_MARKER):])
    name = record.get("profile", {}).get("name")
    if name not in config["profiles"]:
        raise ValueError(f"{lean.rel}: profile {name!r} has no premise mapping")
    semantics = record.get("float_semantics", "ieee")
    if semantics not in config["float_semantics"]:
        raise ValueError(f"{lean.rel}: float semantics {semantics!r} has no premise mapping")
    # An admission opt-in (`"admission": "unqualified-build-mode,no-libc"`) widens the claim scope:
    # each one maps to its premises (`admissions`), and an unmapped one fails closed.
    admissions = [a for a in record.get("admission", "").split(",") if a]
    premises = [config["profiles"][name], *config["float_semantics"][semantics],
                *admission_premises(config, lean, admissions)]
    why = f"profile {name}, float {semantics}" + (f", admission {','.join(admissions)}" if admissions else "")
    # ASM-09 is about named CPU features (`--assume-asm-cpu-features <f,...>`).
    if "asm_cpu_features" in record:
        why += f" (CPU features {','.join(record['asm_cpu_features'])})"
    # MTH-08 is about one platform's libm (`--assume-platform-libm`).
    if "platform_libm" in record:
        why += f" (libm {record['platform_libm']})"
    return premises, why


def close(config: dict, via: dict[str, list[str]], targets=(), modules=(), source=()) -> dict[str, list[str]]:
    """`via` closed under `implies`, each premise stated per architecture by the half that is relied
    on. `targets`: the recorded targets of the generated modules that the closure reaches; `modules`:
    the runtime modules that it reaches; `source`: for a declaration that Lean made, the premises of the
    source declaration that it was made for (`helper_source_bounds`)."""
    pending = list(via)
    while pending:
        premise = pending.pop()
        for implied in config["implies"].get(premise, ()):
            if implied not in via:
                via[implied] = []
                pending.append(implied)
            via[implied].append(f"implied by {premise}")
    # A premise stated per architecture. A closure that reaches a model names its half, and what the
    # architectures share (`ZigLean.Isa.Core`, a generated name) adds nothing to it. One that
    # reaches no model (a block without an instruction) relies on the half of its translations'
    # targets; a module without a target is of the half whose record admits it (`unrecorded`). What
    # the architectures share, over the syntax of one (its registers: `Core.State X86.Reg`), is about
    # that one (`syntax`). What Lean makes for a declaration can reach less than the declaration does
    # (the matcher of a `match` on a shared type): it is of the declaration's architecture.
    halves = {config[key]["premise"]: config[key] for key in config["target_qualified"]
              if config[key]["premise"] != base_id(config[key]["premise"])}
    for base in {base_id(p) for p in halves} & set(via):
        if not any(p != base and base_id(p) == base for p in via):
            for half, record in halves.items():
                if base_id(half) == base and any(
                        record.get("unrecorded") if t is None else f"{base}/{t.name.split('-')[0]}" == half
                        for t in targets):
                    via[half] = list(via[base])
                elif base_id(half) == base and (about := set(record.get("syntax", ())) & set(modules)):
                    via[half] = [f"{reason}, over {min(about)}" for reason in via[base]]
        if not any(p != base and base_id(p) == base for p in via):
            for half in halves.keys() & set(source):
                if base_id(half) == base:
                    via[half] = [f"{reason}, in a helper of a declaration with {half}" for reason in via[base]]
        if any(p != base and base_id(p) == base for p in via):
            del via[base]
    return via


def apply_markers(via: dict, name: str, markers: dict) -> None:
    """A reached generated definition's caller obligations (W1): its marker's premises."""
    for premise, params in markers.items():
        via.setdefault(premise, []).append(f"marker on {name} (parameters {', '.join(map(str, params))})")


# For the patterns of some rules: which of them (by index) each token matches. The closures of the theorems
# share nearly all their tokens, so each is matched once.
_RULE_HITS: dict[tuple[re.Pattern, ...], dict[str, tuple[int, ...]]] = {}


def apply_rules(config: dict, via: dict, tokens, scope: str) -> None:
    rules = [rule for rule in config["rules"] if rule["scope"] == scope]
    patterns = tuple(rule["regex"] for rule in rules)
    known = _RULE_HITS.setdefault(patterns, {})
    first: dict[int, str] = {}  # by rule, the least token that it matches
    for token in tokens:
        if (hits := known.get(token)) is None:
            hits = known[token] = tuple(i for i, pattern in enumerate(patterns) if pattern.search(token))
        for i in hits:
            if i not in first or token < first[i]:
                first[i] = token
    for i in sorted(first):
        via.setdefault(rules[i]["premise"], []).append(f"{scope} token {first[i]}")


def binding_premises(repo: Repository, rel: str, tokens) -> list[tuple[str, str]]:
    """(premise, binding) for each model binding of generated module `rel` whose own premise
    (`extern.premise`, EXT-03) the closure reaches: a token naming the binding's declarations
    (`air2lean_model_<i>`, `_contract`, `_evidence`) or its implementation. The audit derives the
    same premise from the binding's evidence axiom or implementation opaque (scripts/assumptions.py
    `generated_premises`); here a use of any of its declarations counts."""
    module = generated_module(repo.root, rel)
    names = {t.rsplit(".", 1)[-1] for t in tokens}
    found = []
    for index, binding in enumerate(getattr(module, "bindings", ())):
        extern = binding.get("extern")
        premise = extern.get("premise") if isinstance(extern, dict) else None
        stems = {f"air2lean_model_{index}", binding.get("implementation")}
        if isinstance(premise, str) and ID_RE.fullmatch(premise) and any(
                n in stems or (n.startswith(f"air2lean_model_{index}_")) for n in names):
            found.append((premise, f"air2lean_model_{index}"))
    return found


def derive(repo: Repository, theorem: Decl, binding: dict | None = None) -> dict[str, list[str]]:
    """The premises of `theorem`, each with its reasons. `binding`, when given, receives what the
    target binding needs (`target_binding_problems`): `targets`, the target of every generated
    module the closure reaches (`recorded_target`; None for a module that records none), and
    `premises`, the premises the closure itself gives (closed under `implies`). The source
    fallbacks are left out of `premises`: they add what a whole runtime module and its imports
    could bring in through constants the source does not show, an upper bound that says nothing
    about what this theorem's translation does. `compiled` binds every kernel-derived premise."""
    config = repo.config
    via: dict[str, list[str]] = {p: ["universal"] for p in config["universal"]}
    seen, pending, tokens = set(), [], set()
    runtime: set[str] = set()
    guesses: set[str] = set()  # runtime modules that it may use, for the source fallback only
    generated: set[str] = set()
    generated_tokens: set[str] = set()
    classes: set[str] = set()  # of the instance arguments of the runtime declarations that it names
    visible = repo.visible(theorem.file)
    gates, scope = repo.gate_scope(theorem.file)
    instances = repo.instances_in(theorem.file)

    def visit(target: Decl) -> None:
        if id(target) in seen and not target.markers and target.kind != "axiom":
            return  # nothing new; a marker and an axiom give a reason at each visit
        if target.name:
            tokens.add(target.name)  # as in the kernel graph, rules also see resolved names
        apply_markers(via, target.name, target.markers)
        if target.file.runtime:
            runtime.add(target.file.module)
            classes.update(target.class_arguments)
            seen.add(id(target))
            return
        if target.kind == "axiom":
            for premise in config["source_axiom"]:
                via.setdefault(premise, []).append(f"axiom {target.name}")
        if target.file.generated:
            generated.add(target.file.rel)
        if id(target) not in seen:
            seen.add(id(target))
            pending.append(target)

    def for_reached_types(instance: Decl) -> bool:
        """The types of the project in the type of `instance` are ones that the closure reaches, not
        only namesakes (the `Flags` of another target's translation)."""
        named: dict[str, list[Decl]] = {}
        stated = {t.rsplit(".", 1)[-1] for t in name_tokens(statement_of(instance.text))}
        for target in resolve(repo, instance):
            if (last := target.name.rsplit(".", 1)[-1]) in stated and not target.file.runtime:
                named.setdefault(last, []).append(target)
        return all(any(id(t) in seen for t in targets) for targets in named.values())

    # The starting declaration has runtime/generated/profile/marker facts of its own too.
    visit(theorem)
    # What the source does not show of a gate-time translation: the model declarations that it names,
    # the premises of its bindings, and its body, for which committed files stand in. Any theorem that
    # sees the module may rest on them.
    for module, registry in sorted(gates.items()):
        for bound in sorted(registry.bindings, key=str):
            for premise in [*([bound.premise] if bound.premise else []),
                            *(config["source_axiom"] if bound.assumed else [])]:
                via.setdefault(premise, []).append(f"gate-time import {module} ({registry.path} binds {bound.symbol}"
                                                   f"{', assumed' if bound.assumed else ''})")
            for name in bound.declarations:
                for target in repo.table.get(name, ()):
                    if target.file.rel in scope:
                        visit(target)
        for rel in registry.like:
            for target in repo.files[rel].decls if rel in repo.files else ():
                visit(target)
    while True:
        while pending:
            current = pending.pop()
            targets = resolve(repo, current)  # (also completes `current.tokens`)
            tokens |= current.tokens
            guesses |= current.guesses
            if current.file.generated:
                generated_tokens |= current.tokens
            for target in targets:
                visit(target)
        # Instance arguments are implicit in source: assume every visible instance whose type
        # names only things the closure names is used.
        names = {t.rsplit(".", 1)[-1] for t in tokens}
        found = [d for d, need in instances if id(d) not in seen
                 and (need <= names or need <= names | classes and for_reached_types(d))]
        if not found:
            break
        for instance in found:
            visit(instance)
    # A tactic applies lemmas of runtime modules that the source does not name (`tactic_modules`).
    for token in sorted(tokens):
        runtime.update(config.get("tactic_modules", {}).get(token.rsplit(".", 1)[-1], ()))
    fallback_via: dict[str, list[str]] = {}
    import_via: dict[str, list[str]] = {}
    # A simp set that the source names (`simp only [fsym_norm]`) may use a lemma that a visible runtime
    # module tagged with it, if the lemma is about what the reached modules declare.
    reached = {rel for module in runtime if (lean := repo.files.get(module.replace(".", "/") + ".lean"))
               for rel in repo.visible(lean)} if tokens & repo.simp_lemmas.keys() else set()
    for token in sorted(tokens & repo.simp_lemmas.keys()):
        for rel in sorted(repo.simp_lemmas[token].keys() & scope):
            if any(about <= reached for about in repo.simp_lemmas[token][rel]):
                for premise in config["runtime_modules"].get(repo.files[rel].module, ()):
                    import_via.setdefault(premise, []).append(
                        f"runtime module {repo.files[rel].module} (simp set {token})")
    for module in sorted(runtime | guesses):
        lean = repo.files.get(module.replace(".", "/") + ".lean")
        imported = {repo.files[r].module for r in repo.visible(lean) if repo.files[r].runtime} if lean else {module}
        for dependency in sorted(imported):
            source = repo.files.get(dependency.replace(".", "/") + ".lean")
            if source:
                # Elaborated recursors, instances and unfolding can name source-invisible
                # constants. The source fallback conservatively includes the whole module.
                for premise, reasons in repo.runtime_rules(source):
                    if premise not in fallback_via:
                        fallback_via[premise] = [f"{reason} (source runtime fallback {dependency})"
                                                 for reason in reasons]
            for premise in config["runtime_modules"].get(dependency, ()):
                if dependency == module and module in runtime:
                    via.setdefault(premise, []).append(f"runtime module {dependency}")
                else:
                    import_via.setdefault(premise, []).append(
                        f"runtime module {dependency} (source import fallback for {module})")
    apply_rules(config, via, tokens, "closure")
    apply_rules(config, via, name_tokens(theorem.statement), "statement")
    apply_rules(config, via, generated_tokens, "generated")
    stand_ins = generated - visible  # translations that only stand in for one that the gate makes
    generated -= stand_ins
    for rel in sorted(generated):
        profile, reason = profile_premises(config, repo.files[rel])
        for premise in [*config["generated_premises"], *profile]:
            via.setdefault(premise, []).append(f"generated {rel} ({reason})")
        for premise, model in binding_premises(repo, rel, tokens):
            via.setdefault(premise, []).append(f"generated {rel} (extern model binding {model})")
    if gates:
        for premise in [*config["generated_premises"], config["profiles"]["gate-time"]]:
            via.setdefault(premise, []).append("gate-time generated import")
        for like in sorted(stand_ins):  # its admissions and float semantics, not its target
            for premise in profile_premises(config, repo.files[like])[0][1:]:
                via.setdefault(premise, []).append(f"gate-time import like {like}")
    # An admission-only premise is an assumption that the translator admits per profile: a theorem
    # may assume it only over translations that all record the opt-in.
    for premise, admission in config.get("admission_only", {}).items():
        if premise in via and (gates or not generated or not all(
                premise in profile_premises(config, repo.files[rel])[0] for rel in generated)):
            raise ValueError(f"{theorem.file.rel}: {theorem.name} assumes {premise} without a translation "
                             f"that records the admission {admission}")
    targets = {recorded_target(repo.files[rel].header) for rel in generated} | ({None} if gates else set())
    if binding is not None:
        binding["targets"] = targets
        binding["premises"] = set(close(config, {p: [] for p in via}, targets, runtime))
    for extra in (import_via, fallback_via):
        for premise, reasons in extra.items():
            via.setdefault(premise, []).extend(reasons)
    return close(config, via, targets, runtime)


def premise_key(pid: str) -> tuple:
    order = ["PRF", "ALC", "IOM", "THR", "ORD", "TMR", "MTH", "ASM", "SEM", "STK", "EXT", "TRU"]
    prefix = pid.split("-")[0]
    return (order.index(prefix) if prefix in order else len(order), pid)


def is_excluded(config: dict, rel: str) -> bool:
    return any(rel.startswith(prefix) for prefix in config["excluded"])


THEOREM_KINDS = {"theorem", "lemma", "example"}


def rejected_files(root: Path) -> dict[str, str | dict]:
    """The negative controls (`REJECTED`): Lean files that Lean must reject, so they state no theorem. A
    standalone file has its reason, which scripts/lean-deps.py `--elaborate` checks; a file of a fixture
    has `reason` and `fails`, the error of each of its theorems, which `theorem_universe.py audit` checks."""
    path = root / REJECTED
    return json.loads(path.read_text())["reject"] if path.is_file() else {}


def rejected_errors(repo: Repository | SourceInventory) -> list[str]:
    """A negative control of a fixture is a source of the universe, and every theorem of it has its error."""
    errors = []
    for rel, entry in sorted(rejected_files(repo.root).items()):
        if isinstance(entry, str):
            continue
        where = f"{REJECTED}: {rel}"
        fails = entry.get("fails") if isinstance(entry, dict) and set(entry) == {"reason", "fails"} else None
        if (not isinstance(fails, dict) or not isinstance(entry["reason"], str) or not entry["reason"].strip()
                or not all(isinstance(texts, list) and texts and all(isinstance(t, str) and t.strip() for t in texts)
                           for texts in fails.values())):
            errors.append(f"{where} needs a reason and, in fails, the error texts of each theorem")
        elif rel not in repo.files or is_excluded(repo.config, rel) \
                or not rel.startswith(tuple(f"{r}/" for r in repo.config["theorem_roots"])):
            errors.append(f"{where} is no source of the theorem universe")
        elif (stated := {d.name or "example" for d in repo.files[rel].decls if d.kind in THEOREM_KINDS}) != set(fails):
            errors.append(f"{where} gives the errors of {', '.join(sorted(fails))}, but the file states "
                          f"{', '.join(sorted(stated)) or 'no theorem'}")
    return errors


def theorem_files(repo: Repository | SourceInventory) -> list[LeanFile]:
    """The indexed theorem files. scripts/theorem_universe.py compiles and audits exactly these. A negative
    control is not one of them: Lean rejects its theorems."""
    roots, rejected = tuple(f"{r}/" for r in repo.config["theorem_roots"]), rejected_files(repo.root)
    return [repo.files[rel] for rel in sorted(repo.files)
            if rel.startswith(roots) and not is_excluded(repo.config, rel) and rel not in rejected
            and any(d.kind in THEOREM_KINDS for d in repo.files[rel].decls)]


def build_index(repo: Repository, files: list[LeanFile] | None = None) -> tuple[list[dict], list[str]]:
    """The premises of every theorem of `files` (default: all the indexed ones)."""
    errors: list[str] = []
    entries = []
    for lean in theorem_files(repo) if files is None else files:
        rel = lean.rel
        theorems = [d for d in lean.decls if d.kind in THEOREM_KINDS]
        names = set()
        for theorem in theorems:
            if theorem.kind == "example":
                theorem.name = f"example@L{theorem.line}"
            if not theorem.name:
                errors.append(f"{rel}:{theorem.line}: theorem without a parsable name")
                continue
            if theorem.name in names:
                errors.append(f"{rel}:{theorem.line}: duplicate theorem {theorem.name}")
            names.add(theorem.name)
            binding: dict = {}
            try:
                via = derive(repo, theorem, binding)
            except ValueError as error:
                errors.append(str(error))
                continue
            if not via:
                errors.append(f"{rel}:{theorem.line}: theorem {theorem.name} lacks a premise mapping")
            entries.append({"file": rel, "theorem": theorem.name, "line": theorem.line,
                            "premises": sorted(via, key=premise_key), "via": via, "binding": binding})
    return entries, errors


def render_index(entries: list[dict], premises: dict) -> str:
    lines = ["<!-- Generated by `python3 scripts/premises.py write`; do not edit. -->",
             "# Theorem premise index", "",
             "Each row lists the premise IDs that a theorem uses. Their meanings are in",
             "[premises.md](premises.md). `scripts/premises.py explain <theorem>` shows why each",
             "premise was derived. This index covers the committed generated modules.", "",
             f"{len(entries)} theorems in {len({e['file'] for e in entries})} files.", "",
             "| Premise | Theorems | Title |", "|---|---|---|"]
    # A premise stated per architecture has a row for each architecture that a theorem relies on.
    scoped = {p for e in entries for p in e["premises"]} - set(premises)
    split = {base_id(p) for p in scoped}
    for pid in sorted((set(premises) - split) | {p for p in scoped if base_id(p) in premises}, key=premise_key):
        count = sum(pid in e["premises"] for e in entries)
        lines.append(f"| [{pid}](premises.md#{base_id(pid).lower()}) | {count} | {premises[base_id(pid)]['title']} |")
    current = None
    for entry in entries:
        if entry["file"] != current:
            current = entry["file"]
            union = sorted({p for e in entries if e["file"] == current for p in e["premises"]}, key=premise_key)
            lines += ["", f"## `{current}`", "", f"File premises: {', '.join(union)}", "",
                      "| Theorem | Premises |", "|---|---|"]
        lines.append(f"| `{entry['theorem']}` | {', '.join(entry['premises'])} |")
    return "\n".join(lines) + "\n"


# A schedule premise that assumes nothing about the schedule: always true (the unconditional result)
# or always false (vacuous, `Total.under_false`; the claim layer rejects such a return).
CONSTANT_FAIR = {"True", "False", "fun _ => True", "fun _ => False"}
# The names a bracketed binder group binds, whatever its type (`(Fair : (Nat → Nat) → Prop)`).
BOUND_RE = re.compile(r"[(\[{⦃]\s*((?:" + IDENT + r"\s+)*" + IDENT + r")\s*:(?!=)")


def fair_argument(text: str) -> str | None:
    """The first explicit argument at the start of `text`: an identifier or a parenthesized term
    (without its parentheses, spaces normalized); None when there is none or it is named
    (`(Fair := …)`) or explicit-mode (`@…`)."""
    text = text.lstrip()
    if text.startswith("("):
        group = leading_group(text)
        inner = " ".join(group[0].split()) if group else ""
        return None if group is None or top_level(inner, ":=") >= 0 else inner
    match = TOKEN_RE.match(text)
    return match.group(0) if match else None


RUN_RE = re.compile(r"(?<![\w'.)])(?:[\w']+\.)*(?:run(?:Trace)?|Sched\.(go|mainEnds))(?![\w'.])")
# The names of a binder, at the end of the text before its `:` or `,`: `∀ o`, `(x o`.
BOUND_NAMES_RE = re.compile(r"[(\[{⦃∀∃]\s*((?:" + IDENT + r"\s+)*" + IDENT + r")\s*$")
THEOREM_NAME_RE = re.compile(r"\b(?:theorem|lemma)\s+[^\s:(\[{⦃]+")
EXISTS_RE = re.compile(r"∃([^,]*),")
LAMBDA_RE = re.compile(r"(?:\bfun\b|λ)(.*?)(?:=>|↦)", re.DOTALL)
TERM_KW = {"fun", "λ", "if", "then", "else", "let", "in", "match", "with"}


def run_arguments(text: str) -> tuple[list[str], str]:
    """The first four explicit arguments at the start of `text` (`run env dispatch fuel o …`; fewer when
    one is of another form) and the text after them."""
    args, rest = [], text.lstrip()
    while len(args) < 4:
        group, match = leading_group(rest), re.match(r"\d+|" + TOKEN_RE.pattern, rest)
        if group:
            arg, rest = group
        elif rest.startswith("⟨") and "⟩" in rest:
            arg, rest = rest[:rest.index("⟩") + 1], rest[rest.index("⟩") + 1:]
        elif match and match.group(0) not in TERM_KW:
            arg, rest = match.group(0), rest[match.end():]
        else:
            break
        args.append(arg.strip())
        rest = rest.lstrip()
    return args, rest


def statement_parts(text: str) -> tuple[list[str], set[str]]:
    """What lies between the connectives of a statement, without the names its binders bind, and
    these names."""
    pieces = re.split(r"(→|,|:|∧|∨|↔)", text) + [""]
    parts, bound = [], set()
    for part, separator in zip(pieces[::2], pieces[1::2]):
        names = BOUND_NAMES_RE.search(part) if separator in (",", ":") else None
        if names:
            bound |= set(names.group(1).split())
            part = part[:names.start()]
        parts.append(" ".join(part.split()))
    return parts, bound


def free_names(term: str, bound: set[str]) -> set[str]:
    """The names of `term`, dotted ones whole, without keywords and what its own lambdas bind. A name of
    `bound` stays, also as the head of a dotted one."""
    own = {n for names in LAMBDA_RE.findall(term) for n in re.findall(IDENT, re.sub(r":[^)]*", "", names))}
    names = {t.split(".")[0] if t.split(".")[0] in bound else t for t in TOKEN_RE.findall(term)}
    return {n for n in names if n in bound or n.split(".")[0] not in own | TERM_KW}


def schedule_conditions(statement: str, variables: str = "", constant=lambda name: False) -> list[str]:
    """The conditions that `statement` (binders, `:`, type) puts on the schedule, the oracle `o`, of a run
    `run env dispatch fuel o …` for large fuels. `variables` is the text of the `variable` commands in
    scope: their binders count as the statement's own.

    The fuel is large when the statement says more about it than `∀ fuel`: it is no name, `∃` binds
    it, nothing binds it, or a part of the statement outside of the runs names it (`bound ≤ fuel`).
    A run for an unconstrained `∀ fuel` claims no end, and neither does a run in a binder before the `:`,
    which is a hypothesis (and a condition on its own oracle).

    A condition is a part between the statement's connectives that names a variable of the oracle, a
    binder excepted. A name in the oracle that nothing binds is reported itself unless `constant(name)`:
    a declared constant is one schedule. Not seen: a statement inside a definition, a run without four
    explicit arguments, and the scheduler's own step functions `Sched.go` and `Sched.mainEnds` from a state
    inside a run."""
    colon = len(variables) + 1 + max(top_level(statement, ":"), 0)
    text = f"{variables},{statement}"
    runs, at = [], 0  # (start, end, fuel, oracle); a step of the scheduler has neither
    for head in RUN_RE.finditer(text):
        args, rest = run_arguments(text[head.end():])
        if len(args) == 4 and head.start() >= at:
            at = len(text) - len(rest)
            runs.append((head.start(), at, *(("", "") if head.group(1) else args[2:])))
    claims = [run for run in runs if run[0] >= colon]

    def parts_without(runs) -> tuple[list[str], set[str]]:
        kept, at = "", 0
        for start, end, *_ in runs:
            kept, at = kept + text[at:start] + " ", end
        return statement_parts(kept + text[at:])

    def naming(name: str, parts: list[str]) -> list[str]:
        word = re.compile(r"(?<![\w'.])" + re.escape(name) + r"(?![\w'])")
        return [p for p in parts if word.search(p)]

    (outside, _), (parts, bound) = parts_without(runs), parts_without(claims)
    exists = {n for names in EXISTS_RE.findall(text) for n in re.findall(IDENT, names)}

    def large(fuel: str) -> bool:
        return fuel != "" and (not re.fullmatch(IDENT, fuel) or fuel in exists or fuel not in bound
                or bool(naming(fuel, outside)))

    names = {n for *_, fuel, oracle in claims if large(fuel) for n in free_names(oracle, bound)}
    return [part for name in sorted(names)
            for part in (naming(name, parts) if name in bound else [] if constant(name) else [name])]


def is_constant(repo: Repository, decl: Decl, name: str) -> bool:
    """`name` in the statement of `decl` is a declaration that its file sees, and no variable."""
    return name.split(".")[0] not in decl.binders and any(
        t.file.rel in repo.visible(decl.file) for base in scope_bases(decl, repo.spaces)
        for t in repo.table.get(f"{base}.{name}" if base else name, ()))


def fairness_errors(config: dict, repo: Repository) -> list[str]:
    """C13, fail closed: a theorem that states a return under a schedule premise names a fairness
    premise there (a token whose rule gives one of `fairness.premises`: SCH-01's `WeakFair`, or
    THR-09's `Cooperative` until it is retired). A premise elsewhere in the closure does not count,
    nor does a definition that wraps one. The two forms of such a statement:
    - `fairness.head` (`EventuallyReturnsUnder Fair …`): in that `Fair` argument itself, unless `Fair`
      is a variable the statement binds and constrains nowhere else (it holds for every premise) or a
      constant predicate (CONSTANT_FAIR);
    - a run for large fuels: in each condition on its oracle (`schedule_conditions`)."""
    record = config["fairness"]
    head = re.compile(r"(?<![\w'.])(?:[\w']+\.)*" + re.escape(record["head"]) + r"(?![\w'.])")
    rules = [r["regex"] for r in config["rules"] if r["premise"] in record["premises"]]
    errors = []
    for lean in theorem_files(repo):
        for decl in lean.decls:
            statement = decl.statement
            if decl.kind not in THEOREM_KINDS:
                continue
            errors += [f"{lean.rel}:{decl.line}: {decl.name} states that a run ends under `{part}` "
                       f"without a fairness premise ({' or '.join(record['premises'])})"
                       for part in schedule_conditions(THEOREM_NAME_RE.sub("", statement, count=1),
                                                       decl.variables, lambda n: is_constant(repo, decl, n))
                       if not any(r.search(t) for r in rules for t in name_tokens(part))]
            if record["head"] not in statement:
                continue
            bound = {name for group in BOUND_RE.findall(statement) for name in group.split()}
            uses = [fair_argument(statement[m.end():]) for m in head.finditer(statement)]

            def fair_ok(fair: str | None) -> bool:
                if fair is None:
                    return False
                if fair in CONSTANT_FAIR or any(r.search(t) for r in rules for t in name_tokens(fair)):
                    return True
                # A bound `Fair` counts only at its binder and as the head's arguments.
                occurrences = re.findall(r"(?<![\w'.])" + re.escape(fair) + r"(?![\w'])", statement)
                return fair in bound and len(occurrences) == 1 + uses.count(fair)

            bad = next((fair for fair in uses if not fair_ok(fair)), "")
            if bad != "":
                errors.append(f"{lean.rel}:{decl.line}: {decl.name} states {record['head']} "
                              f"under {bad or 'an unparsed premise'} without a fairness premise "
                              f"({' or '.join(record['premises'])})")
    return errors


def gate_reach_errors(repo: Repository) -> list[str]:
    """What an entry of `generated_imports` declares beyond its source is compared with the translation
    by the gate of an indexed theorem file, so it needs one that sees the module."""
    seen = {module for lean in theorem_files(repo) for module in repo.gate_scope(lean)[0]}
    return [f"generated_imports.{module} declares {', '.join(sorted(entry.keys() - {'source'}))}, but no indexed "
            "theorem sees the module, so no gate compares it"
            for module, entry in sorted(repo.config["generated_imports"].items())
            if isinstance(entry, dict) and module not in seen]


def runtime_errors(repo: Repository) -> list[str]:
    errors = []
    mapping = repo.config["runtime_modules"]
    runtime = {lean.module: lean for lean in repo.files.values() if lean.runtime}
    for module, lean in sorted(runtime.items()):
        if lean.decls and module not in mapping:
            errors.append(f"runtime module {module} has declarations but no premise mapping")
        # A runtime module stands for its premise mapping alone (`derive` does not look inside
        # it), so what it imports must be runtime too: a translation or a proof module below it
        # would bring premises that no theorem over it lists.
        errors += [f"runtime module {module} imports {d.module}, which is not a runtime module"
                   for d in lean.resolved_imports if not d.runtime]
        if lean.gate_imports:
            errors.append(f"runtime module {module} imports a gate-time generated module")
        if lean.generated:
            errors.append(f"runtime module {module} is a generated module")
    for module in sorted(mapping):
        if module not in runtime:
            errors.append(f"runtime_modules names missing module {module}")
    for tactic, modules in sorted(repo.config.get("tactic_modules", {}).items()):
        errors += [f"tactic_modules.{tactic} names {m}, which is not a mapped runtime module"
                   for m in modules if m not in mapping]
    errors += [f"runtime module {module} declares the tactic {tactic}, which tactic_modules does not list"
               for module, lean in sorted(runtime.items())
               for tactic in sorted(lean.tactics - repo.config.get("tactic_modules", {}).keys())]
    return errors


# A clause of a register file may name a premise ID the catalogue does not define only when it
# says so: an ID still to be allocated, or one that was removed.
REGISTER_DIR = "assurance/register"
UNDEFINED_MARK_RE = re.compile(r"proposed|to be assigned|deleted|not in the (?:premise )?catalogue",
                               re.IGNORECASE)


def register_errors(root: Path, premises: dict) -> list[str]:
    """Register clauses that cite a premise ID (a catalogue prefix) the catalogue does not define."""
    prefixes = {pid[:3] for pid in premises}
    errors = []
    for path in sorted((root / REGISTER_DIR).glob("*.md")):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            for clause in re.split(r";|\.\s", line):
                undefined = {pid for pid in ID_RE.findall(clause)
                             if pid[:3] in prefixes and pid not in premises}
                if undefined and not UNDEFINED_MARK_RE.search(clause):
                    errors += [f"{REGISTER_DIR}/{path.name}:{number}: cites undefined premise {pid} "
                               "(say proposed, to be assigned, deleted or not in the catalogue)"
                               for pid in sorted(undefined)]
    return errors


# ----------------------------------------------------------------------------- lists in documents

# A document says what a theorem rests on in tables between marker comments:
#   <!-- premises: T … -->    the premise IDs of each theorem T, in the rows' first cells;
#   <!-- hypotheses: D … -->  what the declarations D ask for together (`hypotheses`), in the code
#                             spans of the rows' first cells;
#   <!-- places -->           no list to compare.
# In the last two, the code spans of a row's last cell name declarations or files of this tree. The
# check fails on an item that a table lacks, on one the source does not have, and on a name that is
# gone.
LIST_RE = re.compile(r"^<!-- (premises|hypotheses|places)(?:: ([^\n]+?))? -->\n(.*?)^<!-- /\1 -->$", re.M | re.S)
LIST_MARK_RE = re.compile(r"^\s*<!-- /?(?:premises|hypotheses|places)\b", re.M)
CODE_RE = re.compile(r"`([^`]+)`")
FIELD_RE = re.compile(r"^  (" + IDENT + r"(?: +" + IDENT + r")*)(?= *[:(\[{⦃])", re.M)


def telescope(text: str) -> tuple[list[str], str]:
    """Every binder group and every premise of `(x : A) … : ∀ (y : B), P → … → C`, in order, and
    the conclusion `C`."""
    items = []

    def groups(rest: str) -> str:
        while found := leading_group(rest):
            items.append(found[0])
            rest = found[1]
        return rest

    rest = groups(" ".join(text.split()))
    if not rest.startswith(":"):
        raise ValueError(f"no type after the binders: {rest[:60]!r}")
    rest = rest[1:].lstrip()
    while True:
        if rest.startswith("∀"):
            rest = groups(rest[1:].lstrip())
            comma = top_level(rest, ",")
            if comma < 0:
                raise ValueError(f"no `,` after the binders of a `∀`: {rest[:60]!r}")
            if comma:
                items.append(rest[:comma])
            rest = rest[comma + 1:].lstrip()
            continue
        arrow = top_level(rest, "→")
        if arrow < 0:
            return [item.strip() for item in items], rest
        premise = rest[:arrow].strip()
        found = leading_group(premise)
        items.append(found[0] if found and not found[1] else premise)
        rest = rest[arrow + 1:].lstrip()


def structure_fields(decl: Decl) -> dict[str, str]:
    """Field name -> its text after the name."""
    body = decl.text[max(top_level(decl.text, " where"), 0):]
    found = list(FIELD_RE.finditer(body))
    ends = [m.start() for m in found[1:]] + [len(body)]
    return {name: statement_of(body[m.end():end]) for m, end in zip(found, ends) for name in m.group(1).split()}


def hypotheses(repo: Repository, name: str) -> list[str]:
    """What a declaration asks for: the binders and premises of a theorem or of a structure's
    rule `S.field`, or the field names of a structure `S`."""
    decls = repo.table.get(name, [])
    if len(decls) == 1 and decls[0].kind == "structure":
        return list(structure_fields(decls[0]))
    if len(decls) == 1 and decls[0].kind in {"theorem", "lemma"}:
        decl = decls[0]
        text = NAME_RE.sub("", COMMAND_RE.sub("", decl.statement.lstrip(), count=1), count=1)
    else:
        parent, _, rule = name.rpartition(".")
        owners = [d for d in repo.table.get(parent, []) if d.kind == "structure"]
        if decls or len(owners) != 1 or rule not in (fields := structure_fields(owners[0])):
            raise ValueError("names no theorem, structure or field of a structure")
        decl, text = owners[0], fields[rule]
    # A `variable` of the section may be a hypothesis that the statement's text does not show.
    if decl.variables:
        raise ValueError("is under a `variable`; list a declaration that states its own hypotheses")
    return telescope(text)[0]


def table_rows(body: str) -> list[list[str]]:
    """The cells of each row below the header of the Markdown tables in `body`."""
    rows = []
    for table in re.findall(r"(?:^\|.*\n?)+", body, re.M):
        lines = [[cell.replace("\\|", "|").strip() for cell in re.split(r"(?<!\\)\|", line.strip())[1:-1]]
                 for line in table.splitlines()]
        rows += lines[2:]
    return rows


def list_errors(repo: Repository, entries: list[dict], kind: str, names: list[str], cells: list[str]) -> list[str]:
    """What the first cells of a `premises` or `hypotheses` table lack or have too much."""
    errors, expected = [], []
    if not names:
        errors.append("names no declaration")
    if kind == "premises":
        listed = [pid for cell in cells for pid in ID_RE.findall(cell)]
        for name in names:
            found = [set(entry["premises"]) for entry in entries if entry["theorem"] == name]
            if len(found) == 1:
                expected.append((name, found[0]))
            else:
                errors.append(f"{name} names no single indexed theorem")
    else:
        listed = [" ".join(item.split()) for cell in cells for item in CODE_RE.findall(cell)]
        together: set[str] = set()
        for name in names:
            try:
                together.update(hypotheses(repo, name))
            except ValueError as error:
                errors.append(f"{name} {error}")
        expected.append((", ".join(names), together))
    errors += [f"lists {item} twice" for item in sorted({i for i in listed if listed.count(i) > 1})]
    for name, items in expected:
        errors += [f"{name} has {item}, which the list lacks" for item in sorted(items - set(listed))]
        errors += [f"lists {item}, which {name} does not have" for item in sorted(set(listed) - items)]
    return errors


def names_place(repo: Repository, span: str) -> bool:
    """`span` is a file of the tree, or a declaration or structure field, by its full name or its
    last components."""
    def declared(name: str) -> list[Decl]:
        return [d for full, decls in repo.table.items() if full == name or full.endswith("." + name) for d in decls]

    owner, _, item = span.rpartition(".")
    return ((repo.root / span).is_file() or bool(declared(span))
            or bool(owner) and any(d.kind == "structure" and item in structure_fields(d) for d in declared(owner)))


def document_errors(repo: Repository, entries: list[dict]) -> list[str]:
    """The marked tables in docs/ that do not say what the source says."""
    errors = []
    for path in sorted((repo.root / "docs").rglob("*.md")):
        text = path.read_text()
        rel = path.relative_to(repo.root).as_posix()
        lists = list(LIST_RE.finditer(text))
        if len(LIST_MARK_RE.findall(text)) != 2 * len(lists):
            errors.append(f"{rel}: a premises, hypotheses or places marker without its pair")
        for found in lists:
            kind, names, body = found.groups()
            where = f"{rel}:{text.count(chr(10), 0, found.start()) + 1}: {kind}"
            rows = table_rows(body)
            if not rows or any(len(row) < 2 for row in rows):
                errors.append(f"{where}: no table with a first and a last cell in each row")
                continue
            if kind != "places":
                errors += [f"{where}: {e}" for e in list_errors(repo, entries, kind, (names or "").split(),
                                                                [row[0] for row in rows])]
            for row in rows:
                spans = CODE_RE.findall(row[-1])
                if not spans and kind != "premises":
                    errors.append(f"{where}: the row of {row[0]} names no place in its last cell")
                errors += [f"{where}: {span} names no declaration or file of this tree"
                           for span in spans if kind != "premises" and not names_place(repo, span)]
    return errors


def check(root: Path = ROOT, write: bool = False, *, repo: Repository | None = None) -> tuple[list[str], list[dict]]:
    config = load_config(root / CONFIG)
    premises, reports, errors = load_catalog(root / config["catalog"])
    errors += register_errors(root, premises)
    referenced = set()
    for where, pid in config_ids(config):
        referenced.add(base_id(pid))
        if base_id(pid) not in premises:
            errors.append(f"{CONFIG}: {where} uses undefined premise {pid}")
    for report, ids in reports.items():
        referenced.update(ids)
    for pid in sorted(set(premises) - referenced):
        errors.append(f"premise {pid} is referenced by no rule, runtime module or report")
    # `abi64-be-v1` (the big-endian model profile, T03) is optional for fixture configurations.
    if set(config["profiles"]) - {"abi64-be-v1"} != {"absent", "legacy-abi64-le", "abi64-le-v1", "gate-time"}:
        errors.append(f"{CONFIG}: profiles must map absent, legacy-abi64-le, abi64-le-v1 and gate-time "
                      "(and optionally abi64-be-v1)")
    repo = repo if repo is not None else load_repository(root, config)
    errors += repo.errors + runtime_errors(repo) + gate_reach_errors(repo) + rejected_errors(repo)
    entries, index_errors = build_index(repo)
    errors += index_errors
    errors += memory_model_errors(config, entries, lambda e: f"{e['file']}: {e['theorem']}")
    errors += architecture_errors(config, entries, lambda e: f"{e['file']}: {e['theorem']}")
    errors += fairness_errors(config, repo)
    errors += target_binding_errors(config, entries, lambda e: f"{e['file']}: {e['theorem']}")
    errors += target_record_errors(config, root)
    errors += memory_model_record_errors(config, reports, root)
    for entry in entries:
        for pid in entry["premises"]:
            if base_id(pid) not in premises:
                errors.append(f"{entry['file']}: {entry['theorem']} uses undefined premise {pid}")
    if not entries:
        errors.append("no theorems found; nothing was indexed")
    errors += document_errors(repo, entries)
    rendered = render_index(entries, premises)
    index = root / config["index"]
    if write:
        index.write_text(rendered)
    elif not index.is_file() or index.read_text() != rendered:
        errors.append(f"{config['index']} is stale; run python3 scripts/premises.py write")
    return errors, entries


# ----------------------------------------------------------------------------- compiled graph

# The lemmas about a definition that Lean makes on demand, in the module that first needs one.
EQUATION_RE = re.compile(r"\.(?:eq_\d+|eq_def|eq_unfold|else_eq|congr_simp)$")
# The last name of a theorem that Lean makes for a declaration. Any other theorem without an index row
# is an error, so a theorem that the source parser misses is not taken for a helper.
HELPER_RE = re.compile(r"\.(?:_[A-Za-z]\w*|eq_\d+|eq_def|eq_unfold|else_eq|congr_simp|inj|injEq|sizeOf_spec"
                       r"|ofNat_ctorIdx|brecOn(?:\.eq)?)$")


def equation_parent(node: dict, nodes: dict) -> dict | None:
    """The declaration whose equation lemma `node` is. Lean makes the lemmas of another module's matcher
    private to the module that needs them (`_private.Client.0.f.match_1.eq_1` for `f.match_1`), so a
    lemma without a parent of its own prefix has the one of its user name, if it is about that one."""
    name, user = node["name"], node.get("user_name", node["name"])
    if not EQUATION_RE.search(name):
        return None
    public = EQUATION_RE.sub("", user)
    return nodes.get(EQUATION_RE.sub("", name)) or (
        nodes.get(public) if public in node["dependencies"] else None)


def defining_module(node: dict, nodes: dict) -> str:
    """The module a declaration belongs to for premises. Lean realizes the equation lemmas of a
    definition (`d.eq_1`, `d.eq_def`, a case split's `d.else_eq`) and its congruence lemma for `simp`
    (`d.congr_simp`) in the module whose proof first needs them, which can be another one than the
    definition's; they belong to the definition."""
    return (equation_parent(node, nodes) or node)["module"]


def helper_source_bounds(repo: Repository, nodes: dict, roots: list[dict], *,
                         source_files: dict[str, str] | None = None, made=()) -> dict[str, set[str]]:
    """Conservative source bounds for the theorems of `roots` that Lean made and the source does not
    state (`d.eq_1`, `d.match_1.eq_1`, `d._proof_1`, `S.mk.injEq`): what the source shows of the
    declaration `d` that the helper is named after, or of the type for whose `deriving` clause Lean
    made `d` (`instReprT.repr.match_1.eq_1`). A field of a proposition (`structure S : Prop`) is a theorem
    `S.f` that Lean made for `S`, and so is an instance of one, which the source need not name. `d` is of
    the module of the longest prefix that the graph has or the helper's own module declares. A definition of a
    module that a gate made (`made`) has no source: what the index gives to any theorem that sees the module.
    One of Lean's own brings nothing of the project, so its helper may rest on the universal premises only."""
    modules: dict[str, str] = {}
    for node in nodes.values():
        if node["module"]:
            modules.setdefault(node.get("user_name", node["name"]), node["module"])
    files = {lean.module: lean.rel for lean in repo.files.values()}
    bounds, known = {}, {}

    def declared(name: str, module: str) -> list[Decl]:
        source_file = (source_files or {}).get(module)
        return [d for d in repo.table.get(name, ()) if (d.name == name or name in d.derived) and
                (d.file.rel == source_file if source_file is not None else d.file.module == module)]

    def unnamed(name: str, module: str) -> list[Decl]:
        """The instance without a name in the source that Lean called `name`, made of the names in its
        type: `instErrnoStableProto` for `instance : proto.ErrnoStable`. Of several that fit, the one whose
        names make up the most of it (`instEncFile_Writer` is not for `File`); none on a tie."""
        *scope, last = name.split(".")
        rel = (source_files or {}).get(module, files.get(module))
        fits = [(sum(map(len, need)), d) for d in repo.files[rel].decls if d.kind == "instance" and not d.name
                and d.namespaces == tuple(scope) and (need := instance_type(d))
                and all(n[:1].upper() + n[1:] in last for n in need)] if rel in repo.files else []
        found = [d for size, d in fits if size == max(fits, key=lambda fit: fit[0])[0]]
        return found if last.startswith("inst") and len(found) == 1 else []

    for theorem in roots:
        name, own = nodes[theorem["name"]].get("user_name", theorem["name"]), theorem["module"]
        parts = name.split(".")
        projection = any(parts[-1] in structure_fields(d) for d in declared(".".join(parts[:-1]), own)
                         if d.kind in {"structure", "class"})
        instance = unnamed(name, own)
        if is_runtime(own) or not (projection or instance or HELPER_RE.search(name)) or declared(name, own):
            continue
        prefixes = [".".join(parts[:n]) for n in range(len(parts) - 1, 0, -1)]
        # Lean ends the name of an instance for another package's type with the module's root:
        # `deriving instance DecidableEq for Except` in `Runtime` makes `instDecidableEqExcept_runtime`.
        suffix = f"_{own[:1].lower()}{own.split('.')[0][1:]}"
        stated = [".".join(q.removesuffix(suffix) if q.startswith("inst") else q for q in p.split("."))
                  for p in prefixes]
        parent = equation_parent(nodes[theorem["name"]], nodes)
        module = parent["module"] if parent else next(
            (modules.get(p, own) for p in prefixes if p in modules or declared(p, own)), own)
        client = (source_files or {}).get(own, files.get(own))
        if module.split(".")[0] in EXTERNAL_IMPORTS:
            bounds[theorem["name"]] = set(repo.config["universal"])
            continue
        if module in made and client in repo.files:
            key, owners = client, [Decl("", "theorem", repo.files[client], 0, "", (), ())]
        elif instance:  # (a proposition, so the instance is a theorem)
            key, owners = (own, name), instance
        else:
            key, owners = next((((module, p), found) for p in stated
                                if (found := declared(p, module) or unnamed(p, module))), (None, []))
        if owners:
            if key not in known:
                # The helper's statement is a part of `decl`, which one the source does not show.
                stated_by = {}
                apply_rules(repo.config, stated_by, {t for decl in owners for t in decl.tokens}, "statement")
                known[key] = {*close(repo.config, stated_by), *(p for decl in owners for p in derive(repo, decl))}
            bounds[theorem["name"]] = known[key]
    return bounds


def compiled_graph(report: dict, root: Path, config: dict, *, source_files: dict[str, str] | None = None,
                   made=(), origins: dict | None = None) -> tuple[dict, dict, dict]:
    """Derive every selected compiled root independently of the limited source index. `made`: the modules
    that a gate made, whose profile the client source does not fix (PRF-03). `origins`: the premises of the
    source declarations that Lean's helpers were made for (`helper_source_bounds`), which say of what
    architecture a helper is, and nothing else."""
    if report.get("schema_version") != 1 or report.get("status") not in {"pass", "fail"}:
        raise ValueError("assumption report is not a completed schema-1 audit")
    nodes = {n["name"]: n for n in report["nodes"]}
    errors, theorems, skipped = [], [], 0
    profiles: dict[str, tuple[list[str], str]] = {}
    targets: dict[str, RecordedTarget | None] = {}
    bound = []  # each theorem's name and target binding (premises, targets)
    markers = GeneratedMarkers(root, source_files=source_files)
    # Kernel names of private declarations carry a `_private.<module>.0.` prefix; rules use the
    # user-facing name so module paths cannot trigger token rules.
    def user(name: str) -> str:
        return nodes[name].get("user_name", name) if name in nodes else name

    reasons, edges = {}, {}

    def external(module: str) -> bool:
        return module.split(".")[0] in EXTERNAL_IMPORTS

    for theorem in report["theorems"]:
        # (An equation lemma belongs to the definition, wherever Lean realized it.)
        if is_runtime(defining_module(nodes[theorem["name"]], nodes) if theorem["name"] in nodes
                      else theorem["module"]):
            skipped += 1
            continue
        via: dict[str, list[str]] = {p: ["universal"] for p in config["universal"]}
        seen, pending, names, modules, generated = set(), [theorem["name"]], set(), set(), set()
        generated_names: set[str] = set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            node = nodes.get(name)
            if node is None:
                raise ValueError(f"incomplete declaration graph: {name}")
            if node["kind"] == "unresolved":
                errors.append(f"{theorem['name']}: dependency {name} is unresolved in the checked environment")
            module = defining_module(node, nodes)
            if is_runtime(module):
                modules.add(module)
                names.add(user(name))
                continue
            if external(module):
                continue
            edges[name] = node["dependencies"]
            names.add(user(name))
            if node["kind"] == "axiom" and name not in STANDARD_AXIOMS:
                for premise in config["source_axiom"]:
                    via.setdefault(premise, []).append(f"axiom {name}")
            if markers.generated(module):
                generated.add(module)
                generated_names |= {user(n) for n in node["dependencies"]}
                apply_markers(via, user(name), markers.of(module, user(name)))
            pending.extend(node["dependencies"])
        for axiom in theorem.get("axioms", ()):
            if axiom not in STANDARD_AXIOMS:
                for premise in config["source_axiom"]:
                    via.setdefault(premise, []).append(f"axiom {axiom}")
        # The premises the audit classified its generated axioms and opaques by
        # (assurance/policy.json `generated_declarations`, e.g. an extern binding's EXT-03).
        for premise in theorem.get("declaration_premises", ()):
            via.setdefault(premise, []).append("generated declaration")
        for module in sorted(modules):
            if module not in config["runtime_modules"]:
                errors.append(f"{theorem['name']}: runtime module {module} has no premise mapping")
            for premise in config["runtime_modules"].get(module, ()):
                via.setdefault(premise, []).append(f"runtime module {module}")
        apply_rules(config, via, names, "closure")
        # Statement rules see the kernel type's edges (`statement_dependencies`, as the source
        # index sees the theorem's own statement); a report without them falls back to every
        # direct edge, type and proof.
        statement = theorem.get("statement_dependencies", nodes[theorem["name"]]["dependencies"])
        apply_rules(config, via, {user(n) for n in statement}, "statement")
        apply_rules(config, via, generated_names, "generated")
        for module in sorted(generated):
            if module not in profiles:
                path = generated_path(root, module, source_files=source_files)
                if path.is_file():
                    header = profile_header(path.read_text())
                    profiles[module] = profile_premises(
                        config, LeanFile(path, shown_path(root, path), module, [], header))
                    if module in made:
                        profiles[module][0][0] = config["profiles"]["gate-time"]
                    targets[module] = recorded_target(header)
                else:
                    profiles[module] = ([config["profiles"]["gate-time"]], "generated module not in repository")
                    targets[module] = None
            profile, reason = profiles[module]
            for premise in [*config["generated_premises"], *profile]:
                via.setdefault(premise, []).append(f"generated {module} ({reason})")
        if generated:
            errors += model_without_block_errors(config, theorem["name"], via)
        via = close(config, via, {targets[module] for module in generated}, modules,
                    (origins or {}).get(theorem["name"], ()))
        entry = {"name": theorem["name"], "module": theorem["module"],
                 "premises": sorted(via, key=premise_key)}
        reasons[theorem["name"]] = via
        theorems.append(entry)
        bound.append({"name": entry["name"], "binding": {
            "premises": entry["premises"], "targets": {targets[module] for module in generated}}})
    errors += markers.errors
    errors += memory_model_errors(config, theorems, lambda t: t["name"])
    errors += architecture_errors(config, theorems, lambda t: t["name"])
    errors += target_binding_errors(config, bound, lambda t: t["name"])
    return {"schema_version": 1, "status": "fail" if errors else "pass",
            "theorem_count": len(theorems), "runtime_theorems_skipped": skipped,
            "source_gap_count": 0, "errors": errors, "theorems": theorems}, reasons, edges


def compare_compiled_source(result: dict, nodes: dict, reasons: dict, edges: dict,
                            source: list[dict], origins: dict | None = None, *,
                            source_files: dict[str, str] | None = None) -> None:
    """Compare complete compiled closures; missing source evidence is never an empty success."""
    by_name: dict[tuple[str, str], set] = {}
    by_file: dict[tuple[str, str], set] = {}
    for entry in source:
        key = (module_name(Path(entry["file"])), entry["theorem"])
        by_name.setdefault(key, set()).update(entry["premises"])
        if source_files:
            by_file.setdefault((entry["file"], entry["theorem"]), set()).update(entry["premises"])

    def compare(theorem: dict, known: set) -> bool:
        gaps = theorem["source_gaps"] = sorted(set(theorem["premises"]) - known, key=premise_key)
        if gaps:
            theorem["gap_via"] = {p: sorted(set(reasons[theorem["name"]][p])) for p in gaps}
        return not gaps

    passed, missing = [], []
    for theorem in result["theorems"]:
        node = nodes[theorem["name"]]
        name = node.get("user_name", node["name"])
        source_file = (source_files or {}).get(theorem["module"])
        known = by_file.get((source_file, name)) if source_file is not None else \
            by_name.get((theorem["module"], name))
        if known is None:
            missing.append(theorem)
        elif compare(theorem, known):
            passed.append((theorem["name"], frozenset(known)))
    if missing:
        # Retain each independent passing source bound along actual root-to-helper edges.
        # A helper's own statement rules can add facts absent from its caller's premise set.
        covered, pending = {}, passed
        while pending:
            name, bound = pending.pop()
            bounds = covered.setdefault(name, set())
            if bound not in bounds:
                bounds.add(bound)
                pending.extend((dependency, bound) for dependency in edges.get(name, ()))
        for theorem in missing:
            candidates = list(covered.get(theorem["name"], ()))
            bound = (origins or {}).get(theorem["name"])
            if bound is not None:
                candidates.append(bound)
            if candidates:
                # Never union unrelated source bounds to manufacture complete coverage.
                if len(candidates) == 1:
                    best = candidates[0]
                else:
                    complete = set(theorem["premises"])
                    best = min(candidates, key=lambda known: (len(complete - known), tuple(sorted(known))))
                compare(theorem, best)
            else:
                result["errors"].append(f'{theorem["name"]}: source comparison unavailable: no indexed '
                                        'theorem row, passing indexed root covering it, or source bound of what it is named after')
    result["source_gap_count"] = sum(bool(t.get("source_gaps")) for t in result["theorems"])
    if result["errors"]:
        result["status"] = "fail"


def compiled(report: dict, root: Path, config: dict, source: list[dict] | None,
             source_origins: dict | None = None) -> dict:
    """Derive compiled premises, optionally requiring the separate source comparison."""
    source_files, errors = {}, []
    if source is not None:
        try:
            source_files = compiled_source_files(report, root)
        except (OSError, ValueError, KeyError, IndexError, TypeError, RuntimeError, re.error) as error:
            errors.append(f'source comparison unavailable: {error}')
    result, reasons, edges = compiled_graph(report, root, config, source_files=source_files,
                                            origins=source_origins)
    result["errors"] += errors
    if source is not None:
        compare_compiled_source(result, {n["name"]: n for n in report["nodes"]}, reasons, edges,
                                source, source_origins, source_files=source_files)
    return result


def compare_gate(repo: Repository, report: dict, module: str, rel: str, sources: Path) -> dict:
    """`compare_audit` of the theorems of `rel`, which a gate audited as `module`. The kernel graph shows
    what the source does not: the body of a translation that the gate made. `sources` has the modules
    that the gate made; every other one is the repository's."""
    source_files, made = {module: rel}, set()
    for name in project_modules(report) - {module}:
        path = generated_path(sources, name)
        if path.is_file():
            made.add(name)
        else:
            path = resolve_import(name, repo.files[rel], repo.root, repo.config["import_roots"])
        if path is not None:
            source_files[name] = shown_path(repo.root, path)
    return compare_audit(repo, report, source_files, made)


def project_modules(report: dict) -> set[str]:
    """The modules of the graph of `report` that are neither the runtime's nor Lean's."""
    return {name for n in report["nodes"] if (name := n["module"]) and not is_runtime(name)
            and name.split(".")[0] not in EXTERNAL_IMPORTS}


def compare_audit(repo: Repository, report: dict, source_files: dict[str, str], made=()) -> dict:
    """The compiled premises of the audited theorems of `report`, compared with the source index of
    their files. `source_files`: the source of each compiled module; a Lake module (`Proofs.*`) has its
    own path, and a module without a source is an error. `made`: the modules that a gate made.
    `wider`: what the index lists beyond the graph, per theorem, which its fallbacks may do."""
    root, config = repo.root, repo.config
    lake = {name: generated_path(Path(), name).as_posix() for name in project_modules(report) - source_files.keys()}
    missing = [f"no source of {name}, so what it brings is unknown" for name, path in sorted(lake.items())
               if path not in repo.files]
    source_files = {**lake, **source_files}
    nodes = {n["name"]: n for n in report["nodes"]}
    origins = helper_source_bounds(repo, nodes, report["theorems"], source_files=source_files, made=made)
    result, reasons, edges = compiled_graph(report, root, config, source_files=source_files, made=made,
                                            origins=origins)
    audited = sorted({source_files[t["module"]] for t in result["theorems"]})
    entries, errors = build_index(repo, [repo.files[rel] for rel in audited if rel in repo.files])
    result["errors"] += missing + errors
    compare_compiled_source(result, nodes, reasons, edges, entries, origins, source_files=source_files)
    indexed = {(e["file"], e["theorem"]): set(e["premises"]) for e in entries}
    result["wider"] = {}
    for theorem in result["theorems"]:
        name, rel = nodes[theorem["name"]].get("user_name", theorem["name"]), source_files[theorem["module"]]
        if extra := sorted(indexed.get((rel, name), set()) - set(theorem["premises"]), key=premise_key):
            result["wider"][name] = extra
        if theorem.get("source_gaps"):
            result["errors"].append(f"{rel}: the premise index lacks premises of {name}: " + "; ".join(
                f"{p} ({theorem['gap_via'][p][0]})" for p in theorem["source_gaps"]))
    if result["errors"]:
        result["status"] = "fail"
    return result


# ----------------------------------------------------------------------------- CLI

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    sub = parser.add_subparsers(dest="command")
    sub.add_parser("check", help="verify the committed index and premise mappings (default)")
    sub.add_parser("write", help="regenerate the committed index")
    explain = sub.add_parser("explain", help="show why a theorem has each premise")
    explain.add_argument("theorem")
    dump = sub.add_parser("json", help="write the source-derived index as JSON")
    dump.add_argument("--output", type=Path, required=True)
    graph = sub.add_parser("compiled", help="derive premises from a scripts/assumptions.py report")
    graph.add_argument("--assurance", type=Path, required=True)
    graph.add_argument("--output", type=Path, required=True)
    graph.add_argument("--strict", action="store_true", help="also fail when the source index misses a compiled premise")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    command = args.command or "check"
    try:
        if command == "compiled":
            config = load_config(root / CONFIG)
            audit = assurance_report.load(args.assurance)
            source_files, source_errors = {}, []
            try:
                source_files = compiled_source_files(audit, root)
            except (OSError, ValueError, KeyError, IndexError, TypeError, RuntimeError, re.error) as error:
                source_errors.append(f'source comparison unavailable: {error}')
            nodes = {n["name"]: n for n in audit["nodes"]}
            entries, origins = [], {}
            try:
                repo = load_repository(root, config)
                index_errors, entries = check(root, repo=repo)
                source_errors += index_errors
                origins = helper_source_bounds(repo, nodes, audit['theorems'], source_files=source_files)
            except (OSError, ValueError, KeyError, IndexError, TypeError, RuntimeError, re.error) as error:
                source_errors.append(f'source comparison unavailable: {error}')
            report, reasons, edges = compiled_graph(audit, root, config, source_files=source_files, origins=origins)
            report["errors"] += source_errors
            compare_compiled_source(report, nodes, reasons, edges, entries, origins,
                                    source_files=source_files)
            write_report(args.output, report)
            for error in report["errors"]:
                print(f"  {error}", file=sys.stderr)
            print(f"premises {report['status']}: {report['theorem_count']} compiled theorems, "
                  f"{report['source_gap_count']} with source-index gaps; report: {args.output}", file=sys.stderr)
            return 1 if report["errors"] or (args.strict and report["source_gap_count"]) else 0
        errors, entries = check(root, write=command == "write")
    except (OSError, ValueError, KeyError, re.error) as error:
        print(f"premise error: {error}", file=sys.stderr)
        return 2
    if command == "explain":
        matches = [e for e in entries if e["theorem"] == args.theorem or e["theorem"].endswith("." + args.theorem)]
        if not matches:
            print(f"no indexed theorem named {args.theorem}", file=sys.stderr)
            return 1
        for entry in matches:
            print(f"{entry['theorem']} ({entry['file']}:{entry['line']})")
            for pid in entry["premises"]:
                print(f"  {pid}: {'; '.join(dict.fromkeys(entry['via'][pid]))}")
        return 0
    if command == "json":
        write_report(args.output, [{k: e[k] for k in ("file", "theorem", "line", "premises")} for e in entries])
    for error in errors:
        print(f"  {error}", file=sys.stderr)
    status = "fail" if errors else "pass"
    print(f"premises {status}: {len(entries)} theorems indexed", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
