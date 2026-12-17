#!/usr/bin/env python3
"""Map the residual goals of an `fsym` report to their AIR instruction and Zig line (P08).

    scripts/residual-sites.py REPORT SIDECAR GENERATED [--json]

REPORT is a file holding `fsym-report {json}` lines (`set_option fsym.report true in fsym`; a Lean
run's output). SIDECAR is the `--source-map-json` sidecar (`air2lean-source-map-v4`) of the
translation GENERATED the proof walks; a sidecar of another translation (other profile or
declarations) is rejected, since its IDs could name other instructions. Each residual's `origin.air` names its command by the generated
binder (`i<id>`, the canonical instruction ID) and the locals structure of its function; the
sidecar's `locals` and `sites` give the AIR function and the instruction's location.

Fail closed (docs/counterexamples.md §Residual goals): a residual whose report has no instruction
says why (`origin.air.reason`); a function the sidecar does not hold or an ID it does not list is
`unresolved` with the reason; an instruction without a source span (an export without `src`,
such as the schema-11 goldens) is `unavailable_in_AIR` with the AIR's own `nearest_dbg_line`
(relative to the declaration, which the AIR does not give), never an absolute line derived
otherwise.
"""
import argparse
import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True  # importing the sibling script must not leave __pycache__
_spec = importlib.util.spec_from_file_location(
    "semantic_fingerprints", Path(__file__).resolve().parent / "semantic-fingerprints.py")
_fingerprints = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_fingerprints)
SIDECAR = _fingerprints.SIDECAR
PREFIX = "fsym-report "


def reports(text):
    """Every `fsym-report` JSON object in `text` (Lean messages may indent or prefix the line)."""
    out = []
    for line in text.splitlines():
        at = line.find(PREFIX)
        if at < 0: continue
        try: out.append(json.JSONDecoder().raw_decode(line[at + len(PREFIX):])[0])
        except json.JSONDecodeError as e: raise ValueError(f"malformed fsym report: {e}")
    return out


def load_sidecar(path, generated):
    """The function records of the sidecar of the translation `generated` (both validated by
    `semantic-fingerprints.py`), keyed by the full name of their locals structure, the function
    identity a report carries."""
    doc = _fingerprints.load_sidecar(path, generated)
    ns = doc["namespace"]
    by_locals = {}
    for record in doc["functions"]:
        name = f"{ns}.{record['locals']}" if ns else record["locals"]
        if name in by_locals: raise ValueError(f"{path}: two functions with the locals {name!r}")
        by_locals[name] = record
    return by_locals


def resolve(air, functions):
    """The site of one residual's `origin.air` (None: the report has none)."""
    if air is None: return dict(status="unresolved", reason="no_command")
    if air.get("inst") is None: return dict(status="unresolved", reason=air.get("reason"), binder=air.get("binder"))
    if air.get("reason") is not None:
        return dict(status="unresolved", reason=air["reason"], locals=air.get("locals"), inst=air["inst"])
    record = functions.get(air.get("locals") or "")
    if record is None:
        return dict(status="unresolved", reason="function_not_in_sidecar", locals=air.get("locals"), inst=air["inst"])
    site = next((s for s in record["sites"] if s["id"] == air["inst"]), None)
    out = dict(function=record["air_name"], definition=record["definition"], inst=air["inst"])
    if site is None: return dict(out, status="unresolved", reason="instruction_not_in_sidecar")
    return dict(out, status=site["source_span_status"], tag=site["tag"], source_span=site["source_span"],
                nearest_dbg_line=site["nearest_dbg_line"], inline_depth=site["inline_depth"])


def describe(index, site):
    if site["status"] == "unresolved":
        owner = site.get("function") or site.get("locals") or "an unknown function"
        what = f"%{site['inst']} of {owner}" if site.get("inst") is not None else "its command"
        return f"residual {index}: no AIR site for {what} ({site['reason']})"
    head = f"residual {index}: {site['function']} %{site['inst']} ({site['tag']})"
    span = site["source_span"]
    if span is not None:
        column = f":{span['column']}" if span.get("column") is not None else ""
        return f"{head} at {span['file']}:{span['line']}{column} [{site['status']}]"
    rel = site["nearest_dbg_line"]
    hint = f"; nearest dbg_stmt line {rel} relative to the declaration" if rel is not None else ""
    scope = " of an inlined callee" if site["inline_depth"] else ""
    return f"{head}: no source span in this export (unavailable_in_AIR){hint}{scope}"


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("report"); p.add_argument("sidecar"); p.add_argument("generated")
    p.add_argument("--json", action="store_true", help="print the sites as JSON")
    args = p.parse_args(argv)
    try:
        functions = load_sidecar(args.sidecar, args.generated)
        found = reports(Path(args.report).read_text(encoding="utf-8"))
        if not found: raise ValueError("no fsym report in the input")
        out = [[resolve(r["origin"].get("air"), functions) for r in rep["residuals"]] for rep in found]
    except (OSError, ValueError, KeyError, AttributeError, TypeError) as e:
        print(f"residual-sites: malformed input: {e}", file=sys.stderr); return 2
    if args.json: print(json.dumps(out, indent=2, sort_keys=True))
    else:
        for k, sites in enumerate(out):
            for i, site in enumerate(sites):
                print(f"report {k} " + describe(i, site))
    return 0


if __name__ == "__main__":
    sys.exit(main())
