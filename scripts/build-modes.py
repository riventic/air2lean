#!/usr/bin/env python3
"""Build-mode and backend qualification records (docs/build-modes.md).

`assurance/build-modes.json` holds one record per optimize mode x backend pair. Each
record states `qualified`, `unqualified` or `excluded`, the claim it supports, the
premise relating the safe analyzed AIR to that build, and the evidence. `check` is a light
source-level gate (no Zig or Lean):

* every mode/backend pair has exactly one record;
* cited evidence exists and its contents match the record's mode and backend;
* a `qualified` record cites a profile and a build command, or one native differential run for
  each target it lists (`assurance/build-mode-runs/`; see `record`);
* a run record is internally consistent: counts add up, only the release modes without safety
  checks may exclude model-throwing inputs, fast-math is absent from the tested sources, and the
  mismatches of every function are triaged with a reproducer and fall under an exception
  (qualified) or a finding (otherwise) the record states;
* a run of an example whose translation the mode changes (`mode_translations`) compared it with
  that mode's own translation;
* no record of a mode without safety checks is `qualified`, or claims the transfer, while a layout
  finding is open (`findings`); the open findings are those of the audit (`LAYOUT_AUDIT`);
* premise IDs exist in docs/premises.md;
* the shipping export/native flags appear in their sources and match compatibility.json;
* fast-math and other changed semantics are excluded, with guard text present in the source;
* every README.md or docs/*.md paragraph that names ReleaseFast or ReleaseSmall links the record.

`record` turns one scripts/diff.sh summary into a run record. It refuses a run whose mismatches are
not exactly the triaged ones (`--triage`, or the committed record's under `--verify`): a new
mismatch writes and verifies nothing. `commands` prints the heavy commands that unqualified
records still need.
"""
from __future__ import annotations

import argparse
import functools
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = Path('assurance/build-modes.json')
SCHEMA = 'air2lean-build-modes/1'
MODES = ('Debug', 'ReleaseSafe', 'ReleaseFast', 'ReleaseSmall')
BACKENDS = {'llvm': 'stage2_llvm', 'stage2_x86_64': 'stage2_x86_64'}
STATUSES = ('qualified', 'unqualified', 'excluded')
CLAIMS = ('analyzed-air-model', 'no-illegal-behaviour-transfer', 'tested-input-agreement', 'none')
EVIDENCE = ('profile', 'command', 'literal', 'run')
TARGETS = ('aarch64-macos', 'x86_64-linux', 'aarch64-linux')
RUN_SCHEMA = 'air2lean-build-mode-run/1'
RUN_DIR = 'assurance/build-mode-runs'
# Release modes that remove safety checks: model-throwing inputs are illegal behaviour there.
UNCHECKED = ('ReleaseFast', 'ReleaseSmall')
BACKEND_FLAG = {'llvm': '-fllvm', 'stage2_x86_64': '-fno-llvm'}
# Differential statuses (scripts/diff-report.py) that are not an exact match.
EXCLUSIONS = ('ub_excluded', 'illegal_exclusion', 'unspecified_exclusion', 'search_cap',
              'bounded_no_result', 'host_difference', 'stack_overflow_exclusion', 'unspecified_timer_exclusion')
MATCHES = ('value_match', 'error_return_match', 'panic_match', 'trap_match')
RUN_COUNTS = MATCHES + EXCLUSIONS + ('mismatch', 'input_failure', 'native_harness_failure')
FLOAT_MODE_SOURCES = ('examples', 'tests/diff')
REQUIRED_CHANGED = ('fast-math', 'mode-dependent-layout')
TRANSFER = 'no-illegal-behaviour-transfer'
# A `layout` finding: on a legal execution the layout or code of a program depends on runtime
# safety. It refutes the transfer premise ("only removes safety checks") for every mode of
# UNCHECKED, so it applies to all their records, on every backend.
FINDING_KINDS = ('layout',)
FINDING_STATUSES = ('open', 'fixed')
# Its table states each finding's severity and status; the registry cannot say otherwise.
LAYOUT_AUDIT = 'docs/architecture-audit/2026-11-25-build-modes-0171.md'
AUDIT_ROW = re.compile(r'^\| ([A-Z]+-\d+) \|(.*)\|[ \t]*$', re.M)
# Paragraphs naming an unchecked release mode must link the record.
UNCHECKED_MODE = re.compile(r'\bRelease(?:Fast|Small)\b')
RECORD_LINK = re.compile(r'build-modes\.(?:md|json)')
PREMISE_ID = re.compile(r'[A-Z]{3}-\d{2}')


def read(root, rel, errors, where):
    if not isinstance(rel, str) or not rel or Path(rel).is_absolute() or '..' in Path(rel).parts:
        errors.append(f'{where}: invalid repository path {rel!r}')
        return None
    path = root / rel
    if not path.is_file():
        errors.append(f'{where}: missing file {rel}')
        return None
    return path.read_text(encoding='utf-8')


def premise_ids(root):
    text = (root / 'docs/premises.md').read_text(encoding='utf-8')
    return {m.upper() for m in re.findall(r'<a id="([a-z]{3}-\d{2})"></a>', text)}


def check_evidence(root, record, item, errors, where, own=()):
    if not isinstance(item, dict) or item.get('kind') not in EVIDENCE:
        errors.append(f'{where}: evidence kind must be one of {", ".join(EVIDENCE)}')
        return
    text = read(root, item.get('path'), errors, where)
    if text is None:
        return
    mode, backend = record['mode'], record['backend']
    if item['kind'] == 'run':
        check_run(root, record, item, text, errors, where, own)
        return
    if item['kind'] == 'profile':
        try:
            data = json.loads(text)
        except json.JSONDecodeError as error:
            errors.append(f'{where}: {item["path"]} is not JSON ({error})')
            return
        profile = data.get('profile', data) if isinstance(data, dict) else None
        if not isinstance(profile, dict):
            errors.append(f'{where}: {item["path"]} has no profile object')
            return
        if profile.get('build_mode') != mode:
            errors.append(f'{where}: {item["path"]} records build_mode '
                          f'{profile.get("build_mode")!r}, not {mode!r}')
        if profile.get('backend') != BACKENDS[backend]:
            errors.append(f'{where}: {item["path"]} records backend '
                          f'{profile.get("backend")!r}, not {BACKENDS[backend]!r}')
        return
    needle = item.get('text')
    if not isinstance(needle, str) or not needle:
        errors.append(f'{where}: {item["kind"]} evidence needs non-empty text')
        return
    if needle not in text:
        errors.append(f'{where}: {item["path"]} does not contain {needle!r}')
    if item['kind'] == 'command':
        flags = needle.split()
        if '-O' + mode not in flags:
            errors.append(f'{where}: command {needle!r} does not select -O{mode}')
        if backend == 'llvm' and '-fno-llvm' in flags:
            errors.append(f'{where}: command {needle!r} disables LLVM')
        if backend != 'llvm' and '-fno-llvm' not in flags:
            errors.append(f'{where}: command {needle!r} does not select a non-LLVM backend (-fno-llvm)')


@functools.lru_cache(maxsize=None)
def float_mode_sources(root):
    """The tested sources that use @setFloatMode (fast-math), relative to `root`."""
    return tuple(str(p.relative_to(root)) for rel in FLOAT_MODE_SOURCES
                 for p in sorted((root / rel).rglob('*.zig'))
                 if 'setFloatMode' in p.read_text(encoding='utf-8'))


def by_function(entries):
    """{(example, function): cases} of a mismatch or triage list; None if it is malformed or names
    a function twice."""
    if not isinstance(entries, list):
        return None
    result = {}
    for entry in entries:
        key = (entry.get('example'), entry.get('function')) if isinstance(entry, dict) else None
        if (key is None or not all(isinstance(part, str) for part in key) or key in result
                or type(entry.get('cases')) is not int or entry['cases'] <= 0):
            return None
        result[key] = entry['cases']
    return result


def check_mode_translations(data, errors):
    """The LLVM translations that a mode changes (scripts/check-tree.py mode-translations). That the
    list is complete is checked by tests/roadmap/build-modes/mode_translations.py."""
    entries = data.get('mode_translations')
    if not isinstance(entries, list):
        errors.append('mode_translations: must be a list')
        return []
    fields = {'zig_version', 'target', 'mode', 'example', 'reason'}
    for entry in entries:
        if (not isinstance(entry, dict) or set(entry) != fields
                or not all(isinstance(v, str) and v for v in entry.values())
                or entry['target'] not in TARGETS or entry['mode'] != 'Debug'):
            errors.append(f'mode_translations: {entry!r} must have the fields {", ".join(sorted(fields))}, '
                          'a known target and mode Debug (ReleaseSafe is the committed translation; the '
                          'unchecked modes are compared with it)')
            return []
    return entries


def check_run(root, record, item, text, errors, where, own=()):
    """One differential run record: consistent with its pair, its counts and the sources. `own` is
    the registry's `mode_translations`."""
    mode, backend, path = record['mode'], record['backend'], item['path']
    try:
        run = json.loads(text)
    except json.JSONDecodeError as error:
        errors.append(f'{where}: {path} is not JSON ({error})')
        return
    if not isinstance(run, dict) or run.get('schema') != RUN_SCHEMA:
        errors.append(f'{where}: {path} schema must be {RUN_SCHEMA!r}')
        return
    for field, want in (('mode', mode), ('backend', backend)):
        if run.get(field) != want:
            errors.append(f'{where}: {path} records {field} {run.get(field)!r}, not {want!r}')
    if run.get('target') not in TARGETS:
        errors.append(f'{where}: {path} target must be one of {", ".join(TARGETS)}')
    if not isinstance(run.get('zig_version'), str) or not run['zig_version']:
        errors.append(f'{where}: {path} needs a zig_version')
    expected = Path(path).name
    if expected != f'{run.get("zig_version")}--{run.get("target")}--{mode}--{backend}.json':
        errors.append(f'{where}: {path} is not named <version>--<target>--<mode>--<backend>.json')
    flags = run.get('flags')
    if (not isinstance(flags, str) or '-O' + mode not in flags.split()
            or ('-fno-llvm' in flags.split()) != (backend != 'llvm')):
        errors.append(f'{where}: {path} flags {flags!r} do not select -O{mode} and the {backend} backend')
    if backend == 'stage2_x86_64' and run.get('target') != 'x86_64-linux':
        errors.append(f'{where}: {path} the stage2_x86_64 backend only generates x86_64 code')
    needed = {e['example'] for e in own if backend == 'llvm' and e['example'] in (run.get('examples') or {})
              and (e['zig_version'], e['target'], e['mode']) == (run.get('zig_version'), run.get('target'), mode)}
    if not needed <= set(run.get('own_translations') or []):
        errors.append(f'{where}: {path} does not compare {", ".join(sorted(needed))} with the {mode} '
                      'translation (own_translations; mode_translations lists it)')
    counts = run.get('counts')
    if (not isinstance(counts, dict) or not all(isinstance(v, int) and v >= 0 for v in counts.values())
            or not set(counts) <= set(RUN_COUNTS)):
        errors.append(f'{where}: {path} counts must map known statuses to non-negative integers')
        return
    cases = run.get('cases')
    if not isinstance(cases, int) or cases <= 0 or sum(counts.values()) != cases:
        errors.append(f'{where}: {path} counts do not add up to cases ({cases!r})')
    if counts.get('ub_excluded', 0) and mode not in UNCHECKED:
        errors.append(f'{where}: {path} excludes model-throwing inputs, but {mode} keeps safety checks')
    for bad in ('input_failure', 'native_harness_failure'):
        if counts.get(bad, 0):
            errors.append(f'{where}: {path} has {bad} rows, so the run did not complete')
    if run.get('pin_violations') != 0:
        errors.append(f'{where}: {path} has pin violations')
    triage = run.get('triage')
    if not isinstance(triage, list):
        errors.append(f'{where}: {path} triage must be a list')
        triage = []
    # The mismatching functions; a run without mismatches may leave the field out.
    mismatches = by_function(run.get('mismatches', []))
    if mismatches is None or sum(mismatches.values()) != counts.get('mismatch', 0):
        errors.append(f'{where}: {path} mismatches must list every mismatching case by function')
    if mismatches is None or by_function(triage) != mismatches:
        errors.append(f'{where}: {path} has {counts.get("mismatch", 0)} mismatches that the triage '
                      f'entries do not cover function by function')
    for entry in triage + (run.get('excluded_examples') or []):
        reproducer = entry.get('reproducer') if isinstance(entry, dict) else None
        if not isinstance(reproducer, str) or not (root / reproducer).is_file() or not entry.get('note'):
            errors.append(f'{where}: {path} every triaged mismatch or excluded example needs a note '
                          f'and an existing reproducer file')
    skipped = run.get('skipped_examples')
    listed = {e.get('example') for e in run.get('excluded_examples') or [] if isinstance(e, dict)}
    if not isinstance(skipped, dict) or {k for k, v in skipped.items() if v == 'not_requested'} != listed:
        errors.append(f'{where}: {path} every example left out of the run must be listed in excluded_examples')
    # A qualified record may carry only exceptions (illegal behaviour its premise leaves out);
    # an unqualified one lists its open findings.
    declared = (record.get('exceptions') or []) + (
        record.get('findings') or [] if record.get('status') != 'qualified' else [])
    for entry in triage:
        if isinstance(entry, dict) and entry.get('classification') not in declared:
            errors.append(f'{where}: {path} triage class {entry.get("classification")!r} is not a stated '
                          f'exception of the record')
    exclusions = run.get('exclusions')
    if not isinstance(exclusions, list) or sum(
            e.get('cases', 0) for e in exclusions if isinstance(e, dict)) != sum(
            counts.get(k, 0) for k in EXCLUSIONS):
        errors.append(f'{where}: {path} exclusions must list every excluded case by function')
    if run.get('float_mode_optimized_sources') != []:
        errors.append(f'{where}: {path} fast-math (@setFloatMode) appears in the tested sources')
    else:
        for source in float_mode_sources(root):
            errors.append(f'{where}: {source} uses @setFloatMode; fast-math needs separate treatment')


def check_record(root, record, known, errors, own=()):
    where = f'{record.get("mode")}/{record.get("backend")}'
    if record.get('status') not in STATUSES:
        errors.append(f'{where}: status must be one of {", ".join(STATUSES)}')
    if record.get('claim') not in CLAIMS:
        errors.append(f'{where}: claim must be one of {", ".join(CLAIMS)}')
    for field in ('scope', 'premise'):
        if not isinstance(record.get(field), str) or not record[field].strip():
            errors.append(f'{where}: {field} must be a non-empty statement')
    premises = record.get('premises')
    if not isinstance(premises, list) or not all(isinstance(p, str) and PREMISE_ID.fullmatch(p) for p in premises):
        errors.append(f'{where}: premises must be a list of premise IDs')
        premises = []
    for premise in premises:
        if premise not in known:
            errors.append(f'{where}: unknown premise {premise} (docs/premises.md)')
    evidence = record.get('evidence')
    if not isinstance(evidence, list):
        errors.append(f'{where}: evidence must be a list')
        evidence = []
    for index, item in enumerate(evidence):
        check_evidence(root, record, item, errors, f'{where}: evidence[{index}]', own)
    kinds = {item.get('kind') for item in evidence if isinstance(item, dict)}
    status, claim = record.get('status'), record.get('claim')
    if claim not in (None, 'none') and not premises:
        errors.append(f'{where}: claim {claim!r} must cite the premises it rests on')
    targets = record.get('targets', [])
    if not isinstance(targets, list) or not set(targets) <= set(TARGETS):
        errors.append(f'{where}: targets must be a list of {", ".join(TARGETS)}')
        targets = []
    run_targets = set()
    for item in evidence:
        if isinstance(item, dict) and item.get('kind') == 'run':
            parts = Path(str(item.get('path'))).name.split('--')
            if len(parts) == 4:
                run_targets.add(parts[1])
    if status == 'qualified':
        if claim == 'none':
            errors.append(f'{where}: a qualified record must state its claim')
        if targets:
            for target in targets:
                if target not in run_targets:
                    errors.append(f'{where}: a qualified record must cite a run for target {target}')
        else:
            for kind in ('profile', 'command'):
                if kind not in kinds:
                    errors.append(f'{where}: a qualified record must cite {kind} evidence')
    elif status == 'unqualified':
        if not isinstance(record.get('missing'), str) or not record['missing'].strip():
            errors.append(f'{where}: an unqualified record must state the missing evidence')
        if claim != 'none' and not record.get('commands'):
            errors.append(f'{where}: an unqualified claim must list the commands that would qualify it')
    elif status == 'excluded' and claim != 'none':
        errors.append(f'{where}: an excluded record cannot support a claim')


def check_shipping(root, data, records, errors):
    shipping = data.get('shipping')
    if not isinstance(shipping, dict):
        errors.append('shipping: missing record of the shipping compiler, backend and flags')
        return
    for part in ('export', 'native'):
        entry = shipping.get(part)
        if (not isinstance(entry, dict) or not isinstance(entry.get('flags'), str)
                or not isinstance(entry.get('sources'), list) or not entry['sources']):
            errors.append(f'shipping.{part}: needs flags and sources')
            continue
        for rel in entry['sources']:
            text = read(root, rel, errors, f'shipping.{part}')
            if text is not None and entry['flags'] not in text:
                errors.append(f'shipping.{part}: {rel} does not contain {entry["flags"]!r}')
    export = shipping.get('export')
    if isinstance(export, dict) and export.get('recorded_backend') not in BACKENDS.values():
        errors.append('shipping.export: recorded_backend must be a known backend')
    text = read(root, 'compatibility.json', errors, 'shipping')
    try:
        compat = json.loads(text) if text is not None else {}
    except json.JSONDecodeError as error:
        errors.append(f'shipping: compatibility.json is not JSON ({error})')
        compat = {}
    translation = compat.get('translation') if isinstance(compat, dict) else None
    optimize = translation.get('optimize') if isinstance(translation, dict) else None
    if shipping.get('compatibility_optimize') != optimize:
        errors.append(f'shipping: compatibility.json translation.optimize is {optimize!r}, '
                      f'record says {shipping.get("compatibility_optimize")!r}')
    backend = next((name for name, tag in BACKENDS.items()
                    if isinstance(export, dict) and tag == export.get('recorded_backend')), None)
    reference = records.get((optimize, backend))
    if reference is None or reference.get('status') != 'qualified':
        errors.append(f'shipping: the reference build {optimize}/{backend} is not qualified')


def audit_findings(root, errors):
    """{id: open?} of the SOUNDNESS rows of LAYOUT_AUDIT's table (`| id | severity | text | status |`)."""
    text = read(root, LAYOUT_AUDIT, errors, 'findings') or ''
    rows = {}
    for ident, rest in AUDIT_ROW.findall(text):
        cells = [cell.strip() for cell in rest.split(' | ')]
        if '**SOUNDNESS**' in cells[0]:
            # Anything but an explicit **fixed** counts as open.
            rows[ident] = not cells[-1].startswith('**fixed**')
    if not rows:
        errors.append(f'findings: {LAYOUT_AUDIT} has no SOUNDNESS row in its findings table')
    return rows


def check_findings(root, data, records, errors):
    """The layout findings agree with the audit, and an open one keeps every record of a mode
    without safety checks out of `qualified` and out of the transfer claim."""
    entries = data.get('findings')
    if not isinstance(entries, list):
        errors.append('findings: must be a list')
        entries = []
    audit = audit_findings(root, errors)
    registered = {}
    for entry in entries:
        ident = entry.get('id') if isinstance(entry, dict) else None
        where = f'findings.{ident}'
        if not isinstance(ident, str) or ident in registered:
            errors.append(f'{where}: missing or duplicate id')
            continue
        registered[ident] = entry
        if entry.get('kind') not in FINDING_KINDS:
            errors.append(f'{where}: kind must be one of {", ".join(FINDING_KINDS)}')
        if entry.get('status') not in FINDING_STATUSES:
            errors.append(f'{where}: status must be one of {", ".join(FINDING_STATUSES)}')
        if not isinstance(entry.get('statement'), str) or not entry['statement'].strip():
            errors.append(f'{where}: needs a statement')
        reproducers = entry.get('reproducers')
        if not isinstance(reproducers, list) or not reproducers:
            errors.append(f'{where}: needs at least one reproducer')
            reproducers = []
        for path in reproducers:
            read(root, path, errors, where)
        if ident not in audit:
            errors.append(f'{where}: is not a SOUNDNESS row of {LAYOUT_AUDIT}')
    # The audit decides: dropping or closing a registry entry does not close its finding.
    for ident, is_open in sorted(audit.items()):
        if (registered.get(ident, {}).get('status') == 'open') != is_open:
            errors.append(f'findings.{ident}: {LAYOUT_AUDIT} states it as {"open" if is_open else "fixed"}, '
                          f'the registry does not')
    open_ids = sorted(ident for ident, is_open in audit.items() if is_open)
    for (mode, backend), record in records.items():
        where = f'{mode}/{backend}'
        listed = record.get('findings') or []
        for ident in listed:
            if ident not in registered:
                errors.append(f'{where}: unknown finding {ident!r}')
        if mode not in UNCHECKED:
            continue
        for ident in open_ids:
            if record.get('status') == 'qualified':
                errors.append(f'{where}: cannot be qualified while the layout finding {ident} is open')
            if record.get('claim') == TRANSFER:
                errors.append(f'{where}: cannot claim {TRANSFER} while the layout finding {ident} is open')
            if ident not in listed:
                errors.append(f'{where}: must list the open layout finding {ident}')


def check_changed(root, data, errors):
    entries = data.get('changed_semantics')
    if not isinstance(entries, list):
        errors.append('changed_semantics: must be a list')
        return
    seen = set()
    for entry in entries:
        ident = entry.get('id') if isinstance(entry, dict) else None
        where = f'changed_semantics.{ident}'
        if not isinstance(ident, str) or ident in seen:
            errors.append(f'{where}: missing or duplicate id')
            continue
        seen.add(ident)
        if entry.get('status') != 'excluded':
            errors.append(f'{where}: changed semantics must be excluded until separately treated')
        if not isinstance(entry.get('reason'), str) or not entry['reason'].strip():
            errors.append(f'{where}: needs a reason')
        guards = entry.get('guards')
        if not isinstance(guards, list) or not guards:
            errors.append(f'{where}: needs at least one source guard')
            continue
        for guard in guards:
            text = read(root, guard.get('path') if isinstance(guard, dict) else None, errors, where)
            needle = guard.get('text') if isinstance(guard, dict) else None
            if text is not None and (not isinstance(needle, str) or not needle or needle not in text):
                errors.append(f'{where}: guard text {needle!r} not found in {guard["path"]}')
    for ident in REQUIRED_CHANGED:
        if ident not in seen:
            errors.append(f'changed_semantics: missing {ident!r} treatment')


def doc_files(root):
    yield root / 'README.md'
    yield from sorted((root / 'docs').glob('*.md'))


def check_docs(root, data, errors):
    own = data.get('doc')
    if not isinstance(own, str) or not (root / own).is_file():
        errors.append(f'doc: missing record documentation {own!r}')
    for path in doc_files(root):
        if not path.is_file() or path.relative_to(root).as_posix() == own:
            continue
        text = path.read_text(encoding='utf-8')
        line = 1
        for paragraph in re.split(r'(\n[ \t]*\n)', text):
            if UNCHECKED_MODE.search(paragraph) and not RECORD_LINK.search(paragraph):
                errors.append(f'{path.relative_to(root)}:{line}: paragraph names an unchecked '
                              f'release mode without linking build-modes.md')
            line += paragraph.count('\n')


def validate(data, root=ROOT):
    root = Path(root)
    errors = []
    if not isinstance(data, dict) or data.get('schema') != SCHEMA:
        return [f'registry: schema must be {SCHEMA!r}']
    records = {}
    raw = data.get('records')
    if not isinstance(raw, list):
        return ['records: must be a list']
    known = premise_ids(root)
    own = check_mode_translations(data, errors)
    for record in raw:
        if not isinstance(record, dict):
            errors.append('records: every record must be an object')
            continue
        key = (record.get('mode'), record.get('backend'))
        if key[0] not in MODES or key[1] not in BACKENDS:
            errors.append(f'records: unknown mode/backend {key[0]}/{key[1]}')
            continue
        if key in records:
            errors.append(f'records: duplicate record {key[0]}/{key[1]}')
            continue
        records[key] = record
        check_record(root, record, known, errors, own)
    for mode in MODES:
        for backend in BACKENDS:
            if (mode, backend) not in records:
                errors.append(f'records: no qualification record for {mode}/{backend}')
    check_shipping(root, data, records, errors)
    check_findings(root, data, records, errors)
    check_changed(root, data, errors)
    check_docs(root, data, errors)
    return errors


def run_triage(args, committed):
    """The triage entries of this run: the committed record's under `--verify`, else those of the
    `--triage` files. An entry with `modes` applies to those optimize modes only."""
    entries = [entry for path in args.triage for entry in json.loads(path.read_text())]
    if committed is not None:
        if entries:
            raise ValueError('--verify takes the triage from the committed record, not from --triage')
        return committed.get('triage')
    return [{key: value for key, value in entry.items() if key != 'modes'}
            for entry in entries if args.mode in entry.get('modes', [args.mode])]


def build_run(summary, cases, args, root, triage):
    """The run record for one completed scripts/diff.sh summary and its per-case rows. A run whose
    mismatches are not exactly the triaged ones, or that failed for any other reason, has none."""
    if summary.get('complete') is not True or summary.get('setup_failures') != 0:
        raise ValueError('the differential summary is not a completed run')
    if summary.get('pin_violations') or summary.get('not_run'):
        raise ValueError('the run has exclusion pin violations or inputs that were not run')
    profile = summary.get('profile', {})
    if (profile.get('optimize'), profile.get('backend')) != (args.mode, args.backend):
        raise ValueError(f'summary was made for {profile.get("optimize")}/{profile.get("backend")}')
    excluded = {}
    examples = {}
    mismatching = {}
    cases_rows = list(cases)
    for line in cases_rows:
        row = json.loads(line)
        if 'function' not in row:
            continue
        examples[row['example']] = examples.get(row['example'], 0) + 1
        if row['status'] in EXCLUSIONS:
            key = (row['example'], row['function'], row['status'])
            excluded[key] = excluded.get(key, 0) + 1
        elif row['status'] == 'mismatch':
            mismatching.setdefault((row['example'], row['function']), []).append(row['input_sha256'])
    # The inputs are named by digest, so another input of the same function is a new mismatch.
    mismatches = [{'example': e, 'function': f, 'cases': len(shas),
                   'inputs_sha256': hashlib.sha256('\n'.join(shas).encode()).hexdigest()}
                  for (e, f), shas in sorted(mismatching.items())]
    if by_function(triage) != by_function(mismatches):
        raise ValueError('mismatches without a matching triage entry, or the reverse: run '
                         f'{by_function(mismatches)}, triaged {by_function(triage)}')
    typed = sum(entry['cases'] for entry in mismatches)
    if summary.get('legacy_counts', {}).get('mismatch', typed) != typed:
        raise ValueError('the run log counts mismatches that no typed row has')
    if (args.diff_exit != 0) != bool(mismatches):
        raise ValueError(f'scripts/diff.sh exited {args.diff_exit}, which the {len(mismatches)} triaged '
                         'mismatching functions do not explain')
    flags = f'-O{args.mode} -mcpu=baseline'
    if args.explicit_backend or args.backend != 'llvm':
        flags += ' ' + BACKEND_FLAG[args.backend]
    if args.link_flags:
        flags += ' ' + args.link_flags
    skipped = {row['example']: row['reason'] for row in map(json.loads, cases_rows)
               if row.get('status') == 'skipped'}
    float_mode = list(float_mode_sources(root))
    return {
        'schema': RUN_SCHEMA,
        'zig_version': args.zig_version,
        'target': args.target,
        'host': profile.get('host'),
        'emulated': args.emulated,
        'mode': args.mode,
        'backend': args.backend,
        'flags': flags,
        'stock_zig_sha256': args.zig_sha256 or hashlib.sha256(args.zig.read_bytes()).hexdigest(),
        'sources_sha256': hashlib.sha256(
            json.dumps(summary['runner_runtime_sources'], sort_keys=True).encode()).hexdigest(),
        'examples': dict(sorted(examples.items())),
        'skipped_examples': dict(sorted(skipped.items())),
        'excluded_examples': json.loads(args.excluded_examples.read_text()) if args.excluded_examples else [],
        'own_translations': sorted(args.own_translations.split()),
        'cases': summary['case_count'],
        'counts': {k: v for k, v in sorted(summary['counts'].items()) if v},
        'exclusions': [{'example': e, 'function': f, 'status': st, 'cases': n}
                       for (e, f, st), n in sorted(excluded.items())],
        'pin_violations': len(summary['pin_violations']),
        'float_mode_optimized_sources': float_mode,
        'mismatches': mismatches,
        'triage': triage,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--root', type=Path, default=ROOT)
    sub = parser.add_subparsers(dest='action', required=True)
    sub.add_parser('check', help='light record, evidence and documentation check')
    sub.add_parser('commands', help='print commands that unqualified claims still need')
    rec = sub.add_parser('record', help='write a run record from a scripts/diff.sh summary')
    rec.add_argument('--summary', type=Path, required=True)
    rec.add_argument('--zig', type=Path, help='the stock zig binary that built the harness')
    rec.add_argument('--zig-sha256', help='its digest, when the binary is not on this host')
    rec.add_argument('--zig-version', required=True)
    rec.add_argument('--target', choices=TARGETS, required=True)
    rec.add_argument('--mode', choices=MODES, required=True)
    rec.add_argument('--backend', choices=sorted(BACKENDS), required=True)
    rec.add_argument('--emulated', action='store_true')
    rec.add_argument('--explicit-backend', action='store_true', help='-fllvm was passed')
    rec.add_argument('--triage', type=Path, action='append', default=[],
                     help='JSON list of the triaged mismatches, one entry per function')
    rec.add_argument('--diff-exit', type=int, default=0,
                     help='exit status of scripts/diff.sh; only triaged mismatches may explain a failure')
    rec.add_argument('--verify', action='store_true',
                     help='compare with the committed record (and its triage) instead of writing')
    rec.add_argument('--link-flags', default='', help='extra linker flags the run passed')
    rec.add_argument('--excluded-examples', type=Path,
                     help='JSON list of {example, reason, reproducer} for examples left out of the run')
    rec.add_argument('--own-translations', default='', metavar='"EX ..."',
                     help="examples compared with the translation of the run's own backend and mode "
                          '(scripts/run-translations.py), not the committed one')
    args = parser.parse_args(argv)
    try:
        data = json.loads((args.root / REGISTRY).read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        print(f'build-modes: cannot read {REGISTRY}: {error}', file=sys.stderr)
        return 1
    if args.action == 'record':
        if bool(args.zig) == bool(args.zig_sha256):
            parser.error('record needs exactly one of --zig and --zig-sha256')
        name = f'{args.zig_version}--{args.target}--{args.mode}--{args.backend}.json'
        out = args.root / RUN_DIR / name
        committed = None
        if args.verify:
            try:
                committed = json.loads(out.read_text(encoding='utf-8'))
            except (OSError, json.JSONDecodeError) as error:
                print(f'build-modes: no committed record {out}: {error}', file=sys.stderr)
                return 1
        try:
            summary = json.loads(args.summary.read_text(encoding='utf-8'))
            with open(str(args.summary) + '.jsonl', encoding='utf-8') as cases:
                run = build_run(summary, cases, args, args.root, run_triage(args, committed))
        except (OSError, ValueError, KeyError) as error:
            print(f'build-modes: cannot {"verify" if args.verify else "record"} {args.summary}: {error}',
                  file=sys.stderr)
            return 1
        if args.verify:
            # A fresh run must agree with the committed record on everything that is not
            # schedule- or hash-dependent: the case count and the mismatching inputs.
            problems = [key for key in ('cases', 'examples', 'pin_violations')
                        if committed.get(key) != run.get(key)]
            if committed.get('mismatches', []) != run['mismatches']:
                problems.append('mismatches')
            problems += [f'counts.{key}' for key in ('mismatch', 'ub_excluded')
                         if committed['counts'].get(key, 0) != run['counts'].get(key, 0)]
            for problem in problems:
                print(f'build-modes: {out.name}: {problem} differs from the committed record', file=sys.stderr)
            if not problems:
                print(f'build-modes: {out.name} verified ({run["cases"]} cases)')
            return 1 if problems else 0
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(run, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        print(f'build-modes: wrote {out.relative_to(args.root)} ({run["cases"]} cases)')
        return 0
    if args.action == 'commands':
        for record in data.get('records', []):
            for command in record.get('commands', []):
                print(f'# {record["mode"]}/{record["backend"]}\n{command}')
        return 0
    errors = validate(data, args.root)
    for error in errors:
        print(f'build-modes: {error}', file=sys.stderr)
    if errors:
        return 1
    qualified = sum(r['status'] == 'qualified' for r in data['records'])
    print(f'build-modes: ok ({len(data["records"])} records, {qualified} qualified)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
