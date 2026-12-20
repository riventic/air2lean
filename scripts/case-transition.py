#!/usr/bin/env python3
"""Coverage checks that make the final deletion of the case-family transition safe.

    case-transition.py check  [--base COMMIT]   fail on a missing case, or a pending list that grows
    case-transition.py report [--all]           expected versus built cases (no failure)
    case-transition.py pending                  the current pending cells, one per line

The transition (ledger #case-family-enrollment) ends when every proof is checked against each
translation by a per-case theorem, with no `when_defined` region, translation swap or `all-cases`
marker. Two streams of per-case theorems have to be complete before those go:

* `Gen`: a listed theorem's case theorem on each non-public golden translation. Each cell is a
  (module, Zig version, host) of `scripts/theorem-inventory.py` (`derived_case`, `case_result`).
  `derived_case` falls back to a swap build when a module has no case theorem for a case, so a
  deleted case theorem is invisible to it. Here a cell without its case theorem is an error.
* `Open`: the public interface translation (`Proofs/<F>/Open.lean`) and its per-version
  translations (`Proofs/<F>/Open/V…/H_…/Gen.lean`, `scripts/gen-integrity.py open_profiles`).
  The theorems that list `Proofs/<F>/Open.lean` as `gen` are skipped by `derived_case`, so the
  matrix `assurance/case-transition.json` declares which modules each version needs, and this
  script checks `Proofs/<F>/<Module>Cases.lean` for every cell: one block per case namespace
  `<F>.<contracts>.V….H_….…`, the case's own translation in that module's import closure and not
  the public one, no reference to another case's or the public translation inside the block, and
  for every listed theorem of that module a case theorem with the public statement word for word.

`pending` lists the cells whose case theorem is still to be written. It only shrinks: a pending
cell that is built must be removed (`check` fails), a cell that is neither built nor pending
fails, and a cell the base commit did not list as pending cannot be added (`--base`, else
$AIR2LEAN_CASE_BASE, else origin/main locally, like `gen-integrity.py enrollment`). When it is
empty and the final deletion has happened, this script is deleted with the markers.
"""
from __future__ import annotations

import argparse
import functools
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = Path('assurance/case-transition.json')
CASE = r'V\d+_\d+_\d+\.H_[0-9a-f]+'


@functools.cache
def sibling(script: str) -> dict:
    spec = importlib.util.spec_from_file_location('ct_' + script.replace('-', '_'), Path(__file__).with_name(script))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return vars(module)


def load_data(root: Path) -> dict:
    return json.loads((root / DATA).read_text())


def cap(family: str) -> str:
    return family[0].upper() + family[1:]


# ----------------------------------------------------------------------------- blocks

def blocks(text: str, family: str, contracts: str) -> dict[str, str]:
    """The text of each case namespace `<F>.<contracts>.<case>[.…]` of a case module, by case
    (`V…_….H_…`): from its `namespace` line up to the next one of a case namespace."""
    starts = [(m.start(), m.group(1)) for m in
              re.finditer(rf'^namespace {family}\.{contracts}\.({CASE})\b[\w.]*\s*$', text, re.M)]
    found: dict[str, str] = {}
    for i, (start, case) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        found[case] = found.get(case, '') + text[start:end]
    return found


def foreign_references(block: str, family: str, case: str, streams: tuple[str, ...]) -> list[str]:
    """References in a case block to another case's translation or to the public Open module."""
    bad = []
    for stream in streams:
        for m in re.finditer(rf'\b{family}\.{stream}\.({CASE})\b', block):
            if m.group(1) != case:
                bad.append(m.group(0))
    if 'Open' in streams:
        bad += [m.group(0) for m in re.finditer(rf'\b{family}\.Open\b(?!\.V\d)', block)]
    return sorted(set(bad))


# ----------------------------------------------------------------------------- Open stream

def open_cells(root: Path, data: dict) -> list[dict]:
    """Every (family, module, version, host) the matrix expects, from the declared matrix and the
    enumerated Open profiles (`gen-integrity.py open_profiles`): a version without a declared row
    is an error, as is a row without an Open profile."""
    gi = sibling('gen-integrity.py')
    enrolled = gi['enrolled_families']()
    cells, errors = [], []
    for family, spec in sorted(data.get('open', {}).items()):
        profiles = {(v, h): p for f, v, h, p in gi['open_profiles'](enrolled & {family})}
        declared = spec['modules']
        for (version, host) in sorted(profiles):
            if version not in declared:
                errors.append(f'{family} {version}: Open translation without a declared matrix row')
        for version in sorted(declared):
            if not any(v == version for v, _ in profiles):
                errors.append(f'{family} {version}: matrix row without an Open translation')
        for (version, host) in sorted(profiles):
            for module in declared.get(version, ()):
                path, namespace = gi['case_api'](family, version, host, 'Open')
                cells.append({'stream': 'Open', 'family': family, 'module': module, 'version': version,
                              'host': host, 'gen_path': path, 'gen_namespace': namespace,
                              'contracts': spec['contracts'],
                              'case': namespace.split('.', 2)[2], 'key': f'Open:{family}:{module}:{version}:{host}'})
    if errors:
        raise ValueError('; '.join(errors))
    return cells


def open_problems(root: Path, cell: dict, inv: dict, ti: dict, cache: dict) -> tuple[bool, list[str]]:
    """(present, problems) of one Open cell. Absent: no case module, or no block for the case."""
    family, module, case = cell['family'], cell['module'], cell['case']
    fam = cap(family)
    mod = f'Proofs.{fam}.{module}Cases'
    path = root / ti['module_path'](mod)
    if not path.is_file():
        return False, [f'no {path.relative_to(root)}']
    text = cache.setdefault(path, path.read_text())
    block = blocks(text, fam, cell['contracts']).get(case)
    if block is None:
        return False, [f'{path.relative_to(root)} has no namespace {fam}.{cell["contracts"]}.{case}']
    problems = []
    translation = cell['gen_namespace']
    if not re.search(rf'^open {re.escape(translation)}\b', block, re.M):
        problems.append(f'its block does not open its own translation {translation}')
    problems += [f'its block refers to {ref}, which is not its own translation'
                 for ref in foreign_references(block, fam, case, ('Open', 'Gen'))]
    gen_mod = cell['gen_path'][:-5].replace('/', '.')
    public = f'Proofs.{fam}.Open'
    try:
        closure = ti['closure'](root, [mod])
    except Exception as error:  # an unreadable import is a problem of this cell
        return True, [f'{mod}: {error}']
    if gen_mod not in closure:
        problems.append(f'{mod} does not import {gen_mod}')
    if public in closure:
        problems.append(f'{mod} imports the public translation {public}')
    decls = cache.setdefault((path, 'decls'), ti['declarations'](text))
    public_path = f'Proofs/{fam}/Open.lean'
    for thm in inv['theorems']:
        if (thm.get('example') != family or thm.get('gen') != public_path
                or thm['module'].rsplit('.', 1)[-1] != module):
            continue
        name = f'{fam}.{cell["contracts"]}.{case}.{thm["name"].removeprefix(fam + ".")}'
        pdecls = cache.setdefault((thm['module'], 'decls'),
                                  ti['declarations']((root / ti['module_path'](thm['module'])).read_text()))
        other, own = decls.get(name), pdecls.get(thm['name'])
        if other is None:
            problems.append(f'no case theorem {name}')
        elif own is not None and other['statement'].split() != own['statement'].split():
            problems.append(f'case theorem {name} does not have the public statement of {thm["name"]}')
    return True, problems


# ----------------------------------------------------------------------------- Gen stream

def gen_block_problems(root: Path, row: dict, check: dict, ti: dict) -> list[str]:
    """A golden case theorem against its own generated declarations: its case block (the case
    module's `namespace <F>.CaseContracts.<case>…`) opens or names no other case's translation."""
    fam = cap(row['example'])
    m = re.match(rf'{fam}\.{ti["CASE_NAMESPACE"]}\.({CASE})\.', check['case'])
    path = root / ti['module_path'](row['module'] + 'Cases')
    if m is None or not path.is_file():
        return [f'{check["case"]}: not a case theorem name of {path.name}']
    block = blocks(path.read_text(), fam, ti['CASE_NAMESPACE']).get(m.group(1), '')
    return [f'{check["case"]}: its block refers to {ref}, which is not its own translation'
            for ref in foreign_references(block, fam, m.group(1), ('Gen',))]


def gen_cells(root: Path, inv: dict, ti: dict) -> tuple[list[dict], list[dict]]:
    """(cells, rows): the non-public golden translations of each listed theorem of an enrolled
    family, with the result of `derived_case` and the static part of `case_result`."""
    rows, errors = ti['results'](root, inv, runs=False)
    if errors:
        raise ValueError('theorem inventory: ' + '; '.join(errors[:5]))
    cells: dict[str, dict] = {}
    report = []
    for row in rows:
        for check in row['checks']:
            if row.get('gen') or check['gen'].startswith('Proofs/'):
                continue  # retained or the committed public translation: the module itself
            status = ('excluded' if 'excluded' in check else
                      'case' if 'case' in check else 'swap')
            key = f'Gen:{row["module"]}:{check["zig"]}:{check["target"]}'
            cell = cells.setdefault(key, {'stream': 'Gen', 'key': key, 'module': row['module'],
                                          'example': row['example'], 'version': check['zig'],
                                          'host': check['target'], 'theorems': [], 'built': True, 'problems': []})
            cell['theorems'].append(row['name'])
            if status == 'swap':
                cell['built'] = False
            elif status == 'case':
                cell['problems'].extend(gen_block_problems(root, row, check, ti))
            report.append({'stream': 'Gen', 'example': row['example'], 'version': check['zig'],
                           'host': check['target'], 'theorem': row['name'], 'status': status,
                           'case': check.get('case'), 'gen': check['gen']})
    return list(cells.values()), report


# ----------------------------------------------------------------------------- comparison

def compare(root: Path = ROOT) -> dict:
    """Expected versus built for both streams. {'rows', 'cells': {key: (built, problems)}}."""
    ti = sibling('theorem-inventory.py')
    inv = ti['load_list'](root)
    data = load_data(root)
    cells: dict[str, tuple[bool, list[str]]] = {}
    rows = []
    cache: dict = {}
    for cell in open_cells(root, data):
        present, problems = open_problems(root, cell, inv, ti, cache)
        cells[cell['key']] = (present and not problems, problems)
        rows.append({'stream': 'Open', 'example': cell['family'], 'version': cell['version'],
                     'host': cell['host'], 'theorem': cell['module'] + 'Cases',
                     'status': 'built' if present and not problems else
                               'partial' if present else 'missing', 'detail': '; '.join(problems)})
    gen, gen_rows = gen_cells(root, inv, ti)
    for cell in gen:
        problems = sorted(set(cell['problems']))
        if not cell['built']:
            problems.insert(0, 'a theorem has no case theorem for this translation (derived_case: swap build)')
        cells[cell['key']] = (cell['built'] and not problems, problems)
    rows += gen_rows
    return {'rows': rows, 'cells': cells}


# ----------------------------------------------------------------------------- ratchet

def base_pending(root: Path, base: str | None) -> set[str] | None:
    """The pending cells of the comparison commit; None when it had none (the file is new)."""
    command = ['git', '--no-replace-objects', '-C', str(root)]
    if base is None and os.environ.get('GITHUB_ACTIONS') != 'true':
        try:
            base = subprocess.check_output([*command, 'rev-parse', '--verify', 'origin/main^{commit}'],
                                           text=True, stderr=subprocess.PIPE).strip()
        except subprocess.CalledProcessError as error:
            raise ValueError('pending ratchet baseline origin/main is unavailable; fetch it') from error
    if base is None:
        return None  # restricted CI has no history; the authenticated producer compares
    if not re.fullmatch(r'[0-9a-f]{40}', base) or base == '0' * 40:
        raise ValueError('the pending ratchet needs a nonzero 40-digit --base commit')
    try:
        text = subprocess.check_output([*command, 'show', f'{base}:{DATA}'], text=True,
                                       stderr=subprocess.PIPE)
    except subprocess.CalledProcessError:
        return None
    return set(json.loads(text).get('pending', []))


def check(root: Path = ROOT, base: str | None = None) -> list[str]:
    data = load_data(root)
    pending = data.get('pending', [])
    errors = []
    if pending != sorted(set(pending)):
        errors.append(f'{DATA}: pending must be sorted and without duplicates')
    result = compare(root)
    cells = result['cells']
    for key in sorted(set(pending) - cells.keys()):
        errors.append(f'{key}: pending, but not a cell the matrix or the inventory expects; remove it')
    for key, (built, problems) in sorted(cells.items()):
        if key in pending:
            if built:
                errors.append(f'{key}: built; remove it from pending in {DATA}')
        elif not built:
            errors.append(f'{key}: missing' + (': ' + '; '.join(problems) if problems else ''))
    before = base_pending(root, base)
    if before is not None:
        errors += [f'{key}: pending cell not pending at the base; the list only shrinks'
                   for key in sorted(set(pending) - before)]
    return errors


def render(result: dict, show_all: bool) -> str:
    rows = [r for r in result['rows'] if show_all or r['status'] not in ('public', 'built', 'case')]
    lines = ['stream\texample\tversion\thost\ttheorem\tstatus\tdetail']
    for r in sorted(rows, key=lambda r: (r['stream'], r['example'], r['version'], r['host'], r['theorem'])):
        lines.append('\t'.join((r['stream'], r['example'], r['version'], r['host'], r['theorem'],
                               r['status'], r.get('detail') or r.get('case') or '')))
    counts: dict[str, int] = {}
    for r in result['rows']:
        counts[r['status']] = counts.get(r['status'], 0) + 1
    lines.append('summary: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items())))
    return '\n'.join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('command', choices=('check', 'report', 'pending'))
    parser.add_argument('--base', default=os.environ.get('AIR2LEAN_CASE_BASE'))
    parser.add_argument('--all', action='store_true', help='report: also the built cells')
    args = parser.parse_args(argv)
    try:
        if args.command == 'check':
            errors = check(ROOT, args.base)
            for error in errors:
                print(f'error: {error}', file=sys.stderr)
            return 1 if errors else 0
        result = compare(ROOT)
        if args.command == 'report':
            print(render(result, args.all))
        else:
            print('\n'.join(sorted(k for k, (built, _) in result['cells'].items() if not built)))
        return 0
    except (ValueError, OSError, subprocess.SubprocessError, KeyError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
