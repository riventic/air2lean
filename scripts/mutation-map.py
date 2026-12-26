#!/usr/bin/env python3
"""Check the Q02 register-to-mutation map (assurance/mutation-map.json, docs/mutation-map.md).

The map names, for every requirement register ID, its negative tests and designated semantic
mutants, each mutant with one category. `check` fails when
  * the map's IDs differ from the register, or an entry is malformed;
  * a referenced test file or anchor, or a referenced mutant, does not exist;
  * a `complete` register row lacks a negative test, a designated mutant, or a mutant for one
    of the categories it declares;
  * a mutation of scripts/mutate.sh or tests/roadmap/mutation-map/mutants.py is mapped nowhere;
  * a mutant category has no mutant anywhere in the map;
  * a designated mutant outside tests/roadmap/mutation-map/mutants.py has no recorded kill in
    assurance/mutation-kills.json (which regression killed it: a differential example `diff`, a
    proof module `proof`, or a CI check script `check`, e.g. tests/roadmap/big-endian/check.sh),
    the record names a regression that does not exist (a `check` must be a script a workflow step
    names), was recorded for another version of the mutant (stale), or the ledger names a mutant
    that is gone. A scripts/mutate.sh mutation is keyed by its label and bound to the sha256 of its
    block (`block_sha256`). A fixture-local mutant is keyed `<path>#<name>`. One that is an entry
    of a module-level dictionary literal of a Python file is bound to that entry and the rest of
    the module without the other mutants (`entry_sha256`, `entry_digests`); any other one to the
    sha256 of its whole file (`block_sha256`). A mutant that cannot run on the recording host (asm
    is x86_64 only) may carry `{"unrecorded": reason}` instead of `killed_by`: `check` lists it as
    a kill gap, and only `kills record` from a host that runs it clears it. The Python mutants are
    killed by assertion failures in every CI run of mutants.py, which needs no ledger.
Gaps of incomplete rows (declared category without a mutant, no negative test, no mutant) are
reported, not failed: a partial row may still lack evidence.

`check` reads committed text only; it never runs a test, a mutant or a toolchain. The kills come
from runs with AIR2LEAN_MUTATION_KILL_LOG set: of `scripts/mutate.sh`, and of the fixture checks,
whose mutant runners report each kill they observed (scripts/mutation_kill_log.py):
  kills record --log LOG   merge the killed mutants of LOG into the ledger (fails on a survivor);
                           with --at COMMIT, where LOG was made, only those unchanged since then
  kills verify --log LOG   fail unless LOG's mutants were killed by the regression the ledger names
  kills rebind             turn a whole-file record of a mutant now bound to its entry into an entry
                           record, if the file's recorded content in git history gives the same digest
"""

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import register as register_data  # noqa: E402
from mutation_kill_log import key as mutant_key  # noqa: E402
MAP = 'assurance/mutation-map.json'
SCHEMA = 'air2lean-mutation-map/1'
CATEGORIES = ('forwarding', 'layout', 'operand-order', 'failure-cleanup',
              'profile-selection', 'invariant-transfer')
MUTANT_CATEGORIES = CATEGORIES + ('other',)
MUTATE_SH = 'scripts/mutate.sh'
SHARDS = 'scripts/mutation-shards.txt'
KILLS = 'assurance/mutation-kills.json'
KILLS_SCHEMA = 'air2lean-mutation-kills/1'
KILL_KINDS = ('diff', 'proof', 'check')
# What a record is bound to: a text block or a whole file, or one entry of a Python mutant table.
BLOCK, ENTRY = 'block_sha256', 'entry_sha256'
WORKFLOWS = '.github/workflows'
MUTATION_MARK = re.compile(r'^echo "== mutation \(([a-z]+)\)', re.M)
BLOCK_END = '[ "$mutations_run" -gt 0 ]'
PY_MUTANTS = 'tests/roadmap/mutation-map/mutants.py'


def register(root):
    """Ordered (id, status) rows of the requirement register (assurance/register/<ID>.md)."""
    return [(r['id'], r['status']) for r in register_data.load(root)]


def mutate_sh_labels(root):
    return set(re.findall(r'^echo "== mutation \(([a-z]+)\)', (root / MUTATE_SH).read_text(), re.M))


def sha256(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def git(root, *args):
    """Standard output of `git ARGS` in ROOT, or None if git rejects them."""
    done = subprocess.run(['git', '-C', str(root), *args], capture_output=True, check=False)
    return done.stdout if done.returncode == 0 else None


def source(root, rel, at=None):
    """The bytes of the file REL in the working tree, or at the commit AT; None without such a file."""
    if at is not None:
        return git(root, 'cat-file', 'blob', f'{at}:{rel}')
    return (root / rel).read_bytes() if (root / rel).is_file() else None


def mutation_blocks(root, at=None):
    """label -> sha256 of the text of that mutation in scripts/mutate.sh (marker to the next)."""
    text = (source(root, MUTATE_SH, at) or b'').decode()
    marks = list(MUTATION_MARK.finditer(text))
    end = text.find(BLOCK_END)
    blocks = {}
    for i, mark in enumerate(marks):
        stop = marks[i + 1].start() if i + 1 < len(marks) else (end if end > mark.start() else len(text))
        blocks[mark.group(1)] = sha256(text[mark.start():stop])
    return blocks


def syntax(node):
    """The syntax NODE as text, without positions and comments. Unlike `ast.dump`, whose output
    depends on the Python version, it leaves out every empty field and is ASCII."""
    if isinstance(node, ast.AST):
        fields = [f'{name}={syntax(value)}' for name, value in ast.iter_fields(node)
                  if value != [] and (value is not None or isinstance(node, ast.Constant) and name == 'value')]
        return f'{type(node).__name__}({", ".join(fields)})'
    if isinstance(node, list):
        return f'[{", ".join(map(syntax, node))}]'
    return ascii(node)


def drop_docstrings(module):
    for node in ast.walk(module):
        if (isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef))
                and ast.get_docstring(node, clean=False) is not None):
            del node.body[0]


def words(node):
    """How often each string, and each word in a string, occurs as a constant below NODE."""
    found = Counter()
    for n in ast.walk(node):
        if isinstance(n, ast.Constant) and isinstance(n.value, str):
            found.update({n.value, *re.findall(r'[\w.-]+', n.value)})
    return found


def entry_digests(text, names):
    """name -> digest, for those designated mutants NAMES of the Python source TEXT that are one entry
    of a mutant table: a module-level assignment of a dictionary literal with string literal keys only.

    The digest covers the entry, the table it is in, and the harness: the rest of the module, from
    which the entries of the other designated mutants are left out. An entry stays in the harness
    if anything outside it names it, since another mutant may then be built from it, or if it binds
    a name (`:=`). A name with no entry or with several, or whose entry reads a mutant table, has no
    digest here; its caller binds it to the whole file. The modules that the file imports are not covered.
    """
    try:
        module = ast.parse(text)
    except (SyntaxError, ValueError):
        return {}
    drop_docstrings(module)
    entries, count, tables = {}, Counter(), set()
    for index, node in enumerate(module.body):
        table = node.value if isinstance(node, (ast.Assign, ast.AnnAssign)) else None
        if not isinstance(table, ast.Dict):
            continue
        keys = [k.value if isinstance(k, ast.Constant) else None for k in table.keys]
        count.update(k for k in keys if isinstance(k, str))
        if all(isinstance(k, str) for k in keys):
            entries.update((k, (index, table, value)) for k, value in zip(keys, table.values) if k in names)
        if names & set(keys):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            tables.update(n.id for target in targets for n in ast.walk(target) if isinstance(n, ast.Name))
    entries = {name: entry for name, entry in entries.items() if count[name] == 1
               and not any(isinstance(n, ast.Name) and n.id in tables for n in ast.walk(entry[2]))}
    everywhere = words(module)
    digests = {name: [name, index, syntax(value)] for name, (index, _, value) in entries.items()}
    private = {name for name, (_, _, value) in entries.items()
               if everywhere[name] == 1 + words(value)[name]
               and not any(isinstance(n, ast.NamedExpr) for n in ast.walk(value))}
    for table in {id(table): table for _, table, _ in entries.values()}.values():
        kept = [(k, v) for k, v in zip(table.keys, table.values) if k.value not in private]
        table.keys, table.values = [k for k, _ in kept], [v for _, v in kept]
    harness = syntax(module)
    return {name: sha256(json.dumps([*entry, harness])) for name, entry in digests.items()}


def file_bindings(path, data, names):
    """name -> the binding of each mutant NAMES of the file PATH with the content DATA (or None)."""
    digests = entry_digests(data, names) if data is not None and path.endswith('.py') else {}
    whole = {BLOCK: None if data is None else sha256(data)}
    return {name: {ENTRY: digests[name]} if name in digests else whole for name in names}


def names_by_path(keys):
    """path -> the names of the fixture-local mutants KEYS (`<path>#<name>`) that it defines."""
    paths = {}
    for k in keys:
        path, name = k.rsplit('#', 1)
        paths.setdefault(path, set()).add(name)
    return paths


def mutant_blocks(root, fixture, at=None):
    """Ledger key -> what its kill is bound to, `{BLOCK or ENTRY: digest}`, in the working tree or at
    the commit AT: every mutate.sh mutation, and the designated fixture mutants FIXTURE."""
    blocks = {label: {BLOCK: digest} for label, digest in mutation_blocks(root, at).items()}
    for path, names in names_by_path(fixture).items():
        for name, binding in file_bindings(path, source(root, path, at), names).items():
            blocks[mutant_key(path, name)] = binding
    return blocks


def map_fixture_keys(root):
    """The ledger keys of the fixture-local mutants the committed map designates (`kills`)."""
    data = json.loads((root / MAP).read_text())
    return {mutant_key(m['path'], m['name']) for entry in data['requirements'].values()
            for m in entry.get('mutants', []) if m['path'] not in (MUTATE_SH, PY_MUTANTS)}


def ci_names(root, rel):
    """Whether a workflow file under .github/workflows names the repository path REL."""
    pattern = re.compile(r'(?<![\w/.-])' + re.escape(rel) + r'(?![\w/.-])')
    workflows = root / WORKFLOWS
    return workflows.is_dir() and any(pattern.search(p.read_text(encoding='utf-8', errors='replace'))
                                      for p in sorted(workflows.glob('*.yml')))


def kill_target_exists(root, kind, target):
    """A diff example, a root-package proof module, or a script a CI step runs (any fixture's check)."""
    if kind == 'diff':
        return bool(re.fullmatch(r'[a-zA-Z0-9_-]+', target)) and (root / 'examples' / target / f'{target}.zig').is_file()
    if kind == 'check':
        return (bool(re.fullmatch(r'(?:tests|scripts)(?:/[\w.-]+)+', target)) and '..' not in target.split('/')
                and (root / target).is_file() and ci_names(root, target))
    return bool(re.fullmatch(r'\w+(\.\w+)+', target)) and (root / (target.replace('.', '/') + '.lean')).is_file()


def recorded_binding(entry):
    return {field: entry[field] for field in (BLOCK, ENTRY) if field in entry}


def check_kills(root, kills, designated, blocks, problems, gaps):
    """Every designated mutant outside mutants.py needs a current recorded kill by an existing regression."""
    if not isinstance(kills, dict) or kills.get('schema') != KILLS_SCHEMA or not isinstance(kills.get('mutants'), dict):
        problems.append(f'{KILLS}: expected schema {KILLS_SCHEMA!r} with a mutants object')
        return
    entries = kills['mutants']
    for name in sorted(entries.keys() - blocks.keys()):
        problems.append(f'{KILLS}: kill recorded for {name}, which is no longer a designated mutant')
    for name in sorted(designated):
        entry, where = entries.get(name), f'{KILLS}: {name}'
        if entry is None:
            problems.append(f'{where}: designated mutant has no recorded kill')
            continue
        entry = entry if isinstance(entry, dict) else {}
        by, bound = entry.get('killed_by'), recorded_binding(entry)
        unrecorded = len(bound) == 1 and entry.keys() - bound.keys() == {'unrecorded'} and isinstance(entry['unrecorded'], str)
        if unrecorded:
            gaps.append(f'{name}: {entry["unrecorded"]}')
        elif (len(bound) != 1 or entry.keys() - bound.keys() != {'killed_by'} or not isinstance(by, dict) or set(by) != {'kind', 'target'}
                or by['kind'] not in KILL_KINDS or not isinstance(by['target'], str)):
            problems.append(f'{where}: needs killed_by {{kind: {"|".join(KILL_KINDS)}, target}} and {BLOCK} or {ENTRY}')
            continue
        elif not kill_target_exists(root, by['kind'], by['target']):
            problems.append(f'{where}: killing {by["kind"]} regression {by["target"]!r} does not exist')
            continue
        current = blocks.get(name, {})
        if bound.keys() == {BLOCK} and current.keys() == {ENTRY}:
            problems.append(f'{where}: recorded with {BLOCK}, but the mutant is bound to its entry ({ENTRY}); '
                            '`kills rebind`, or rerun it and `kills record`')
        elif bound != current:
            problems.append(f'{where}: unrecorded entry is for a different version of the mutation' if unrecorded else
                            f'{where}: kill recorded for a different version of the mutation; rerun it and `kills record`')


def shard_labels(root):
    return set((root / SHARDS).read_text().split())


def py_mutant_names(root):
    """Keys of the module-level `MUTANTS = {...}` literal, however they are written."""
    for node in ast.parse((root / PY_MUTANTS).read_text()).body:
        if (isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict)
                and any(isinstance(t, ast.Name) and t.id == 'MUTANTS' for t in node.targets)):
            return {k.value for k in node.value.keys if isinstance(k, ast.Constant) and isinstance(k.value, str)}
    raise ValueError(f'{PY_MUTANTS}: no MUTANTS dictionary literal')


def repo_file(root, rel, where, problems):
    """Text of a repository-relative file, or None after recording a problem."""
    if not isinstance(rel, str) or not rel or rel.startswith('/') or '..' in Path(rel).parts:
        problems.append(f'{where}: path must be repository-relative: {rel!r}')
        return None
    path = root / rel
    if not path.is_file():
        problems.append(f'{where}: missing file {rel}')
        return None
    return path.read_text(encoding='utf-8', errors='replace')


def check_entry(root, rid, entry, problems, labels):
    """Validate one entry; return (declared categories, tests, mutants, mutant categories).

    Malformed parts are recorded as problems and returned empty, so callers never iterate them.
    """
    fields = ('categories', 'negative_tests', 'mutants')
    if (not isinstance(entry, dict) or set(entry) - {*fields, 'note'}
            or any(not isinstance(entry.get(f, []), list) for f in fields)):
        problems.append(f'{rid}: entry must be an object with categories/negative_tests/mutants lists and a note')
        return [], [], [], set()
    declared = entry.get('categories', [])
    if any(c not in CATEGORIES for c in declared) or len(set(declared)) != len(declared):
        problems.append(f'{rid}: categories must be distinct names from {", ".join(CATEGORIES)}')
        declared = []
    tests, mutants = entry.get('negative_tests', []), entry.get('mutants', [])
    for i, test in enumerate(tests):
        where = f'{rid}: negative_tests[{i}]'
        if (not isinstance(test, dict) or set(test) != {'path', 'anchor'}
                or not isinstance(test['anchor'], str) or not test['anchor']):
            problems.append(f'{where}: needs exactly a path and a nonempty anchor')
            continue
        text = repo_file(root, test['path'], where, problems)
        if text is not None and test['anchor'] not in text:
            problems.append(f'{where}: anchor {test["anchor"]!r} not in {test["path"]}')
    found, seen, valid = set(), set(), []
    for i, mutant in enumerate(mutants):
        where = f'{rid}: mutants[{i}]'
        if (not isinstance(mutant, dict) or not {'name', 'path', 'category'} <= set(mutant) <= {'name', 'path', 'category', 'anchor'}
                or any(not isinstance(mutant[k], str) or not mutant[k] for k in ('name', 'path', 'category'))):
            problems.append(f'{where}: needs name, path, category and optional anchor')
            continue
        valid.append(mutant)
        key = (mutant['path'], mutant['name'])
        if key in seen:
            problems.append(f'{where}: duplicate mutant {mutant["name"]}')
        seen.add(key)
        if mutant['category'] not in MUTANT_CATEGORIES:
            problems.append(f'{where}: unknown category {mutant["category"]!r}')
        else:
            found.add(mutant['category'])
        text = repo_file(root, mutant['path'], where, problems)
        if text is None:
            continue
        name = mutant['name']
        if mutant['path'] == MUTATE_SH:
            if name not in labels['mutate.sh'] or name not in labels['shards']:
                problems.append(f'{where}: {MUTATE_SH} has no sharded mutation ({name})')
        elif mutant['path'] == PY_MUTANTS:
            if name not in labels['python']:
                problems.append(f'{where}: {PY_MUTANTS} has no mutant {name}')
        elif 'anchor' in mutant:
            if not isinstance(mutant['anchor'], str) or not mutant['anchor'] or mutant['anchor'] not in text:
                problems.append(f'{where}: anchor {mutant.get("anchor")!r} not in {mutant["path"]}')
        elif f"'{name}'" not in text and f'"{name}"' not in text:
            problems.append(f'{where}: no mutant named {name!r} in {mutant["path"]}')
    return declared, tests, valid, found


def analyze(root=ROOT, data=None, kills=None):
    """Return the coverage report; report['problems'] is empty iff the map passes."""
    root = Path(root)
    if data is None:
        data = json.loads((root / MAP).read_text())
    if kills is None and (root / KILLS).is_file():
        kills = json.loads((root / KILLS).read_text())
    problems = []
    if not isinstance(data, dict) or data.get('schema') != SCHEMA or not isinstance(data.get('requirements'), dict):
        return {'problems': [f'{MAP}: expected schema {SCHEMA!r} with a requirements object']}
    rows = register(root)
    status = dict(rows)
    entries = data['requirements']
    for rid in [r for r, _ in rows if r not in entries]:
        problems.append(f'{rid}: register ID missing from {MAP}')
    for rid in [r for r in entries if r not in status]:
        problems.append(f'{rid}: not a register ID')
    labels = {'mutate.sh': mutate_sh_labels(root), 'shards': shard_labels(root), 'python': py_mutant_names(root)}
    by_category = {c: [] for c in MUTANT_CATEGORIES}
    mapped = {MUTATE_SH: set(), PY_MUTANTS: set()}
    fixture, complete_keys = set(), []
    gaps = []
    for rid, _ in rows:
        entry = entries.get(rid)
        if entry is None:
            continue
        declared, tests, mutants, found = check_entry(root, rid, entry, problems, labels)
        for m in mutants:
            if m['category'] in by_category:
                by_category[m['category']].append(f'{rid}:{m["name"]}')
            if m['path'] in mapped:
                mapped[m['path']].add(m['name'])
            else:
                fixture.add(mutant_key(m['path'], m['name']))
            if status[rid] == 'complete' and m['path'] != PY_MUTANTS:
                complete_keys.append((rid, m['name'] if m['path'] == MUTATE_SH else mutant_key(m['path'], m['name'])))
        missing = [c for c in declared if c not in found]
        lacks = [what for what, items in (('negative tests', tests), ('designated mutants', mutants)) if not items]
        if missing:
            lacks.append('mutants for ' + ', '.join(missing))
        if not lacks:
            continue
        if status[rid] == 'complete':
            problems.append(f'{rid}: complete row lacks ' + '; '.join(lacks))
        else:
            gaps.append({'id': rid, 'status': status[rid], 'lacks': lacks})
    for path, names in ((MUTATE_SH, labels['mutate.sh']), (PY_MUTANTS, labels['python'])):
        for name in sorted(names - mapped[path]):
            problems.append(f'{path}: mutation {name} is mapped to no register ID')
    kill_gaps = []
    check_kills(root, kills, mapped[MUTATE_SH] | fixture, mutant_blocks(root, fixture), problems, kill_gaps)
    # A complete row's mutants detect the wrong behaviour only if a run killed each one.
    ledger = kills.get('mutants') if isinstance(kills, dict) and isinstance(kills.get('mutants'), dict) else {}
    for rid, k in complete_keys:
        if isinstance(ledger.get(k), dict) and 'unrecorded' in ledger[k]:
            problems.append(f'{rid}: complete row relies on mutant {k}, whose kill is unrecorded')
    for category in CATEGORIES:
        if not by_category[category]:
            problems.append(f'category {category}: no designated mutant in the map')
    return {'problems': problems, 'categories': by_category, 'gaps': gaps,
            'complete': [r for r, s in rows if s == 'complete'], 'requirements': len(rows), 'kill_gaps': kill_gaps}


def read_kill_log(path):
    """label -> (status, kind, target) from a mutate.sh AIR2LEAN_MUTATION_KILL_LOG."""
    log = {}
    for number, line in enumerate(Path(path).read_text().splitlines(), 1):
        parts = line.split()
        if len(parts) != 4 or parts[1] not in ('killed', 'survived') or parts[2] not in KILL_KINDS:
            raise ValueError(f'{path}:{number}: expected "<label> killed|survived diff|proof <target>"')
        log[parts[0]] = tuple(parts[1:])
    if not log:
        raise ValueError(f'{path}: no mutation was run')
    return log


def past_contents(root, rel):
    """Every content that the file REL had at an ancestor of HEAD, the newest first."""
    log = git(root, 'log', '--full-history', '-m', '--raw', '--no-abbrev', '--no-renames', '--format=', 'HEAD', '--', rel)
    blobs = dict.fromkeys(line.split()[3] for line in (log or b'').decode().splitlines() if line.startswith(':'))
    return [data for data in (git(root, 'cat-file', 'blob', blob) for blob in blobs if set(blob) != {'0'}) if data is not None]


def rebind(root, mutants):
    """Give each whole-file record in MUTANTS of a mutant that is now bound to its entry that binding, if
    the file content it was recorded for has the entry and the harness of the working tree. Return the
    names of the records converted and of those left stale."""
    done, left = [], []
    fixture = map_fixture_keys(root)
    blocks = mutant_blocks(root, fixture)
    old = {k for k in fixture if ENTRY in blocks[k] and 'killed_by' in mutants.get(k, {}) and BLOCK in mutants[k]}
    designated = names_by_path(fixture)
    for path, names in names_by_path(old).items():
        data = source(root, path)
        contents, then = {sha256(data): data}, {}
        if any(mutants[mutant_key(path, name)][BLOCK] not in contents for name in names):
            contents.update((sha256(data), data) for data in past_contents(root, path))
        for name in sorted(names):
            k = mutant_key(path, name)
            recorded = mutants[k][BLOCK]
            if recorded not in then:
                then[recorded] = file_bindings(path, contents.get(recorded), designated[path])
            if then[recorded][name] == blocks[k]:
                mutants[k] = {'killed_by': mutants[k]['killed_by'], **blocks[k]}
                done.append(k)
            else:
                left.append(k)
    return done, left


def write_ledger(path, ledger):
    ledger['mutants'] = dict(sorted(ledger['mutants'].items()))
    path.write_text(json.dumps(ledger, indent=2) + '\n')


def kills_command(args):
    path = args.root / KILLS
    ledger = json.loads(path.read_text()) if path.is_file() else {'schema': KILLS_SCHEMA, 'mutants': {}}
    if args.kills_command == 'rebind':
        done, left = rebind(args.root, ledger['mutants'])
        if done:
            write_ledger(path, ledger)
        for name in left:
            print(f'error: {name}: the recorded version differs, or is not in the history; rerun it', file=sys.stderr)
        print(f'kills rebind: {len(done)} records now bound to their entry, {len(left)} stale')
        return 1 if left else 0
    fixture = map_fixture_keys(args.root)
    log, blocks = read_kill_log(args.log), mutant_blocks(args.root, fixture)
    problems = [f'{name}: survived (ran {kind} {target})' for name, (status, kind, target) in sorted(log.items())
                if status != 'killed']
    problems += [f'{name}: not a {MUTATE_SH} mutation or a designated fixture mutant'
                 for name in sorted(log.keys() - blocks.keys())]
    problems += [f'{name}: killing {kind} regression {target!r} does not exist'
                 for name, (status, kind, target) in sorted(log.items())
                 if status == 'killed' and not kill_target_exists(args.root, kind, target)]
    if args.kills_command == 'verify':
        for name, (status, kind, target) in sorted(log.items()):
            entry = ledger['mutants'].get(name)
            if (status == 'killed' and name in blocks and 'unrecorded' not in (entry or {})
                    and (entry is None or entry['killed_by'] != {'kind': kind, 'target': target})):
                problems.append(f'{name}: killed by {kind} {target}, ledger records {entry and entry["killed_by"]}')
    elif not problems:
        if args.at is not None:
            commit = git(args.root, 'rev-parse', '--verify', '--quiet', '--end-of-options', f'{args.at}^{{commit}}')
            if commit is None:
                raise ValueError(f'--at {args.at}: no such commit')
            then = mutant_blocks(args.root, fixture, commit.decode().strip())
            changed = sorted(name for name in log if then.get(name) != blocks[name])
            problems = [f'{name}: changed since {args.at}; not recorded, rerun it' for name in changed]
            log = {name: kill for name, kill in log.items() if name not in changed}
        for name, (_, kind, target) in log.items():
            ledger['mutants'][name] = {'killed_by': {'kind': kind, 'target': target}, **blocks[name]}
        if log:
            write_ledger(path, ledger)
            print(f'kills record: {len(log)} kills recorded')
    for problem in problems:
        print(f'error: {problem}', file=sys.stderr)
    if not problems and args.kills_command == 'verify':
        print(f'kills verify: {len(log)} mutations killed')
    return 1 if problems else 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    sub = parser.add_subparsers(dest='command', required=True)
    check = sub.add_parser('check', help='validate the map and report per-category coverage gaps')
    check.add_argument('--root', type=Path, default=ROOT)
    check.add_argument('--json', action='store_true', help='print the report as JSON')
    kills = sub.add_parser('kills', help='record or verify which regression kills each designated mutant')
    kills.add_argument('kills_command', choices=('record', 'verify', 'rebind'))
    kills.add_argument('--root', type=Path, default=ROOT)
    kills.add_argument('--log', type=Path, help='AIR2LEAN_MUTATION_KILL_LOG of a mutate.sh or fixture-check run')
    kills.add_argument('--at', metavar='COMMIT', help='record: the commit on which the log was made (default: the working tree)')
    args = parser.parse_args(argv)
    if args.command == 'kills':
        if (args.log is None) != (args.kills_command == 'rebind'):
            kills.error('record and verify need --log; rebind takes none')
        if args.at is not None and args.kills_command != 'record':
            kills.error('--at belongs to record')
    try:
        if args.command == 'kills':
            return kills_command(args)
        report = analyze(args.root)
    except (OSError, ValueError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for category, mutants in report.get('categories', {}).items():
            ids = sorted({m.split(':', 1)[0] for m in mutants})
            print(f'{category}: {len(mutants)} mutants' + (f' ({", ".join(ids)})' if ids else ''))
        for gap in report.get('gaps', []):
            print(f'gap {gap["id"]} ({gap["status"]}): ' + '; '.join(gap['lacks']))
        for gap in report.get('kill_gaps', []):
            print(f'kill gap {gap}')
        for problem in report['problems']:
            print(f'error: {problem}', file=sys.stderr)
        if not report['problems']:
            print(f'mutation map ok: {report["requirements"]} register IDs; '
                  f'{len(report["complete"])} complete rows have negative tests and designated mutants')
    return 1 if report['problems'] else 0


if __name__ == '__main__':
    sys.exit(main())
