#!/usr/bin/env python3
"""Theorem inventory: each headline theorem, its scope and domain, and its current check result.

assurance/theorem-list.json (committed) lists each theorem (Lean name, module, example, scope
class, domain). assurance/theorem-inventory.json is the whole-tree generated file (assurance/
generated.json, docs/ci.md#whole-tree-generated-files): that list plus the guarded `lake build`
runs that checked it, which `plan` derives from the list and `record` stores. It and
docs/theorem-inventory.md (docs/theorem-inventory.template.md with the table filled in) are
never committed: `scripts/generated.py materialize` supplies them, and every reader fails
closed when they are missing. A theorem must be checked against
the translation of every Zig version/target that its example supports (`translations`):
`tests/golden/<v>/<ex>/Gen-<os>.lean`, else `tests/golden/<v>/<ex>/Gen.lean`, else the
committed `Proofs/<Ex>/Gen.lean` (the rule of scripts/check.sh); a theorem whose entry names
`gen` against that retained translation (`retained`) and, when it is a public Open interface
module, against each Open case its module instantiates (`open_translations`). The theorem's
module checks its own public translation. Every other translation is checked by the theorem's
case theorem in `M`Cases (`M` its module), which is derived from the names alone and never
listed (`derived_case`, `case_result`: the same statement over that case's own committed module,
in a block that names no other case's translation; its build is the result). A missing case
theorem is an error: no module is ever built against another translation than its own.
`open_case_errors` checks every Open case of every module of scripts/gen-integrity.py
`OPEN_INSTANCES`, listed theorems or not. A run result is current only while the translation
file and every `Proofs` source the module imports have the hashes the run recorded.

`check` (default) fails when a listed theorem is missing from its module, has no current
successful run for a required translation, has an all-schedules scope without a statement
over every fuel and oracle, names a `completes` witness that does not show a completed run of
the same program, when a document or Lean doc comment says "every schedule" of a
theorem whose scope is narrower, when a theorem of a proved-examples table is not listed,
or when docs/theorem-inventory.md is stale. `check --list` checks the list alone, with no
generated file. `write` regenerates the document from its template. `record` adds a
build-guard report of a planned `lake build` to the inventory, after scripts/gen-integrity.py
attests that each translation file it records is a fresh translation of its committed AIR. See
docs/theorem-inventory.md.
"""
from __future__ import annotations

import argparse
import functools
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIST = Path('assurance/theorem-list.json')
INVENTORY = Path('assurance/theorem-inventory.json')
TEMPLATE = Path('docs/theorem-inventory.template.md')
DOC = Path('docs/theorem-inventory.md')
MATERIALIZE = 'run python3 scripts/generated.py materialize (whole-tree generated file, not committed)'
BEGIN, END = '<!-- BEGIN theorem-inventory -->', '<!-- END theorem-inventory -->'
SCOPES = ('single-step', 'single-schedule', 'bounded-schedules', 'fair-schedules', 'all-schedules', 'sequential')
# Host keys of the translation files (`Gen-<target>.lean`, as scripts/check.sh selects them).
TARGETS = ('linux', 'darwin', 'linux-aarch64')
# Documents whose claims are checked against the scopes. Lean doc comments of listed theorems
# are checked too.
CLAIM_DOCS = ('README.md', 'PLAN.md', 'docs/proofs.md', 'docs/vector-proofs.md',
              'docs/rwlock-contracts.md', 'docs/std-models.md')
ALL_SCHEDULES_RE = re.compile(
    r'(?i)\b(?:every|all|any|no)\s+(?:schedules?|oracles?)\b|all-schedules|over all schedules')
# Proved-example tables: (document, heading, module of a row that names no file). Every theorem
# a row names must be listed.
LISTINGS = (('docs/proofs.md', '## Proved examples', None),
            ('docs/vector-proofs.md', '# Checked vector addition proofs', 'Proofs.Vectors.Proofs'))
TICK_RE = re.compile(r'`([^`]+)`')
DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*'
                     r'theorem\s+([^\s(:{\[]+)')
PROFILE_PREFIX = '-- air2lean-profile: '


def sibling(script: str):
    spec = importlib.util.spec_from_file_location('inventory_' + script[:-3].replace('-', '_'),
                                                  Path(__file__).resolve().with_name(script))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module  # a dataclass looks its module up there
    spec.loader.exec_module(module)
    return module


DEPS = sibling('lean-deps.py')
# The case API (`case_api`, `open_module`) and the Open case matrix (`OPEN_INSTANCES`).
GI = functools.cache(lambda: sibling('gen-integrity.py'))
# The parser of a statement's binders and premises (`telescope`).
PREMISES = functools.cache(lambda: sibling('premises.py'))


class Error(Exception):
    pass


@functools.lru_cache(maxsize=None)
def _sha256(path: Path, mtime_ns: int, size: int) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256(path: Path) -> str:
    info = path.stat()
    return _sha256(path, info.st_mtime_ns, info.st_size)


def module_path(module: str) -> Path:
    return Path(*module.split('.')).with_suffix('.lean')


def gen_module(example: str) -> str:
    return f'Proofs.{family_name(example)}.Gen'


def family_name(example: str) -> str:
    """The namespace and `Proofs/` directory of an example (scripts/gen-integrity.py `case_api`)."""
    return example[0].upper() + example[1:]


def canonical_example(module: str) -> str | None:
    """Only an example's exact canonical translation owns its short inventory key."""
    return module.split('.')[1].lower() if canonical_gen(module) else None


class CommandParser(argparse.ArgumentParser):
    def error(self, message):
        raise Error(message)


def argument_parser(root: Path = ROOT):
    """The executable inventory CLI."""
    p = CommandParser(description=__doc__.split('\n\n')[0])
    p.add_argument('--root', type=Path, default=root)
    sub = p.add_subparsers(dest='cmd')
    ck = sub.add_parser('check')
    ck.add_argument('--list', action='store_true', help='check the committed list alone (no generated file)')
    sub.add_parser('write')
    rc = sub.add_parser('record')
    rc.add_argument('--run', required=True)
    rc.add_argument('--zig', required=True)
    rc.add_argument('--target', choices=TARGETS, default='linux')
    rc.add_argument('--guard-report', type=Path, required=True)
    rc.add_argument('--guard-log', type=Path, required=True)
    return p


class BuildCommand:
    """A recorded `lake build` of explicit modules (`parse_build_command`)."""
    def __init__(self, lake, modules, lake_args=()):
        self.lake, self.modules, self.lake_args = lake, modules, lake_args

    def invocation(self, lake: Path) -> list[str]:
        """Reconstruct supported semantics with an explicitly selected local producer."""
        return [str(lake), *self.lake_args]

    def renewal(self, lake: Path) -> list[str]:
        """Fresh renewal permits rebuilding; historical recording keeps captured policy."""
        return [arg for arg in self.invocation(lake) if arg != '--no-build']


def parse_build_command(root: Path, command: list[str], *, lake: str | None = None) -> BuildCommand:
    """Supported build targets, under the trusted local runtime.

    Command spelling identifies the supported producer position, not the authenticity of
    a historical executable. Lake's root-preserving subset follows the pinned Lake CLI;
    workspace/configuration changes, unknown options and implicit default targets fail closed.
    """
    if not isinstance(command, list) or not command or any(not isinstance(arg, str) for arg in command):
        raise Error('malformed recorded build command')
    if not (command[0] == 'lake' or (lake is not None and command[0] == lake)):
        raise Error('unsupported build producer: expected direct Lake')
    lake, lake_args = command[0], command[1:]
    # These alter hashing, reporting, failure thresholds or cache/build policy, never
    # the selected workspace/configuration. Lake processes options among targets too.
    flags = {'--rehash', '-H', '--quiet', '-q', '--verbose', '-v', '--text', '--json', '-J',
             '--ansi', '--no-ansi', '--wfail', '--iofail', '--no-build', '--no-cache',
             '--try-cache', '--offline'}
    levels = {'trace', 'info', 'information', 'warn', 'warning', 'error'}
    modules, build, index = [], False, 1
    while index < len(command):
        arg = command[index]
        if arg in flags:
            index += 1
            continue
        option, equals, value = arg.partition('=')
        if option in ('--log-level', '--fail-level'):
            if not equals:
                index += 1
                value = command[index] if index < len(command) else ''
            if value.lower() not in levels:
                raise Error(f'bad Lake log level {value!r}')
        elif arg.startswith('-'):
            raise Error(f'unsupported Lake option {arg!r}: expected a root-preserving build')
        elif not build:
            if arg != 'build':
                raise Error('unsupported Lake command: expected build with explicit modules')
            build = True
        else:
            modules.append(arg)
        index += 1
    if not build:
        raise Error('unsupported Lake command: expected build with explicit modules')
    if not modules or any(not isinstance(m, str) or not DEPS.MODULE_NAME.fullmatch(m) for m in modules):
        raise Error('build requires explicit Lean module or library names')
    return BuildCommand(lake, modules, lake_args)


def selected_lake(root: Path) -> Path:
    """The physical pinned toolchain, using CI's Elan lookup without invoking Lean/Lake."""
    pin = (root / 'lean-toolchain').read_text().strip()
    if not pin:
        raise Error('lean-toolchain is empty')
    try:
        result = subprocess.run(['elan', 'which', 'lake'], cwd=root,
                                env={**os.environ, 'ELAN_TOOLCHAIN': pin}, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise Error('cannot locate pinned Lean toolchain: ' + result.stderr.strip())
        entry = Path(result.stdout.strip())
        if not entry.is_absolute() or not entry.is_file():
            raise Error('Elan did not name an installed absolute Lake entry')
        lake = entry.resolve(strict=True)
        if not lake.is_file() or not os.access(lake, os.X_OK):
            raise Error('selected toolchain Lake is not executable: ' + str(lake))
        return lake
    except OSError as error:
        raise Error('cannot locate pinned Lean toolchain: ' + str(error)) from error


def producer_path(run: dict) -> str | None:
    """A structurally valid historical identity, without inspecting its file or release pin."""
    row = run.get('producer')
    if not isinstance(row, dict) or set(row) != {'path', 'sha256', 'bytes'}:
        return None
    path, digest, size = row['path'], row['sha256'], row['bytes']
    valid = (isinstance(path, str) and Path(path).is_absolute() and str(Path(path)) == path
            and '..' not in Path(path).parts and '\0' not in path
            and isinstance(digest, str) and re.fullmatch(r'[0-9a-f]{64}', digest) is not None
            and type(size) is int and size > 0)
    return path if valid else None


def producer_matches(root: Path, run: dict, build: BuildCommand) -> bool:
    """Historical identity only: never open another host's captured producer path."""
    path = producer_path(run)
    return (path is not None and build.lake == path
            and run.get('lean_toolchain_sha256') == sha256(root / 'lean-toolchain'))


def captured_producer(root: Path, report: dict, build: BuildCommand, lake: Path) -> dict:
    """Validate live selected bytes against the guard's actual producer capture at record time."""
    expected = {'path': str(lake), 'sha256': hashlib.sha256(lake.read_bytes()).hexdigest(),
                'bytes': lake.stat().st_size}
    if build.lake != str(lake):
        raise Error('build command must name the selected physical Lake explicitly')
    if report.get('schema') != 1 or report.get('requested_command') != report.get('command'):
        raise Error('guard command capture is missing or inconsistent')
    tools = report.get('tools')
    if not isinstance(tools, list):
        raise Error('guard producer capture is missing')
    if expected not in tools[:1]:
        raise Error('guard producer capture differs from selected Lake')
    pin = root / 'lean-toolchain'
    pin_row = {'path': str(pin.resolve()), 'sha256': sha256(pin), 'bytes': pin.stat().st_size}
    if pin_row not in report.get('pins', []):
        raise Error('guard toolchain pin is missing or stale')
    return expected


# ----------------------------------------------------------------------------- Lean sources

def declarations(text: str) -> dict[str, dict]:
    """Theorem full name -> statement (up to `:=`) and the doc comment right before it."""
    stack: list[tuple[str, str | None]] = []
    lines = text.splitlines()
    found: dict[str, dict] = {}
    for i, line in enumerate(lines):
        if m := re.match(r'^namespace\s+([\w.]+)\s*$', line):
            stack.append(('namespace', m.group(1)))
        elif m := re.match(r'^section(?:\s+([\w.]+))?\s*$', line):
            stack.append(('section', m.group(1)))
        elif m := re.match(r'^end(?:\s+([\w.]+))?\s*$', line):
            if stack:
                stack.pop()
        elif m := DECL_RE.match(line):
            ns = [name for kind, name in stack if kind == 'namespace']
            full = '.'.join([*ns, m.group(1)])
            statement = []
            for rest in lines[i:]:
                statement.append(rest.split(':=')[0])
                if ':=' in rest:
                    break
            doc = []
            j = i - 1
            while j >= 0 and lines[j].startswith('@['):
                j -= 1
            if j >= 0 and lines[j].rstrip().endswith('-/'):
                while j >= 0:
                    doc.insert(0, lines[j])
                    if lines[j].lstrip().startswith('/-'):
                        break
                    j -= 1
                if not doc[0].lstrip().startswith('/--'):
                    doc = []  # a module or section comment, not this theorem's
            found[full] = {'statement': '\n'.join(statement), 'doc': '\n'.join(doc), 'line': i + 1}
    return found


def all_schedules_statement(statement: str) -> bool:
    """`Sched.run env dispatch fuel o …` with `fuel` and `o` bound by the statement itself (the
    environment `env` is explicit: a bound variable or a literal)."""
    for m in re.finditer(r'Sched\.run\b', statement):
        args = _sched_args(statement, m.end(), 4)
        if len(args) < 4 or not re.fullmatch(r'\w+', args[2]) or not re.fullmatch(r'\w+', args[3]):
            continue
        fuel, oracle = args[2], args[3]
        if (re.search(r'[({]\s*' + fuel + r'\b[^:]*:\s*Nat\s*[)}]', statement) and
                re.search(r'[({][^:]*\b' + oracle + r'\b[^:]*:\s*Nat\s*→\s*Nat\s*[)}]', statement)):
            return True
    return False


def _sched_args(text: str, start: int, count: int) -> list[str]:
    """The next `count` whitespace-separated arguments after `start`, keeping brackets balanced."""
    args, depth, current = [], 0, ''
    for ch in text[start:]:
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            if depth == 0:
                break
            depth -= 1
        if ch.isspace() and depth == 0:
            if current:
                args.append(current)
                current = ''
                if len(args) == count:
                    break
            continue
        current += ch
    if current and len(args) < count:
        args.append(current)
    return args


def sched_programs(statement: str) -> set[str]:
    """Head identifiers of the programs run by `Sched.run env dispatch fuel o program mem`."""
    programs = set()
    for m in re.finditer(r'Sched\.run\b', statement):
        args = _sched_args(statement, m.end(), 5)
        if len(args) == 5 and (head := re.match(r'[(\s]*([\w.]+)', args[4])):
            programs.add(head.group(1))
    return programs


def completion_errors(thm: dict, decl: dict, listed: dict, decls: dict) -> list[str]:
    """An all-schedules theorem says nothing about runs that never complete (out of fuel is
    allowed). Its `completes` companion, if named, is a listed single- or bounded-schedule
    theorem of the same example whose statement shows a `Sched.run` of the same program with a
    successful result (`= some ...`): at least one schedule completes within its fuel."""
    name, companion = thm['name'], thm.get('completes')
    if companion is None:
        return []
    if thm['scope'] != 'all-schedules':
        return [f'{name}: `completes` is only for all-schedules theorems']
    other = listed.get(companion)
    if other is None or other['scope'] not in ('single-schedule', 'bounded-schedules') \
            or other['example'] != thm['example']:
        return [f'{name}: completion witness {companion} is not a listed single- or bounded-schedule '
                f'theorem of {thm["example"]}']
    statement = (decls.get(other['module']) or {}).get(companion, {}).get('statement', '')
    if not (sched_programs(statement) & sched_programs(decl['statement'])) or not re.search(r'=\s*some\b', statement):
        return [f'{name}: completion witness {companion} does not show a completed `Sched.run` of the same program']
    return []


def scope_label(row: dict) -> str:
    """The rendered scope: an all-schedules theorem without a completion witness is labelled so."""
    if row['scope'] == 'all-schedules' and not row.get('completes'):
        return 'all-schedules (no run shown to complete)'
    return row['scope']


def closure(root: Path, modules: list[str]) -> list[str]:
    """`Proofs` imports of the modules' sources, with the modules themselves."""
    seen: set[str] = set()
    todo = list(modules)
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = root / module_path(mod)
        if not path.is_file():
            raise Error(f'{mod}: no source file {module_path(mod)}')
        try:
            todo.extend(m for m in DEPS.imports(path) if m.startswith('Proofs.'))
        except ValueError as error:
            raise Error(str(error)) from error
    return sorted(seen)


def library_modules(root: Path) -> list[str]:
    return sorted('.'.join(p.relative_to(root).with_suffix('').parts)
                  for p in (root / 'Proofs').rglob('*.lean'))


def discover_modules(root: Path, modules: list[str], cache=None) -> list[str]:
    """Share source discovery only within an invocation."""
    whole_library = 'Proofs' in modules
    key = (root.resolve(), 'library') if whole_library else (root.resolve(), tuple(sorted(set(modules))))
    cache = {} if cache is None else cache
    if key not in cache:
        cache[key] = library_modules(root) if whole_library else closure(root, modules)
    return cache[key]


# ----------------------------------------------------------------------------- translations

def versions(root: Path) -> list[str]:
    data = json.loads((root / 'compatibility.json').read_text())
    return [v['version'] for v in data['zig']['versions']]


@functools.lru_cache(maxsize=None)
def golden_cases(root: Path) -> dict[str, list]:
    """scripts/gen-integrity.py `golden_cases` by example, enumerated once per invocation (`check`
    and `plan` clear it: a test or a caller may change the tree between invocations)."""
    found: dict[str, list] = {}
    for case in GI().golden_cases(root=root):
        found.setdefault(case.family, []).append(case)
    return found


def translations(root: Path, example: str) -> list[dict]:
    """The (version, target, translation file) of every golden case of `example`: the golden
    enumeration of scripts/gen-integrity.py (`golden_cases`), with the file its translation must
    equal (the committed `Proofs/<Ex>/Gen.lean` where it is the public translation)."""
    order = versions(root)
    result = []
    for case in golden_cases(root).get(example, []):
        if case.host not in TARGETS:
            raise Error(f'{example} {case.version}: golden host {case.host} is not one of {", ".join(TARGETS)}')
        result.append({'zig': case.version, 'target': case.host, 'gen': case.path})
    return sorted(result, key=lambda tr: (order.index(tr['zig']) if tr['zig'] in order else len(order),
                                          tr['zig'], TARGETS.index(tr['target'])))


@functools.lru_cache(maxsize=None)
def _is_translation(path: Path, mtime_ns: int, size: int) -> bool:
    with path.open('rb') as f:
        return f.readline().startswith(PROFILE_PREFIX.encode())


def is_translation(path: Path) -> bool:
    """A profile-bearing module, cached with the existing source-hash metadata key."""
    info = path.stat()
    return _is_translation(path, info.st_mtime_ns, info.st_size)


def retained(root: Path, gen: str) -> dict:
    """A theorem's own retained translation (`gen` in its entry: a generated module of `Proofs`
    other than its example's `Gen.lean`, such as a translation with an open interface), with the
    Zig version and target of its profile record."""
    first = (root / gen).read_text().split('\n', 1)[0]
    if not first.startswith(PROFILE_PREFIX):
        raise Error(f'{gen}: no `{PROFILE_PREFIX.strip()}` record on its first line')
    profile = json.loads(first[len(PROFILE_PREFIX):])['profile']
    triple = profile['target_triple']
    target = ('darwin' if 'macos' in triple else
              'linux-aarch64' if triple.startswith('aarch64') else 'linux')
    return {'zig': profile['zig_version'], 'target': target, 'gen': gen}


def open_translations(root: Path, thm: dict) -> list[dict]:
    """The Open interface cases a theorem over its family's public Open module must hold for: the
    Linux translation of each compiler of compatibility.json (scripts/gen-integrity.py
    `open_profiles`), but the versions that `OPEN_INSTANCES` names without its module's API. Each
    carries the namespace word of its case theorems (`contracts`)."""
    gi = GI()
    family = thm['example']
    if thm.get('gen') != gi.open_module(family):
        return []
    contracts, modules = gi.OPEN_INSTANCES.get(family, (None, {}))
    module = thm['module'].rsplit('.', 1)[-1]
    if module not in modules:
        raise Error(f'{thm["module"]} is over {thm["gen"]}, but scripts/gen-integrity.py OPEN_INSTANCES '
                    f'has no Open case instances of {module}')
    return [{'zig': version, 'target': 'linux', 'gen': gi.case_api(family, version, 'linux', 'Open')[0],
             'contracts': contracts} for version in versions(root) if version not in modules[module][1]]


def theorem_translations(root: Path, thm: dict) -> list[dict]:
    """The translations a theorem must hold for: its retained one and its Open cases, else its
    example's."""
    if thm.get('gen'):
        return [retained(root, thm['gen']), *open_translations(root, thm)]
    return translations(root, thm['example'])


def gen_key(thm: dict) -> str:
    """The key of a theorem's translation in a run's `gens`: the module of a retained
    translation, else the example."""
    return '.'.join(Path(thm['gen']).with_suffix('').parts) if thm.get('gen') else thm['example']


def canonical_gen(mod: str) -> bool:
    parts = mod.split('.')
    return len(parts) == 3 and parts[0] == 'Proofs' and parts[-1] == 'Gen'


def module_evidence_matches(root: Path, run: dict, module: str) -> bool:
    """A built module has its own current evidence."""
    path = module_path(module)
    source = root / path
    if not source.is_file():
        return False
    info = source.stat()
    example = canonical_example(module)
    if example is not None:
        recorded = run.get('gens', {}).get(example, {})
    elif module.endswith('.Gen') or _is_translation(source, info.st_mtime_ns, info.st_size):
        recorded = run.get('gens', {}).get(module, {})
    else:
        return run.get('sources', {}).get(module) == _sha256(source, info.st_mtime_ns, info.st_size)
    return (recorded.get('path') == str(path)
            and recorded.get('sha256') == _sha256(source, info.st_mtime_ns, info.st_size))


# ----------------------------------------------------------------------------- check

def load_list(root: Path) -> dict:
    return json.loads((root / LIST).read_text())


def load(root: Path) -> dict:
    """The generated inventory (the list and its runs). Missing, or generated from another list:
    an error naming the way to get a current one, never a silent skip."""
    path = root / INVENTORY
    if not path.is_file():
        raise Error(f'{INVENTORY} is missing: {MATERIALIZE}')
    inv, listed = json.loads(path.read_text()), load_list(root)
    if any(inv.get(key) != listed.get(key) for key in ('schema', 'scopes', 'theorems')):
        raise Error(f'{INVENTORY} was generated from a different {LIST}: {MATERIALIZE}')
    return inv


def prepare_run(root: Path, run: dict, discovered=None):
    """Parse and discover one candidate run; source evidence remains checked by each caller."""
    try:
        build = parse_build_command(root, run.get('command'), lake=producer_path(run))
        if not producer_matches(root, run, build):
            return None
        built = discover_modules(root, build.modules, discovered)
        if sorted(m for m in built if not m.endswith('.Gen')) != run.get('modules'):
            return None
        return build, built
    except Error:
        return None


def current_result(root: Path, inv: dict, thm: dict, tr: dict, decl_closure: list[str], prepared=None, discovered=None):
    """The id of a successful run whose recorded hashes match the current files, or None."""
    gen_sha = sha256(root / tr['gen'])
    prepared = {} if prepared is None else prepared
    discovered = {} if discovered is None else discovered
    for run_id, run in sorted(inv.get('runs', {}).items()):
        if run.get('outcome') != 'success' or run.get('exit_code') != 0:
            continue
        if thm['module'] not in run.get('modules', []):
            continue
        gen = run.get('gens', {}).get(gen_key(thm))
        if not gen or gen.get('path') != tr['gen'] or gen.get('sha256') != gen_sha:
            continue
        if run_id not in prepared:
            prepared[run_id] = prepare_run(root, run, discovered)
        if prepared[run_id] is None:
            continue
        if all(module_evidence_matches(root, run, mod) for mod in decl_closure):
            return run_id
    return None


CASE_NAMESPACE = 'CaseContracts'
# A case of scripts/gen-integrity.py `case_api`: `V<version>.H_<hex of the host>`.
CASE = r'V\d+_\d+_\d+\.H_[0-9a-f]+'


def translation_label(tr: dict) -> str:
    return f'{tr["zig"]}/{tr["target"]}' + (' Open case' if 'contracts' in tr else '')


def derived_case(thm: dict, tr: dict) -> dict | None:
    """The case theorem that checks translation `tr` of `thm`, by the names of the case family
    (scripts/gen-integrity.py `case_api`) alone: for `<Family>.<rest>` in module `M`, the theorem
    `<Family>.<contracts>.V<version>.H_<hex of the target>.<rest>` of `M`Cases, over that case's
    own committed module: `Proofs/<Family>/Gen/V<version>/H_<hex>/Gen.lean` (`CaseContracts`) for
    a golden case, or the Open case that `tr` names (`open_translations`). None when `tr` is the
    theorem's own public translation, which its module checks. The case theorem may be missing,
    which `case_result` reports."""
    example, family = thm['example'], family_name(thm['example'])
    if 'contracts' in tr:
        contracts, stream = tr['contracts'], 'Open'
    elif thm.get('gen') or tr['gen'] == f'Proofs/{family}/Gen.lean':
        return None
    else:
        contracts, stream = CASE_NAMESPACE, 'Gen'
    gen = GI().case_api(example, tr['zig'], tr['target'], stream)[0]
    namespace = GI().case_api(example, tr['zig'], tr['target'], contracts)[1]
    return {'name': f'{namespace}.{thm["name"].removeprefix(family + ".")}',
            'module': thm['module'] + 'Cases', 'example': example, 'scope': thm['scope'],
            'gen': gen, 'contracts': contracts, 'stream': stream}


def case_blocks(text: str, family: str, contracts: str) -> tuple[dict[str, str], str]:
    """The text of each case namespace `<Family>.<contracts>.<case>[.…]` of a case module, by case
    (from its `namespace` line to its `end` line, else to the next case namespace), and the text
    outside every case block."""
    starts = list(re.finditer(rf'^namespace ({family}\.{contracts}\.({CASE})\b[\w.]*)\s*$', text, re.M))
    found: dict[str, str] = {}
    outside, pos = [], 0
    for i, m in enumerate(starts):
        limit = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        close = re.compile(rf'^end {re.escape(m.group(1))}\s*$', re.M).search(text, m.end(), limit)
        end = close.end() if close else limit
        found[m.group(2)] = found.get(m.group(2), '') + text[m.start():end]
        outside.append(text[pos:m.start()])
        pos = end
    return found, ''.join(outside) + text[pos:]


def foreign_references(block: str, family: str, stream: str, case: str | None) -> list[str]:
    """The names in a case block of another case's translation (`<Family>.Gen.<case>`,
    `<Family>.Open.<case>`; with `case` None, of any case) or, in an Open case, of the public
    Open module."""
    bad = {m.group(0) for m in re.finditer(rf'\b{family}\.(Gen|Open)\.({CASE})\b', block)
           if (m.group(1), m.group(2)) != (stream, case)}
    if stream == 'Open':
        bad |= {m.group(0) for m in re.finditer(rf'\b{family}\.Open\b(?!\.V\d)', block)}
    return sorted(bad)


def case_module_problems(root: Path, module: str, example: str, contracts: str, version: str,
                         host: str, stream: str, public: str, discovered: dict) -> list[str]:
    """A case module checks only its own translation, the case (`version`, `host`) of `stream`
    (scripts/gen-integrity.py `case_api`): it imports that translation and not the public one
    `public` (the case theorem's text could name its declarations), and the case's block opens
    the translation's namespace and names no other translation. The text outside the case
    blocks (imports aside) is shared by every case, so it names no case's translation. Shared
    within an invocation through `discovered`."""
    key = ('case module', root, module, contracts, version, host, stream, public)
    if key not in discovered:
        discovered[key] = _case_module_problems(root, module, example, contracts, version, host,
                                                stream, public, discovered)
    return discovered[key]


def _case_module_problems(root, module, example, contracts, version, host, stream, public, discovered):
    path = root / module_path(module)
    if not path.is_file():
        return [f'no {module_path(module)}']
    text = path.read_text()
    family = family_name(example)
    gen, namespace = GI().case_api(example, version, host, stream)
    case = namespace.removeprefix(f'{family}.{stream}.')
    blocks, outside = case_blocks(text, family, contracts)
    block = blocks.get(case)
    if block is None:
        return [f'{module_path(module)} has no case block `namespace {family}.{contracts}.{case}`']
    problems = [] if re.search(rf'^open\s(?:.*\s)?{re.escape(namespace)}(?![\w.])', block, re.M) else [
        f'the case block of {module} does not open its own translation {namespace}']
    problems += [f'the case block of {module} names {ref}, which is not its own translation'
                 for ref in foreign_references(block, family, stream, case)]
    shared = re.sub(r'^import\s.*$', '', outside, flags=re.M)
    problems += [f'{module} names {ref} outside its case blocks'
                 for ref in foreign_references(shared, family, stream, None)]
    try:
        mods = discover_modules(root, [module], discovered)
    except Error as error:
        return problems + [str(error)]
    own = '.'.join(Path(gen).with_suffix('').parts)
    if own not in mods:
        problems.append(f'{module} does not import {own}')
    if public in mods:
        problems.append(f'{module} imports the public translation {public}')
    return problems


def case_result(root: Path, inv: dict, thm: dict, decl: dict, case: dict, tr: dict,
                decl_cache: dict, runs: bool, prepared: dict, discovered: dict):
    """A translation that a case theorem checks (`derived_case`): the theorem must exist, over
    the committed module of exactly that Zig version and target, with this theorem's statement
    word for word (its module opens the case's namespace, so the same text names that
    translation's declarations), but for std's own names in that version (scripts/gen-integrity.py
    `STD_NAMES`), in a case module that checks only that translation
    (`case_module_problems`). Its current run is the result. (problem or None, run id or None)"""
    name, module = case['name'], case['module']
    path = root / module_path(module)
    if not path.is_file():
        return f'no case module {module_path(module)} (case theorem {name})', None
    if module not in decl_cache:
        decl_cache[module] = declarations(path.read_text())
    other_decl = decl_cache[module].get(name)
    if other_decl is None:
        return f'no case theorem {name} in {module_path(module)}', None
    std_names = GI().STD_NAMES.get(thm['example'], {}).get(tr['zig'], {})
    statement = GI().LEAN_NAME.sub(lambda m: GI().std_name(m[0], std_names), decl['statement'])
    if other_decl['statement'].split() != statement.split():
        return f'case theorem {name} does not have this theorem\'s statement', None
    try:
        own = retained(root, case['gen'])
    except (Error, OSError, KeyError, ValueError) as error:
        return f'case theorem {name}: {error}', None
    if (own['zig'], own['target']) != (tr['zig'], tr['target']):
        return f'case theorem {name}: {case["gen"]} is a translation for {own["zig"]}/{own["target"]}', None
    public = gen_key(thm) if thm.get('gen') else gen_module(thm['example'])
    problems = case_module_problems(root, module, thm['example'], case['contracts'], tr['zig'],
                                    tr['target'], case['stream'], public, discovered)
    if problems:
        return f'case theorem {name}: ' + '; '.join(problems), None
    if not runs:
        return None, None
    return None, current_result(root, inv, case, own, discover_modules(root, [module], discovered),
                                prepared, discovered)


def open_case_errors(root: Path) -> list[str]:
    """Every Open case of every module of scripts/gen-integrity.py `OPEN_INSTANCES`, with listed
    theorems or not (`case_result` checks those): its case module `Proofs/<Family>/<M>Cases.lean`
    checks only that case's translation (`case_module_problems`)."""
    gi, errors, discovered = GI(), [], {}
    for family, (contracts, modules) in sorted(gi.OPEN_INSTANCES.items()):
        public = gi.open_module(family)
        if not (root / public).is_file():
            continue  # no Open case is expected (scripts/gen-integrity.py open_profiles)
        for module, (_, without) in sorted(modules.items()):
            mod = f'Proofs.{family_name(family)}.{module}Cases'
            for version in versions(root):
                if version not in without:
                    errors += [f'{mod}: Open case {version}/linux: {problem}' for problem in case_module_problems(
                        root, mod, family, contracts, version, 'linux', 'Open',
                        gen_key({'gen': public}), discovered)]
    return errors


def results(root: Path, inv: dict, runs: bool = True,
            only: tuple[str, str] | None = None) -> tuple[list[dict], list[str]]:
    """Per theorem: its required translations with the current run (or the exclusion).
    `runs=False` checks the list alone: no run is looked up. `only`: the one (Zig version, target)
    to check, instead of every translation."""
    errors: list[str] = []
    rows = []
    names = set()
    decl_cache: dict[str, dict] = {}
    prepared = {}  # Invocation-local: never persist parsing or module discovery.
    discovered = {}
    listed = {t['name']: t for t in inv.get('theorems', []) if all(t.get(k) for k in ('name', 'module', 'example', 'scope'))}
    for thm in listed.values():
        path = root / module_path(thm['module'])
        if thm['module'] not in decl_cache and path.is_file():
            decl_cache[thm['module']] = declarations(path.read_text())
    for thm in inv.get('theorems', []):
        name = thm.get('name', '?')
        missing = [k for k in ('name', 'module', 'example', 'scope', 'domain') if not thm.get(k)]
        if missing:
            errors.append(f'{name}: missing {", ".join(missing)}')
            continue
        if 'cases' in thm or f'.{CASE_NAMESPACE}.' in name:
            # One mechanism: a hand-kept link could name another theorem than the derived one.
            errors.append(f'{name}: a case theorem is derived from its public theorem (`derived_case`); '
                          + ('remove its `cases` field' if 'cases' in thm else 'remove the entry'))
            continue
        key = (name, thm['module'])
        if key in names:
            errors.append(f'{name}: listed twice')
        names.add(key)
        if thm['scope'] not in SCOPES:
            errors.append(f'{name}: unknown scope {thm["scope"]!r} (one of {", ".join(SCOPES)})')
        path = root / module_path(thm['module'])
        if not path.is_file():
            errors.append(f'{name}: no module {thm["module"]}')
            continue
        decls = decl_cache.setdefault(thm['module'], declarations(path.read_text()))
        decl = decls.get(name)
        if decl is None:
            errors.append(f'{name}: no `theorem` of this name in {module_path(thm["module"])}')
            continue
        if thm['scope'] == 'all-schedules' and not all_schedules_statement(decl['statement']):
            errors.append(f'{name}: scope all-schedules, but its statement does not quantify '
                          f'`Sched.run` over every fuel and oracle')
        if thm['scope'] == 'fair-schedules' and not re.search(r'\bWeakFair\b', decl['statement']):
            errors.append(f'{name}: scope fair-schedules, but its statement does not assume `Sched.WeakFair`')
        if thm['scope'] != 'all-schedules' and ALL_SCHEDULES_RE.search(decl['doc']):
            errors.append(f'{name}: its doc comment claims every schedule, scope is {thm["scope"]}')
        errors += completion_errors(thm, decl, listed, decl_cache)
        try:
            mods = discover_modules(root, [thm['module']], discovered)
        except Error as error:
            errors.append(str(error))
            continue
        imported = gen_key(thm) if thm.get('gen') else gen_module(thm['example'])
        if imported not in mods:
            errors.append(f'{name}: {thm["module"]} does not import {imported}')
        excluded = {(e['zig'], e['target']): e['reason'] for e in thm.get('excluded', [])}
        checks = []
        try:
            required = theorem_translations(root, thm)
        except (Error, OSError, KeyError, ValueError) as error:
            errors.append(f'{name}: {error}')
            continue
        for tr in required:
            if only not in (None, (tr['zig'], tr['target'])):
                excluded.pop((tr['zig'], tr['target']), None)
                continue
            label = translation_label(tr)
            case = derived_case(thm, tr)
            if (tr['zig'], tr['target']) in excluded:
                if case and (case_path := root / module_path(case['module'])).is_file():
                    if case['module'] not in decl_cache:
                        decl_cache[case['module']] = declarations(case_path.read_text())
                    if case['name'] in decl_cache[case['module']]:
                        errors.append(f'{name}: excludes {label}, which its case theorem covers')
                checks.append({**tr, 'excluded': excluded.pop((tr['zig'], tr['target']))})
                continue
            if case is not None:
                problem, run = case_result(root, inv, thm, decl, case, tr, decl_cache,
                                           runs, prepared, discovered)
                if problem:
                    errors.append(f'{name}: {label}: {problem}')
                elif runs and run is None:
                    errors.append(f'{name}: no current check result for {label} '
                                  f'(case theorem {case["name"]})')
                checks.append({**tr, 'case': case['name'], 'run': run})
                continue
            run = current_result(root, inv, thm, tr, mods, prepared, discovered) if runs else None
            if runs and run is None:
                errors.append(f'{name}: no current check result for {label} ({tr["gen"]})')
            checks.append({**tr, 'run': run})
        for zig, target in excluded:
            errors.append(f'{name}: excludes {zig}/{target}, which is not a translation of '
                          f'{thm["example"]}')
        rows.append({**thm, 'checks': checks})
    return rows, errors


# ----------------------------------------------------------------------------- applicability

# The binder types of an all-schedules statement that are data: the theorem holds for every value.
DATA_TYPE = re.compile(r'Env|Placement|Mem|Nat|Nat → Nat|Error|Io|BitVec \d+|Except ErrName \(BitVec \d+\)'
                       r'|(?:Zig\.Os\.)?HasEnv')
# The hypotheses that every differential run meets: its environment is `⟨.any, .available⟩`
# (tests/diff/Concurrent.lean `diffEnv`), and a `.stackOverflow` run is no exact match (STK-01).
RUN_HYPOTHESIS = re.compile(r'env\.spawn = \.available'
                            r'|\(Sched\.run env dispatch .*\)\.run = some \(\.ok \(v, m\)\)|e ≠ \.stackOverflow')


def bindings(statement: str, module: str = '') -> tuple[list[str], list[str], str]:
    """The binders of the `variable` commands of `module` (the text around the statement), then the
    binders and premises of the statement, then its conclusion. Raises ValueError or IndexError for
    a form that is not known."""
    telescope = PREMISES().telescope
    groups = re.findall(r'^[ \t]*variable\b(.*(?:\n[ \t]+\S.*)*)', module, re.M)
    return ([item for group in groups for item in telescope(f'{group} : _')[0]],
            *telescope(' '.join(statement.split()).split(' ', 2)[2]))


def unmet_hypotheses(statement: str, module: str = '') -> list[str]:
    """What an all-schedules statement assumes beyond what a differential run is known to meet
    (`DATA_TYPE`, `RUN_HYPOTHESIS`). A form that is not recognized is listed, never taken as met.
    `module`: the text around the statement; a theorem can take each `variable` of it without
    showing it in its statement."""
    try:
        assumed, items, conclusion = bindings(statement, module)
    except (ValueError, IndexError) as error:
        return [f'a statement of an unknown form ({error})']
    kinds = [(item, item.partition(':')[2].strip() or item) for item in assumed + items]
    return ([item for item, kind in kinds if not (DATA_TYPE.fullmatch(kind) or RUN_HYPOTHESIS.fullmatch(kind))]
            + ([conclusion] if re.search(r'→|∀|\blet\b|\bfun\b', conclusion) else []))


def exported_programs(statement: str, module: str = '') -> set[str]:
    """The generated functions whose exported program the statement runs: `Sched.run env dispatch
    fuel o (f x …) (mem0 σ)`, with the translation's own dispatcher and start memory. The arguments
    are distinct variables that the statement or a `variable` of `module` binds: a theorem about
    `f 3` or `f x x` says nothing about `f`'s other runs."""
    try:
        assumed, items, _ = bindings(statement, module)
    except (ValueError, IndexError):
        return set()
    bound = {name for item in assumed + items if ':' in item for name in item.partition(':')[0].split()}
    found = set()
    for m in re.finditer(r'Sched\.run\b', statement):
        args = _sched_args(statement, m.end(), 6)
        if len(args) == 6 and args[1] == 'dispatch' and re.fullmatch(r'\(mem0 \w+\)', args[5]):
            program = re.fullmatch(r'\((\w+(?: \w+)*)\)|(\w+)', ' '.join(args[4].split()))
            fn, *given = (program.group(1) or program.group(2)).split() if program else ['']
            if fn and len(set(given)) == len(given) and set(given) <= bound:
                found.add(fn)
    return found


def statement_sha256(decl: dict) -> str:
    return hashlib.sha256(' '.join(decl['statement'].split()).encode()).hexdigest()


def translation_body(path: Path) -> bytes:
    return sibling('normalize-generated.py').split_generated(path.read_bytes())[1]


def applicability(root: Path, example: str, zig: str, target: str, executed: Path) -> dict:
    """Which listed all-schedules theorems hold for the runs of `executed`, the module a
    differential run executed as `example`'s translation for (`zig`, `target`), by generated
    function: {'problems': [...], 'runs': {id: ...}, 'functions': {fn: {'theorems': [...],
    'problems': [...]}}}. A theorem applies when

    - it is about the function's exported program (`exported_programs`) and assumes nothing that a
      differential run may not meet (`unmet_hypotheses`);
    - `executed` is the translation that its module, or its case theorem, is about, body for body;
    - `results` has no error for it at this translation: the module and the theorem exist, and a
      recorded build of exactly these files succeeded.

    Anything else is a problem, of the function or, when it cannot be tied to one (a listed module
    or theorem that does not exist), of the whole example."""
    golden_cases.cache_clear()
    report = {'problems': [], 'runs': {}, 'functions': {}}
    listed = load_list(root)
    try:
        inv = load(root)
    except Error as error:
        inv = {**listed, 'runs': {}}
        report['problems'].append(str(error))
    # A theorem about a retained translation (`gen`) is not about the example's own.
    mine = [t for t in inv['theorems'] if t.get('example') == example and not t.get('gen')]
    chosen = [tr for tr in translations(root, example) if (tr['zig'], tr['target']) == (zig, target)]
    if len(chosen) != 1:
        report['problems'].append(f'{example} has no committed translation for {zig}/{target}')
    rows, errors = results(root, {**inv, 'theorems': mine}, only=(zig, target))
    checks = {(row['name'], row['module']): row['checks'] for row in rows}
    body, family = translation_body(executed), family_name(example)
    for thm in mine:
        name = thm.get('name', '?')
        if thm.get('scope') != 'all-schedules':
            continue
        own = [e for e in errors if e.startswith(f'{name}: ')]
        errors = [e for e in errors if e not in own]
        if (name, thm.get('module')) not in checks:
            report['problems'] += own
            continue
        text = (root / module_path(thm['module'])).read_text()
        decl = declarations(text)[name]
        own += [f'{name}: assumes `{h}`' for h in unmet_hypotheses(decl['statement'], text)]
        entry = {'name': name, 'module': thm['module'], 'statement_sha256': statement_sha256(decl)}
        for check in checks[name, thm['module']]:
            if 'excluded' in check:
                own.append(f'{name}: excluded for {translation_label(check)}: {check["excluded"]}')
                continue
            case = derived_case(thm, check)
            gen, space = GI().case_api(example, zig, target) if case else (check['gen'], family)
            if translation_body(root / gen) != re.sub(rf'\b{family}\b', space, body.decode()).encode():
                own.append(f'{name}: the executed module is not {gen}')
            entry.update(translation=gen, translation_sha256=sha256(root / gen), run=check['run'],
                         **({'case': case['name']} if case else {}))
            if check['run'] is not None:
                run = inv['runs'][check['run']]
                report['runs'][check['run']] = {k: run[k] for k in (
                    'revision', 'started_utc', 'log_sha256', 'lean_toolchain_sha256', 'outcome')}
        if 'translation' not in entry and not own:
            own.append(f'{name}: not checked for {zig}/{target}')
        for fn in sorted(exported_programs(decl['statement'], text)):
            row = report['functions'].setdefault(fn, {'theorems': [], 'problems': []})
            row['theorems'].append(entry)
            row['problems'] += own
    # Errors of the other scopes' theorems do not concern the all-schedules ones.
    others = tuple(f'{t.get("name", "?")}: ' for t in mine)
    report['problems'] += [e for e in errors if not e.startswith(others)]
    return report


def named_theorem_problems(root: Path, example: str, function: str, theorems: list[dict]) -> list[str]:
    """The entries of a recorded qualification of `example`'s `function` (`applicability`) that this
    tree does not have: the listed theorem, its module, its case theorem and its statement must be
    the present ones, and the statement must be about that function."""
    listed = {(t.get('name'), t.get('module')) for t in load_list(root)['theorems'] if t.get('example') == example}
    problems = []
    for thm in theorems:
        name, module = thm['name'], thm['module']
        if (name, module) not in listed:
            problems.append(f'{name} ({module}) is no theorem of {example} in {LIST}')
        for wanted, where in ((name, module), (thm.get('case'), module + 'Cases')):
            if wanted is None:
                continue
            path = root / module_path(where)
            text = path.read_text() if path.is_file() else ''
            decl = declarations(text).get(wanted)
            if decl is None:
                problems.append(f'no theorem {wanted} in {module_path(where)}' if path.is_file()
                                else f'{wanted}: no module {module_path(where)}')
            elif wanted == name and statement_sha256(decl) != thm['statement_sha256']:
                problems.append(f'{name}: its statement is not the recorded one')
            elif wanted == name and function not in exported_programs(decl['statement'], text):
                problems.append(f'{name}: its statement is not about {function}')
    return problems


def segments(line: str) -> list[str]:
    """The clauses of a line (split at `;` and sentence ends). In a table row each clause is
    split again at every mention, since a cell gives each theorem's claim after its name."""
    clauses = re.split(r';\s+|(?<=\.)\s+(?=[A-Z`(])', line)
    if not line.lstrip().startswith('|'):
        return clauses
    parts = []
    for clause in (c for cell in clauses for c in cell.split('|')):
        starts = [m.start() for m in TICK_RE.finditer(clause)]
        bounds = [0, *starts[1:], len(clause)]
        parts.extend(clause[a:b] for a, b in zip(bounds, bounds[1:]))
    return parts


def claim_errors(root: Path, inv: dict) -> list[str]:
    """A document that says "every schedule" of a theorem whose scope is narrower."""
    by_name: dict[str, set[str]] = {}
    for thm in inv.get('theorems', []):
        for alias in (thm['name'], thm['name'].rsplit('.', 1)[-1]):
            by_name.setdefault(alias, set()).add(thm['scope'])
    errors = []
    for doc in CLAIM_DOCS:
        path = root / doc
        if not path.is_file():
            continue
        for number, line in enumerate(path.read_text().splitlines(), 1):
            for part in segments(line):
                if not ALL_SCHEDULES_RE.search(part):
                    continue
                for token in TICK_RE.findall(part):
                    narrower = by_name.get(token, set()) - {'all-schedules'}
                    if narrower:
                        errors.append(f'{doc}:{number}: says every schedule of `{token}`, whose '
                                      f'scope is {", ".join(sorted(narrower))}')
    return errors


def listing_errors(root: Path, inv: dict) -> list[str]:
    """Every theorem of a proved-examples table is in the inventory."""
    listed = {(t['name'].rsplit('.', 1)[-1], t['module']) for t in inv.get('theorems', [])}
    # A listed theorem's case theorems (`derived_case`) are in the inventory through it.
    for t in inv.get('theorems', []):
        try:
            required = theorem_translations(root, t)
        except (Error, OSError, KeyError, ValueError):
            continue  # `results` reports it
        listed |= {(t['name'].rsplit('.', 1)[-1], case['module']) for tr in required
                   if (case := derived_case(t, tr))}
    errors = []
    for doc, heading, default in LISTINGS:
        text = (root / doc).read_text()
        if heading not in text:
            errors.append(f'{doc}: heading {heading!r} not found')
            continue
        section = text.split(heading, 1)[1]
        section = re.split(r'^#{1,2} ', section, maxsplit=1, flags=re.M)[0]
        for line in section.splitlines():
            if not line.startswith('|') or line.startswith('|---'):
                continue
            ticks = TICK_RE.findall(line)
            files = ['.'.join(Path(t).with_suffix('').parts) for t in ticks if t.endswith('.lean')]
            modules = files or ([default] if default else [])
            shorts = {m: {n.rsplit('.', 1)[-1] for n in declarations(source.read_text())}
                      for m in modules if (source := root / module_path(m)).is_file()}
            for token in ticks:
                short = token.rsplit('.', 1)[-1]
                for module, declared in shorts.items():
                    if short in declared and (short, module) not in listed:
                        errors.append(f'{doc}: `{token}` ({module}) is not in {LIST}')
    return errors


# ----------------------------------------------------------------------------- document

def render(rows: list[dict], inv: dict) -> str:
    def cell(text: str) -> str:
        return ' '.join(text.split()).replace('|', '\\|')

    out = ['| Theorem | Module | Scope | Domain | Check results |', '|---|---|---|---|---|']
    for row in rows:
        checks = []
        for c in row['checks']:
            label = translation_label(c)
            if 'excluded' in c:
                checks.append(f'{label}: excluded ({cell(c["excluded"])})')
            elif 'case' in c:
                checks.append(f'{label}: ' + (f'pass via `{c["case"]}`, run `{c["run"]}`' if c['run']
                                              else f'none (via `{c["case"]}`)'))
            else:
                checks.append(f'{label}: {"pass, run `" + c["run"] + "`" if c["run"] else "none"}')
        out.append(f'| `{row["name"]}` | `{row["module"]}` | {scope_label(row)} | {cell(row["domain"])} '
                   f'| {"<br>".join(checks)} |')
    # No start time or log digest: the generated document is the same for every run of one tree
    # (they stay in the generated inventory file).
    out += ['', '| Run | Translation | Build | Result | Revision |', '|---|---|---|---|---|']
    for run_id, run in sorted(inv.get('runs', {}).items()):
        translation = 'committed: each module over its own translation'
        revision = run.get('revision', {})
        rev = revision.get('head', 'unknown')[:12] + (' (dirty)' if revision.get('tracked_dirty') else '')
        out.append(f'| `{run_id}` | {translation} | `{" ".join(run["command"])}` | '
                   f'{run["outcome"]} (exit {run["exit_code"]}) | `{rev}` |')
    return '\n'.join(out) + '\n'


def document(root: Path, rows: list[dict], inv: dict) -> str:
    """The generated document: its template with the table filled in."""
    text = (root / TEMPLATE).read_text()
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise Error(f'{TEMPLATE}: needs one {BEGIN} and one {END}')
    head, rest = text.split(BEGIN)
    _, tail = rest.split(END)
    return f'{head}{BEGIN}\n{render(rows, inv)}{END}{tail}'


def check(root: Path = ROOT, write: bool = False, list_only: bool = False) -> list[str]:
    golden_cases.cache_clear()
    inv = load_list(root) if list_only else load(root)
    rows, errors = results(root, inv, runs=not list_only)
    errors += claim_errors(root, inv) + listing_errors(root, inv) + open_case_errors(root)
    if list_only:
        return errors
    try:
        new = document(root, rows, inv)
        if write:
            (root / DOC).write_text(new)
        elif not (root / DOC).is_file():
            errors.append(f'{DOC} is missing: {MATERIALIZE}')
        elif (root / DOC).read_text() != new:
            errors.append(f'{DOC} is stale: {MATERIALIZE}')
    except Error as error:
        errors.append(str(error))
    return errors


# ----------------------------------------------------------------------------- plan

COMMITTED_RUN = 'committed'
COMMITTED_ZIG = '0.16.0'  # the version the committed `Proofs/<Ex>/Gen.lean` modules are translations for


def plan(root: Path, inv: dict) -> dict[str, dict]:
    """The run that gives every listed theorem a check result per required translation, derived
    from the list alone: `committed`, one `lake build` of each theorem's module (its own public
    or retained translation) and of each case module of its case theorems (`derived_case`: the
    case's own committed translation). {run id: {zig, target, modules}}."""
    golden_cases.cache_clear()
    committed: set[str] = set()
    for thm in inv.get('theorems', []):
        excluded = {(e['zig'], e['target']) for e in thm.get('excluded', [])}
        for tr in theorem_translations(root, thm):
            if (tr['zig'], tr['target']) not in excluded:
                case = derived_case(thm, tr)
                committed.add(case['module'] if case else thm['module'])
    return {COMMITTED_RUN: {'zig': COMMITTED_ZIG, 'target': 'linux',
                            'modules': sorted(committed)}} if committed else {}


def plan_command(run: dict, lake: Path) -> BuildCommand:
    """The guarded build of one planned run, in the grammar `record` and `check` accept."""
    return BuildCommand(str(lake), run['modules'], ['build', *run['modules']])


# ----------------------------------------------------------------------------- build and record

def attest_generated(root: Path, paths: list[str]) -> None:
    """Refuse a result over a translation file that is not a fresh translation of its committed
    AIR (scripts/gen-integrity.py attest; the translator must be built)."""
    result = subprocess.run([sys.executable, str(root / 'scripts/gen-integrity.py'), 'attest', *paths],
                            cwd=root, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    if result.returncode != 0:
        raise Error('translation files are not fresh translations of their committed AIR:\n'
                    + result.stderr.strip())


def record(root: Path, zig: str, target: str, report_path: Path, log_path: Path) -> dict:
    report = json.loads(report_path.read_text())
    log = log_path.read_bytes()
    if hashlib.sha256(log).hexdigest() != report.get('log_sha256'):
        raise Error(f'{log_path}: does not match the log_sha256 of {report_path}')
    if report.get('log_truncated'):
        raise Error(f'{log_path}: truncated; rerun with a larger --log-bytes')
    if Path(report.get('cwd', '')).resolve() != root.resolve():
        raise Error(f'{report_path}: ran in {report.get("cwd")}, not {root}')
    command = report.get('command') or []
    lake = selected_lake(root)
    build = parse_build_command(root, command, lake=str(lake))
    producer = captured_producer(root, report, build, lake)
    built = discover_modules(root, build.modules)
    gens, sources = {}, {}
    for mod in built:
        path = module_path(mod)
        source = root / path
        # Only the canonical example translation owns the short key. Deeper Gen modules
        # are retained translations, each recorded under its full module below.
        example = canonical_example(mod)
        if example is not None:
            gens[example] = {'path': str(path), 'sha256': sha256(source)}
        elif mod.endswith('.Gen') or is_translation(source):
            gens[mod] = {'path': str(path), 'sha256': sha256(source)}
        else:
            sources[mod] = sha256(source)
    if gens:
        attest_generated(root, sorted({gen['path'] for gen in gens.values()}))
    return {
        'zig': zig, 'target': target, 'command': build.invocation(Path(producer['path'])),
        'producer': producer,
        'outcome': report.get('outcome'), 'exit_code': report.get('exit_code'),
        'revision': report.get('revision', {}), 'started_utc': report.get('started_utc'),
        'elapsed_seconds': report.get('elapsed_seconds'), 'host': report.get('host'),
        'log_sha256': report.get('log_sha256'),
        'lean_toolchain_sha256': sha256(root / 'lean-toolchain'),
        'modules': sorted(m for m in built if not m.endswith('.Gen')),
        'gens': dict(sorted(gens.items())), 'sources': dict(sorted(sources.items())),
    }


def seed(root: Path) -> dict:
    """A generated inventory with the list and no run yet."""
    return {**load_list(root), 'runs': {}}


def write_inventory(root: Path, inv: dict) -> None:
    (root / INVENTORY).write_text(json.dumps(inv, indent=2, ensure_ascii=False) + '\n')


def main(argv: list[str] | None = None) -> int:
    try:
        a = argument_parser().parse_args(argv)
        root = a.root.resolve()
        if a.cmd == 'record':
            inv = load(root) if (root / INVENTORY).is_file() else seed(root)
            inv.setdefault('runs', {})[a.run] = record(root, a.zig, a.target,
                                                       a.guard_report, a.guard_log)
            write_inventory(root, inv)
            print(f'recorded run {a.run}: {inv["runs"][a.run]["outcome"]}')
            return 0
        errors = check(root, write=a.cmd == 'write', list_only=getattr(a, 'list', False))
    except (Error, OSError, KeyError, ValueError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 1
    for error in errors:
        print(f'error: {error}', file=sys.stderr)
    if errors:
        return 1
    print('theorem inventory: every listed theorem has ' +
          ('a scope' if getattr(a, 'list', False) else 'a current check result and scope'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
