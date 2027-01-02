#!/usr/bin/env python3
"""The census of V01/V02 (docs/air-semantics.md §Census): what the formal AIR semantics and the
translation certificates leave out, over every committed AIR export.

    census.py check   [--translator PATH] [--jobs N]     the tree against census.json
    census.py update  [--accept-rise] [...]              write census.json
    census.py show    [--only TEXT] [--functions] [...]  the tables, or a line per function and reason
    census.py exports [--only TEXT]                      each translation: its AIR and its options
                                                         (no translator)

Every tracked AIR file is in at least one translation, and an export is translated with every
option set that a check of the repository gives it (`translations`):

- the cases of scripts/gen-integrity.py (every committed generated module: the goldens of each
  example, Zig version and host, and the fixtures with a retained translation), the example
  certificates (test_cli.py) and the workloads of assurance/perf-budgets.json;
- the golden overlay that a host without its own files gets (check.sh), as an x86_64-linux or an
  aarch64-macos export, where a host's own files replace all of it above; where it mixes the exports of
  several Zig versions, the files of each with their recorded profile (as one program without a
  profile only where a call goes from one export to another);
- another Zig version of a fixture's export with such a case: the case's option sets (the
  fixture's check runs every version with the same arguments);
- else a row of `OPTIONS`, from the fixture's own check. `EXTRA` adds the option sets that a check
  gives beside a retained translation's.

An export that none of them covers fails the run, and so does a row without an export.

Per accepted function, `air2lean --semantics-census-json` gives the reasons for which `Sem` does not
cover it, and the reason for which `--air-certificate` leaves it out. Tables count them by reason
(`reason_class`: without the names in it) and by export group (`group_of`): `semantics` (a function
counts under each of its reasons), `certificates` (its one reason) and `trusted-canon` (each Canon
rewrite on its `trusted-Canon` line).

A program that the translator rejects is translated function by function, each with its callees, as
the fixtures' negative checks do. A function whose own closure is rejected counts in `rejected`, by
the code of the first diagnostic of `--diagnostics-json`. So nothing is left out without a reason.

census.json is an upper bound: `check` fails when a count is above it and prints the functions of
that reason and group. `certificates` and `rejected` have only the first reason of a function, which
changes when a rule gets better: there a count may rise while its group's total does not. `update`
(scripts/regen.sh, step `semantics-census`) writes such moves and the lower counts, and refuses a
rise without `--accept-rise`; a new fixture with uncovered functions is one. The file is a reviewed
expectation and no generated inventory (assurance/generated.json): an inventory that CI makes from
the tree under test cannot show that this tree covers less than the last one.

A certificate is generated here, not elaborated: certificate_check.py does that for all of them, and the functions
whose certificate Lean rejects (certificate-failures.json) count apart, outside census.json.
Where the generated module has a recursive declaration group, the generator needs Lean's compiler
metadata, and the census takes its choice of functions only; certificate_check.py makes those certificates too.
"""
import argparse
from collections import defaultdict
import dataclasses
import fnmatch
import functools
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = HERE / 'census.json'
FAILURES = HERE / 'certificate-failures.json'
FAILURES_SCHEMA = 'air2lean-certificate-failures/1'
REJECTED_CERTIFICATE = 'Lean rejects the certificate (certificate-failures.json)'
SCHEMA = 'air2lean-semantics-census/1'
TABLES = ('semantics', 'certificates', 'trusted-canon', 'rejected')
FIRST_REASON = ('certificates', 'rejected')  # a function counts once, under the first reason found

# Every AIR file is below one of these (test_census.py): the CI part of the check gets no others.
ROOTS = ('assurance', 'case-studies', 'tests')
FIXTURE = 'tests/roadmap/'
FILL = ROOT / 'tests/roadmap/models/fill_registry.py'
PLAIN = ()
UNQUALIFIED = ('--allow-unqualified-build-mode',)
WEAK = ('--assume-weak-exports',)
TRANSLATED_IO = ('--io-model', 'translated')
FALLIBLE = ('--spawn-policy', 'fallible')
IO_OPEN = ('--model-registry', 'tests/roadmap/io-open/registry.json')
ALLOCATOR = ('--model-registry', 'tests/roadmap/interfaces/registry-alloc.json')
TSC = ('--device-contract', 'tests/roadmap/volatile-effects/tsc.json')
# The exports without a gen-integrity case of any version: (directory pattern below tests/roadmap,
# option sets), as the fixture's own check has them. The first row that matches is the export's.
# `@BINDINGS` as a registry is the translator's registry template filled by FILL from BINDINGS.
OPTIONS = [
    ('aggregate-casts/air-fast/*', [UNQUALIFIED]),
    ('air-semantics/fixtures/opencalls/*', [('--model-registry', '@tests/roadmap/air-semantics/opencalls/registry.json')]),
    ('air-semantics/fixtures/takencalls/*', [('--model-registry', '@tests/roadmap/air-semantics/takencalls/bindings.json')]),
    ('build-modes/*', [UNQUALIFIED]),
    ('const-bases/air-*', [UNQUALIFIED]),
    ('extern-abi/air-*', [WEAK]),
    ('extern-calls/air/*-weak', [WEAK]),
    ('global-init/air-threaded/*', [TRANSLATED_IO]),
    ('host-imports/air/*/wasm32', [('--model-registry', '@tests/roadmap/host-imports/bindings.json')]),
    ('interfaces/air/*/nansent', [PLAIN]),
    ('io-clock/air-*', [(*IO_OPEN, *TRANSLATED_IO)]),
    ('io-open/air-resolution*', [TRANSLATED_IO, (*IO_OPEN, *TRANSLATED_IO)]),
    ('io-threaded/air-*', [TRANSLATED_IO]),
    ('mul-add-lowering/*', [('--float-semantics', 'ieee'), ('--float-semantics', 'compiler-rt')]),
    ('pointer-atomics/mutants/*', [ALLOCATOR]),
    ('pointer-width/air/*/pointer_width/wasm32-atomics', [ALLOCATOR]),
    ('registry-width/air/*/wasm32', [('--model-registry', '@tests/roadmap/registry-width/bindings.json')]),
    ('registry-width/air/*/x86_64', [('--model-registry', '@tests/roadmap/registry-width/bindings.json')]),
    ('union-bases/air-reject/*', [UNQUALIFIED]),
    ('vector-layouts/air-reads/*', [PLAIN]),
    ('vector-layouts/air-*', [UNQUALIFIED]),
    *((pattern, [PLAIN]) for pattern in (
        'air-semantics/fixtures/*', 'alloc-fba/air/permuted/*', 'architecture-audit/*', 'array-values/*',
        'asm-a64/air/macos/*',
        'asm-crc32/air/macos/*', 'asm-identity/air/collide/*', 'atomic-arms/*', 'big-endian/air/*/s390x-reject', 'bitops-native/shift-panic/*',
        'c-ptr-arith/air/*/signed/*', 'cond-broadcast/*', 'cond-timed/air-macos/*', 'constant-addresses/*',
        'detached-threads/air-*',
        'emit-large/*', 'error-width/air-fresh/*', 'event-reuse/air-group/*', 'event-timed/air-macos/*',
        'fast-math/*', 'fuzz/regressions/*', 'global-init/air-*', 'host-imports/air/*/python-call',
        'host-imports/air/*/rule-import', 'illegal-behavior/*-air*', 'lang-long-tail/air/bool_casts_aarch64/*',
        'models', 'noalias/probe-air', 'noreturn-memory/*', 'noreturn-variants/air-reject/*',
        'null-pointers/air-reject/*', 'opaque-pointers/*', 'packed-casts/air*', 'pointer-bytes/*',
        'pointer-width/air/*', 'profiles', 'queue-adt/air/permuted', 'registry-width/air/*/host-import',
        'runtime-tags/*', 'spawn-arms/*', 'struct-values/*', 'sync-arms/*', 'thread-rwlock/air-aarch64/*',
        'tuple-memory/*', 'undef-operands/air-*', 'undef-values/*', 'unfair-lock/*', 'union-values/*', 'view-calls/*',
        'zig017/*', 'indirect-calls/*')),
]
# Option sets that a check gives an export beside those of its retained translation.
EXTRA = [
    ('futures/air/*', [FALLIBLE]),
    ('io-open/air/*', [PLAIN]),
    ('map-adt/air/*', [PLAIN]),
    ('thread-tuples/air/*', [FALLIBLE]),
    ('volatile-effects/air-asm/*', [PLAIN, TSC]),
]
# Arguments that select no other model (with their number of values): names, the proof interface, and
# the profile that the input must have.
IGNORED = {'--namespace': 1, '--prefix': 1, '--profile': 1, '--name-bool-enc': 0, '--proof-api': 0}
# The options that `--diagnostics-json` takes too, with their number of values.
DIAGNOSED = {'--profile': 1, '--allow-unqualified-build-mode': 0, '--spawn-policy': 1, '--assume-no-lb': 0,
             '--assume-weak-exports': 0, '--assume-asm-cpu-features': 1, '--device-contract': 1, '--io-model': 1}
COMPTIME_FN = re.compile(r'"comptime_fn":\s*("(?:[^"\\]|\\.)*")')
INSTRUCTION = re.compile(r'^inst \d+: ')
NAMED = re.compile(r'\b(calls?|spawns|struct|field) `[^`]*`')
VERSION = re.compile(r'(?<![0-9.])0\.\d+\.\d+(?![0-9])')


class Error(Exception):
    pass


@functools.cache
def load(name, directory=ROOT / 'scripts'):
    spec = importlib.util.spec_from_file_location(name.replace('-', '_'), directory / f'{name}.py')
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


@dataclasses.dataclass(frozen=True)
class Translation:
    """AIR files (relative to the checkout) translated together with the options `args`. `stage`
    writes them to a directory and returns the profile arguments that they need."""
    files: tuple
    args: tuple
    stage: object = dataclasses.field(compare=False)

    @property
    def group(self):
        return group_of(self.files[-1])

    @property
    def label(self):
        directories = dict.fromkeys(str(Path(f).parent) for f in self.files)
        return '+'.join(directories if len(directories) > 1 or len(self.files) > 1 else self.files)


def group_of(path):
    """The export group of an AIR file: its fixture, or `examples/<name>` for a golden."""
    parts = Path(path).parts
    if parts[:2] == ('tests', 'roadmap'):
        return parts[2]
    if parts[:2] == ('tests', 'golden'):
        return 'examples/' + parts[3 if VERSION.fullmatch(parts[2]) else 2]
    return '/'.join(parts[:2])


def split_args(args, table):
    """`args` as (those with a flag in `table`, the others); `table`: flag -> number of values."""
    taken, rest, args = [], [], list(args)
    while args:
        count = 1 + table.get(args[0], 0)
        (taken if args[0] in table else rest).extend(args[:count])
        del args[:count]
    return taken, rest


def exports(roots=ROOTS):
    """`{directory: [AIR file]}` of every tracked AIR file below `roots`."""
    found = defaultdict(list)
    for name in load('gen-integrity').git_files(*(f'{root}/*.json' for root in roots)):
        data = (ROOT / name).read_bytes() if (ROOT / name).is_file() else b''
        if b'"zig_version"' not in data:
            continue
        try:
            document = json.loads(data)
        except ValueError:
            continue
        if load('coverage').is_air_json(document):
            found[str(Path(name).parent)].append(name)
    return dict(found)


def sibling_args(args, directory):
    """The option set `args` of another version's export for `directory`, a file of that version
    replaced by its own one; None when that file has no other version (the set is that version's)."""
    version = VERSION.search(directory)
    out = tuple(VERSION.sub(version[0], a) if version and '/' in a else a for a in args)
    return out if all('/' not in a or (ROOT / a).is_file() for a in out) else None


def translations(air, options=None, extra=None):
    """Every translation of the exports `air` (`exports`). Raises Error for an AIR file in none."""
    gen, perf, examples = load('gen-integrity'), load('perf-budgets'), load('test_cli', HERE)
    options, extra = OPTIONS if options is None else options, EXTRA if extra is None else extra
    found, sets = {}, defaultdict(list)

    def add(files, args, stage):
        args = tuple(a.removeprefix(f'{ROOT}/') for a in split_args(args, IGNORED)[1])
        found.setdefault((tuple(sorted(files)), args), Translation(tuple(sorted(files)), args, stage))
        return args

    def fixture(directory, args):
        """The AIR of one directory. A file is a program of its own where other JSON lies beside it."""
        files = air[directory]
        whole = len(files) == len(list((ROOT / directory).glob('*.json')))
        for part in [files] if whole else [[f] for f in files]:
            case = gen.Case('', [ROOT / (directory if whole else part[0])], [], 'exact', directory)
            add(part, args, functools.partial(gen.stage, case))
        if args not in sets[directory]:
            sets[directory].append(args)

    def selected(dirs):
        return [str(p.relative_to(ROOT)) for entries in gen.overlay(dirs).values() for p, _ in entries]

    goldens, seen = [], set()
    for case in gen.all_cases():
        stage = functools.partial(gen.stage, case)
        if case.mode == 'golden':
            goldens.append(case)
            continue
        if case.namespaced:
            files = selected(case.dirs)
            seen.update(files)
            add(files, case.args, stage)
            continue
        source = str(case.dirs[0].relative_to(ROOT))
        directory = source if source in air else str(Path(source).parent)
        sets[directory].append(add(air.get(source, [source]), case.args, stage))
    # The namespaced case of a golden is the same export with its profile, so only the files that a
    # host's overlay replaces are left: with the arguments of the host that exported them, if it has a case.
    shared = []
    for case in goldens:
        dirs = [d for d in case.dirs if d.name == 'air']
        if files := selected(dirs):
            target = gen.triple_target(json.loads((ROOT / files[-1]).read_text())['profile']['target_triple'])
            shared.append((len(by_profile(files)) > 1, gen.host_target(case.host) != target, len(shared),
                           target, files, dirs, case))
    for mixed, _, _, (arch, os), files, dirs, case in sorted(shared, key=lambda entry: entry[:3]):
        fresh = set(files) - seen
        seen.update(fresh)
        if not fresh:
            continue
        # An overlay of several exports is no build, so it has no profile. Its new files are translated
        # with the recorded profile, by export, if no call goes from one export to another.
        parts = [part for part in by_profile(files) if fresh.intersection(part)]
        if mixed and not any(crossing(part, files) for part in parts):
            for part in parts:
                add(part, case.args, functools.partial(stage_files, part))
        else:
            host = f"{'darwin' if os == 'macos' else os}-{arch}"
            add(files, case.args, functools.partial(gen.stage, dataclasses.replace(case, dirs=dirs, host=host)))
    # The shared slices golden mixes compiler versions: test_lean.py translates the files of one.
    mixed = defaultdict(list)
    for name in air['tests/golden/slices/air']:
        mixed[json.loads((ROOT / name).read_text())['zig_version']].append(name)
    for files in mixed.values():
        add(files, PLAIN, functools.partial(stage_files, files))
    for ex in examples.EXAMPLES:
        case = gen.Case('', [ROOT / examples.golden(ex)], [], 'exact', ex)
        add(air[examples.golden(ex)], examples.example_args(ROOT, ex), functools.partial(gen.stage, case))
    for workload in json.loads((ROOT / 'assurance/perf-budgets.json').read_text())['workloads']:
        dirs, version = workload['air'], workload['air_zig_version']
        add([str(p.relative_to(ROOT)) for p in perf.air_set(ROOT, dirs, version).values()],
            workload['translate_args'], functools.partial(stage_workload, workload))

    versions = defaultdict(list)
    for directory, own in list(sets.items()):
        versions[VERSION.sub('V', directory)] += own
    used, missing = set(), []
    for directory in sorted(air):
        if directory not in sets and directory.startswith(FIXTURE):
            own = [sibling_args(a, directory) for a in dict.fromkeys(versions[VERSION.sub('V', directory)])]
            row = next((k for k, (pattern, _) in enumerate(options)
                        if fnmatch.fnmatchcase(directory, FIXTURE + pattern)), None)
            if not any(args is not None for args in own) and row is not None:
                used.add(row)
                own = options[row][1]
            for args in own:
                if args is not None:
                    fixture(directory, args)
        for k, (pattern, more) in enumerate(extra):
            if fnmatch.fnmatchcase(directory, FIXTURE + pattern):
                used.add(~k)
                for args in more:
                    fixture(directory, args)
    covered = {f for files, _ in found for f in files}
    missing = sorted(f for files in air.values() for f in files if f not in covered)
    if missing:
        directories = sorted({str(Path(f).parent) for f in missing})
        raise Error(f'{len(missing)} AIR files are in no translation; add a row to OPTIONS from the '
                    f'check that translates them: {", ".join(directories)}')
    unused = [row for k, row in enumerate(options) if k not in used] + \
        [row for k, row in enumerate(extra) if ~k not in used]
    if unused:
        raise Error(f'rows without an export: {unused}')
    return list(found.values())


def stage_files(files, air):
    for name in files:
        shutil.copy(ROOT / name, air)
    return []


def stage_workload(workload, air):
    load('perf-budgets').stage_air(ROOT, workload['air'], air, workload['air_zig_version'])
    return split_args(workload['translate_args'], {'--profile': 1})[0]


def by_profile(files):
    """The AIR files `files`, one list per recorded profile (one export)."""
    parts = defaultdict(list)
    for name in files:
        parts[json.dumps(json.loads((ROOT / name).read_text()).get('profile'), sort_keys=True)].append(name)
    return list(parts.values())


def crossing(part, files):
    """Whether a function of `part` reaches one of `files` that is not in `part`."""
    texts, names = {name: (ROOT / name).read_text() for name in files}, defaultdict(list)
    for name, text in texts.items():
        names[json.loads(text)['name']].append(name)
    return any(closure(name, texts, names) - set(part) for name in part)


def closure(path, texts, names):
    """The AIR files that the function of the file `path` reaches: `fixture-exports.func_refs`, and
    the task that a call takes at compile time (`Io.Group.async`)."""
    exporter = load('fixture-exports')
    work, keep = [path], set()
    while work:
        path = work.pop()
        if path not in keep:
            keep.add(path)
            tasks = {json.loads(name) for name in COMPTIME_FN.findall(texts[path])}
            for ref in exporter.func_refs(texts[path], io_slots()) | tasks:
                work += names.get(ref, [])
    return keep


@functools.cache
def io_slots():
    return load('fixture-exports').io_slot_contracts()


class Census:
    """The functions of translations, by one translator binary."""
    def __init__(self, binary):
        self.binary = str(binary)

    def run(self, *args):
        return subprocess.run([self.binary, *map(str, args)], cwd=ROOT, capture_output=True, text=True,
                              timeout=600)

    def registry(self, air, args, work):
        """`args` with a `@BINDINGS` registry made from the translator's template."""
        out = list(args)
        for k, arg in enumerate(args):
            if arg.startswith('@'):
                template, out[k] = work / 'template.json', str(work / 'registry.json')
                rest = split_args(args, {'--model-registry': 1})[1]
                made = self.run(air, '-o', template, '--namespace', 'Census', *rest, '--model-registry-template')
                if made.returncode:
                    raise Error(f'{air}: no registry template: {made.stderr.strip()[:300]}')
                subprocess.run([sys.executable, '-B', str(FILL), str(ROOT / arg[1:]), str(template), out[k]],
                               check=True)
        return out

    def accepted(self, air, args, work):
        """`{AIR file name: record}` of the program `air`, or None when the translator rejects it."""
        report = work / 'census.json'
        run = self.run(air, '-o', work / 'Gen.lean', '--namespace', 'Census', *args,
                       '--semantics-census-json', report)
        if run.returncode:
            if run.returncode != 1 or not run.stderr.strip():
                raise Error(f'{air}: the translator fails with status {run.returncode}: {run.stderr.strip()[:300]}')
            return None
        document = json.loads(report.read_text())
        if document.get('format') != 'air2lean-semantics-census-v1':
            raise Error(f'{air}: unknown census report')
        return {f['file']: {**f, 'generated': document['certificates']} for f in document['functions']}

    def rejection(self, air, args, names):
        """The code of the first diagnostic of a rejected part of the program with the functions `names`."""
        run = self.run('--diagnostics-json', air, *split_args(args, DIAGNOSED)[0])
        for diagnostic in json.loads(run.stdout)['diagnostics']:
            if diagnostic['code'] != 'PREREQUISITE_SKIPPED':
                missing = diagnostic['dependency_chain'][-1:] if diagnostic['code'] == 'CALLEE_MISSING' else []
                left_out = {name for m in missing for name in names.get(m, [])} - {p.name for p in air.iterdir()}
                if left_out:
                    raise Error(f'{air}: `closure` misses {", ".join(left_out)}')
                return diagnostic['code']
        return 'the translator only (no diagnostic)'

    def functions(self, translation):
        """One record per AIR file of `translation`: `{'rejected': code}` or the translator's."""
        with tempfile.TemporaryDirectory(prefix='air2lean-census.') as tmp:
            work = Path(tmp)
            air = work / 'air'
            air.mkdir()
            args = [*translation.stage(air), *translation.args]
            args = self.registry(air, args, work)
            files = sorted(p.name for p in air.glob('*.json'))
            records = self.accepted(air, args, work)
            if records is None:
                texts = {p.name: p.read_text() for p in air.glob('*.json')}
                names, records = defaultdict(list), {}
                for name, text in texts.items():
                    names[json.loads(text).get('name')].append(name)
                for root in files:
                    part = work / 'part'
                    part.mkdir()
                    for name in [*closure(root, texts, names), *(p.name for p in air.glob('*-table.air2lean'))]:
                        shutil.copyfile(air / name, part / name)
                    own = self.accepted(part, args, work)
                    records[root] = {'rejected': self.rejection(part, args, names)} if own is None else own[root]
                    shutil.rmtree(part)
            if sorted(records) != files:
                raise Error(f'{translation.label}: the census has {len(records)} of {len(files)} functions')
            return records


def reason_class(reason):
    """`reason` without what names one program: the instruction and the function, type or field."""
    return NAMED.sub(r'\1 `…`', INSTRUCTION.sub('', reason))


def key_of(translation):
    """A translation's name in certificate-failures.json."""
    return translation.label + (f' [{" ".join(translation.args)}]' if translation.args else '')


def read_failures(path=FAILURES):
    """`{(translation, AIR file): cause}`: the functions whose certificate Lean rejects (certificate_check.py)."""
    document = json.loads(path.read_text())
    if document.get('schema') != FAILURES_SCHEMA or set(document) != {'schema', 'note', 'failures'}:
        raise Error(f'{path.name}: want the schema {FAILURES_SCHEMA} with `failures`')
    out = {}
    for cause, translations in document['failures'].items():
        for key, files in translations.items():
            for file in files:
                if (key, file) in out:
                    raise Error(f'{path.name}: {key}: {file} is listed twice')
                out[key, file] = cause
    return out


def write_failures(failures, path=FAILURES):
    note = ('The functions with a certificate that Lean rejects, by cause; the list may only shrink. '
            'certificate_check.py update writes it (docs/air-semantics.md, Checked certificates).')
    lines = [f'{{"schema": {json.dumps(FAILURES_SCHEMA)},', f' "note": {json.dumps(note)},', ' "failures": {']
    for cause, translations in sorted(failures.items()):
        lines.append(f'  {json.dumps(cause, ensure_ascii=False)}: {{')
        lines += [f'   {json.dumps(key)}: {json.dumps(files)},' for key, files in sorted(translations.items())]
        lines[-1] = lines[-1].removesuffix(',') + '},'
    lines[-1] = lines[-1].removesuffix(',') + '}}'
    path.write_text('\n'.join(lines) + '\n')


def rows(translation, records, failures):
    """`(table, reason class, file, reason)` of each reason of a translation's functions. `failures`: the
    functions whose certificate Lean rejects (`read_failures`), which count as functions without one."""
    for name, record in sorted(records.items()):
        if 'rejected' in record:
            yield 'rejected', record['rejected'], name, record['rejected']
            continue
        seen = set()
        for reason in record['outside']:
            key = reason_class(reason.partition(': ')[2])
            if key not in seen:
                seen.add(key)
                yield 'semantics', key, name, reason
        if record['certificate'] is not None:
            yield 'certificates', reason_class(record['certificate']), name, record['certificate']
        elif cause := failures.get((key_of(translation), name)):
            yield 'certificates', REJECTED_CERTIFICATE, name, f'{REJECTED_CERTIFICATE}: {cause}'
        for rewrite in record['trusted_canon']:
            yield 'trusted-canon', rewrite, name, rewrite


def tables_of(results, failures=None):
    """`{table: {reason: {group: [(translation, file, reason)]}}}`."""
    failures = read_failures() if failures is None else failures
    out = {table: defaultdict(lambda: defaultdict(list)) for table in TABLES}
    for translation, records in results:
        for table, key, name, reason in rows(translation, records, failures):
            out[table][key][translation.group].append((translation, name, reason))
    return out


def counts(tables):
    """The counts that census.json bounds: not `REJECTED_CERTIFICATE`, whose functions certificate-failures.json
    names (certificate_check.py lets that file shrink only)."""
    return {table: {reason: {group: len(found) for group, found in sorted(groups.items())}
                    for reason, groups in sorted(reasons.items()) if reason != REJECTED_CERTIFICATE}
            for table, reasons in tables.items()}


def compare(tables, pinned):
    """(rises, other changes) against the pinned counts: `(table, reason, group, now, pinned)` each."""
    now, rises, others = counts(tables), [], []

    def total(reasons, group):
        return sum(groups.get(group, 0) for groups in reasons.values())

    for table in TABLES:
        for reason in sorted({*now[table], *pinned.get(table, {})}):
            here, there = now[table].get(reason, {}), pinned.get(table, {}).get(reason, {})
            for group in sorted({*here, *there}):
                a, b = here.get(group, 0), there.get(group, 0)
                moved = table in FIRST_REASON and total(now[table], group) <= total(pinned.get(table, {}), group)
                if a != b:
                    (rises if a > b and not moved else others).append((table, reason, group, a, b))
    return rises, others


def read_pin(path):
    document = json.loads(path.read_text())
    if document.get('schema') != SCHEMA or set(document) != {'schema', 'note', *TABLES}:
        raise Error(f'{path.name}: want the schema {SCHEMA} with the tables {", ".join(TABLES)}')
    return {table: document[table] for table in TABLES}


def write_pin(path, tables):
    note = ('Upper bounds, a reviewed expectation: functions by reason and export group. '
            'census.py update writes it (docs/air-semantics.md, Census).')
    lines = [f'{{"schema": {json.dumps(SCHEMA)},', f' "note": {json.dumps(note)}']
    for table, reasons in counts(tables).items():
        lines[-1] += ','
        lines.append(f' {json.dumps(table)}: {{')
        lines += [f'  {json.dumps(reason, ensure_ascii=False)}:\n   {json.dumps(groups)},'
                  for reason, groups in reasons.items()]
        lines[-1] = lines[-1].removesuffix(',') + '}'
    path.write_text('\n'.join(lines) + '}\n')


def print_rises(tables, rises):
    for table, reason, group, now, pinned in rises:
        print(f'census: {table}, {group}: {now} functions, {pinned} allowed: {reason}')
        for translation, name, detail in tables[table][reason][group]:
            print(f'  {line(translation, name, detail)}')


def print_trusted(tables):
    """Print each function with a canonicalizer step that no theorem binds; their number."""
    found = [entry for groups in tables['trusted-canon'].values() for group in groups.values() for entry in group]
    for entry in found:
        print(f'  {line(*entry)}')
    return len(found)


def line(translation, name, reason):
    return f'{key_of(translation)}: {name.removesuffix(".json")}: {reason}'


def summary(results, tables):
    records = [r for _, found in results for r in found.values()]
    accepted = [r for r in records if 'rejected' not in r]
    covered = sum(not r['outside'] for r in accepted)
    certified = [r['generated'] for r in accepted if r['certificate'] is None]
    rejected = sum(len(found) for found in tables['certificates'][REJECTED_CERTIFICATE].values())
    print(f'census: {len(results)} translations with {len(records)} functions, {len(accepted)} accepted: '
          f'{covered} covered by Sem and {len(accepted) - covered} not; '
          f'{len(certified) - rejected} with a certificate (certificate_check.py lets Lean check it), '
          f'{rejected} with one that Lean rejects ({FAILURES.name}), and {len(accepted) - len(certified)} without; '
          f'for {certified.count("selected")} of the certificates the translator compiles the module first')


def print_tables(results, tables):
    alone = defaultdict(int)
    for _, records in results:
        for record in records.values():
            keys = {reason_class(r.partition(': ')[2]) for r in record.get('outside', [])}
            if len(keys) == 1:
                alone[keys.pop()] += 1
    for table, reasons in tables.items():
        print(f'\n{table}: functions | ' + ('for this reason only | ' if table == 'semantics' else '') + 'reason')
        for reason, groups in sorted(reasons.items(), key=lambda kv: (-sum(map(len, kv[1].values())), kv[0])):
            only = f'{alone[reason]} | ' if table == 'semantics' else ''
            print(f'{sum(map(len, groups.values()))} | {only}{reason}')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('command', choices=('check', 'update', 'show', 'exports'))
    parser.add_argument('--translator', type=Path, default=ROOT / '.lake/build/bin/air2lean')
    parser.add_argument('--jobs', type=int, help='translators at once (default: scripts/par.py)')
    parser.add_argument('--only', default='', help='show, exports: translations whose label contains TEXT')
    parser.add_argument('--functions', action='store_true', help='show: a line per function and reason')
    parser.add_argument('--accept-rise', action='store_true', help='update: write a higher count too')
    args = parser.parse_args(argv)
    if args.only and args.command in ('check', 'update'):
        parser.error('--only is for show and exports')
    try:
        selected = [t for t in translations(exports()) if args.only in t.label]
        if args.command == 'exports':
            for t in selected:
                print(f'{t.group}\t{t.label}\t{len(t.files)}\t{" ".join(t.args)}')
            return 0
        if not args.translator.is_file():
            raise Error(f'no translator {args.translator} (lake build air2lean)')
        census = Census(args.translator.resolve())
        with ThreadPoolExecutor(load('par').workers(args.jobs)) as pool:
            results = list(zip(selected, pool.map(census.functions, selected)))
        tables = tables_of(results)
        if args.command == 'show' and args.functions:
            for table, reasons in tables.items():
                for groups in reasons.values():
                    for found in groups.values():
                        for entry in found:
                            print(f'{table}\t{line(*entry)}')
            return 0
        summary(results, tables)
        if args.command == 'show':
            print_tables(results, tables)
            return 0
        rises, others = compare(tables, read_pin(PIN) if PIN.is_file() else {})
        if rises and not args.accept_rise:
            print_rises(tables, rises)
            print('census: these counts may only fall. Cover the functions, or raise the bound after review '
                  '(census.py update --accept-rise)')
            return 1
        if trusted := print_trusted(tables):
            print(f'census: {trusted} trusted canonicalizer steps, 0 allowed: every step is bound to a theorem '
                  '(CanonCertificate.boundRel); --accept-rise does not raise this')
            return 1
        if args.command == 'update':
            write_pin(PIN, tables)
        elif others:
            print(f'census: {len(others)} counts differ from {PIN.name} without a rise; census.py update writes them')
        return 0
    except (Error, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f'census: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
