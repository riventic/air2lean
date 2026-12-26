#!/usr/bin/env python3
"""Bind a trusted local theorem audit to byte identities; never claim authenticity."""
import argparse
import fcntl
import functools
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import stat
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import assurance_report  # noqa: E402

ROOT = Path(__file__).absolute().parents[1]
# Every JSON file but the audit, whose limit is assurance_report.MAX_BYTES (load_audit).
MAX_JSON = 256 * 1024 * 1024
MAX_FILES = 30000  # Files of a checkout/inventory; independent of the audit's entry counts below.


def entry_limit(byte_limit, smallest_entry):
    """Most entries of a JSON array that fit in `byte_limit` bytes: each takes at least the compact
    encoding of the smallest entry its validator accepts, plus a separating comma."""
    return byte_limit // (len(json.dumps(smallest_entry, separators=(',', ':'))) + 1)


# The audit's limits (docs/proof-receipts.md): the stated theorem capacity, and for the other arrays the
# entries that fit in its byte limit. Entries differ in name, so each has a row of its own in the
# audit's file: its shape and one index per field.
MAX_THEOREMS = assurance_report.THEOREM_CAPACITY
MAX_DECLARATIONS = entry_limit(assurance_report.MAX_BYTES, [0] * (1 + len(('dependencies', 'kind', 'module', 'name'))))
MAX_ARTIFACTS = entry_limit(assurance_report.MAX_BYTES, [0] * (1 + len(('module',))))
MAX_LITERAL_DIGITS = 4300  # of a number in the audit: Python's own default limit, which the audit's writer has too
MAX_FILE = 512 * 1024 * 1024
MAX_TOTAL = 16 * 1024 * 1024 * 1024
OVERLAYS = ('LEAN', 'LAKE', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_HOME', 'ELAN_TOOLCHAIN',
            'LD_PRELOAD', 'LD_LIBRARY_PATH', 'DYLD_LIBRARY_PATH', 'DYLD_INSERT_LIBRARIES',
            # An enclosing run's toolchain digest (assumptions.py runtime_run): a receipt hashes its own.
            'AIR2LEAN_TOOLCHAIN_RUNTIME_RUN')
INPUTS = ('lean-toolchain', 'lakefile.toml', 'assurance/policy.json', 'scripts/assumptions.py',
          'tools/Assurance.lean', 'tools/AssuranceMain.lean', 'tools/AssuranceRun.lean', 'scripts/proof-receipt.py', 'scripts/assurance_report.py',
          'tests/roadmap/proof-receipts/check.sh',
          'assurance/float-semantics.json', 'scripts/float-semantics.py', 'scripts/gen-integrity.py',
          'scripts/premise_markers.py', 'assurance/witness-fixtures.json', 'scripts/theorem_universe.py',
          'scripts/premises.py', 'scripts/example_args.py', 'scripts/lean-deps.py', 'scripts/par.py')
OUTPUTS = ('before.json', 'audit.json', 'after.json')
REPLAY_JOBS = 2  # concurrent kernel replays that fit the guard RSS budget (worker)


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def physical(path):
    path = Path(os.path.abspath(path))
    demand(path.resolve() == path, 'symlink path: ' + str(path))
    return path


def read_file(path, cap=MAX_FILE):
    path = physical(path)
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as stream:
        demand(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), 'not a regular file: ' + str(path))
        raw = stream.read(cap + 1)
        demand(len(raw) <= cap, 'oversized file: ' + str(path))
        return raw


def fingerprint(path, allowance=None):
    path = physical(path)
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as stream:
        initial = os.fstat(stream.fileno())
        demand(stat.S_ISREG(initial.st_mode), 'not a regular file: ' + str(path))
        cap = MAX_FILE if allowance is None else min(MAX_FILE, allowance)
        demand(cap >= 0 and initial.st_size <= cap, 'identity byte budget exhausted')
        sha, count = hashlib.sha256(), 0
        while chunk := stream.read(min(65536, cap - count + 1)):
            count += len(chunk)
            demand(count <= cap, 'identity byte budget exhausted')
            sha.update(chunk)
        final = os.fstat(stream.fileno())
        demand((initial.st_size, initial.st_mtime_ns, initial.st_ctime_ns) ==
               (final.st_size, final.st_mtime_ns, final.st_ctime_ns) and count == final.st_size,
               'file changed during hashing')
        return {'path': str(path), 'bytes': count, 'sha256': sha.hexdigest(),
                'mode': stat.S_IMODE(final.st_mode)}


def pairs(items):
    result = {}
    for key, value in items:
        demand(key not in result, 'duplicate JSON key: ' + key)
        result[key] = value
    return result


def parse_json(raw, cap=MAX_JSON, digits=24):
    demand(len(raw) <= cap, 'JSON exceeds byte bound')
    depth, quoted, escaped = 0, False, False
    for byte in raw:
        if quoted:
            if escaped:
                escaped = False
            elif byte == 92:
                escaped = True
            elif byte == 34:
                quoted = False
        elif byte == 34:
            quoted = True
        elif byte in (91, 123):
            depth += 1
            demand(depth <= 64, 'JSON exceeds nesting bound')
        elif byte in (93, 125):
            depth -= 1
    def number(value):
        demand(len(value) <= digits, 'oversized JSON number')
        return int(value)
    def decimal(value):
        demand(len(value) <= 64, 'oversized JSON decimal')
        result = float(value)
        demand(math.isfinite(result), 'nonfinite JSON decimal')
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_int=number, parse_float=decimal,
                      parse_constant=lambda _: demand(False, 'nonfinite JSON number'))


def mapping(value, label):
    demand(isinstance(value, dict), label + ' must be a JSON object')
    return value


def load(path):
    return mapping(parse_json(read_file(path, MAX_JSON)), str(path))


def load_audit(path):
    """The report in an attempt's audit.json, parsed as strictly as `load` and decoded from its file
    format. Its numbers may be longer: a theorem's statement holds its natural-number literals."""
    raw = read_file(path, assurance_report.MAX_BYTES)
    return assurance_report.decode(parse_json(raw, assurance_report.MAX_BYTES, MAX_LITERAL_DIGITS))


def write_new(path, data):
    path = physical(path)
    raw = (json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode()
    demand(len(raw) <= MAX_JSON, 'receipt exceeds byte bound')
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            temporary.unlink()
            raise
    try:
        os.link(temporary, path)  # Atomic no-clobber, including concurrent finalizers.
    finally:
        temporary.unlink()
    directory = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(directory)  # Persist the published name before reporting success.
    except OSError:
        pass
    finally:
        os.close(directory)


def run_child(argv, cwd, grace=2.0):
    """Run the auditor in its own process group; any exit path stops the whole group.

    SIGINT/SIGTERM/SIGHUP become one KeyboardInterrupt here, so cancellation never leaves a
    live auditor writing into the attempt after this worker (and the outer guard) report it."""
    cancelled = []
    def cancel(signum, frame):
        if not cancelled:  # Raise once: a repeated signal must not abort stop() mid-cleanup.
            cancelled.append(signum)
            raise KeyboardInterrupt
    child = None
    def group_alive():
        try:
            os.killpg(child.pid, 0)
        except ProcessLookupError:
            return False
        except PermissionError:
            return True
        return True
    def stop():
        for signum in (signal.SIGTERM, signal.SIGKILL):
            try:
                os.killpg(child.pid, signum)
            except (ProcessLookupError, PermissionError):
                pass
            try:
                child.wait(timeout=grace if signum == signal.SIGTERM else None)
            except subprocess.TimeoutExpired:
                continue
            for _ in range(int(grace * 50) + 1):
                if not group_alive():
                    return
                time.sleep(0.02)
    previous = {s: signal.signal(s, cancel) for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
    try:
        child = subprocess.Popen(argv, cwd=cwd, start_new_session=True)
        returncode = child.wait()
        if group_alive():
            raise ValueError('auditor exited with live child processes')
        return subprocess.CompletedProcess(argv, returncode)
    except BaseException:
        if child is not None:
            stop()
        raise
    finally:
        for signum, handler in previous.items():
            signal.signal(signum, handler)


def git(*args):
    return subprocess.run(['git', '-C', str(ROOT), *args], check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=5).stdout


def withheld():
    """{path: placeholder blob} of the tracked files a restricted CI checkout withholds
    (scripts/ci-reuse.py restrict; docs/ci.md#restricted-checkout): the paths its state file lists,
    while HEAD is its restricted commit and they are still skip-worktree. They are recorded as
    withheld, never read or fingerprinted, and a receipt with any is not a release receipt. A
    skip-worktree entry set any other way is fingerprinted like every file."""
    git_dir = Path(git('rev-parse', '--absolute-git-dir').decode().strip())
    try:
        state = load(git_dir / 'air2lean-restricted.json')
    except OSError:
        return {}
    if state.get('discover') or state.get('commit') != git('rev-parse', 'HEAD').decode().strip():
        return {}
    skipped = {}
    for item in git('ls-files', '-t', '-s', '-z').decode().split('\0')[:-1]:
        meta, path = item.split('\t', 1)
        tag, _mode, oid, _stage = meta.split()
        if tag == 'S':
            skipped[path] = oid
    demand(all(path in skipped for path in state['withheld']), 'restricted checkout state does not match the index')
    return {path: skipped[path] for path in state['withheld']}


def revision():
    return {'head': git('rev-parse', 'HEAD').decode().strip(),
            'tracked_dirty': bool(git('status', '--porcelain', '--untracked-files=no'))}


def tracked():
    paths = git('ls-files', '-z').decode().split('\0')[:-1]
    demand(paths == sorted(set(paths)) and 0 < len(paths) <= MAX_FILES, 'invalid tracked inventory')
    return paths


def source_target(path, names):
    path = Path(os.path.abspath(path))
    physical(path.parent)
    demand(path.relative_to(ROOT).as_posix() in names, 'source is not tracked')
    if not path.is_symlink():
        return physical(path), None
    link = os.readlink(path)
    demand(not Path(link).is_absolute(), 'absolute source alias')
    target = physical(path.parent / link)  # Reject directory aliases and alias chains.
    demand(target.is_relative_to(ROOT) and target.relative_to(ROOT).as_posix() in names,
           'source alias target must be tracked inside repository')
    return target, link


def source_fingerprint(path, names, allowance, hidden=None):
    rel = Path(os.path.abspath(path)).relative_to(ROOT).as_posix()
    if hidden and rel in hidden:
        demand(os.path.lexists(path) and Path(path).lstat().st_mode & 0o777 == 0, 'withheld source is readable: ' + rel)
        return {'path': str(path), 'kind': 'withheld', 'blob': hidden[rel], 'bytes': 0}
    target, link = source_target(path, names)
    if link is None:
        return dict(fingerprint(target, allowance), kind='regular')
    initial = Path(path).lstat()
    link_bytes = len(os.fsencode(link))
    content = fingerprint(target, allowance - link_bytes)
    final = Path(path).lstat()
    demand((initial.st_mode, initial.st_size, initial.st_mtime_ns, initial.st_ctime_ns) ==
           (final.st_mode, final.st_size, final.st_mtime_ns, final.st_ctime_ns)
           and os.readlink(path) == link, 'source alias changed during hashing')
    return {'path': str(path), 'kind': 'symlink', 'link': link, 'target': content,
            'bytes': link_bytes + content['bytes']}


def inventory(paths, source_names=None):
    demand(len(paths) <= MAX_FILES, 'file inventory exceeds bound')
    rows, remaining = [], MAX_TOTAL
    hidden = withheld() if source_names is not None else None
    for path in sorted(paths):
        row = (fingerprint(path, remaining) if source_names is None
               else source_fingerprint(path, source_names, remaining, hidden))
        remaining -= row['bytes']
        rows.append(row)
    return rows


def source_inventory(names=None):
    names = tracked() if names is None else names
    return inventory([ROOT / path for path in names], set(names))


def tree(directory):
    directory = physical(directory)
    demand(directory.is_dir(), 'missing identity directory: ' + str(directory))
    paths = []
    for parent, directories, files in os.walk(directory):
        for name in directories + files:
            physical(Path(parent) / name)
        paths.extend(Path(parent) / name for name in files)
        demand(len(paths) <= MAX_FILES, 'directory inventory exceeds bound')
    return paths


def module_file(module):
    demand(isinstance(module, str) and lean_deps().MODULE_NAME.fullmatch(module), 'invalid module name')
    return module.replace('.', '/') + '.lean'


@functools.cache
def lean_deps():
    path = Path(__file__).resolve().with_name('lean-deps.py')
    spec = importlib.util.spec_from_file_location(
        'receipt_lean_deps', path)
    module = importlib.util.module_from_spec(spec)
    exec(compile(path.read_bytes(), str(path), 'exec', dont_inherit=True), module.__dict__)
    return module


def helper(name):
    spec = importlib.util.spec_from_file_location('receipt_' + name, ROOT / 'scripts' / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module  # dataclasses resolve annotations through sys.modules
    spec.loader.exec_module(module)
    return module


def context(plan):
    overlays = set(OVERLAYS) | {name for name in os.environ
        if name.startswith(('LEAN_', 'LAKE_', 'DYLD_')) and name != 'LEAN_NUM_THREADS'}
    for name in overlays:
        demand(not os.environ.get(name), 'environment overlay: ' + name)
    demand(not (ROOT / 'lakefile.lean').exists(), 'lakefile.lean shadows selected configuration')
    manifest = load(ROOT / 'lake-manifest.json')
    demand(manifest.get('packages') == [] and manifest.get('packagesDir') == '.lake/packages'
           and manifest.get('lakeDir') == '.lake', 'external Lake package closure is unsupported')
    packages = ROOT / '.lake/packages'
    demand(not packages.exists() or not tree(packages), 'unrecorded Lake packages')
    names = tracked()
    for path in git('ls-files', '--others', '--exclude-standard', '-z').decode().split('\0')[:-1]:
        demand(not path.endswith(('.lean', '.json', '.toml', '.py', '.sh')), 'untracked build input: ' + path)
    demand(all(module_file(m) in names for m in plan['modules']), 'selected module source is not tracked')
    toolchain = physical(plan['toolchain'])
    tools = inventory([toolchain / 'bin/lean', toolchain / 'bin/lake', toolchain / 'bin/leanchecker',
                       Path(sys.executable).resolve()])
    return {'revision': revision(), 'sources': source_inventory(names),
            'tools': tools, 'lean_library': inventory(tree(toolchain / 'lib/lean'))}


def compiled(plan):
    own = ROOT / '.lake/build/lib/lean'
    files = tree(own)
    names = set(tracked())
    for path in files:
        suffix = str(path.relative_to(own))
        if '.olean' in suffix:
            source = suffix.split('.olean', 1)[0] + '.lean'
            demand(source in names, 'compiled module has no tracked source: ' + suffix)
            demand(source not in ('Init.lean', 'Std.lean', 'Lean.lean')
                   and not source.startswith(('Init/', 'Std/', 'Lean/')), 'standard-library module shadow')
    for module in plan['modules'] + ['tools.Assurance']:
        base = own / module.replace('.', '/')
        demand(base.with_suffix('.olean').is_file(), 'missing selected compiled module: ' + module)
        demand(base.with_suffix('.trace').is_file(), 'missing selected Lake trace: ' + module)
    return inventory(files)


def profiles():
    split = helper('normalize-generated').split_generated
    result = {}
    names = set(tracked())
    for path in sorted(names):
        if path.endswith('/Gen.lean'):
            identity = source_fingerprint(ROOT / path, names, MAX_TOTAL)
            target, _ = source_target(ROOT / path, names)
            raw = read_file(target, MAX_JSON)
            demand(identity == source_fingerprint(ROOT / path, names, MAX_TOTAL)
                   and hashlib.sha256(raw).hexdigest() ==
                   (identity['target'] if identity['kind'] == 'symlink' else identity)['sha256'],
                   'generated source changed during profile read')
            metadata, _ = split(raw)
            result[path] = {'sha256': hashlib.sha256(raw).hexdigest(), 'metadata': metadata,
                            'scope': 'validated-header' if metadata else 'legacy-or-unannotated'}
    return result


def plan_for(attempt):
    attempt = physical(attempt)
    plan = load(attempt / 'plan.json')
    demand(set(plan) == {'schema', 'root', 'attempt', 'toolchain', 'profile', 'lock', 'modules', 'scope', 'python', 'revision', 'sources', 'guard', 'allow_dirty'},
           'unknown plan fields')
    demand(type(plan['allow_dirty']) is bool, 'invalid plan dirty-tree flag')
    demand(type(plan['schema']) is int and plan['schema'] == 1 and plan['root'] == str(ROOT)
           and plan['attempt'] == str(attempt), 'plan root/attempt mismatch')
    demand(plan['scope'] in ('all-shipped-modules', 'explicit-modules') and plan['modules'] == sorted(set(plan['modules']))
           and bool(plan['modules']), 'invalid plan scope')
    for module in plan['modules']:
        module_file(module)
    if plan['scope'] == 'all-shipped-modules':
        demand(plan['modules'] == helper('assumptions').shipped_modules(), 'shipped inventory changed')
    demand(plan['python'] == str(Path(sys.executable).resolve()), 'planned Python identity differs')
    mapping(plan['guard'], 'planned guard')
    demand(plan['guard'] == fingerprint(plan['guard']['path']), 'reviewed guard identity changed')
    demand(isinstance(plan['profile'], str) and 0 < len(plan['profile']) <= 128, 'invalid run profile label')
    return plan


def artifact_rows(freshness):
    """module -> its row in the audit's freshness binding (scripts/assumptions.py
    `replay_and_freshness`): the olean the audit loaded, its source, and both digests."""
    rows = freshness.get('artifacts')
    demand(isinstance(rows, list) and len(rows) <= MAX_ARTIFACTS, 'invalid audit artifact binding')
    bound = {}
    for row in rows:
        mapping(row, 'audit artifact')
        demand(isinstance(row.get('module'), str) and row['module'] not in bound, 'invalid audit artifact binding')
        bound[row['module']] = row
    return bound


def fresh_artifact(row):
    """A module the audit loaded from neither the root Lake build nor the toolchain, such as a
    registered witness fixture (scripts/assumptions.py compiles those under
    .lake/assurance/witness-fixtures): bound only by its row of the audit, whose olean must lie in
    this checkout's .lake and whose source must be tracked, both still with the audited digests."""
    olean, source = row.get('olean'), row.get('source')
    parts = Path(olean).parts if isinstance(olean, str) else ()
    demand(parts[:1] == ('.lake',) and '..' not in parts and isinstance(source, str) and source in tracked(),
           'audit module artifact not bound to this checkout: ' + row['module'])
    demand(fingerprint(ROOT / olean)['sha256'] == row.get('olean_sha256')
           and fingerprint(ROOT / source)['sha256'] == row.get('source_sha256'),
           'audit module artifact stale: ' + row['module'])


def audit_ok(plan, audit):
    mapping(audit, 'audit')
    demand(audit.get('status') == 'pass' and audit.get('scope') == plan['scope']
           and audit.get('modules') == plan['modules'] and audit.get('build_checked') is True,
           'audit status/scope/build mismatch')
    theorems = audit.get('theorems')
    demand(isinstance(theorems, list) and bool(theorems) and len(theorems) <= MAX_THEOREMS,
           'empty/oversized theorem inventory')
    for theorem in theorems:
        mapping(theorem, 'theorem entry')
    nodes = audit.get('nodes')
    demand(isinstance(nodes, list) and len(nodes) <= MAX_DECLARATIONS, 'invalid declaration graph')
    for node in nodes:
        mapping(node, 'declaration entry')
        demand(all(isinstance(node.get(key), str) for key in ('name', 'module', 'kind'))
               and isinstance(node.get('dependencies'), list)
               and all(isinstance(d, str) for d in node['dependencies']), 'invalid declaration entry')
    demand(type(audit.get('theorem_count')) is int and audit['theorem_count'] == len(theorems)
           and len({t['name'] for t in theorems}) == len(theorems)
           and all(t['module'] in plan['modules'] and t['allowed'] is True for t in theorems),
           'invalid theorem inventory')
    policy_path = ROOT / 'assurance/policy.json'
    load(policy_path)  # Enforce duplicate-key/size bounds before the existing policy loader.
    auditor = helper('assumptions')
    policy = auditor.load_policy(policy_path)
    recalculated = auditor.apply_policy(audit, policy)
    for key in recalculated:
        demand(audit.get(key) == recalculated[key], 'audit graph/policy mismatch: ' + key)
    demand(audit['policy_sha256'] == fingerprint(policy_path)['sha256']
           and audit['lean_toolchain'] == read_file(ROOT / 'lean-toolchain', 4096).decode().strip(),
           'audit policy/toolchain mismatch')
    freshness = mapping(audit.get('freshness'), 'audit freshness')
    bound = None  # the audit's own artifact rows, read once a module is in neither library
    validated_modules = set()
    for node in nodes:
        module = node['module']
        if module and module not in validated_modules:
            module_file(module)
            relative = module.replace('.', '/') + '.olean'
            own, standard = ROOT / '.lake/build/lib/lean' / relative, Path(plan['toolchain']) / 'lib/lean' / relative
            if not (own.is_file() or standard.is_file()):
                bound = artifact_rows(freshness) if bound is None else bound
                demand(module in bound, 'audit module artifact missing: ' + module)
                fresh_artifact(bound[module])
            validated_modules.add(module)
    # S1: the kernel re-checked every non-toolchain module of the audited closure, with the
    # planned toolchain's own leanchecker; H1: the audit is bound to the planned revision.
    replay = audit['kernel_replay']
    toolchain = Path(plan['toolchain'])
    demand(replay['status'] == 'pass' and replay['reused'] == [] and set(plan['modules']) <= set(replay['modules'])
           and replay['tool_sha256'] == fingerprint(toolchain / 'bin/leanchecker')['sha256']
           and replay['lean_sha256'] == fingerprint(toolchain / 'bin/lean')['sha256']
           and replay['toolchain'] == audit['lean_toolchain'], 'kernel replay missing, failed or from another toolchain')
    demand(freshness.get('revision') == plan['revision']
           and mapping(freshness.get('lake_trace_check'), 'trace check').get('status') == 'up-to-date',
           'audit is not bound to the planned revision and current Lake traces')
    extractor = mapping(audit['extractor'], 'audit extractor')
    for key, path in [('source_sha256', ROOT / 'tools/Assurance.lean'),
                      ('olean_sha256', ROOT / '.lake/build/lib/lean/tools/Assurance.olean'),
                      ('lake_trace_sha256', ROOT / '.lake/build/lib/lean/tools/Assurance.trace'),
                      ('executable_sha256', ROOT / '.lake/build/bin/assurance'),
                      ('lean_toolchain_sha256', ROOT / 'lean-toolchain'), ('lake_config_sha256', ROOT / 'lakefile.toml')]:
        demand(extractor.get(key) == fingerprint(path)['sha256'], 'extractor identity mismatch: ' + key)


def worker(attempt):
    plan = plan_for(attempt)
    demand(os.environ.get('LEAN_NUM_THREADS') == '1', 'guard single-thread environment is missing')
    descriptor = os.open(physical(plan['lock']), os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(descriptor, 'rb') as lock:
        demand(stat.S_ISREG(os.fstat(lock.fileno()).st_mode), 'guard lock is not regular')
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            pass
        else:
            raise ValueError('worker requires an already-held root guard lock')
    demand(str(Path(os.environ['PATH'].split(os.pathsep)[0])) == str(Path(plan['toolchain']) / 'bin'),
           'selected toolchain must be first on PATH')
    before = context(plan)
    demand(before['revision'] == plan['revision'] and before['sources'] == plan['sources'],
           'planned source context changed before guarded audit')
    write_new(Path(attempt) / 'before.json', before)
    argv = [plan['python'], str(ROOT / 'scripts/assumptions.py'), '--output', str(Path(attempt) / 'audit.json')]
    if plan['scope'] == 'explicit-modules':
        for module in plan['modules']:
            argv += ['--module', module]
    # The guard caps the whole process tree at 8 GiB (check.sh); four concurrent leanchecker
    # replays (the assumptions.py default on a 4-CPU runner) exceed it, two fit.
    os.environ['AIR2LEAN_REPLAY_JOBS'] = str(REPLAY_JOBS)
    result = run_child(argv, ROOT)  # The outer guard owns the timeout; cancellation stops the group.
    if result.returncode:
        return result.returncode if result.returncode > 0 else 128 - result.returncode
    after = context(plan)
    demand(before == after, 'source/tool/library context changed during audit')
    audit_ok(plan, load_audit(Path(attempt) / 'audit.json'))
    write_new(Path(attempt) / 'after.json', {'context': after, 'compiled': compiled(plan), 'profiles': profiles()})
    return 0


def evidence_matches(rows, paths):
    expected = [fingerprint(path) for path in paths]
    demand(isinstance(rows, list) and len(rows) == len(expected), 'guard identity inventory mismatch')
    for row, actual in zip(rows, expected):
        demand(isinstance(row, dict), 'malformed guard identity row')
        demand(all(row.get(key) == actual[key] for key in ('path', 'sha256', 'bytes')),
               'guard identity mismatch: ' + actual['path'])


def replay_summary(audit):
    """Receipt copy of the audit's kernel replay: tool identity and replayed module digest."""
    replay = audit['kernel_replay']
    return {key: replay[key] for key in ('tool', 'tool_sha256', 'lean_sha256', 'toolchain', 'modules_sha256', 'status')}


def tree_state(plan):
    count = sum(row.get('kind') == 'withheld' for row in plan['sources'])
    return dict(plan['revision'], dirty_allowed=plan['allow_dirty'], **({'withheld': count} if count else {}))


def float_labels(audit):
    """Receipt copy of the audit's float-semantics summary plus each stated theorem's label."""
    labels = {t['name']: t['float_semantics']['label'] for t in audit['theorems']
              if t.get('float_semantics', {}).get('scope') == 'stated'}
    return dict(audit['float_semantics'], theorems=dict(sorted(labels.items())))


def caller_obligations(audit):
    """W1: theorems whose kernel closure reaches a generated definition with a caller-supplied
    Allocator/Io parameter, with those premises (docs/premises.md ALC-09, IOM-01)."""
    try:
        return helper('premise_markers').caller_obligations(audit, ROOT)
    except (OSError, ValueError, KeyError) as error:
        raise ValueError('caller obligations: ' + str(error)) from error


def seal(attempt):
    attempt = physical(attempt)
    plan = plan_for(attempt)
    before, after, guard = [load(attempt / name) for name in ('before.json', 'after.json', 'guard.json')]
    audit = load_audit(attempt / 'audit.json')
    demand(type(guard.get('schema')) is int and guard['schema'] == 1 and guard.get('outcome') == 'success'
           and type(guard.get('exit_code')) is int and guard['exit_code'] == 0
           and type(guard.get('child_status')) is int and guard['child_status'] == 0
           and guard.get('log_truncated') is False and guard.get('drain_incomplete') is False,
           'guard did not complete successfully')
    overrides = mapping(guard.get('environment_overrides'), 'guard environment overrides')
    command = [plan['python'], str(ROOT / 'scripts/proof-receipt.py'), 'worker', str(attempt)]
    demand(guard.get('requested_command') == command and guard.get('command') == command
           and guard.get('cwd') == str(ROOT) and guard.get('profile') == plan['profile']
           and guard.get('phase') == 'proof' and guard.get('lock') == plan['lock']
           and guard.get('revision') == before['revision']
           and overrides.get('LEAN_NUM_THREADS') == '1', 'guard invocation mismatch')
    evidence_matches(guard['inputs'], [attempt / 'plan.json'] + [ROOT / path for path in INPUTS] + [Path(plan['guard']['path'])])
    evidence_matches(guard['outputs'], [attempt / path for path in OUTPUTS])
    evidence_matches(guard['pins'], [ROOT / 'lean-toolchain', ROOT / 'zig-patch/versions.toml'])
    evidence_matches([guard['guard']], [plan['guard']['path']])
    ps = shutil.which('ps')
    demand(ps is not None, 'guard observer tool missing')
    evidence_matches(guard['tools'], [plan['python'], plan['python'], Path(ps).resolve(),
                                    Path(plan['toolchain']) / 'bin/lean', Path(plan['toolchain']) / 'bin/lake',
                                    Path(plan['toolchain']) / 'bin/leanchecker'])
    logfile = fingerprint(attempt / 'guard.log')
    demand(guard['log'] == logfile['path'] and guard['log_sha256'] == logfile['sha256']
           and guard['log_bytes'] == logfile['bytes'], 'guard log mismatch')
    demand(before['revision'] == plan['revision'] and before['sources'] == plan['sources']
           and before == after['context'] == context(plan), 'source context stale')
    demand(after['compiled'] == compiled(plan) and after['profiles'] == profiles(), 'compiled/profile context stale')
    audit_ok(plan, audit)
    demand(not plan['revision']['tracked_dirty'] or plan['allow_dirty'], 'tracked changes: a release receipt needs a clean tree')
    # The audit's float-semantics summary (recomputed by audit_ok) states which semantics the
    # numerical theorems concern; it never claims binary/native correspondence.
    write_new(attempt / 'receipt.json', {'schema': 3, 'status': 'audited', 'authentication': 'not_attested',
              'proof_scope': 'selected compiled Lean theorem dependency policy only',
              'source_correspondence': 'not_attested', 'native_adequacy': 'not_attested',
              'attempt': str(attempt), 'theorem_count': audit['theorem_count'],
              'float_semantics': float_labels(audit), 'kernel_replay': replay_summary(audit),
              'tree': tree_state(plan), 'caller_obligations': caller_obligations(audit),
              'artifacts': inventory([attempt / n for n in ('plan.json', *OUTPUTS, 'guard.json', 'guard.log')])})


def release_ready(receipt):
    """A release consumes only receipts sealed over a clean, whole tree: never under --allow-dirty,
    never over a restricted CI checkout that withheld files."""
    tree = mapping(receipt.get('tree'), 'receipt tree state')
    demand(tree.get('dirty_allowed') is False and tree.get('tracked_dirty') is False,
           'receipt was sealed over a dirty tree (tree.dirty_allowed); a release needs a clean-tree receipt')
    demand(not tree.get('withheld'),
           'receipt was sealed over a restricted checkout (tree.withheld); a release needs the whole tree')


def verify(attempt, release=False):
    attempt = physical(attempt)
    receipt = load(attempt / 'receipt.json')
    demand(set(receipt) == {'schema', 'status', 'authentication', 'proof_scope', 'source_correspondence',
                          'native_adequacy', 'attempt', 'theorem_count', 'float_semantics', 'kernel_replay',
                          'tree', 'caller_obligations', 'artifacts'} and
           type(receipt['schema']) is int and receipt['schema'] == 3 and receipt['status'] == 'audited' and receipt['attempt'] == str(attempt)
           and receipt['authentication'] == receipt['source_correspondence'] == receipt['native_adequacy'] == 'not_attested'
           and receipt['proof_scope'] == 'selected compiled Lean theorem dependency policy only',
           'invalid receipt')
    demand(receipt['artifacts'] == inventory([attempt / n for n in ('plan.json', *OUTPUTS, 'guard.json', 'guard.log')]),
           'receipt artifacts changed')
    plan, after, audit = plan_for(attempt), load(attempt / 'after.json'), load_audit(attempt / 'audit.json')
    demand(type(receipt['theorem_count']) is int and receipt['theorem_count'] == audit['theorem_count'], 'receipt theorem count mismatch')
    # audit_ok below recomputes the audit labels, which never claim binary correspondence.
    demand(receipt['float_semantics'] == float_labels(audit),
           'receipt float-semantics labels differ from the audit or claim binary correspondence')
    demand(receipt['kernel_replay'] == replay_summary(audit) and receipt['tree'] == tree_state(plan)
           and (not plan['revision']['tracked_dirty'] or plan['allow_dirty']),
           'receipt kernel replay or tree state differs from the audit')
    demand(receipt['caller_obligations'] == caller_obligations(audit),
           'receipt caller obligations differ from the audited theorems and generated markers')
    demand(after['context'] == context(plan) and after['compiled'] == compiled(plan)
           and after['profiles'] == profiles(), 'receipt stale')
    audit_ok(plan, audit)
    if release:
        release_ready(receipt)
    return {'status': 'current', 'checking': 'not_rerun', 'authentication': 'not_attested',
            'tree': 'restricted' if receipt['tree'].get('withheld') else
            'dirty-allowed' if receipt['tree']['dirty_allowed'] else 'clean'}


def main():
    if len(sys.argv) > 1 and sys.argv[1] in ('manifest', 'check-manifest'):
        return helper('artifact-manifest').manifest_main(sys.argv[1:])  # Loaded only when used.
    if sys.argv[1:] == ['inputs']:  # The guard's --input paths, one source (proof-receipts/check.sh).
        print('\n'.join(INPUTS))
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('prepare', 'worker', 'seal', 'verify'))
    parser.add_argument('attempt', type=Path)
    parser.add_argument('--toolchain', type=Path)
    parser.add_argument('--profile')
    parser.add_argument('--guard', type=Path, default=ROOT / 'scripts/build-guard.py')
    parser.add_argument('--guard-sha256')
    parser.add_argument('--module', action='append', default=[])
    parser.add_argument('--allow-dirty', action='store_true',
                        help='audit a tree with uncommitted tracked changes; recorded in the receipt')
    parser.add_argument('--release', action='store_true',
                        help='verify: also refuse a receipt sealed over a dirty tree (release use)')
    parser.add_argument('--lock', type=Path, default=Path(os.environ.get('AIR2LEAN_BUILD_LOCK',
                                                              str(Path.home() / '.cache/air2lean/build.lock'))))
    a = parser.parse_args()
    if a.release and a.action != 'verify':
        parser.error('--release applies to verify only')
    try:
        demand(a.attempt.is_absolute(), 'attempt path must be absolute')
        attempt = physical(a.attempt)
        if a.action == 'prepare':
            demand(a.toolchain is not None and a.profile is not None, 'prepare needs toolchain and profile label')
            demand(a.toolchain.is_absolute(), 'toolchain path must be absolute')
            guard = fingerprint(a.guard)
            if a.guard != ROOT / 'scripts/build-guard.py':
                demand(a.guard_sha256 is not None, 'external guard requires reviewed --guard-sha256')
            if a.guard_sha256 is not None:
                demand(bool(re.fullmatch('[0-9a-f]{64}', a.guard_sha256)) and a.guard_sha256 == guard['sha256'],
                       'reviewed guard SHA256 mismatch')
            modules = sorted(set(a.module)) if a.module else helper('assumptions').shipped_modules()
            for module in modules:
                module_file(module)
            plan = {'schema': 1, 'root': str(ROOT), 'attempt': str(attempt),
                    'toolchain': str(physical(a.toolchain)), 'profile': a.profile, 'lock': str(physical(a.lock)),
                    'modules': modules, 'scope': 'explicit-modules' if a.module else 'all-shipped-modules',
                    'python': str(Path(sys.executable).resolve()), 'revision': revision(),
                    'sources': source_inventory(), 'guard': guard, 'allow_dirty': a.allow_dirty}
            demand(not plan['revision']['tracked_dirty'] or a.allow_dirty,
                   'tracked changes: commit them or pass --allow-dirty (recorded in the receipt)')
            attempt.mkdir(mode=0o700)
            write_new(attempt / 'plan.json', plan)
        elif a.action == 'worker':
            return worker(attempt)
        elif a.action == 'seal':
            seal(attempt)
        else:
            print(json.dumps(verify(attempt, a.release)))
        return 0
    except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.SubprocessError) as error:
        print('proof receipt unavailable/stale: ' + str(error), file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print('proof receipt incomplete: interrupted; no receipt was published', file=sys.stderr)
        return 130


if __name__ == '__main__':
    raise SystemExit(main())
