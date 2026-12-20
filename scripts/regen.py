#!/usr/bin/env python3
"""Bring every generated file up to date, in dependency order (scripts/regen.sh).

  regen.sh [--pr] [--only STEP[,STEP]] [--no-commit] [--keep-going]   regenerate
  regen.sh --check [--pr]                                             check only (preflight, op table, pins)
  regen.sh --list [--json]                                            steps, scope and outputs

Each step drives the repository's own generator (coverage.py, premises.py, theorem-inventory.py,
support-matrix.py, gen-integrity.py, provenance-evidence.py, ...). A step whose own check passes is
skipped, so a second run changes nothing. Heavy builds run under scripts/build-guard.py and are
retried while the build lock is busy (exit 75). With AIR2LEAN_CAS_DIR set, Lake builds, patched
compilers and pristine compiler sources come from the shared cache (scripts/cas.py).

Scope: a `tree` step generates the whole-tree files of assurance/generated.json (coverage
inventories, premise index, provenance fixtures). They are never committed: CI produces them on
the tested tree and publishes them on the `generated` branch (docs/ci.md); here they are only
regenerated in place for local tools, and `--pr` skips them. Every other step is `pr`: its
committed output is checked in every CI run, so a PR regenerates it.

Provenance runs last: its proof receipts need a clean committed tree, so when a fixture is stale
the earlier (committed) outputs are committed first, then both fixtures are regenerated in place
by scripts/generated.py. `--no-commit` stops before that commit.
Exit 0: up to date; 1: a step failed; 2: usage; 3: provenance needs commits (--no-commit).
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import par  # noqa: E402
PY = sys.executable
LOCK_BUSY = 75
WORK = ROOT / '.lake/regen'


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


cas = load('cas', 'cas.py')


class Failed(Exception):
    def __init__(self, message, code=1):
        super().__init__(message)
        self.code = code  # 3: provenance needs commits (--no-commit)


def log(message):
    print('regen: ' + message, file=sys.stderr, flush=True)


def run(argv, env=None, check=True, quiet=False, **kw):
    if not quiet:
        log('$ ' + ' '.join(map(str, argv)))
    done = subprocess.run([str(a) for a in argv], cwd=ROOT, env=env, **kw)
    if check and done.returncode != 0:
        raise Failed('%s exited %d' % (' '.join(map(str, argv[:4])), done.returncode))
    return done


def ok(argv, env=None):
    """Whether a check command passes (its output is suppressed)."""
    return run(argv, env=env, check=False, quiet=True, stdout=subprocess.DEVNULL,
               stderr=subprocess.DEVNULL).returncode == 0


def lake_env():
    return dict(os.environ, **cas.lake_env())


def lock_retries():
    """Attempts of a heavy command while the build lock is busy (at least one)."""
    return max(1, int(os.environ.get('AIR2LEAN_LOCK_RETRIES', '6')))


def retry_while_busy(name, attempt, busy):
    """attempt(n) until it returns a result that busy() rejects no more (the build lock was busy
    longer than AIR2LEAN_LOCK_WAIT), at most AIR2LEAN_LOCK_RETRIES times, 120 s apart."""
    retries = lock_retries()
    for n in range(1, retries + 1):
        result = attempt(n)
        if n == retries or not busy(result):
            return result
        log('build lock busy during %s (attempt %d); retrying in 120 s' % (name, n))
        time.sleep(120)


def guarded(name, argv, env=None, timeout=18000, tools=(), rss_mib=6144, jobs=1, lean_threads=1):
    """argv under scripts/build-guard.py (lock AIR2LEAN_BUILD_LOCK), retried while the lock is busy;
    its RSS limit is AIR2LEAN_REGEN_RSS_MIB, else `rss_mib` (the guard reserves that much of the
    machine's build memory budget while the step runs). The default 6144 MiB is the largest
    measured peak of the fixed steps, `claims` building its modules in a cold worktree at 4131 MiB,
    plus 30%, in whole GiB. Returns (report path, log path)."""
    WORK.mkdir(parents=True, exist_ok=True)
    report, logfile = WORK / (name + '.guard.json'), WORK / (name + '.guard.log')
    wait = os.environ.get('AIR2LEAN_LOCK_WAIT', '21600')
    code = retry_while_busy(name, lambda n: run(
        [PY, 'scripts/build-guard.py', '--cwd', ROOT, '--lock-wait', wait, '--timeout', timeout,
         '--rss-mib', os.environ.get('AIR2LEAN_REGEN_RSS_MIB', rss_mib), '--log-bytes', 16 << 20,
         '--report', report, '--log', logfile, '--jobs', jobs, '--lean-threads', lean_threads,
         *[arg for tool in tools for arg in ('--tool', str(tool))], '--', *argv],
        env=env, check=False).returncode, lambda code: code == LOCK_BUSY)
    if code != 0:
        raise Failed('%s failed (exit %d); log %s' % (name, code, logfile))
    return report, logfile


def write_if_changed(path, data):
    path = ROOT / path
    if path.exists() and path.read_bytes() == data:
        return False
    staged = path.with_name(path.name + '.partial')
    staged.write_bytes(data)
    os.replace(staged, path)
    log('wrote ' + str(path.relative_to(ROOT)))
    return True


def versions():
    return [v['version'] for v in json.loads((ROOT / 'compatibility.json').read_text())['zig']['versions']]


# ------------------------------------------------------------------ steps

def generation_workers():
    """Use the requested concurrency, or sample spare cores for this phase."""
    return min(256, par.workers() if os.environ.get('AIR2LEAN_JOBS') else par.build_workers())


def step_translator(check):
    """`lake build air2lean`: the translator that later steps run."""
    # Bound simultaneous compiler processes by the same RSS allowance as the guard.
    slots = max(1, int(os.environ.get('AIR2LEAN_REGEN_RSS_MIB', '6144')) // 2048)
    guarded('translator', ['lake', 'build', 'air2lean'], env=lake_env(), timeout=3600,
            lean_threads=min(slots, generation_workers()))


def step_gen(check):
    """Generated modules from committed AIR; `write` ends with the full check itself."""
    env = dict(os.environ, AIR2LEAN_JOBS=str(generation_workers()))
    command = [PY, '-B', 'scripts/gen-integrity.py']
    if not check:
        # Write skips current modules and checks every output using its existing translations.
        result = run(command + ['write'], env=env, check=False, stderr=subprocess.PIPE, text=True)
        for line in result.stderr.splitlines():
            if not line.startswith('ok '):
                print(line, file=sys.stderr)
        if result.returncode:
            raise Failed('generated module update failed')
    elif not ok(command + ['check'], env=env):
        raise Failed('generated modules are stale; regenerate with: scripts/gen-integrity.py write')


def step_invgen(check):
    """Generated loop invariants (`Inv.lean`) from the translated modules `gen` wrote: always a
    generator run, which also sees what the records do not hash (docs/invariant-synthesis.md); a
    check runs with the network disabled (`--offline`)."""
    guarded('invgen', [PY, '-B', 'scripts/invgen.py', *(['check', '--offline'] if check else ['write'])],
            env=lake_env(), timeout=3600, jobs=generation_workers())


def simple(check_argv, write_argv):
    def step(check):
        if ok(check_argv):
            return
        if check:
            raise Failed('stale; regenerate with: ' + ' '.join(write_argv))
        run(write_argv)
        run(check_argv)
    return step


def step_aircert(check):
    """Run the independent example checks together. --write also checks its outputs."""
    jobs = par.workers(jobs=generation_workers(), mem_mib=1024)
    command = [PY, '-B', 'tests/roadmap/air-semantics/test_cli.py',
               ROOT / '.lake/build/bin/air2lean', '--jobs', str(jobs)]
    if check:
        run(command)
    elif not ok(command):
        run(command + ['--write'])


def step_op_table(check):
    fresh = run([ROOT / '.lake/build/bin/air2lean', '--print-op-table'], quiet=True, stdout=subprocess.PIPE).stdout
    target = 'coverage/op-table/op-table.json'
    if check:
        if (ROOT / target).read_bytes() != fresh:
            raise Failed(target + ' is stale')
    else:
        write_if_changed(target, fresh)


def step_coverage(check):
    with tempfile.TemporaryDirectory(prefix='air2lean-regen.') as scratch:
        for version in versions():
            source = cas.pristine_source(ROOT, version, Path(scratch) / version)
            args = ['--version', version, '--source', source, '--os', 'linux', '--inventory',
                    'coverage/%s.json' % version]
            if not ok([PY, 'scripts/coverage.py', 'check', *args]):
                if check:
                    raise Failed('coverage/%s.json is stale; run scripts/regen.sh' % version)
                run([PY, 'scripts/coverage.py', 'generate', *args])
                run([PY, 'scripts/coverage.py', 'check', *args])
    run([PY, 'scripts/coverage.py', 'l14', 'coverage/0.14.1.json', 'coverage/0.15.2.json', 'coverage/0.16.0.json'])


def step_pins(check):
    """Input pins of the L04 try-pointers integration (check-artifacts.py): its retained
    translation and the exporter it was taken with. Outputs are pinned, not translator sources:
    check.sh and gen-integrity.py re-translate and compare the output itself. Also the retained
    translations in the `artifacts` inventories of fixture manifests their check scripts compare:
    `gen`/`exports` regenerate those translations, so their hashes follow."""
    digest = lambda rel: cas.sha256_file(ROOT / rel)

    def sync(rel, fields, section=None, drop=()):
        data = json.loads((ROOT / rel).read_text())
        target = data if section is None else data[section]
        if all(target.get(k) == v for k, v in fields.items()) and not any(k in target for k in drop):
            return
        if check:
            raise Failed(rel + ' pins are stale')
        for k in drop:
            target.pop(k, None)
        target.update(fields)
        write_if_changed(rel, (json.dumps(data, indent=2) + '\n').encode())

    # The v1 emitter pin is dropped, so a format change is a regen.
    sync('tests/roadmap/try-pointers/emitter-integration.json',
         {'format': 'l04-emitter-integration-inputs-v2',
          'current_generated_sha256': digest('tests/roadmap/try-pointers/TryPointers/Gen.lean')},
         drop=['current_emitter_sha256'])
    sync('tests/roadmap/try-pointers/integration-qualification.json',
         {'current_exporter_sha256': digest('zig-patch/air-json/json.zig')})
    retained = {'tests/roadmap/try-pointers/aliases/provenance.json': ['TryAliases/Gen.lean'],
                'tests/roadmap/packed-fields/compiler-provenance.json':
                    ['PackedFieldsFresh/Gen.lean', 'PackedFieldsX86/Gen.lean']}
    for rel, gens in retained.items():
        sync(rel, {g: digest(Path(rel).parent / g) for g in gens}, section='artifacts')


def step_exports(check):
    """tests/roadmap/<fixture>/exports.lock.json of every fixture with an export manifest
    (scripts/fixture-exports.py): when a lock is stale (the exporter, a source or the manifest
    changed), the fixture is re-exported with the patched compilers of this checkout and its lock
    rewritten; a changed export is a reviewed diff."""
    tool = [PY, '-B', 'scripts/fixture-exports.py']
    names = run(tool + ['list'], quiet=True, stdout=subprocess.PIPE, text=True).stdout.split()
    stale = [n for n in names if not ok(tool + ['check', n])]
    if not stale:
        return
    if check:
        raise Failed(', '.join('tests/roadmap/%s/exports.lock.json' % n for n in stale) +
                     ' stale; run scripts/regen.sh --only exports')
    run(tool + ['export'] + stale)
    run(tool + ['check'] + stale)


def step_claims(check):
    """tests/roadmap/claims/fixture-report.json from the statement extractor (Lean build)."""
    guarded('claims', ['bash', 'tests/roadmap/claims/check.sh'] + ([] if check else ['--write']),
            env=lake_env(), timeout=7200)


def step_assurance_statements(check):
    """The kernel statement structures consumed by the coverage-report regressions."""
    source = 'tests/roadmap/assurance/StatementBinding.lean'
    module = 'tests.roadmap.assurance.StatementBinding'
    fixtures = ROOT / '.lake/assurance/fixtures/lean'
    olean = fixtures / (module.replace('.', '/') + '.olean')
    olean.parent.mkdir(parents=True, exist_ok=True)
    inherited_path = os.environ.get('LEAN_PATH', '')
    env = dict(lake_env(), LEAN_PATH=str(fixtures) +
               (os.pathsep + inherited_path if inherited_path else ''))
    guarded('assurance-statements-deps', [PY, '-B', 'scripts/lean-deps.py', '--build', source], env=env)
    guarded('assurance-statements-compile', ['lake', 'env', 'lean', '-o', olean, source], env=env)
    audit = WORK / 'statement-binding.json'
    guarded('assurance-statements-audit', ['bash', 'scripts/assumptions.sh', '--no-build',
                                           '--module', module, '--output', audit], env=env)
    report = json.loads(audit.read_text())
    if report['status'] != 'pass':
        raise Failed('statement-binding assurance audit failed')
    fields = ('name', 'module', 'dependencies', 'statement_dependencies', 'conclusion_dependencies',
              'conclusion', 'statement')
    target = 'tests/roadmap/coverage-report/statement-binding.json'
    expected = json.loads((ROOT / target).read_text())
    expected['theorems'] = [{k: t[k] for k in fields} for t in report['theorems']]
    data = (json.dumps(expected, indent=2) + '\n').encode()
    if check:
        if (ROOT / target).read_bytes() != data:
            raise Failed(target + ' is stale; run scripts/regen.sh --only assurance-statements')
    else:
        write_if_changed(target, data)


def step_audit_exposure(check):
    """tests/roadmap/architecture-audit/claims/exposure-report.json: the kernel statements of the
    audit fixtures (their fingerprints and redirections follow the library they import)."""
    snapshot = [PY, '-B', 'tests/roadmap/architecture-audit/claims/snapshot.py']
    # One guarded run, so one build-lock admission: build.sh builds the libraries the fixtures
    # import, then audits the fixtures.
    guarded('audit-exposure', ['bash', 'tests/roadmap/architecture-audit/claims/build.sh'],
            env=lake_env(), timeout=14400)
    if ok(snapshot + ['check']):
        return
    if check:
        raise Failed('exposure-report.json is stale; regenerate with: '
                     'tests/roadmap/architecture-audit/claims/snapshot.py write')
    run(snapshot + ['write'])
    run(snapshot + ['check'])


def run_is_current(inv_mod, run_record):
    """Whether a recorded theorem-inventory run still matches the tree (the hashes `record` took)."""
    if run_record.get('outcome') != 'success' or run_record.get('exit_code') != 0:
        return False
    if run_record.get('lean_toolchain_sha256') != inv_mod.sha256(ROOT / 'lean-toolchain'):
        return False
    for gen in run_record.get('gens', {}).values():
        if not (ROOT / gen['path']).is_file() or inv_mod.sha256(ROOT / gen['path']) != gen['sha256']:
            return False
    for mod, digest in run_record.get('sources', {}).items():
        path = ROOT / inv_mod.module_path(mod)
        if not path.is_file() or inv_mod.sha256(path) != digest:
            return False
    prepared = inv_mod.prepare_run(ROOT, run_record)
    if prepared is None:
        return False
    build, built = prepared
    return (sorted(m for m in built if not m.endswith('.Gen')) == run_record.get('modules')
            and all(inv_mod.module_evidence_matches(ROOT, run_record, mod, build.swaps) for mod in built))


def planned_run_is_current(inv_mod, run_record, planned):
    """A recorded run is kept only for the same build the list plans now, with current hashes."""
    try:
        build = inv_mod.parse_build_command(ROOT, run_record.get('command'), lake=inv_mod.producer_path(run_record))
    except inv_mod.Error:
        return False
    return (build.swaps == planned['swaps'] and set(planned['modules']) <= set(run_record.get('modules', []))
            and run_is_current(inv_mod, run_record))


def step_inventory(check):
    """The theorem inventory (assurance/theorem-inventory.json, docs/theorem-inventory.md): whole-tree
    generated files, never committed (assurance/generated.json). The runs are planned from the
    committed list (theorem-inventory.py `plan`); a run whose recorded hashes still match is kept,
    the others are rebuilt (guarded) and recorded, then the document is rendered and checked."""
    inv_mod = load('theorem_inventory', 'theorem-inventory.py')
    if check:
        run([PY, '-B', 'scripts/theorem-inventory.py', 'check'])
        return
    listed = inv_mod.load_list(ROOT)
    try:
        previous = inv_mod.load(ROOT).get('runs', {})
    except (inv_mod.Error, OSError, ValueError):
        previous = {}  # missing, or generated from another list: every run is rebuilt
    planned = inv_mod.plan(ROOT, listed)
    kept = {rid: record for rid, record in previous.items()
            if rid in planned and planned_run_is_current(inv_mod, record, planned[rid])}
    stale = [rid for rid in planned if rid not in kept]
    inv_mod.write_inventory(ROOT, {**listed, 'runs': kept})
    try:
        lake = inv_mod.selected_lake(ROOT) if stale else None
    except inv_mod.Error as error:
        raise Failed(f'theorem-inventory: cannot select Lake for the runs: {error}') from error
    for rid in stale:
        log('recording theorem-inventory run %s' % rid)
        command = inv_mod.plan_command(planned[rid], lake, PY)
        # A run rebuilds its proof set cold, up to the whole tree: the full build's per-process
        # limit (scripts/full-build.sh), since one-thread Proofs.Sync builds peak 5.3 GB and up to
        # 6.9 GB within accepted variance (assurance/perf-budgets.json, `sync`).
        report, logfile = guarded('inventory-' + rid, command.renewal(lake, python=PY), env=lake_env(),
                                  tools=[lake] if command.kind == 'swap' else [], rss_mib=11000)
        run([PY, '-B', 'scripts/theorem-inventory.py', 'record', '--run', rid, '--zig', planned[rid]['zig'],
             '--target', planned[rid]['target'], '--guard-report', report, '--guard-log', logfile])
    run([PY, '-B', 'scripts/theorem-inventory.py', 'write'])
    run([PY, '-B', 'scripts/theorem-inventory.py', 'check'])


def provenance_current():
    return all(ok([PY, 'scripts/provenance-evidence.py', '--fixture', 'all', action, '--strict'])
               for action in ('check', 'replay'))


def commit(message, paths):
    run(['git', 'add', '-A', '--', *paths])
    if run(['git', 'diff', '--cached', '--quiet'], check=False, quiet=True).returncode != 0:
        run(['git', 'commit', '-q', '-m', message])


def step_provenance(check, allow_commit, written):
    """The provenance fixtures' manifest, pins and receipts: whole-tree generated files, never
    committed (assurance/generated.json). Regenerated in place by scripts/generated.py; its proof
    receipts need a clean tracked tree, so this step's earlier outputs are committed first."""
    if provenance_current():
        return
    if check:
        raise Failed('provenance fixtures are stale; run scripts/regen.sh --only provenance '
                     '(or scripts/generated.py fetch --group provenance --group provenance-gap)')
    dirty = changed_paths()
    if dirty:
        if not allow_commit:
            raise Failed('provenance receipts need a clean tree; rerun without --no-commit', code=3)
        foreign = sorted(dirty - written)
        if foreign:
            raise Failed('provenance receipts need a clean tree; commit or stash these first: '
                         + ', '.join(foreign[:10]))
        commit('Regenerate generated files (scripts/regen.sh)', sorted(written))
    env = dict(os.environ, AIR2LEAN_ZIG_AIR=str(cas.zig_air(ROOT, '0.16.0')), AIR2LEAN_ZIG=str(cas.host_zig('0.16.0')))
    for name in cas.lake_env():  # Proof receipts refuse Lake environment overlays.
        env.pop(name, None)
    # provenance-evidence.py waits for the build lock itself (--lock-wait).
    run([PY, '-B', 'scripts/generated.py', 'regen', '--group', 'provenance-gap', '--group', 'provenance'], env=env)
    if not provenance_current():
        raise Failed('provenance fixtures still stale after regeneration')


# name, scope, outputs, function; in dependency order (provenance is handled last, separately).
STEPS = [
    ('translator', 'pr', [], step_translator),
    ('precompiled', 'pr', ['lakefile.toml (the globs of FsymDeps)'],
     simple([PY, '-B', 'scripts/lean-deps.py', '--precompiled', 'check'],
            [PY, '-B', 'scripts/lean-deps.py', '--precompiled', 'write'])),
    ('gen', 'pr', ['Gen.lean modules (scripts/gen-integrity.py list)'], step_gen),
    ('instances', 'pr', ['Threadsync case code instances'],
     simple([PY, '-B', 'scripts/gen-integrity.py', 'instances'],
            [PY, '-B', 'scripts/gen-integrity.py', 'write-instances'])),
    ('invgen', 'pr', ['Inv.lean generated invariants (scripts/invgen.py TARGETS)'], step_invgen),
    ('ci-matrix', 'pr', ['.github/workflows/ci.yml, ci-macos.yml (generated matrix regions)'],
     simple([PY, 'scripts/ci-matrix.py', 'check'], [PY, 'scripts/ci-matrix.py', 'write'])),
    ('trust-report', 'pr', ['docs/trust-report.md'],
     simple([PY, 'scripts/trust-report.py', 'check'], [PY, 'scripts/trust-report.py', 'write'])),
    ('op-table', 'pr', ['coverage/op-table/op-table.json'], step_op_table),
    ('aircert', 'pr', ['Proofs/<Ex>/AirCert.lean (AIR semantics certificates)'],
     step_aircert),
    ('coverage', 'tree', ['coverage/<version>.json'], step_coverage),
    ('pins', 'pr', ['tests/roadmap/try-pointers/emitter-integration.json',
                      'tests/roadmap/try-pointers/integration-qualification.json'], step_pins),
    ('exports', 'pr', ['tests/roadmap/<fixture>/exports.lock.json and the AIR of every fixture with an '
                       'exports.json (scripts/fixture-exports.py)'],
     step_exports),
    ('premises', 'tree', ['docs/premise-index.md'],
     simple([PY, '-B', 'scripts/premises.py', 'check'], [PY, '-B', 'scripts/premises.py', 'write'])),
    ('register', 'pr', ['ROADMAP.md and remaining-acceptance.md (marked regions)'],
     simple([PY, 'scripts/register.py', 'check'], [PY, 'scripts/register.py', 'generate'])),
    ('engine-ledger', 'pr', ['docs/engine-ledger.md', 'ROADMAP.md (the engine-ledger row count)'],
     simple([PY, '-B', 'scripts/engine-ledger.py', 'check'], [PY, '-B', 'scripts/engine-ledger.py', 'generate'])),
    ('target-matrix', 'pr', ['docs/target-matrix.md (marked tables)'],
     simple([PY, '-B', 'scripts/target-matrix.py', 'check', '--page-only'], [PY, '-B', 'scripts/target-matrix.py', 'render'])),
    ('support-matrix', 'pr', ['docs/support-matrix.md', 'README.md and PLAN.md (marked regions)'],
     simple([PY, 'scripts/support-matrix.py', 'check'], [PY, 'scripts/support-matrix.py', 'generate'])),
    ('claims', 'pr', ['tests/roadmap/claims/fixture-report.json'], step_claims),
    ('assurance-statements', 'pr', ['tests/roadmap/coverage-report/statement-binding.json'], step_assurance_statements),
    ('audit-exposure', 'pr', ['tests/roadmap/architecture-audit/claims/exposure-report.json'],
     step_audit_exposure),
    ('inventory', 'tree', ['assurance/theorem-inventory.json', 'docs/theorem-inventory.md'], step_inventory),
    ('provenance', 'tree', ['assurance/provenance-gap/{manifest,pins}.json, receipt/',
                            'assurance/provenance/{manifest,pins}.json, receipt/'], None),
]
# The `tree` steps are exactly the generators of assurance/generated.json (one source of truth):
# whole-tree files are never committed; CI produces them and publishes them on `generated`.
TREE_GROUPS = {'coverage': ['coverage'], 'premises': ['premise-index'], 'inventory': ['theorem-inventory'],
               'provenance': ['provenance', 'provenance-gap']}
GENERATED = load('generated', 'generated.py')
assert sorted(g for groups in TREE_GROUPS.values() for g in groups) == sorted(
    g['name'] for g in GENERATED.load(ROOT)['groups']), 'regen.py TREE_GROUPS out of step with ' + GENERATED.REGISTRY
assert {name for name, scope, _, _ in STEPS if scope == 'tree'} == set(TREE_GROUPS)


def changed_paths():
    out = run(['git', 'status', '--porcelain', '--untracked-files=no'], quiet=True, stdout=subprocess.PIPE,
              text=True).stdout
    return {line[3:] for line in out.splitlines()}


def dirty_state():
    """Content hash of every modified tracked file (None: deleted)."""
    return {path: cas.sha256_file(ROOT / path) if (ROOT / path).is_file() else None for path in changed_paths()}


def export_example(example, version, target, cpu, output):
    """Stage a complete example overlay without overwriting tracked or local files."""
    source = ROOT / 'examples' / example / (example + '.zig')
    if (not example.isidentifier() or not source.is_file() or version not in versions()
            or not target or not cpu):
        raise Failed('expected a known example, supported Zig version, target and CPU')
    output = Path(output).resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise Failed(f'{output} already exists')
    exports = load('fixture_exports', 'fixture-exports.py')
    names = load('normalize_air', 'normalize-air.py')
    zig = run(['scripts/zig-air.sh', version], stdout=subprocess.PIPE, text=True).stdout.strip()
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        raw = Path(tmp) / 'raw'
        raw.mkdir()
        env = dict(os.environ, ZIG_AIR_JSON_DIR=str(raw),
                   ZIG_AIR_JSON_FILTER=exports.example_filter(example, version))
        run([zig, 'build-obj', '-fno-emit-bin', '-OReleaseSafe', '-fno-error-tracing',
             '-target', target, '-mcpu=' + cpu, source.relative_to(ROOT)], env=env)
        staged = Path(tmp) / 'staged'
        staged.mkdir()
        groups = {}
        for path in sorted(raw.glob('*.json')):
            doc = json.loads(path.read_bytes())
            if (doc.get('zig_version') != version or not isinstance(doc.get('name'), str)
                    or not doc['name']):
                raise Failed(f'invalid function or Zig version in {path.name}')
            identity = names.storage_name(doc['name'], doc)
            name = names.canonical_filename(names.IDENTITY_MARKER.sub(r'__\1_N', identity))
            groups.setdefault(name, []).append((identity, path))
        for normalized, entries in groups.items():
            # Keep each concrete instantiation when two functions normalize alike.
            # Reserved hashes also bind the original (unnormalized) storage identity.
            concrete = len(entries) > 1 or names.HASHED_NAME.fullmatch(normalized)
            for identity, path in entries:
                name = names.canonical_filename(identity) if concrete else normalized
                if (staged / name).exists():
                    raise Failed(f'conflicting golden identity {name}')
                shutil.copyfile(path, staged / name)
        if not any(staged.iterdir()):
            raise Failed('example export produced no AIR')
        staged.rename(output)


BASELINE_X86 = 'x86_64'  # The CPU of `-mcpu=baseline` on x86_64.


def rerecord_profiles(examples, golden=ROOT / 'tests/golden'):
    """Re-export, at the baseline CPU, every x86_64-linux golden AIR file of `examples` whose
    profile records another CPU (scripts/check.sh exports Linux AIR with `-mcpu=baseline`;
    docs/architecture-audit/export-host-cpu.md). A file is replaced by its fresh export only when
    the two agree after check.sh's normalization without the profile; any other difference fails
    before a file is written (a changed body is a reviewed golden update, not a profile record).
    Then `regen.sh --pr` rewrites the generated headers and certificates that quote the profiles."""
    normalize = load('normalize_air', 'normalize-air.py').normalize
    body = lambda doc: normalize({k: v for k, v in doc.items() if k != 'profile'})
    replace = []
    with tempfile.TemporaryDirectory() as tmp:
        for example in examples:
            dirs = [golden / example / 'air', *golden.glob(f'*/{example}/air'), *golden.glob(f'*/{example}/air-linux')]
            stale = {}
            for path in sorted(p for d in dirs if d.is_dir() for p in d.glob('*.json')):
                doc = json.loads(path.read_bytes())
                profile = doc.get('profile') or {}
                if profile.get('target_triple', '').startswith('x86_64-linux') and profile.get('cpu') != BASELINE_X86:
                    stale.setdefault(doc['zig_version'], []).append((path, doc))
            for version, files in sorted(stale.items()):
                fresh_dir = Path(tmp) / example / version
                export_example(example, version, 'x86_64-linux-gnu', 'baseline', fresh_dir)
                for path, doc in files:
                    fresh = fresh_dir / path.name
                    if not fresh.is_file():
                        raise Failed(f'{path.relative_to(golden)}: no fresh baseline export of this function')
                    if body(json.loads(fresh.read_bytes())) != body(doc):
                        raise Failed(f'{path.relative_to(golden)}: the baseline export differs beyond the profile')
                    replace.append((fresh, path))
        for fresh, path in replace:
            shutil.copyfile(fresh, path)
    log('re-recorded %d golden AIR files at the baseline CPU' % len(replace))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='check only (runs scripts/preflight.sh)')
    parser.add_argument('--pr', action='store_true', help='skip whole-tree steps (produced at merge)')
    parser.add_argument('--only', default='', help='comma-separated step names')
    parser.add_argument('--no-commit', action='store_true', help='never commit; stop before stale provenance')
    parser.add_argument('--keep-going', action='store_true', help='run the remaining steps after a failure')
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--export-example', nargs=5, metavar=('EXAMPLE', 'ZIG', 'TARGET', 'CPU', 'OUT'),
                        help='stage fresh example AIR in a new directory for golden review')
    parser.add_argument('--rerecord-profiles', nargs='+', metavar='EXAMPLE',
                        help='re-export the x86_64-linux golden AIR of EXAMPLEs whose profile is not the '
                             'baseline CPU (only where the AIR is otherwise unchanged)')
    a = parser.parse_args(argv)
    for option, label, action in (('export_example', 'example export', lambda: export_example(*a.export_example)),
                                  ('rerecord_profiles', 'profile re-recording',
                                   lambda: rerecord_profiles(a.rerecord_profiles))):
        if not getattr(a, option):
            continue
        if any(value for key, value in vars(a).items() if key != option):
            parser.error('--%s runs alone' % option.replace('_', '-'))
        try:
            action()
        except (Failed, OSError, ValueError) as error:
            log('FAILED %s: %s' % (label, error))
            return 1
        return 0
    names = [s[0] for s in STEPS]
    only = [n for n in a.only.split(',') if n]
    if any(n not in names for n in only):
        parser.error('unknown step; choose from ' + ', '.join(names))
    if a.list:
        rows = [{'step': n, 'scope': scope, 'outputs': outputs} for n, scope, outputs, _ in STEPS]
        print(json.dumps(rows, indent=2) if a.json else
              '\n'.join('%-15s %-5s %s' % (r['step'], r['scope'], ', '.join(r['outputs'])) for r in rows))
        return 0
    if a.check and not only:
        # preflight runs the checks of these steps (plus the record gates) except the op table,
        # checked here; the claims fixture needs a Lean build (--only claims).
        code = run(['bash', 'scripts/preflight.sh'] + (['--pr'] if a.pr else []), check=False).returncode
        if not a.pr:
            try:
                step_op_table(True)
            except (Failed, OSError) as error:
                log('FAILED op-table: %s' % error)
                code = code or 1
        return code
    selected = [s for s in STEPS if (not only or s[0] in only) and not (a.pr and s[1] == 'tree')]
    if any(s[0] in ('gen', 'op-table', 'inventory') for s in selected) and 'translator' not in [s[0] for s in selected]:
        selected.insert(0, STEPS[0])
    written = set()  # Files a step changed: only these are ever committed (never the user's edits).
    failures, timings, code = [], [], 1
    state = dirty_state()
    for name, scope, _, function in selected:
        start = time.monotonic()
        log('== %s (%s)' % (name, scope))
        try:
            if name == 'provenance':
                step_provenance(a.check, not a.no_commit, written)
            else:
                function(a.check)
        except (Failed, cas.CasError) as error:
            failures.append(name)
            log('FAILED %s: %s' % (name, error.args[0]))
            code = getattr(error, 'code', 1)
            if code != 1 or not a.keep_going:
                break
        finally:
            after = dirty_state()
            written |= {path for path, digest in after.items() if state.get(path, '') != digest}
            state = after
            timings.append((name, time.monotonic() - start))
    for name, seconds in timings:
        log('%-15s %7.1f s' % (name, seconds))
    if not a.check:
        cas.gc_if_due()
    if failures:
        log('failed: ' + ', '.join(failures))
        return code
    log('every generated file is up to date' if not a.pr else 'every PR-scoped generated file is up to date')
    return 0


if __name__ == '__main__':
    sys.exit(main())
