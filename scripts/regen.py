#!/usr/bin/env python3
"""Bring every generated file up to date, in dependency order (scripts/regen.sh).

  regen.sh [--pr] [--only STEP[,STEP]] [--no-commit] [--keep-going]   regenerate
  regen.sh --check [--pr]                                             check only (preflight, op table, pins)
  regen.sh --list [--json]                                            steps, scope and outputs
  regen.sh --relocate MAP [--dry-run] [--declarations FILE]           move modules (see below)
  regen.sh --relocate-compare MAP OLD NEW                             compare declarations across a move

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

`--relocate MAP` moves the modules of a relocation file (assurance/relocations/<id>.json) with
`git mv` and rewrites every reference to them in the tracked files outside the file's `frozen`
list: module names (`Lib.Dir.Mod`, also inside `_private.`/hygienic names), paths
(`Lib/Dir/Mod.lean`, `../Lib/...`), the short forms prose uses (`Dir/Mod`, with a leading
directory of SHORT_ROOTS dropped) and an emptied directory where it stands for itself (`Lib/Dir/`
becomes the directory that holds its modules' new places). A `namespaces` row renames a
namespace: qualified names everywhere, and in Lean its namespace commands, `open` commands and
relative names. A relocation that renames declarations needs the built tree's declaration list
under its renaming (`--declarations FILE`, else made with `scripts/assumptions.py --declarations`):
it refuses a new name that two declarations would share; a `renames` row resolves one, renamed
first at the uses the tree's Lean reference index (`.ilean`) records, where a use that a new
name would take from its declaration is also qualified. It refuses a dirty tree, a module in an
emptied directory without a row, and a target that exists. It reports what no row can rewrite (an
emptied directory before a name: a deleted module, a `{A,B}` list; a relative name outside Lean)
for a hand edit; the generated files follow with `regen.sh --pr`. It is re-runnable: an open
branch applies the same file to itself, then merges. `--dry-run` reports the moves, rewrites and
residual mentions and changes nothing. `--relocate-compare MAP OLD NEW` compares
the declaration lists of the trees before (under the renaming) and after: the same declarations
with the same kernel fingerprints (an equation lemma Lean makes on demand, tactic code no
theorem uses and a hygienic context number are compared as far as they are, and listed).
Exit 0: up to date; 1: a step failed; 2: usage; 3: provenance needs commits (--no-commit).
"""
import argparse
import contextlib
import fnmatch
import importlib.util
import json
import os
from pathlib import Path
import re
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
    _, built = prepared
    return (sorted(m for m in built if not m.endswith('.Gen')) == run_record.get('modules')
            and all(inv_mod.module_evidence_matches(ROOT, run_record, mod) for mod in built))


def planned_run_is_current(inv_mod, run_record, planned):
    """A recorded run is kept only for the same build the list plans now, with current hashes."""
    return (set(planned['modules']) <= set(run_record.get('modules', []))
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
        command = inv_mod.plan_command(planned[rid], lake)
        # A run rebuilds its proof set cold, up to the whole tree: the full build's per-process
        # limit (scripts/full-build.sh), since one-thread Proofs.Sync builds peak 5.3 GB and up to
        # 6.9 GB within accepted variance (assurance/perf-budgets.json, `sync`).
        report, logfile = guarded('inventory-' + rid, command.renewal(lake), env=lake_env(), rss_mib=11000)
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
    ('provenance-air', 'pr', ['assurance/provenance/air', 'assurance/provenance-gap/air'],
     simple([PY, '-B', 'scripts/provenance-evidence.py', '--fixture', 'all', 'export', '--check'],
            [PY, '-B', 'scripts/provenance-evidence.py', '--fixture', 'all', 'export'])),
    # Before `gen` and `pins`: they translate and hash the AIR that this step renews.
    ('exports', 'pr', ['tests/roadmap/<fixture>/exports.lock.json and the AIR of every fixture with an '
                       'exports.json (scripts/fixture-exports.py)'],
     step_exports),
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


# ------------------------------------------------------------------ relocation

RELOCATION_SCHEMA = 'air2lean-relocation/1'
RELOCATIONS = 'assurance/relocations/'  # the relocation files: their old names are the record, never rewritten
IDENT = r"[A-Za-z_][A-Za-z0-9_]*"
MODULE_NAME = re.compile(r"%s(?:\.%s)+\Z" % (IDENT, IDENT))
# A short form drops one of these leading directories from a path (`Dir/Mod` for `Lib/Dir/Mod`),
# as prose writes them; it always keeps a `/`.
SHORT_ROOTS = ('ZigLean/Sep/', 'ZigLean/', 'Proofs/')
# Each kind of reference, with its boundaries and the separator before a module's basename: a
# dotted module name may follow a `.` (`_private.<module>.0.x`, `._@.<module>._hyg`), a path may
# follow a `/` (`../`, a build directory), a short form neither. A quote is a boundary (Python's
# `'Lib.Dir.Mod'`): no module name has a prime. A directory the relocation empties is renamed
# where it stands for itself (`Lib/Dir/`, `Lib.Dir.*`), not before a name (a deleted module).
FORMS = (('module', r"(?<![\w/])", r"(?!\w)", '.'),
         ('path', r"(?<![\w-])", r"(?![\w-])", '/'),
         ('short', r"(?<![\w./-])", r"(?![\w/-])", '/'),
         ('directory', r"(?<![\w-])", r"(?![\w-])(?![/.][\w{])", None))


NAME = re.compile(r"[^\s.\[\](){}]+(?:\.[^\s.\[\](){}]+)*\Z")  # a namespace or declaration name
# The scope commands of a Lean file, on its code (comments and strings masked): a namespace and the
# `end` that closes it, and the other scopes an `end` closes (`section`, `mutual`).
SCOPE = re.compile(r"^[ \t]*(?:(namespace|end)(?:[ \t]+([^\s]+))?|(?:@\[[^\]]*\][ \t]*)?(?:(?:noncomputable|public|private)"
                   r"[ \t]+)*(section|mutual)\b(?:[ \t]+([^\s]+))?)[ \t]*$")
OPEN = re.compile(r"(?<![\w.'])(?:open|export)(?:[ \t]+scoped)?[ \t]+")
# A command whose effect lasts to the end of its scope (not one ending in `in`, which is the next
# command's): a namespace that holds one and is dropped is kept as a section.
SCOPED = re.compile(r"^[ \t]*(?:open|variable|universe|set_option|include|omit|local|attribute[ \t]*\[[ \t]*local)\b"
                    r"(?!.*\bin[ \t]*$)")


def module_path(module):
    return module.replace('.', '/') + '.lean'


def under(name, prefix):
    """Whether `name` is `prefix` or a name in it (whole components)."""
    return name == prefix or name.startswith(prefix + '.')


def lean_code(text):
    """`text` with the comments and string literals of Lean source blanked (newlines kept), so a
    command is found only in code."""
    out, i, n, depth = list(text), 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith('/-', i):
                depth, step = depth + 1, 2
            elif text.startswith('-/', i):
                depth, step = depth - 1, 2
            else:
                step = 1
        elif text.startswith('/-', i):
            depth, step = 1, 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            step = (end if end >= 0 else n) - i
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            step = j + 1 - i
        elif text[i] == "'" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            # a character literal ('"', '\''), not the prime of a name (sep_assoc')
            end = text.find("'", i + 3 if text[i + 1:i + 2] == '\\' else i + 2)
            step = end + 1 - i if 0 < end <= i + 12 else 1
        else:
            out[i] = text[i]
            i += 1
            continue
        for k in range(i, min(n, i + step)):
            if text[k] != '\n':
                out[k] = ' '
        i += step
    return ''.join(out)


class Relocation:
    """A relocation file (assurance/relocations/<id>.json): module moves and the files that keep the
    old names. Every reference is rewritten by `FORMS` in order; no new name contains an old one, so
    the passes do not cascade and a second run changes nothing."""

    def __init__(self, path, emptied=()):
        self.path = Path(path)
        doc = json.loads(self.path.read_text())
        if doc.get('schema') != RELOCATION_SCHEMA:
            raise Failed(f'{path}: not an {RELOCATION_SCHEMA} file')
        self.frozen = list(doc.get('frozen', []))
        self.moves = {}  # old module -> new module
        self.whole = set()  # module directories that no module may stay directly in
        for group in doc['groups']:
            for base in group['modules']:
                old, new = group['from'] + '.' + base, group['to'] + '.' + base
                if old in self.moves:
                    raise Failed(f'{path}: {old} has two rows')
                self.moves[old] = new
            if group.get('whole'):
                self.whole.add(group['from'])
        names = [m for pair in self.moves.items() for m in pair]
        if any(not MODULE_NAME.match(m) for m in names):
            raise Failed(f'{path}: not a module name: ' + ', '.join(m for m in names if not MODULE_NAME.match(m)))
        targets = list(self.moves.values())
        clash = sorted({n for n in targets if targets.count(n) > 1} | (set(self.moves) & set(targets)))
        if clash:
            raise Failed(f'{path}: a new name is another row\'s new or old name: ' + ', '.join(clash))
        self.tables = {kind: {} for kind, _, _, _ in FORMS}
        ambiguous = set()
        for old, new in self.moves.items():
            self.tables['module'][old] = new
            op, np = module_path(old)[:-5], module_path(new)[:-5]
            self.tables['path'][op] = np
            for root in SHORT_ROOTS:
                if op.startswith(root) and np.startswith(root) and '/' in op[len(root):]:
                    short = op[len(root):]
                    if self.tables['short'].setdefault(short, np[len(root):]) != np[len(root):]:
                        ambiguous.add(short)
        for short in ambiguous:
            del self.tables['short'][short]
        for directory in emptied:
            # the deepest directory that holds every new place of its modules (Lib.Old -> Lib)
            parts = os.path.commonprefix([new.split('.')[:-1] for old, new in self.moves.items()
                                          if old.rsplit('.', 1)[0] == directory])
            self.tables['directory'][directory] = '.'.join(parts)
            self.tables['directory'][directory.replace('.', '/')] = '/'.join(parts)
        self.passes = []
        for kind, left, right, separator in FORMS:
            table = self.tables[kind]
            if not table:
                continue
            # One alternative per parent, so a position that starts no parent fails at once; the
            # parents are also the needles a file must contain for the pass to run at all.
            groups = {}
            for old in table:
                parent, _, base = old.rpartition(separator) if separator else ('', '', old)
                groups.setdefault(parent + (separator or '') if parent else '', []).append(base)
            longest = lambda names: sorted(names, key=len, reverse=True)
            alternatives = [re.escape(parent) + '(?:' + '|'.join(map(re.escape, longest(bases))) + ')'
                            for parent, bases in sorted(groups.items(), key=lambda kv: -len(kv[0]))]
            self.passes.append((kind, re.compile(left + '(' + '|'.join(alternatives) + ')' + right), table,
                                [parent for parent in groups if parent] or list(table)))
        news = '\n'.join(v for table in self.tables.values() for v in table.values())
        inside = sorted({m.group(1) for _, regex, _, _ in self.passes for m in regex.finditer(news)})
        if inside:
            raise Failed(f'{path}: an old name occurs inside a new one: ' + ', '.join(inside))
        # Declaration names. A namespace row renames every declaration in a namespace, and the
        # rewrite renames every reference to it. A rename row renames one declaration (with its
        # auxiliary declarations) whose name a renamed one would take: a collision resolved by a
        # deliberate rename. Its bare uses cannot be told from the other declaration's by text:
        # `relocate` renames them where Lean's reference index records them, before the move.
        self.namespaces, self.renames = {}, {}
        for kind, table in (('namespaces', self.namespaces), ('renames', self.renames)):
            for row in doc.get(kind, []):
                old, new = row['from'], row['to']
                if not (NAME.match(old) and NAME.match(new)) or under(new, old):
                    raise Failed(f'{path}: {kind} row {old} -> {new}: not two names, the new one outside the old')
                if old in self.namespaces or old in self.renames:
                    raise Failed(f'{path}: {old} has two name rows')
                table[old] = new
        cascade = sorted(f'{n} (under {o})' for n in self.namespaces.values() for o in self.namespaces if under(n, o))
        if cascade:
            raise Failed(f'{path}: a new namespace is in a renamed one: ' + ', '.join(cascade))
        # The relative form of a namespace row `A.B` (its last component `B`) is renamed in Lean
        # code: as a namespace command's name and before a name (`B.x`, in a scope that opens or is
        # in `A`), to the new full name. (This file names no real row: the tool rewrites it too.)
        last = lambda name: name.rpartition('.')[2]
        shared = {last(old) for old in self.namespaces if [last(o) for o in self.namespaces].count(last(old)) > 1}
        self.relative = {last(old): new for old, new in self.namespaces.items() if last(old) not in shared}
        if self.namespaces:
            self.qualified = qualified_names(self.namespaces)
        if self.relative:
            alternatives = '|'.join(map(re.escape, sorted(self.relative, key=len, reverse=True)))
            # `B.lean` is a file; a moved module's short form (`B.Mod`) is left for a hand edit.
            self.before_name = re.compile(r"(?<![\w.'/-])(" + alternatives + r")\.(?=[A-Za-z_«])(?!lean\b)")
            self.open_token = re.compile(r"(?<![\w.'])(" + alternatives + r")(?![\w.'])")

    def renaming(self):
        """The renaming of the extractor's declaration list (tools/Assurance.lean `Renaming`):
        each module to its new place, and each namespace and renamed declaration to its new name."""
        return {'modules': sorted([old, new] for old, new in self.moves.items()),
                'prefixes': sorted([old, new] for old, new in {**self.namespaces, **self.renames}.items())}

    def new_name(self, name):
        """The new name of a declaration `name` (a user name; the extractor also renames private
        and hygienic names): its longest renamed prefix replaced."""
        rows = {**self.namespaces, **self.renames}
        prefix = max((old for old in rows if under(name, old)), key=len, default=None)
        return name if prefix is None else rows[prefix] + name[len(prefix):]

    def rewrite(self, text, lean=False):
        """`text` with every reference renamed, and the number of replacements of each kind.
        `lean`: the text is Lean source, whose namespace commands, `open` lines and relative names
        (`B.x` for a row `A.B`) are renamed too."""
        counts = {}
        for kind, regex, table, needles in self.passes:
            if any(needle in text for needle in needles):
                text, n = regex.subn(lambda m: table[m.group(1)], text)
                if n:
                    counts[kind] = n
        if self.namespaces:
            text, n = subn_names(self.qualified, self.namespaces, text)
            if lean:
                text, m = self.lean_names(text)
                n += m
            if n:
                counts['namespace'] = n
        return text, counts

    def lean_names(self, text):
        """The namespace rows applied to a Lean file's scope commands, `open`/`export` commands and
        relative names; the number of replacements. A `namespace` whose new name is its scope's
        own goes, with its `end`: as two lines when it spans its scope, else as a section."""
        code = lean_code(text)
        lines, masked = text.split('\n'), code.split('\n')
        edits, n = {}, 0  # line index -> new line (None: deleted)
        # Lean opens one scope per component of a namespace command and an `end N` closes as many;
        # a group is one command, renamed only when one `end` closes exactly its scopes.
        stack, groups = [], []  # stack: (component or None, group index)
        for index, line in enumerate(masked):
            m = SCOPE.match(line)
            if not m:
                continue
            command, name = m.group(1) or m.group(3), m.group(2) or m.group(4)
            parts = name.split('.') if name else []
            if command == 'end':
                closed = [stack.pop() for _ in range(max(1, len(parts))) if stack]
                ids = {g for _, g in closed}
                if len(ids) == 1:
                    group = groups[ids.pop()]
                    if len(closed) == group['size'] and [c for c, _ in reversed(closed)] == (parts or [None]):
                        group['close'] = index
                continue
            group = {'kind': command, 'open': index, 'size': max(1, len(parts)) if command == 'namespace' else 1,
                     'new': None, 'parent': stack[-1][1] if stack else None}
            if command == 'namespace' and parts:
                context = [c for c, g in stack if groups[g]['kind'] == 'namespace']
                full, new = '.'.join(context + parts), self.new_name('.'.join(context + parts))
                new_context = self.new_name('.'.join(context)) if context else ''
                written = new[len(new_context) + 1:] if new_context else new
                if written != name and (not new_context or under(new, new_context)):
                    group['new'] = written
            groups.append(group)
            stack += [(c, len(groups) - 1) for c in (parts if command == 'namespace' else [name])]
        blank = lambda a, b: all(not masked[k].strip() for k in range(a + 1, b))
        for group in groups:
            if group['new'] is None or 'close' not in group:
                continue  # unrenamed, or closed irregularly: its old name is reported as a residual
            start, close = group['open'], group['close']
            if group['new']:
                edits[start] = re.sub(r"namespace[ \t]+\S+", 'namespace ' + group['new'], lines[start], count=1)
                edits[close] = re.sub(r"end[ \t]+\S+", 'end ' + group['new'], lines[close], count=1)
            else:
                parent = groups[group['parent']] if group['parent'] is not None else None
                spans = parent is not None and 'close' in parent and blank(parent['open'], start) and blank(close, parent['close'])
                scoped = any(SCOPED.match(masked[k]) for k in range(start + 1, close))
                keep = scoped and not spans
                edits[start] = re.sub(r"namespace[ \t]+\S+", 'section', lines[start], count=1) if keep else None
                edits[close] = re.sub(r"end[ \t]+\S+", 'end', lines[close], count=1) if keep else None
            n += 2
        out = []
        for index, line in enumerate(lines):
            if index in edits:
                if edits[index] is not None:
                    out.append(edits[index])
                continue
            if self.relative and line.strip():
                line, k = self.lean_relative(line, masked[index])
                n += k
            out.append(line)
        return '\n'.join(out), n

    def lean_relative(self, line, code):
        """One Lean line with the relative names of renamed namespaces replaced by the new full
        names (row `A.B` -> `C`): before a name anywhere (`B.x` -> `C.x`) and alone in an
        `open`/`export` command's code (`open B` -> `open C`, repeated names of that command dropped)."""
        k = 0
        spans = []  # (start, end) of the open/export commands' names in the code
        for m in OPEN.finditer(code):
            end = m.end()
            while True:
                word = re.match(r"[^\s()]+[ \t]*", code[end:])
                if not word or word.group().strip() in ('in', 'hiding', 'renaming', 'scoped'):
                    break
                end += word.end()
            spans.append((m.end(), end))
        for start, end in reversed(spans):
            names = code[start:end].split()
            new = [self.relative.get(w, w) if self.open_token.fullmatch(w) else w for w in names]
            seen, kept = set(), []
            for w in new:
                if w not in seen:
                    kept.append(w)
                    seen.add(w)
            if kept != names:
                k += 1
                line = line[:start] + ' '.join(kept) + (' ' if line[end - 1:end].isspace() else '') + line[end:]
        line, m = self.before_name.subn(lambda m: self.relative[m.group(1)] + '.', line)
        return line, k + m

    def rename(self, text):
        return self.rewrite(text)[0]

    def name_residuals(self, lean):
        """Mentions of a renamed namespace the rewrite leaves: in Lean, a namespace command it could
        not rename (an irregular `end`); elsewhere, a relative name (`B.x`; prose also writes a
        module that way). Reported for a hand edit."""
        if not self.relative:
            return []
        alternatives = '|'.join(map(re.escape, sorted(self.relative, key=len, reverse=True)))
        if lean:
            return [re.compile(r"^[ \t]*(?:namespace|end)[ \t]+((?:" + alternatives + r")(?:\.\S*)?)[ \t]*$", re.M)]
        return [re.compile(r"(?<![\w.'/-])((?:" + alternatives + r")\.(?!lean\b)[A-Za-z_]\w*)")]

    def is_frozen(self, path):
        return path.startswith(RELOCATIONS) or any(fnmatch.fnmatchcase(path, pattern) for pattern in self.frozen)


def relocated_text(root):
    """`text` -> `text` with the names of every relocation file of the tree at `root` renamed: a
    check that compares an identity with its base revision (scripts/engine-ledger.py's row titles)
    renames the base's side, so a recorded move is not a different identity."""
    relocations = [Relocation(p) for p in sorted((Path(root) / RELOCATIONS).glob('*.json'))]

    def rename(text):
        for relocation in relocations:
            text = relocation.rename(text)
        return text
    return rename


def residual_patterns(directories):
    """Mentions of a directory the relocation empties that the rewrite leaves: before the name of a
    deleted module (`Lib/Dir/Gone.lean`) or a list (`Dir/{A,B}`). Reported for a hand edit."""
    if not directories:
        return []
    alternation = lambda forms: '|'.join(map(re.escape, sorted(forms, key=len, reverse=True)))
    long = set(directories) | {d.replace('.', '/') for d in directories}
    # (not below Proofs/: a family's own module directories share those names, `Counted/Gen.lean`)
    short = {d.replace('.', '/')[len(root):] + '/' for d in directories for root in SHORT_ROOTS
             if d.replace('.', '/').startswith(root) and root != 'Proofs/'}
    patterns = [re.compile(r"(?<![\w-])(" + alternation(long) + r")(?![\w-])")]
    if short:
        patterns.append(re.compile(r"(?<![\w./-])(" + alternation(short) + r")"))
    return patterns


def tracked_files(root):
    out = subprocess.run(['git', '-C', str(root), 'ls-files', '-z'], check=True, capture_output=True).stdout
    return [p for p in out.decode().split('\0') if p]


def relocation_plan(relocation, root):
    """(moves, emptied, errors, notes): the `git mv` pairs still to do, the module directories the
    relocation leaves without a tracked file, and what blocks it."""
    files = set(tracked_files(root))
    moves, errors, notes = [], [], []
    for old, new in sorted(relocation.moves.items()):
        src, dst = module_path(old), module_path(new)
        if src in files and dst in files:
            errors.append(f'{src} and {dst} both exist')
        elif src in files:
            moves.append((src, dst))
        elif dst not in files:
            notes.append(f'{old}: neither {src} nor {dst} exists (row skipped)')
    for directory in sorted(relocation.whole):
        prefix = directory.replace('.', '/') + '/'
        for path in sorted(files):
            rest = path[len(prefix):]
            if (path.startswith(prefix) and path.endswith('.lean') and '/' not in rest
                    and path[:-5].replace('/', '.') not in relocation.moves):
                errors.append(f'{path}: a module in the relocated directory {prefix} without a row in '
                              f'{relocation.path.name}; add it to a group')
    left = (files - {src for src, _ in moves}) | {dst for _, dst in moves}
    emptied = {old.rsplit('.', 1)[0] for old in relocation.moves}
    emptied = sorted(d for d in emptied if not any(p.startswith(d.replace('.', '/') + '/') for p in left))
    return moves, emptied, errors, notes


def shipped_modules(files):
    """The modules of the shipped scope (scripts/assumptions.py `shipped_modules`) among `files`."""
    modules = {p[:-5].replace('/', '.') for p in files if p.endswith('.lean') and p.startswith(('ZigLean/', 'Proofs/'))}
    return sorted(modules | ({'ZigLean'} if 'ZigLean.lean' in files else set()))


def declaration_list(relocation, root, path=None):
    """The declaration list of the built tree at `root` under the relocation's renaming: the file
    `path` (written by `scripts/assumptions.py --declarations --rename`), else made now."""
    if path is None:
        if Path(root).resolve() != ROOT:
            raise Failed('a declaration list of another tree is given with --declarations')
        WORK.mkdir(parents=True, exist_ok=True)
        renaming, path = WORK / (relocation.path.stem + '.renaming.json'), WORK / (relocation.path.stem + '.declarations.json')
        renaming.write_text(json.dumps(relocation.renaming(), indent=1) + '\n')
        guarded('relocation-declarations', [PY, 'scripts/assumptions.py', '--declarations', '--rename', renaming,
                                            '--output', path], env=lake_env(), rss_mib=9000)
    report = json.loads(Path(path).read_text())
    if report.get('renaming') != relocation.renaming():
        raise Failed(f'{path}: not a declaration list under the renaming of {relocation.path.name} '
                     '(scripts/assumptions.py --declarations --rename FILE)')
    missing = sorted(set(shipped_modules(set(tracked_files(root)))) - set(report['modules']))
    if missing:
        raise Failed(f'{path}: the declaration list lacks {len(missing)} module(s) of the tree: ' + ', '.join(missing[:5]))
    return report


def name_check(relocation, report):
    """(collisions, pending, stale) of a declaration list under the relocation's renaming: each new
    name two declarations would share, with both sources; the declarations still to rename by a
    rename row (old -> new name: the row's declaration, which the list has, and those in it, such
    as `A.x.lemma` of a row `A.x`); each rename row that names no declaration."""
    rows, originals = {}, set()
    for row in report['declarations']:
        rows.setdefault(row['name'], []).append(row)
        originals.add(row.get('original', row['name']))
    source = lambda row: f"{row.get('original', row['name'])} ({row['module']})"
    collisions = [f'{name}: ' + ' and '.join(map(source, group)) for name, group in sorted(rows.items())
                  if len(group) > 1]
    rows_pending = {old for old in relocation.renames if old in originals}
    pending = {}
    for name in originals:
        parts = name.split('.')
        if any('.'.join(parts[:k]) in rows_pending for k in range(1, len(parts) + 1)):
            pending[name] = relocation.new_name(name)
    stale = [f'{old} -> {new}: neither is a declaration' for old, new in sorted(relocation.renames.items())
             if old not in originals and new not in rows]
    return collisions, pending, stale


def utf16_index(line, units):
    """The index in `line` of the character at the UTF-16 offset `units` (an LSP column)."""
    count = 0
    for index, char in enumerate(line):
        if count >= units:
            return index
        count += 2 if ord(char) > 0xFFFF else 1
    return len(line)


def reference_index(root, files):
    """{path: [(line, start, end, name, definition)]}: the uses and definitions of constants that
    the Lean reference index (`.ilean`) of each built Lake package of the tree records in its
    tracked Lean files, at 0-based lines and UTF-16 columns (one-line ranges)."""
    index = {}
    for lakefile in (p for p in files if Path(p).name in ('lakefile.toml', 'lakefile.lean')):
        package = Path(lakefile).parent
        for ilean in sorted((root / package / '.lake/build/lib/lean').rglob('*.ilean')):
            data = json.loads(ilean.read_text())
            path = (package / module_path(data['module'])).as_posix()
            if path not in files:
                continue
            sites = index.setdefault(path, [])
            for key, ref in data['references'].items():
                name = json.loads(key).get('c', {}).get('n')
                if not name:
                    continue
                definition = ref.get('definition')
                for r, is_definition in [*((u, False) for u in ref.get('usages') or []),
                                         *([(definition, True)] if definition else [])]:
                    if r[0] == r[2]:
                        sites.append((r[0], r[1], r[3], name, is_definition))
    return index


def namespaces_by_line(code):
    """The namespace each line of a Lean file's code (comments and strings masked) is in."""
    stack, out = [], []  # stack: a namespace component, or None for a section or mutual block
    for line in code.split('\n'):
        out.append('.'.join(c for c in stack if c))
        m = SCOPE.match(line)
        if not m:
            continue
        command, name = m.group(1) or m.group(3), m.group(2) or m.group(4)
        parts = name.split('.') if name else []
        if command == 'end':
            del stack[len(stack) - min(len(stack), max(1, len(parts))):]
        else:
            stack += parts if command == 'namespace' else [None]
    return out


def resolve(namespace, written, names):
    """The declaration among `names` that the identifier `written` names by the namespace rule in
    the namespace `namespace`: Lean tries it in the namespace and in each enclosing one, innermost
    first, before any opened namespace. None: no declaration there (an `open` decides)."""
    if written.startswith('_root_.'):
        return written[7:] if written[7:] in names else None
    parts = namespace.split('.') if namespace else []
    for k in range(len(parts), -1, -1):
        candidate = '.'.join(parts[:k] + [written])
        if candidate in names:
            return candidate
    return None


def site_edits(relocation, report, root, index, renames):
    """({path: {(line, i, j): (new text, kind)}}, notes, problems): the edits at the sites of the
    reference index (`reference_index`) a relocation makes before its move, at character indices:
    - `declaration`: each use and definition of a declaration a rename row renames (`renames`),
      as it is written there: relative to the same prefix (`x` in `A` -> `C.x` for `A.x` ->
      `A.C.x`), else in full;
    - `qualify`: each use that a declaration's new name would take from the declaration it names
      (`x` in namespace `A.D` meant `A.D.E.x` through an `open`, and `A.x` is the new name of
      `A.B.x`): written with the shortest suffix of its new name that still names it there.
    A field (`h.x`) names its declaration through the type, renamed with it. A site whose text is
    not its declaration's name, nor a declaration's that contains it, is a stale index (a problem)."""
    old_names, new_names = set(), set()
    for row in report['declarations']:
        old_names.add(row.get('original', row['name']))
        new_names.add(row['name'])
    rewritten = {}

    def rewrite(text):
        if text not in rewritten:
            rewritten[text] = relocation.rewrite(text, lean=True)[0]
        return rewritten[text]
    edits, notes, problems = {}, [], []
    for path, sites in sorted(index.items()):
        text = (root / path).read_text(encoding='utf-8')
        lines, namespaces = text.split('\n'), None
        for number, start, end, name, is_definition in sites:
            line = lines[number] if number < len(lines) else ''
            i, j = utf16_index(line, start), utf16_index(line, end)
            written = line[i:j]
            top = written.startswith('_root_.')
            parts, olds = written[7 * top:].split('.'), name.split('.')
            if parts != olds[len(olds) - len(parts):]:
                if name in renames and not any(parts == olds[k - len(parts):k] for k in range(len(parts), len(olds))):
                    problems.append(f'{path}:{number + 1}: {written!r} is not a use of {name} (a stale .ilean: rebuild)')
                continue
            if i and line[i - 1] == '.':
                continue  # a field
            if name in renames:
                prefix, news = olds[:len(olds) - len(parts)], renames[name].split('.')
                relative = not top and news[:len(prefix)] == prefix
                new = '.'.join(news[len(prefix):]) if relative else '_root_.' + renames[name]
                edits.setdefault(path, {})[(number, i, j)] = (new, 'declaration')
                continue
            if is_definition or name.startswith('_private.') or re.match(r"[ \t]*:=", line[j:]):
                continue  # (`x := v`: a structure instance's field, named by its structure)
            if namespaces is None:
                namespaces = namespaces_by_line(lean_code(text))
            old_namespace = namespaces[number]
            if resolve(old_namespace, written, old_names) not in (None, name):
                continue  # the namespace rule is not how Lean found it (a protected name): not modelled
            target, namespace = relocation.new_name(name), relocation.new_name(old_namespace)
            taken = resolve(namespace, rewrite(written), new_names)
            if taken in (None, target):
                continue
            targets = target.split('.')
            new = next((q for q in ('.'.join(targets[-k:]) for k in range(len(parts) + 1, len(targets) + 1))
                        if resolve(namespace, q, new_names) == target and rewrite(q) == q), '_root_.' + target)
            edits.setdefault(path, {})[(number, i, j)] = (new, 'qualify')
            notes.append(f'qualify {path}:{number + 1}: {written} -> {new} (for {target}: {taken} would take it)')
    for path, here in edits.items():
        ranges = sorted(here)
        problems += [f'{path}:{a[0] + 1}: two site edits overlap' for a, b in zip(ranges, ranges[1:])
                     if a[0] == b[0] and b[1] < a[2]]
    return edits, notes, problems


def apply_edits(text, edits):
    """`text` with the site edits (`site_edits`) of one file made."""
    lines = text.split('\n')
    for (number, i, j), (new, _) in sorted(edits.items(), reverse=True):
        lines[number] = lines[number][:i] + new + lines[number][j:]
    return '\n'.join(lines)


def rename_qualified(text, renames):
    """(text, count): the qualified old names of `renames` (`Zig.x`, `_root_.Zig.x`) renamed, in
    any file: before the relocation an old name means its old declaration."""
    return subn_names(qualified_names(renames, after_dot=False), renames, text)


def qualified_names(names, after_dot=True):
    """A regex of the names `names` at name boundaries: not inside a longer name (a prime ends a
    name, `x'`), after a `.` only with `after_dot` or as `_root_.`; `subn_names` tells a prime
    after the name from a closing quote."""
    alternatives = '|'.join(map(re.escape, sorted(names, key=len, reverse=True)))
    before = r"(?<!\w)(?<!\w')" if after_dot else r"(?:(?<=_root_\.)|(?<![\w.])(?<!\w'))"
    return re.compile(before + "(" + alternatives + r")(?!\w)")


def subn_names(regex, table, text):
    """(text, count) with the names `qualified_names` finds replaced by `table`; a name followed by
    a prime is another name (`'A.x'` is quoted, `A.x'` is primed)."""
    count = 0

    def replace(m):
        nonlocal count
        if text[m.end():m.end() + 1] == "'" and text[m.start() - 1:m.start()] != "'":
            return m.group(0)
        count += 1
        return table[m.group(1)]
    return regex.sub(replace, text), count


def relocate(map_path, dry_run=False, root=ROOT, declarations=None):
    """Apply (or with dry_run, report) a relocation: `git mv` each module, then rewrite every
    reference in the tracked files outside `frozen`. A relocation that renames declarations first
    checks the declaration list of a built tree (`declarations`, else made now from this one): it
    refuses a new name two declarations would share and a rename row that names no declaration.
    The edits at the sites of the tree's Lean reference index (`.ilean`, so the tree is built:
    `site_edits`) come first: a rename row whose old declaration the list has is applied at each
    use and definition, and where the old name is written qualified; a use that a new name would
    take from its declaration is qualified. Re-runnable: moved modules are skipped and a tree without old names is
    left as it is (with nothing left to move, the names are not checked or renamed again), so a
    branch made before the move applies the same file to itself. Returns the report as text lines."""
    moves, emptied, errors, notes = relocation_plan(Relocation(map_path), root)
    relocation = Relocation(map_path, emptied)
    files = set(tracked_files(root))
    renames, edits, qualified = {}, {}, []
    if (relocation.namespaces or relocation.renames) and not moves:
        notes.append('no module left to move: the declaration names are not checked or renamed again')
    elif relocation.namespaces or relocation.renames:
        report = declaration_list(relocation, root, declarations)
        collisions, renames, stale = name_check(relocation, report)
        errors += [f'name collision {line}: add a rename row' for line in collisions] + [f'rename row {line}' for line in stale]
        notes.append(f'{len(report["declarations"])} declaration(s) of {len(report["modules"])} module(s) checked: '
                     'no new name is two declarations\'')
        index = {path: sites for path, sites in reference_index(root, files).items() if not relocation.is_frozen(path)}
        unindexed = sorted(m for m in report['modules'] if module_path(m) in files and module_path(m) not in index)
        if unindexed:
            errors.append(f'{len(unindexed)} module(s) of the declaration list have no .ilean (build the tree '
                          'first): ' + ', '.join(unindexed[:5]))
        defined = {site[3] for sites in index.values() for site in sites if site[4]}
        errors += [f'rename row {old}: no .ilean defines it (build the tree first)'
                   for old in sorted((set(relocation.renames) & set(renames)) - defined)]
        edits, qualified, problems = site_edits(relocation, report, root, index, renames)
        errors += problems
    if errors:
        raise Failed('relocation blocked:\n  ' + '\n  '.join(errors))
    if not dry_run:
        dirty = run(['git', '-C', str(root), 'status', '--porcelain', '--untracked-files=no'], quiet=True,
                    stdout=subprocess.PIPE, text=True).stdout.strip()
        if dirty:
            raise Failed('relocation needs a clean tracked tree (commit first): the move is its own commit')
        for src, dst in moves:
            (root / dst).parent.mkdir(parents=True, exist_ok=True)
            run(['git', '-C', str(root), 'mv', src, dst], quiet=True)
            # an emptied source directory goes too (one with untracked files stays)
            with contextlib.suppress(OSError):
                os.removedirs(root / Path(src).parent)
    renamed = dict(moves)  # a dry run reads each file under its old name and reports the new one
    old_path = {} if dry_run else {dst: src for src, dst in moves}  # the index names the old paths
    totals, changed, residuals, frozen_hits = {}, [], [], []
    patterns = residual_patterns(emptied)
    for path in tracked_files(root):
        shown = renamed.get(path, path)
        if (root / path).is_symlink():  # its target is rewritten (or kept frozen) under its own path
            continue
        try:
            text = (root / path).read_text(encoding='utf-8')
        except (UnicodeDecodeError, IsADirectoryError, FileNotFoundError):
            continue
        lean = path.endswith('.lean')
        before = {}
        if not relocation.is_frozen(path):  # first, on the old names
            here = edits.get(old_path.get(path, path), {})
            text = apply_edits(text, here)
            for _, kind in here.values():
                before[kind] = before.get(kind, 0) + 1
            if renames:
                text, m = rename_qualified(text, renames)
                if m:
                    before['declaration'] = before.get('declaration', 0) + m
        new, counts = relocation.rewrite(text, lean)
        counts.update(before)
        if relocation.is_frozen(path):
            if counts:
                frozen_hits.append(f'{path}: {sum(counts.values())} old name(s) kept (frozen)')
            continue
        if counts:
            changed.append(f'{shown}: ' + ', '.join(f'{n} {k}' for k, n in sorted(counts.items())))
            for kind, n in counts.items():
                totals[kind] = totals.get(kind, 0) + n
            if not dry_run:
                (root / path).write_text(new, encoding='utf-8')
        found = [p for p in patterns + relocation.name_residuals(lean) if p.search(new)]
        if found:
            for number, line in enumerate(new.splitlines(), 1):
                for m in (m for p in found for m in p.finditer(line)):
                    residuals.append(f'{shown}:{number}: {m.group(1)}: {line.strip()[:120]}')
    report = [f'relocation {relocation.path.name}: {len(moves)} module(s) to move, {len(changed)} file(s) to '
              f'rewrite ({", ".join(f"{n} {k}" for k, n in sorted(totals.items())) or "nothing"})'
              + (' [dry run: nothing changed]' if dry_run else '')]
    report += [f'move {src} -> {dst}' for src, dst in moves]
    report += ['rewrite ' + line for line in changed]
    report += ['note ' + line for line in notes + frozen_hits]
    report += [f'rename {old} -> {new}' for old, new in sorted(renames.items())]
    report += qualified
    report += [f'residual {line}' for line in residuals]
    if residuals:
        report.append(f'{len(residuals)} residual mention(s) of a relocated directory or namespace: edit them by hand')
    if not dry_run and moves:
        report.append('next: commit, then scripts/regen.sh --pr (FsymDeps globs, Inv.lean, rendered '
                      'pages) and scripts/full-build.sh')
    return report


HYGIENIC_CONTEXT = re.compile(r'\.\d+\._hygCtx')  # `<module>.<uniq>._hygCtx`: <uniq> follows the command's text


def compare_declarations(map_path, old_path, new_path):
    """(problems, count, notes) between the declaration lists (`scripts/assumptions.py
    --declarations`) of the trees before a relocation, under its renaming, and after it, plain:
    the same declarations of the same modules, each with the same kind and kernel fingerprints
    (its type, so its statement, and its value, with every constant, universe parameter and name
    literal renamed). `count`: the declarations matched. `notes`: the differences that are not
    the logic's, each compared as far as it is:
    - `realized`: a reserved declaration (an equation lemma, `f.eq_1`) is one Lean makes on demand,
      in each module that asks for it first, and an import takes one of the copies: its module and
      proof follow the import order; it is compared by kind and statement where both lists have it;
    - `meta`: the value of a declaration no theorem uses (`logical`: tactic and elaborator code)
      may differ beyond its name literals (a `match` on a renamed name, a quotation of a rewritten
      identifier); its module, kind and type are compared;
    - `context`: a hygienic name's context number follows its command's text, which the rewrite
      changes: a declaration whose name differs only there is the same, compared like the rest
      (several such of one name are paired only if they agree, as a multiset, on what is compared)."""
    relocation = Relocation(map_path)
    old, new = (json.loads(Path(p).read_text()) for p in (old_path, new_path))
    problems = []
    if old.get('renaming') != relocation.renaming():
        problems.append(f'{old_path}: not under the renaming of {relocation.path.name} (assumptions.py --declarations --rename)')
    if new.get('renaming'):
        problems.append(f'{new_path}: a list under a renaming; the tree after the relocation is listed plain')
    if sorted(relocation.moves.get(m, m) for m in old['modules']) != sorted(new['modules']):
        problems.append('the two lists are of different modules (after renaming)')
    before, after = {}, {row['name']: row for row in new['declarations']}
    for row in old['declarations']:
        if row['name'] in before:
            problems.append(f"{row['name']}: the new name of {before[row['name']].get('original')} and {row.get('original')}")
        before[row['name']] = row
    pairs = {name: name for name in set(before) & set(after)}
    only_before, only_after = {}, {}
    for side, only in ((set(before) - set(after), only_before), (set(after) - set(before), only_after)):
        for name in side:
            only.setdefault(HYGIENIC_CONTEXT.sub('.#._hygCtx', name), []).append(name)
    notes = []
    compared = lambda row: (row['module'], row['kind'], row['type_fingerprint'],
                            row['fingerprint'] if row.get('logical') else '')
    for key in set(only_before) & set(only_after):
        # several (two `initialize`s of a module): in the order of what is compared below
        olds, news = (sorted(names, key=lambda name: (compared(rows[name]), name))
                      for names, rows in ((only_before[key], before), (only_after[key], after)))
        if len(olds) == len(news) and (len(olds) == 1 or [compared(before[n]) for n in olds]
                                       == [compared(after[n]) for n in news]):
            pairs.update(zip(olds, news))
            notes += [f'context {old_name} -> {new_name}' for old_name, new_name in zip(olds, news)]
    for name in sorted((set(before) | set(after)) - set(pairs) - set(pairs.values())):
        row = before.get(name) or after[name]
        if row.get('reserved'):
            notes.append(f'realized {name}: only {"before" if name in before else "after"} the relocation')
            continue
        origin = f" (was {row['original']})" if 'original' in row else ''
        problems.append(f'{name}{origin}: only {"before" if name in before else "after"} the relocation')
    for name, new_name in sorted(pairs.items()):
        old_row, new_row = before[name], after[new_name]
        reserved = old_row.get('reserved') or new_row.get('reserved')
        logical = old_row.get('logical') or new_row.get('logical')
        exact = ('kind', 'type_fingerprint') if reserved else ('module', 'kind', 'type_fingerprint') + (
            ('fingerprint',) if logical else ())
        problems += [f'{name}: {field} {old_row[field]} before, {new_row[field]} after'
                     for field in exact if old_row[field] != new_row[field]]
        relaxed = [f for f in ('module', 'fingerprint') if f not in exact and old_row[f] != new_row[f]]
        if relaxed:
            notes.append(f'{"realized" if reserved else "meta"} {name}: {" and ".join(relaxed)} '
                         + ('differ' if len(relaxed) > 1 else 'differs'))
    return problems, len(pairs), sorted(notes)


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
    parser.add_argument('--relocate', metavar='MAP',
                        help='move the modules of a relocation file and rewrite every reference to them')
    parser.add_argument('--dry-run', action='store_true', help='with --relocate: report, change nothing')
    parser.add_argument('--declarations', metavar='FILE',
                        help='with --relocate: the declaration list of the built tree under the relocation\'s '
                             'renaming (default: made now with scripts/assumptions.py --declarations)')
    parser.add_argument('--relocate-compare', nargs=3, metavar=('MAP', 'OLD', 'NEW'),
                        help='compare the declaration lists (`assumptions.py --declarations`) of the trees before '
                             '(under the renaming) and after a relocation')
    a = parser.parse_args(argv)
    if (a.dry_run or a.declarations) and not a.relocate:
        parser.error('--dry-run and --declarations need --relocate')

    def report_relocation():
        print('\n'.join(relocate(a.relocate, a.dry_run, declarations=a.declarations)))

    def report_comparison():
        problems, count, notes = compare_declarations(*a.relocate_compare)
        kinds = {}
        for kind in (note.split()[0] for note in notes):
            kinds[kind] = kinds.get(kind, 0) + 1
        print('\n'.join(['note ' + note for note in notes] + (problems or [
            f'relocation comparison: {count} declaration(s), nothing changed but the names'
            + (' (' + ', '.join(f'{n} {k}' for k, n in sorted(kinds.items())) + ' compared as far as they are)' if kinds else '')])))
        return 1 if problems else 0

    for option, label, action in (('export_example', 'example export', lambda: export_example(*a.export_example)),
                                  ('rerecord_profiles', 'profile re-recording',
                                   lambda: rerecord_profiles(a.rerecord_profiles)),
                                  ('relocate', 'relocation', report_relocation),
                                  ('relocate_compare', 'relocation comparison', report_comparison)):
        if not getattr(a, option):
            continue
        if any(value for key, value in vars(a).items() if key not in (option, 'dry_run', 'declarations')):
            parser.error('--%s runs alone' % option.replace('_', '-'))
        try:
            return action() or 0
        except (Failed, OSError, ValueError, KeyError) as error:
            log('FAILED %s: %s' % (label, error))
            return 1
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
