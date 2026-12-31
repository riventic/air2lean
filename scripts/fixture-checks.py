#!/usr/bin/env python3
"""Every proof-fixture check that CI runs, run locally (scripts/full-build.sh, docs/ci.md#full-build).

    scripts/fixture-checks.sh [--logs DIR] [--only TEXT]...   (guarded; full-build.sh)
    python3 -B scripts/fixture-checks.py [--jobs N] [--mem-mib M] [--only TEXT]... [--logs DIR] [--rerun]
                                         [--build-lean-threads N]
    python3 -B scripts/fixture-checks.py --pending [--only TEXT]...
    python3 -B scripts/fixture-checks.py --list [--only TEXT]...
    python3 -B scripts/fixture-checks.py --prepare [--only TEXT]...

The checks are derived from the workflow, not listed: a *proof-fixture check* is a
`tests/**/check.sh` or `tests/**/check-NAME.sh` (a fixture's second gate:
tests/roadmap/volatile-effects/check-device.sh, which no local run covered while only `check.sh`
matched, so its proofs stayed red on main from 2026-11-03 to 2026-11-24) whose directory holds
tracked `.lean` files, and its *unit* is the CI step
that runs it (the whole `run:` script, with its `env:`), for every job row the step's `if:` may
run for (scripts/ci-reuse.py's `may_run`). The step is rendered for that row (`matrix.*`,
`github.workspace`, `runner.temp`); rows whose rendered step is the same run it once. So a new
check is covered by adding it to CI, and a step's own prerequisites, sibling gates and mode
switches (`check.sh --native`, `--export DIR`, an `if` on the version) run as CI runs them.

Toolchains (`--list` prints each unit's): the CI layout is provided from the shared cache
(docs/build-cache.md). `github.workspace` is a directory of links to the checkout's entries plus
`zig-air-VERSION` (the patched compiler, `scripts/zig-air.sh VERSION`, built on a miss) and
`host-zig` (the stock Zig of the row's version, `scripts/cas.py host-zig`), which also leads PATH
as CI's "Install host zig" puts it there; `runner.temp/host-zig-VERSION` is the stock Zig of
VERSION; a variable set to `github.workspace` itself is a directory of every version's compiler.
On macOS a stock 0.14.1 or 0.15.2 links with a failing `xcrun` first on PATH (as cas.py builds
them). A unit that names a toolchain the host cannot provide fails, naming it.

On a host other than the job's runner (the dev Mac for the x86_64-linux rows) the native-execution
invocations, a tests/ script called with `--native...` (scripts/target-matrix.py's convention),
are no-ops: they run binaries of the runner's target (scripts/local-ci.sh part PART runs them in
the Rosetta container, docs/rosetta.md). `--list` names them; a run prints their count.

Units run in parallel (scripts/par.py: --jobs, else AIR2LEAN_JOBS), in the checkout, after the
full build's Lean phases: the longest first, each admitted while the memory requests of the
running units fit in the guard's budget (`schedule`; from the last runs' wall times and peaks,
`hints_path`; --mem-mib for a unit not measured yet). Those measurements decide only order and
admission.

A unit runs unless a pass of exactly its inputs is recorded. Its key covers everything it can
read, not the files it names (a key over those missed every input reached by a path built in
code: a stale pass of tests/roadmap/callbacks after an edit of tests/roadmap/asm-effects, #443):
the content of every file of the checkout, tracked or not, and of the whole-tree generated
files; every build output of the three Lake packages; the Lean toolchain's runtime digest; the
content of each Zig compiler it names; python3, bash and git on PATH; the host; the inherited
environment (all of it but RUN_VARIABLES, RUN_PREFIXES); and its CI step (`run_inputs`, `unit_key`). So any edit
anywhere runs every unit again, and an unchanged tree runs none (docs/ci.md#full-build). The
one exception is `OUTPUT_ROOTS`, the directories a check only writes (check trees, reports) and
the workspaces whose stored results Lake validates on every use (replay, extraction, mutants):
no input, so a check that writes there still records its pass. A pass
is recorded (~/.cache/air2lean/fixture-checks/passes, AIR2LEAN_FIXTURE_PASSES) only when those
inputs are the same at the end of the run as at its start. CI (GITHUB_ACTIONS or CI set: pull
requests, main, nightly, release) never reuses or records a pass. `--rerun` runs every unit;
`--pending` exits 0 when no unit would run (scripts/fixture-checks.sh then takes no admission).

The units of one run audit one build, so their `fixtures.py audit`s share one kernel-replay cache
(AIR2LEAN_FIXTURE_REPLAY_CACHE, a file in the run's scratch directory, removed with it): a
Lake-built module that one audit replayed is not replayed again in this run
(scripts/assumptions.py `kernel_replay`). They also share one digest of the Lean toolchain's
runtime, hashed when the run starts and again when it ends (a change fails the run;
assumptions.py `runtime_run`). Before the units start, the selected libraries of the proof-fixture
package (tests/roadmap/lakefile.toml, `scripts/fixtures.py build`) and the compiled assurance
extractor (assumptions.py `prepared_tool`) are built (`prepare_shared`): no unit builds a module
of the root or the fixture package, and a run in which one changed fails, naming the module and the
unit (`attributed`). The root modules are those the units' scripts and Lean files name
(`root_build_targets`). Nothing outlives the run.

What CI's job gives a step, the runner gives its unit before the units start (docs/ci.md#full-build,
`discover`). A step with a check of its own (no fixture's `check.sh`) of a job that installs the
whole-tree generated files gets them made (`materialize`), and of a job that needs job `lake` gets
the whole root package built. A step declares the rest in its `env:`:
AIR2LEAN_UNIT_ALONE: "1" (it runs alone: `--alone`, in a build-guard --exclusive admission;
`--together` is the others), AIR2LEAN_CAS_DIR: "" (without the shared Lake cache and the run's
shared digest and replays), AIR2LEAN_TOOLS (programs on PATH) and AIR2LEAN_UNIT_OWN_TREE: "1"
(it changes sources in place: it runs in its own copy of the checkout, scripts/check-tree.py
--own-repository, removed with the run). A unit whose need cannot be met is refused at the start
with one line naming it. A unit that needs a program this host has not (`host_missing`: its
AIR2LEAN_TOOLS and its row's native runners) does not start at all, is not recorded and not reused,
and the run exits 1; `--list` shows the requirement.

`--prepare` resolves the toolchains of the units that will run (a patched-compiler miss builds it
under its own scripts/build-guard.py); scripts/full-build.sh calls it before its guarded run.
Exit status: 0 when every unit passed, else 1 with each failure's log tail.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import functools
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import par  # noqa: E402
import assumptions  # noqa: E402
import invgen  # noqa: E402
import ci_steps as CI_STEPS  # noqa: E402


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CR = _load('air2lean_ci_reuse', 'scripts/ci-reuse.py')
TM = CR.TM
CAS = _load('air2lean_cas', 'scripts/cas.py')
GUARD = _load('air2lean_build_guard', 'scripts/build-guard.py')
DEPS = _load('air2lean_lean_deps', 'scripts/lean-deps.py')
PEAKS = _load('air2lean_lean_peaks', 'scripts/lean-peaks.py')

WS, TMP = '@WORKSPACE@', '@RUNNER_TEMP@'  # placeholders for the unit's scratch paths
CHECK = re.compile(r'(?<![\w/.-])(tests/[\w/.-]+/check(?:-[\w-]+)?\.sh)\b')
ARG = r'(?:[ \t]+(?:\\\n[ \t]*)?[^\s;&|()<>]+)'
NATIVE = re.compile(r'(?<![\w/.:-])(?:bash[ \t]+)?tests/[\w/.-]+\.sh%s*?[ \t]+--native[\w-]*%s*' % (ARG, ARG))
# A native row's runner (AIR2LEAN_<ARCH>_RUN, a command prefix; empty: the host): `_stage` fails a
# unit whose runner is not installed, since a check script may send the runner's errors to a file.
RUNNER = re.compile(r'AIR2LEAN_\w+_RUN')
# Scheduling (`schedule`): a request is the largest of a unit's last HINT_RUNS sampled peaks times
# MEM_MARGIN (sampling every 2 s misses short spikes), at least MEM_FLOOR_MIB. In an elastic
# admission (scripts/fixture-checks.sh, scripts/full-build.sh) each unit is a sub-admission of
# build-guard charged its request (`admitted`); elsewhere the requests of the running units stay
# within MEM_SHARE of the guard's limit (AIR2LEAN_MEM_MIB), which the guard enforces on their sum.
HINT_RUNS, MEM_MARGIN, MEM_FLOOR_MIB, MEM_SHARE = 5, 1.5, 1024, 0.85
# The measurement a hint holds: 2 counts the whole unit (par.py `group_usage`: its descendants in
# sessions of their own too). Hints of version 1 measured a sub-admission's guard alone (~36 MB),
# so they under-charge every unit: an entry of another version is unmeasured (`_hint`).
HINT_VERSION = 2
_ARCH = {'arm64': 'aarch64', 'amd64': 'x86_64'}
HOST = '%s-%s' % (_ARCH.get(platform.machine().lower(), platform.machine().lower()),
                  {'Darwin': 'macos'}.get(platform.system(), platform.system().lower()))


# ---- the tree ---------------------------------------------------------------------------------

class Tree:
    """The checkout's files (tracked, and new ones not ignored)."""

    def __init__(self):
        out = subprocess.run(['git', 'ls-files', '-z', '-co', '--exclude-standard'], cwd=ROOT,
                             check=True, capture_output=True, text=True).stdout
        self.files = sorted({f for f in out.split('\0') if f and (ROOT / f).is_file()})

    def under(self, d):
        prefix = d.rstrip('/') + '/'
        return [f for f in self.files if f.startswith(prefix)]


def is_proof_fixture(tree, script):
    return any(f.endswith('.lean') for f in tree.under(str(Path(script).parent)))


# ---- discovery --------------------------------------------------------------------------------

class Unsupported(Exception):
    pass


def render(text, row):
    try:
        text = re.sub(r'\$\{\{\s*github\.workspace\s*\}\}', WS, TM.expression_string(text))
        text = re.sub(r'\$\{\{\s*runner\.temp\s*\}\}', TMP, text)
        return TM.interpolate(text, {'matrix': row, 'runner.os': 'Linux'})
    except TM.Unknown as error:
        raise Unsupported(str(error)) from None


def may_run(step, context):
    """The step's `if:` for a passing run (success() true, failure() false); a condition this
    offline evaluator cannot decide runs the step."""
    try:
        return TM.condition(step.get('if'), context)
    except TM.Unknown as error:
        if not isinstance(step.get('if'), str):
            raise Unsupported('unsupported condition DATA: %s' % error) from error
        return True


def strip_native(run):
    """RUN with every native-execution invocation (a tests/ script called with --native...,
    scripts/target-matrix.py's convention) turned into a no-op `:`; and those invocations."""
    found = NATIVE.findall(run)
    return NATIVE.sub(lambda m: ': ' + m.group(0), run), [' '.join(f.split()) for f in found]


def discover(tree):
    """[unit]: one per distinct rendered CI step that runs a proof-fixture check."""
    workflow = CR.load_workflow(ROOT)
    default = json.loads((ROOT / 'compatibility.json').read_text())['zig']['default'] \
        if (ROOT / 'compatibility.json').is_file() else None
    units = {}
    for job_id, job in (workflow.get('jobs') or {}).items():
        host = TM.runner_host(str(job.get('runs-on', '')))
        runner_os = host and TM.RUNNER_OS[host.split('-', 1)[1]]
        rows = CR.job_rows(job)
        needs = job.get('needs') or []
        needs = [needs] if isinstance(needs, str) else needs
        installs = any('scripts/generated.py install' in str(s.get('run', '')) for s in job.get('steps') or [])
        # A step that renders the same for several rows runs once, for the default version's row.
        rows = sorted(rows, key=lambda r: (r or {}).get('zig') != default)
        for row in rows:
            context = {'matrix': row or {}, 'runner.os': runner_os}
            try:
                if not may_run(job, context):
                    continue
            except Unsupported as error:
                raise Unsupported('%s: job %s: %s' % (CR.WORKFLOW, job_id, error)) from error
            for step in job.get('steps') or []:
                if 'run' not in step:
                    continue
                name = '%s: %s' % (job_id, step.get('name', '?'))
                try:
                    if not may_run(step, context):
                        continue
                    run_text = TM.expression_string(step['run'])
                except (TM.Unknown, Unsupported) as error:
                    raise Unsupported('%s: %s: %s' % (CR.WORKFLOW, name, error)) from error
                fixtures = sorted({s for s in CHECK.findall(run_text) if is_proof_fixture(tree, s)})
                checks = fixtures or CI_STEPS.local(run_text, host, HOST)
                if not checks:
                    continue
                env = {**(job.get('env') or {}), **(step.get('env') or {})}
                try:
                    run, env, error = render(run_text, row or {}), \
                        {k: render(v, row or {}) for k, v in env.items()}, None
                except Unsupported as unsupported:  # this unit fails, naming it; the others run
                    run, env = run_text, {}
                    error = '%s: %s: unsupported expression: %s' % (CR.WORKFLOW, name, unsupported)
                skipped = []
                if host != HOST:
                    run, skipped = strip_native(run)
                identity = [job_id, step.get('name'), run, env]
                if error:
                    identity.append(error)
                ident = json.dumps(identity, sort_keys=True)
                if ident in units:
                    units[ident]['rows'].append(CR.part_id(job_id, row))
                    continue
                units[ident] = {'name': name, 'job': job_id, 'rows': [CR.part_id(job_id, row)],
                                'zig': (row or {}).get('zig') or default, 'checks': checks,
                                'run': run, 'env': env, 'runner': host, 'skipped': skipped,
                                'error': error, 'step': job['steps'].index(step), 'steps': [step.get('name')],
                                # What CI's job and the step's `env:` give it (`materialize`,
                                # `prepare_shared`, `_stage`). A fixture's check names what it
                                # builds (`root_build_targets`).
                                'generated': not fixtures and installs,
                                'package': not fixtures and 'lake' in needs,
                                'alone': env.get('AIR2LEAN_UNIT_ALONE') == '1',
                                'uncached': env.get('AIR2LEAN_CAS_DIR') == '',
                                'own_tree': env.get('AIR2LEAN_UNIT_OWN_TREE') == '1',
                                'tools': sorted(env.get('AIR2LEAN_TOOLS', '').split()),
                                'state': set() if fixtures else CI_STEPS.state(run, env)}
    out = CI_STEPS.joined(list(units.values()))
    shared = {u['name'] for u in out if sum(v['name'] == u['name'] for v in out) > 1}
    for unit in out:
        try:
            unit['toolchains'] = toolchains(unit)
        except Unsupported as unsupported:
            unit['toolchains'], unit['error'] = {'patched': [], 'stock': []}, unit['error'] or str(unsupported)
        if unit['name'] in shared:
            unit['name'] += ' [%s]' % ', '.join(unit['rows'])
    return sorted(out, key=lambda u: u['name'])


def zig_versions():
    """The Zig versions zig-patch/versions.toml supports."""
    data = tomllib.loads((ROOT / 'zig-patch/versions.toml').read_text(encoding='utf-8'))
    return sorted(v for v in data if re.fullmatch(r'\d+\.\d+\.\d+', v))


def toolchains(unit):
    """{'patched': [versions], 'stock': [versions]} the rendered step names. A variable set to
    github.workspace itself names the directory of every version's zig-air-VERSION."""
    text = unit['run'] + '\n' + '\n'.join(unit['env'].values())
    patched = set(re.findall(r'zig-air-(\d+\.\d+\.\d+)', text))
    if WS in unit['env'].values():
        patched.update(zig_versions())
    if len(re.findall(re.escape(WS) + r'/zig-air-\d+\.\d+\.\d+/', text)) != len(re.findall('zig-air-', text)):
        raise Unsupported('a patched compiler not at github.workspace/zig-air-VERSION')
    if re.search(r'(?<!%s/)(?<!\$GITHUB_WORKSPACE/)host-zig/' % re.escape(WS), text):
        raise Unsupported('the stock compiler not at github.workspace/host-zig')
    stock = set(re.findall(r'host-zig-(\d+\.\d+\.\d+)', text))
    if 'host-zig/' in text or any(v.strip() == 'zig' for v in unit['env'].values()):
        stock.add(unit['zig'])
    return {'patched': sorted(patched), 'stock': sorted(stock)}


# ---- running ----------------------------------------------------------------------------------

class Unavailable(Exception):
    pass


def resolve(kind, version):
    """bin/zig of a toolchain; a patched-compiler miss builds it (scripts/build-guard.py)."""
    try:
        return Path(CAS.zig_air(ROOT, version) if kind == 'patched' else CAS.host_zig(version))
    except CAS.CasError as error:
        raise Unavailable('cannot provide the %s Zig %s: %s' % (kind, version, error.args[0])) from None


def runners(unit):
    """{AIR2LEAN_<ARCH>_RUN: command prefix} of the unit's row (empty: the host runs the binary)."""
    return {name: value for name, value in sorted(unit['env'].items())
            if RUNNER.fullmatch(name) and value.strip()}


def host_missing(unit):
    """Why this host cannot run UNIT, one reason per missing program: a declared tool
    (AIR2LEAN_TOOLS; where native runs are left out, a tool may be theirs alone) or, on the job's
    kind of host, where its native runs execute, its row's runner."""
    missing = ['needs %s, which is not installed' % tool
               for tool in (() if unit['skipped'] else unit.get('tools', ())) if not shutil.which(tool)]
    if unit['runner'] == HOST:
        missing += ['missing prerequisite: %s=%s is not installed (scripts/doctor.sh native-runners)'
                    % (name, value) for name, value in runners(unit).items() if not shutil.which(value.split()[0])]
    return missing


def stage(unit, scratch):
    """(argv, env) of the unit: the CI layout under SCRATCH, the step's environment; a unit whose
    toolchain this host cannot provide becomes a command that fails with the reason."""
    try:
        if unit['error']:
            raise Unavailable(unit['error'])
        return _stage(unit, scratch)
    except Unavailable as error:
        return ['sh', '-c', 'echo "fixture-checks: $1" >&2; exit 1', 'sh', str(error)], None


def _stage(unit, scratch):
    if unit.get('alone') and not (GUARD.read_grant() or {}).get('exclusive'):
        raise Unavailable('runs alone (AIR2LEAN_UNIT_ALONE), but not in a build-guard --exclusive '
                          'admission (scripts/fixture-checks.sh runs it in one)')
    workspace, temp = scratch / 'workspace', scratch / 'temp'
    workspace.mkdir(parents=True)
    temp.mkdir()
    # The shared build runs after the staging and creates this in a worktree where nothing was built.
    (ROOT / '.lake').mkdir(exist_ok=True)
    # A unit that changes sources in place works on its own copy, which its command makes when it
    # starts (after the shared build), below OUTPUT_ROOTS and on the checkout's file system.
    tree = unit_trees(scratch.parent) / scratch.name if unit.get('own_tree') else ROOT
    for entry in ROOT.iterdir():
        (workspace / entry.name).symlink_to(tree / entry.name)
    for version in unit['toolchains']['patched']:
        (workspace / ('zig-air-' + version)).symlink_to(resolve('patched', version).parent.parent)
    for version in unit['toolchains']['stock']:
        (temp / ('host-zig-' + version)).symlink_to(resolve('stock', version).parent)
    env = dict(os.environ, RUNNER_TEMP=str(temp), GITHUB_WORKSPACE=str(workspace))
    env[CI_STEPS.FAILURES] = str(scratch / 'failures')
    env.setdefault('AIR2LEAN_LOCK_WAIT', '3600')  # units run at once and share the checkout's locks (translate.sh)
    path = []
    try:  # CI's "Install host zig": the row's stock Zig, first on PATH, for every unit
        (workspace / 'host-zig').symlink_to(resolve('stock', unit['zig']).parent)
        path.append(str(workspace / 'host-zig'))
    except Unavailable:
        if unit['zig'] in unit['toolchains']['stock']:  # named by the step: required
            raise
    if platform.system() == 'Darwin' and CAS.DARWIN_NO_XCRUN & {unit['zig'], *unit['toolchains']['stock']}:
        # As for building these compilers (scripts/cas.py): a failing `xcrun` makes the stock Zig
        # link against its bundled macOS libc; Apple's current SDK fails its detection.
        shim = scratch / 'no-xcrun'
        shim.mkdir()
        (shim / 'xcrun').write_text('#!/bin/sh\nexit 1\n')
        (shim / 'xcrun').chmod(0o755)
        path.insert(0, str(shim))
    env['PATH'] = os.pathsep.join(path + [env.get('PATH', '')])

    def place(text):
        return text.replace(WS, str(workspace)).replace(TMP, str(temp))

    env.update({name: place(value) for name, value in unit['env'].items()})
    if unit.get('uncached'):  # what the enclosing `cas.py run` or runtime_run exported
        for name in (*CAS.LAKE_CACHE_VARIABLES, assumptions.RUNTIME_RUN):
            env.pop(name, None)
    # Every attempt starts from the staged temp, as a CI job starts from a fresh runner.temp:
    # build-guard runs a unit stopped at its charge again with the same command
    # (`retries_at_declared`), and the stopped attempt's outputs there are no input of the rerun
    # (spawn-failure's evidence directory must be empty). The staged entries are the host-zig links.
    reset = ': >"$%s"\n' % CI_STEPS.FAILURES
    reset += 'find %s -mindepth 1 -maxdepth 1 ! -name "host-zig-*" -exec rm -rf -- {} +\n' % shlex.quote(str(temp))
    if tree != ROOT:  # recreated by every attempt, as the temp above
        reset += 'python3 -B %s create %s --own-repository\ncd %s\n' % (
            shlex.quote(str(ROOT / 'scripts/check-tree.py')), shlex.quote(str(tree)), shlex.quote(str(tree)))
    return ['bash', '--noprofile', '--norc', '-e', '-o', 'pipefail', '-c', CI_STEPS.traced(unit['name'], reset + place(unit['run']))], env


def name_failure(name, status, log, record):
    """End the failed unit's LOG with the steps and commands that failed (RECORD,
    ci_steps.traced): a guard writes a unit's output as it ends, so an error can be anywhere."""
    text = record.read_text(errors='replace') if record.is_file() else ''
    failed = [line.splitlines()[0] for line in text.split('\0') if line.strip()]
    with log.open('a') as out:
        out.write('\nfixture-checks: FAILED %s (exit %d)\n' % (name, status))
        for line in failed or ['no failing command recorded (an explicit `exit`, a refusal or a stopped run): '
                               'see the output above']:
            out.write('  %s\n' % line)


def unit_trees(scratch):
    """The directory of the units' own copies of the checkout for the run whose scratch is SCRATCH."""
    return ROOT / '.lake/check-tree/units' / ('%d-%s' % (os.getpid(), scratch.name))


def sweep_unit_trees():
    """Remove the copies that a run ended by a signal left (its process is gone)."""
    for old in (ROOT / '.lake/check-tree/units').glob('*-*'):
        try:
            os.kill(int(old.name.split('-')[0]), 0)
        except ProcessLookupError:
            shutil.rmtree(old, ignore_errors=True)
        except (PermissionError, ValueError):  # another user's process, or no copy of a run
            pass


def elastic_grant():
    """The enclosing guard's admission when it is elastic (build-guard.py --elastic: the units'
    guard, scripts/fixture-checks.sh), else None."""
    grant = GUARD.read_grant()
    return grant if grant and grant.get('elastic') and isinstance(grant.get('lock'), str) else None


def admitted(command, request_mib, grant):
    """A unit's command as a sub-admission of the elastic guard: it holds its own slots, charged
    its request, while it runs, and runs again at build-guard's PROCESS_MIB if it outgrows them.
    It keeps the units' guard's jobs and Lean threads (which the sub-admission sets again), samples
    as often as the hints were measured (`write_hints`)."""
    return [sys.executable, '-B', str(ROOT / 'scripts/build-guard.py'),
            *GUARD.part_options(request_mib, grant['lock'], 2), '--cwd', str(ROOT),
            '--jobs', os.environ.get('AIR2LEAN_JOBS') or '1',
            '--lean-threads', os.environ.get('LEAN_NUM_THREADS') or '1', '--', *command]


def dispatch_budget(jobs, requests, grant):
    """Pack units before starting their guards. The guard still owns admission and retries."""
    if not grant:
        for job, request in zip(jobs, requests, strict=True):
            job.mem_mib = request
        return int(par.memory_budget_mib() * MEM_SHARE)

    # Even on an otherwise idle machine the whole batch cannot exceed the
    # shared budget minus its own base. Reserve in the guard's slot units so
    # smaller jobs can fill gaps instead of queuing behind oversized requests.
    slot = GUARD.SLOT_MIB
    for job, request in zip(jobs, requests, strict=True):
        job.mem_mib = math.ceil(min(request, GUARD.PROCESS_MIB) / slot) * slot
    slots = int(grant['budget_mib'] // slot) - math.ceil(grant['rss_mib'] / slot)
    return max(1, slots) * slot


def lean_processes_env(grant):
    """The environment of the proof-fixture package's build in an elastic admission: each of its
    Lean processes is a sub-admission charged its module's measured peak (build-guard.py
    --lean-processes; the package holds the largest modules, 9 GB and more). Only that build:
    the assurance tools refuse a LEAN_SYSROOT overlay."""
    sysroot = subprocess.run(['lean', '--print-prefix'], cwd=ROOT, check=True, capture_output=True,
                             text=True).stdout.strip()
    return os.environ | GUARD.lean_processes_env(sysroot, Path(grant['lock']))


def hints_path():
    """The last runs' per-unit measurements, one file per machine (every worktree runs the same
    units, and a gate's worktree is fresh): $AIR2LEAN_FIXTURE_SCHEDULE, else beside the build
    lock in ~/.cache/air2lean. It holds no result, so it is not in the artifact cache."""
    path = os.environ.get('AIR2LEAN_FIXTURE_SCHEDULE')
    return Path(path) if path else Path.home() / '.cache' / 'air2lean' / 'fixture-checks' / 'schedule.json'


def lean_threads():
    """The Lean processes each unit's Lake runs at once (LEAN_NUM_THREADS, set by the guard)."""
    text = os.environ.get('LEAN_NUM_THREADS', '')
    return int(text) if text.isdigit() and int(text) > 0 else 1


def _hint(entry):
    """A well-formed measurement, else None (the file is a cache: a bad entry is unmeasured)."""
    number = lambda x: isinstance(x, (int, float)) and not isinstance(x, bool) and x >= 0
    if (isinstance(entry, dict) and entry.get('version') == HINT_VERSION and number(entry.get('elapsed_s'))
            and isinstance(entry.get('peak_rss_kib'), list) and all(map(number, entry['peak_rss_kib']))
            and isinstance(entry.get('lean_threads'), int) and entry['lean_threads'] > 0):
        return entry
    return None


def read_hints():
    try:
        data = json.loads(hints_path().read_text())
    except (OSError, ValueError):
        return {}
    return {k: v for k, v in data.items() if _hint(v)} if isinstance(data, dict) else {}


def write_hints(units, stats):
    """Record each measured unit's wall time and its peaks of the last HINT_RUNS runs with this
    run's Lean thread count (peaks measured with another count are dropped). A file that cannot
    be written only loses the measurements: a warning, never a failed run."""
    hints, threads = read_hints(), lean_threads()
    for u, s in zip(units, stats):
        if s:
            old = hints.get(u['name'])
            peaks = old['peak_rss_kib'] if old and old['lean_threads'] == threads else []
            hints[u['name']] = {'version': HINT_VERSION, 'elapsed_s': s['elapsed_s'], 'lean_threads': threads,
                                'peak_rss_kib': ([s['peak_rss_kib']] + peaks)[:HINT_RUNS]}
    path, written = hints_path(), None
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=path.parent, delete=False) as handle:
            written = handle.name
            json.dump(hints, handle, indent=1, sort_keys=True)
        os.replace(written, path)
    except OSError as error:
        print('fixture-checks: the schedule was not recorded: %s' % error, file=sys.stderr)
        if written:
            Path(written).unlink(missing_ok=True)


def schedule(units, mem_mib, elastic=False):
    """(start order, memory requests in MiB): the longest units first by their last wall time, an
    unmeasured one before all; a request is the largest recent peak with a margin (MEM_MARGIN,
    at least MEM_FLOOR_MIB), scaled up by the ratio of Lean threads when this run has more than
    the measured one. An unmeasured unit requests `mem_mib`; in an elastic admission, where its
    request is its limit and one that outgrows it runs again at PROCESS_MIB (`admitted`), it
    requests the typical request of every unit this machine measured, selected or not
    (lean-peaks.py `typical`, the quantile a Lean module never measured is charged by), at most
    PROCESS_MIB. Only order and admission depend on these measurements, never a unit's result."""
    hints, threads = read_hints(), lean_threads()

    def request(hint):
        if not hint or not hint['peak_rss_kib']:
            return None
        return max(MEM_FLOOR_MIB, int(max(hint['peak_rss_kib']) / 1024 * MEM_MARGIN
                                      * max(1, threads / hint['lean_threads'])))

    known = [hints.get(u['name']) for u in units]
    order = sorted(range(len(units)), key=lambda i: -(known[i]['elapsed_s'] if known[i] else float('inf')))
    unmeasured = mem_mib
    if elastic:
        typical = PEAKS.typical(filter(None, map(request, hints.values())))
        unmeasured = min(GUARD.PROCESS_MIB, typical or GUARD.PROCESS_MIB)
    return order, [request(h) or unmeasured for h in known]


def report(units, statuses, stats, path, top=20):
    """Print the `top` longest units (wall time, peak RSS, time by process kind); write every
    unit's row to PATH (JSON) when given."""
    # A unit's status is also in its statistics: a stopped run reports its finished units' too.
    rows = [{'name': u['name'], 'status': status, **(s or {})} for u, status, s in zip(units, statuses, stats)]
    if path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(rows, indent=1) + '\n')
    print('fixture-checks: longest units (wall s, peak RSS MiB, s by process kind):')
    for row in sorted(rows, key=lambda r: -r.get('elapsed_s', 0))[:top]:
        print('  %7.1f %6d  %-40s %s' % (row.get('elapsed_s', 0), row.get('peak_rss_kib', 0) // 1024,
                                         ' '.join('%s %d' % kv for kv in row.get('busy_s', {}).items()),
                                         row['name']))


# The compiled modules the units import: the root package's and the proof-fixture package's
# (tests/roadmap/lakefile.toml). FIXTURE_BUILD prepares the selected libraries before the units.
SHARED_PACKAGES = (ROOT / '.lake', ROOT / 'tests/roadmap/.lake')  # the two packages' Lake directories
SHARED = tuple(p / 'build/lib/lean' for p in SHARED_PACKAGES)
# The shared build (`prepare_shared`) writes only below a package's `.lake` (Lake's build tree, its
# traces, the extractor's tool traces): the only paths that may differ after it, as outputs.
SHARED_BUILD_OUTPUTS = tuple(str(p.relative_to(ROOT)) + os.sep for p in SHARED_PACKAGES)
FIXTURE_BUILD = [sys.executable, '-B', str(ROOT / 'scripts/fixtures.py'), 'build']


def log_tail(log: Path, lines=15):
    """The last lines of a failure's log, indented, for the failure message (the log may not
    outlive the run)."""
    tail = log.read_text(errors='replace').strip().splitlines()[-lines:] if log.is_file() else []
    return ''.join('\n    ' + line for line in tail)


def shared_build(command, build_threads, out):
    """One Lake graph, with per-module guard admissions when elastic."""
    grant = elastic_grant()
    env = lean_processes_env(grant) if grant else None
    if env is not None and build_threads:
        env['LEAN_NUM_THREADS'] = str(build_threads)
    return subprocess.run(command, cwd=ROOT, env=env,
                          stdout=out, stderr=subprocess.STDOUT).returncode


def build_package(build_threads, targets=(), out=None):
    return shared_build([*FIXTURE_BUILD, *targets], build_threads, out)


def needs_invgen(units):
    """Include checks that delegate to a helper, using the generator's own fixture roots."""
    roots = {Path(root) for _, root, _, _ in invgen.TARGETS if root != '.'}
    for unit in units:
        if 'invgen.py' in unit.get('run', ''):
            return True
        for check in unit['checks']:
            directory = Path(check).parent
            if any(root.is_relative_to(directory) or directory.is_relative_to(root) for root in roots):
                return True
    return False


# A dotted name that can be a module's, and a script of tests/ that a script runs or reads.
MENTION = re.compile(r"(?<![\w./-])[A-Z][\w']*(?:\.[A-Za-z_][\w']*)+")
REFERENCE = re.compile(r'(?<![\w.-])tests/[\w/.-]+\.(?:sh|py)\b')
TRANSLATOR = re.compile(r'\.lake/build/bin/air2lean\b|\bAIR2LEAN_TRANSLATOR\b')


def named_modules(units):
    """The root modules that the units name: in their run text, in their checks' directories (a
    .lean file's imports; any mention in a .sh or .py, so also the `import` lines a script writes
    into a file it generates and a list of build targets) and in the tests/ scripts those name.
    And `air2lean` where one runs the translator. Naming a module that a unit never builds only
    costs its build: every root module builds."""
    libraries = DEPS.lib_roots()
    names, translator, pending, seen = set(), set(), [], set()

    def script(text):
        code = '\n'.join(line for line in text.splitlines() if not line.lstrip().startswith('#'))
        names.update(MENTION.findall(code))
        pending.extend(ROOT / found for found in REFERENCE.findall(code))
        if TRANSLATOR.search(code):
            translator.add('air2lean')

    for unit in units:
        script(unit.get('run', ''))
        for check in unit['checks']:
            path = ROOT / check
            # A check's fixture is its directory; a gate of scripts/ is the script alone.
            fixture = path if path.is_dir() else path.parent
            pending.extend(fixture.rglob('*') if check.startswith('tests/') else [path])
    while pending:
        path = pending.pop()
        if path in seen or path.suffix not in ('.lean', '.sh', '.py') or not path.is_file():
            continue
        seen.add(path)
        if path.suffix == '.lean':
            names.update(DEPS.imports(path))
        else:
            script(path.read_text(encoding='utf-8', errors='replace'))
    return translator | {name for name in names if name.split('.')[0] in libraries
                         and (ROOT / (name.replace('.', '/') + '.lean')).is_file()}


def root_build_targets(units):
    """Every root module the units need, so that no unit's `lake build` adds or changes an output
    of the root package while another unit reads it: what their scripts and Lean files name
    (`named_modules`) and the targets of their build commands. A build whose targets are only
    computed when the unit runs is not seen here; the shared output check names it. Never
    evaluate shell expressions from a unit."""
    targets, sources = named_modules(units), set()
    roadmap = ROOT / 'tests/roadmap'
    libraries = DEPS.lib_roots()
    command = re.compile(r'\s*(lake\s+build|(?:python3\s+(?:-B\s+)?)?(?:scripts/)?'
                         r'(?:fixtures\.py\s+build|lean-deps\.py\s+--build))\s+([^;&|)#]+)')

    def include(text):
        for line in text.replace('\\\n', ' ').splitlines():
            match = command.match(line)
            if not match:
                continue
            for name in match[2].split():
                if name in ('-q', '--quiet', '--verbose'):
                    continue
                if 'lean-deps.py' in match[1]:
                    path = ROOT / name
                    if path.is_relative_to(roadmap) and path.exists() and path.resolve() == path:
                        sources.add(str(path))
                elif not DEPS.MODULE_NAME.fullmatch(name):
                    break
                elif name.split('.')[0] in libraries or (name == 'air2lean' and match[1].startswith('lake')):
                    targets.add(name)

    for unit in units:
        include(unit.get('run', ''))
        for check in unit['checks']:
            path = ROOT / check
            if path.is_relative_to(roadmap) and path.is_file() and path.resolve() == path:
                include(path.read_text(encoding='utf-8'))
    if sources:
        targets.update(DEPS.repo_modules(DEPS.lean_files(sorted(sources))))
    return sorted(targets)


# A script that shell text runs: below tests/roadmap/ by its path, or below a variable's directory.
INVOKED = re.compile(r'(?:\$\{?\w+\}?/|(?<![\w/.-]))tests/roadmap/([\w/.-]+\.sh)\b|\$\{?\w+\}?/([\w/.-]+\.sh)\b')


def focused_libraries(units, package=None):
    """Return library names, () for the whole package, or None for standalone checks. A script of
    the package that a unit's commands or its checks run (`invoked`) counts like a check. What a
    Python program builds is not seen here; the shared output check names it."""
    package = (package or ROOT / 'tests/roadmap').resolve()
    config = package / 'lakefile.toml'
    if not units or not config.is_file():
        return ()
    libraries = tomllib.loads(config.read_text(encoding='utf-8')).get('lean_lib', [])
    if not libraries:
        return ()
    names = {lib['name'] for lib in libraries}

    def standalone(text):
        # "fixtures.py instance" compares source substitutions without invoking Lake, and a
        # workspace requires the root package only (the MANIFEST of scripts/fixtures.py).
        # Ignore whole-line shell comments as in include_builds. Keep every command
        # on other lines: a second invocation can still require the package.
        text = '\n'.join(line for line in text.splitlines() if not line.lstrip().startswith('#'))
        return not re.search(r'fixtures\.py(?![ \t]+(?:instance|workspace)(?:[ \t]|$))'
                             r'|roadmap/\.lake(?!/workspaces\b)'
                             r'|\blake\s+(?:-d|--dir)\b|\bcd\s+tests/roadmap\b', text, re.M)

    def include_builds(text):
        # A check may build a second library that imports its own, so it isn't
        # necessarily in the first library's Lake dependency closure. Accept
        # literal targets only. Dynamic shell commands need the entire package.
        for line in text.splitlines():
            if line.lstrip().startswith('#') or 'fixtures.py' not in line or 'build' not in line:
                continue
            command = re.search(r'fixtures\.py\s+build\b([^;&|)]*)', line)
            if not command or line.count('fixtures.py') != 1:
                return False
            args = command[1].split()
            if not args:
                return False
            for arg in args:
                if not re.fullmatch(r'[\w.-]+', arg):
                    return False
                owner = arg.split('.')[0]
                if owner in names:
                    targets.add(owner)
                elif owner not in {'Air2Lean', 'ZigLean', 'Proofs'}:
                    return False
        return True

    def invoked(text, directory):
        """The scripts of the package that TEXT runs, or None when one is not found: a variable
        holds the script's own directory (`$here`) or the repository's (`$repo`)."""
        found = []
        for line in text.splitlines():
            for m in () if line.lstrip().startswith('#') else INVOKED.finditer(line):
                candidates = [package / m[1]] if m[1] else [directory / m[2], package.parents[1] / m[2]]
                script = next((path.resolve() for path in candidates if path.is_file()), None)
                if script is None:
                    return None
                if script.is_relative_to(package):  # a gate of scripts/ builds no fixture library
                    found.append(script)
        return found

    targets = set()
    for unit in units:
        if not unit['checks'] or unit.get('error') or not include_builds(unit.get('run', '')):
            return ()
        pending, checks, seen = invoked(unit.get('run', ''), package), set(), set()
        if pending is None:
            return ()
        for check in unit['checks']:
            path = Path(check)
            if '..' in path.parts or not path.is_relative_to('tests/roadmap'):
                return ()
            script = package / path.relative_to('tests/roadmap')
            if not script.is_file() or script.resolve() != script:
                return ()
            checks.add(script)
        pending += checks
        while pending:
            script = pending.pop()
            if script in seen:
                continue
            seen.add(script)
            # The package assigns libraries by srcDir. A parent check may invoke nested
            # checks, and a nested check can use the enclosing fixture's library.
            matches = {lib['name'] for lib in libraries
                       if (src := package / lib.get('srcDir', '.')).is_relative_to(script.parent)
                       or script.parent.is_relative_to(src)}
            text = script.read_text(encoding='utf-8')
            if script not in checks and standalone(text):
                matches = set()
            if not matches and not (standalone(text) and standalone(unit.get('run', ''))):
                return ()
            nested = invoked(text, script.parent)
            if nested is None or not include_builds(text):
                return ()
            pending += nested
            targets.update(matches)
    return tuple(sorted(targets)) if targets else None


def audit_closures(units):
    """For each module that a `fixtures.py audit` of UNITS may name, itself and the built modules it
    imports: the ones whose kernel replay the audit asks for (assumptions.py `prepare_replays`).
    Those are the modules of the check's fixture libraries (by directory, as `focused_libraries`)
    and every other one its script names, since its module lists are shell arrays. An audit checks
    the modules this misses itself, and one that no audit names costs a check nobody asks for."""
    package = ROOT / 'tests/roadmap'
    config = package / 'lakefile.toml'
    if not config.is_file():
        return []
    sources = [(package / lib.get('srcDir', '.')).resolve()
               for lib in tomllib.loads(config.read_text(encoding='utf-8')).get('lean_lib', [])]
    named = set()
    for check in {ROOT / check for unit in units if not unit.get('error') for check in unit['checks']}:
        text = check.read_text(encoding='utf-8') if check.is_file() else ''
        text = '\n'.join(line for line in text.splitlines() if not line.lstrip().startswith('#'))
        if not re.search(r'fixtures\.py[ \t]+audit\b', text):
            continue
        directory = check.parent.resolve()
        named |= {'.'.join(file.relative_to(source).with_suffix('').parts) for source in sources
                  if source.is_relative_to(directory) or directory.is_relative_to(source)
                  for file in source.rglob('*.lean')}
        # Capitalized: `air2lean`, the executable, would find Air2Lean.olean on a Mac's disk.
        named |= set(re.findall(r'(?<![\w./-])(?=[A-Z])' + DEPS.MODULE_NAME.pattern + r'(?![\w/-])', text))

    @functools.cache
    def imports(module):
        """MODULE's imports; None for the toolchain's or one not built: no replay of it is stored."""
        relative = Path(*module.split('.'))
        if not any((built / relative).with_suffix('.olean').is_file() for built in SHARED):
            return None
        files = ((source / relative).with_suffix('.lean') for source in (ROOT, *sources))
        file = next((f for f in files if f.is_file()), None)
        return None if file is None else DEPS.imports(file)

    closures = set()
    for module in named:
        found, pending = set(), [module]
        while pending:
            module = pending.pop()
            if module not in found and (below := imports(module)) is not None:
                found.add(module)
                pending += below
        closures.add(tuple(sorted(found)))
    return sorted(closures - {()})


# What CI's job `generated` makes and the jobs that need it install: the cheap groups.
GENERATE = [sys.executable, '-B', str(ROOT / 'scripts/generated.py'), 'regen']


def materialize(units):
    """Make the whole-tree generated files (not committed, so absent or stale in a checkout) for
    the units whose CI job installs them; where that fails, those units fail, naming the reason."""
    need = [u for u in units if u.get('generated')]
    if not need:
        return
    result = subprocess.run(GENERATE, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        reason = (result.stdout.strip().splitlines() or ['exit %d' % result.returncode])[-1]
        for unit in need:
            unit['error'] = unit['error'] or 'needs the generated files, which scripts/generated.py ' \
                'regen could not make: ' + reason


def prepare_shared(log: Path, build_threads=None, targets=(), units=()):
    """Build what the units share before any of them starts, so no unit builds it under the
    others: the root modules they name (all of them where a unit's CI job is handed the built root
    package), the requested libraries of the proof-fixture package (a unit's own `fixtures.py
    build` is then an up-to-date check), and the compiled assurance extractor (assumptions.py
    `prepared_tool`).
    In an elastic admission Lake runs up to `build_threads` Lean processes of the package at once
    (--build-lean-threads; default the units' LEAN_NUM_THREADS): each is a sub-admission on one
    Lean thread, so the slots they hold bound their memory, as in the full build's root phase.
    With the units' one thread the package (the largest modules of the tree) was built one module
    at a time. In such an admission the kernel replays the audits will ask for (`audit_closures`)
    are written last, each process admitted the same way (assumptions.py `prepare_replays`): the
    audits share one replay workspace and would write them one at a time, the others waiting. That
    only saves time: the audits write any that is missing, so its failure is reported and no more.
    Returns the failure, or None."""
    try:
        with open(log, 'wb') as out:
            roots = root_build_targets(units)
            if any(u.get('package') for u in units):  # what CI's job `lake` hands to such a step
                roots = sorted({*roots, *DEPS.all_targets()})
            if roots and shared_build(['lake', 'build', *roots], build_threads, out):
                return 'root dependencies: build failed (log %s)%s' % (log, log_tail(log))
            # Standalone checks still need the extractor and the shared output checks.
            status = 0 if targets is None else build_package(build_threads, targets, out=out)
            if not status and needs_invgen(units):
                # invgen.py builds this executable even in offline check mode. Do it
                # before taking the shared output snapshot or starting any readers.
                status = shared_build(invgen.BUILD_COMMAND, build_threads, out)
                if status:
                    return 'the invariant generator: build exited %d (log %s)' % (status, log)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        return 'the proof-fixture package: %s' % error
    if status:
        return 'the proof-fixture package: fixtures.py build exited %d (log %s)%s' % (status, log, log_tail(log))
    try:
        with assumptions.prepared_tool():
            pass
    except (OSError, ValueError, RuntimeError) as error:
        return 'the assurance extractor: %s' % error
    if (grant := elastic_grant()) and (closures := audit_closures(units)):
        started = time.monotonic()
        env = lean_processes_env(grant)
        if build_threads:
            env['LEAN_NUM_THREADS'] = str(build_threads)
        try:
            count = assumptions.prepare_replays(closures, ROOT / 'tests/roadmap', env)
            outcome = '%s kernel replays prepared' % ('no' if count is None else count)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            # No verdict: it may concern a module that no audit reaches. The audits write what is missing.
            outcome = 'kernel replays left to the audits, their preparation failed: %s' % error
        print('fixture-checks: %s in %.0f s' % (outcome, time.monotonic() - started), flush=True)
    return None


def shared_outputs():
    """Identity (inode, size, mtime) of every compiled file of the shared packages (`SHARED`):
    each module's .olean and its companions, the files an audit binds (assumptions.py
    `COMPILED_SUFFIXES`, `lean_path_binding`). They are built before the units (`prepare_shared`);
    Lake has no build lock, so a unit that rebuilds or deletes one in place races every unit that
    reads the package (a missing .olean mid-walk, "compiler-owned Unit imported inputs changed").
    Lake's trace and hash files are not compared: an up-to-date check may rewrite them."""
    found = {}
    for shared in SHARED:
        for path in (p for suffix in assumptions.COMPILED_SUFFIXES for p in shared.rglob('*' + suffix)):
            try:
                info = path.lstat()
            except FileNotFoundError:
                continue
            found[os.path.relpath(path, ROOT)] = (info.st_ino, info.st_size, info.st_mtime_ns)
    return found


def changed_outputs(before, after):
    return sorted(name for name in before.keys() | after.keys() if before.get(name) != after.get(name))


def module_of(output):
    """The module of the compiled file OUTPUT (a `shared_outputs` name)."""
    for shared in SHARED:
        path = Path(os.path.normpath(ROOT / output))
        if path.is_relative_to(shared):
            relative = path.relative_to(shared)
            return '.'.join([*relative.parts[:-1], relative.name.split('.')[0]])
    return output


def attributed(changed, after, units, logs, stats):
    """One line per module of the CHANGED outputs, naming the units that wrote it: those whose log
    says Lake built it, else those that ran when its newest file (AFTER) was written, else
    none. LOGS and STATS are the units' logs and statistics, in the units' order."""
    texts = [log.read_text(errors='replace') if log.is_file() else '' for log in logs]
    modules = {}
    for name in changed:
        modules.setdefault(module_of(name), []).append(name)
    lines = []
    for module, names in sorted(modules.items()):
        built = re.compile(r"\bBuilt %s(?![\w.'])" % re.escape(module))
        found, how = [u['name'] for u, text in zip(units, texts) if built.search(text)], 'built by'
        if not found and (written := [after[n][2] / 1e9 for n in names if n in after]):
            found = [u['name'] for u, s in zip(units, stats)
                     if s and s['ended'] - s['elapsed_s'] - 1 <= max(written) <= s['ended'] + 1]
            how = 'written while these ran:'
        lines.append('%s (%s %s)' % (module, how, ', '.join(found)) if found else
                     '%s (no unit identified)' % module)
    return lines


# ---- passes of unchanged inputs ---------------------------------------------------------------

SCHEMA = 'air2lean-fixture-pass-v1'
PASSES = Path(os.environ.get('AIR2LEAN_FIXTURE_PASSES') or Path.home() / '.cache/air2lean/fixture-checks/passes')
# CI (every workflow run: pull requests, main, nightly, release) never reuses or records a pass:
# its runs are the independent confirmation of the local ones.
IN_CI = bool(os.environ.get('GITHUB_ACTIONS') or os.environ.get('CI'))
# The environment a unit inherits is an input, every variable of it except these: the run's own
# scratch paths, admission, worker counts and pass store, which differ per run and select no
# result (the guard always sets ELAN_NO_OVERRIDE_NOTICE for the units; LEAN_NUM_THREADS and
# AIR2LEAN_GUARD_MODE schedule, and differ between `--pending` and the guarded run); and the
# shell's and the terminal's session state (RUN_PREFIXES; WSL_INTEROP, a socket of each WSL
# login). A variable not named here is an input: a new one runs every unit again.
RUN_VARIABLES = ('AIR2LEAN_FIXTURE_REPLAY_CACHE', 'AIR2LEAN_TOOLCHAIN_RUNTIME_RUN', 'AIR2LEAN_GUARD_ADMISSION',
                 'AIR2LEAN_GUARD_MODE', 'AIR2LEAN_GUARD_PRIORITY', 'AIR2LEAN_JOBS', 'AIR2LEAN_MEM_MIB',
                 'AIR2LEAN_LOCK_WAIT', 'AIR2LEAN_BUILD_MEM_MIB',
                 'AIR2LEAN_FIXTURE_PASSES', 'AIR2LEAN_FULL_BUILD_INNER', 'GITHUB_WORKSPACE',
                 'LEAN_NUM_THREADS', 'ELAN_NO_OVERRIDE_NOTICE', 'PWD', 'OLDPWD', 'SHLVL', '_', 'TERM',
                 'WSL_INTEROP')
RUN_PREFIXES = ('CLAUDE', 'AI_AGENT', 'WARP_', 'TERM_', 'COLORTERM', 'SSH_', 'XPC_', '__CF', 'HIST')


# The worktree directories that are no input of a later run (the one list `worktree_records` leaves
# out of the digest, at the start and at the end of a run alike: a run's leftovers must not change
# the next run's key either). A directory is here only when it is rebuilt from scratch or
# overwritten before anything reads it:
#   .lake/check-tree/                  derived workspaces (scripts/check-tree.py `create` removes
#                                      DEST first); a copy of the checkout, never its source
#   .lake/architecture-audit/claims/   the audit claims' reports (build.sh, test_cache.py), each
#                                      written by the run that reads it
#   .lake/assurance/claims/            the claim fixtures' reports (tests/roadmap/claims/check.sh)
#   .lake/assurance/{outcome-taxonomy,regressions,fixtures}/
#                                      the reports and compiled fixtures of
#                                      tests/roadmap/{outcome-taxonomy,assurance}/check.sh, each
#                                      written by the run that reads it
# or when it is a generated Lake workspace, whose stored results are used only after Lake compared
# their trace with the current inputs (which this key holds) and are built again otherwise. So a
# result is the same with the workspace, without it or with an older one; the first run after a
# change always writes there, which kept every such run from recording a pass:
#   {,tests/roadmap/}.lake/replay/      kernel-replay receipts (assumptions.py `lake_kernel_replay`)
#   {,tests/roadmap/}.lake/extraction/  extractor drivers (assumptions.py `lake_extraction`)
#   tests/roadmap/.lake/{mutants,workspaces}/
#                                       changed copies (fixtures.py `mutant` and `workspace`: the sources
#                                       are copied afresh; a module that must fail is stored only as
#                                       `mutant --reuse` records it, under Lake's trace)
# A source, script, generated file or Lake build output is never here: an edit of it during a run
# still prevents the pass.
OUTPUT_ROOTS = ('.lake/check-tree', '.lake/architecture-audit/claims', '.lake/assurance/claims',
                '.lake/assurance/outcome-taxonomy', '.lake/assurance/regressions', '.lake/assurance/fixtures',
                *(package + '.lake/' + workspace for package in ('', 'tests/roadmap/')
                  for workspace in ('replay', 'extraction')),
                'tests/roadmap/.lake/mutants', 'tests/roadmap/.lake/workspaces')


class Unkeyable(Exception):
    """An input the key cannot cover: nothing is reused or recorded."""


def directory_records(path):
    """Every file below PATH (followed through aliases) with its content digest, and each alias's
    target (scripts/assumptions.py input_tree_records); None when PATH does not exist."""
    if not path.exists():
        return None
    return [[str(p.relative_to(path)), link, content]
            for p, link, content in assumptions.input_tree_records(path, binaries=True)]


def worktree_records(root):
    """Every file of the worktree ROOT, ignored or not, by content: the checkout, its generated
    files, every Lake package's `.lake` (build outputs, receipts, extraction drivers, tool traces,
    mutants) and any other file a unit may read below ROOT. Left out: `.git` (its state: `git_state`)
    and `__pycache__` (bytecode Python checks against its source). An alias records its target;
    one that leaves ROOT also records what it reaches."""
    records = []
    for directory, dirs, files in os.walk(root):
        here = Path(directory)
        skip = {'__pycache__', '.git'} if here == root else {'__pycache__'}  # `.git`: a file in a worktree
        dirs[:] = sorted(d for d in dirs if d not in skip and str((here / d).relative_to(root)) not in OUTPUT_ROOTS)
        for name in sorted({*dirs, *files} - skip):
            path = here / name
            rel = str(path.relative_to(root))
            if path.is_symlink():
                target, reached = os.readlink(path), path.resolve()
                inside = reached == root or root in reached.parents
                records.append([rel, '->', target, None if inside else
                                directory_records(reached) if reached.is_dir() else
                                assumptions.file_sha256(reached) if reached.is_file() else 'missing'])
                if name in dirs:
                    dirs.remove(name)  # not descended: an alias inside ROOT is covered by its target
            elif name in files:
                records.append([rel, assumptions.file_sha256(path)])
    return records


def git_state(root):
    """What git reports beside the files: HEAD, the index and the main branch it is compared to."""
    def git(*args):
        result = subprocess.run(['git', *args], cwd=root, capture_output=True)
        return [result.returncode, hashlib.sha256(result.stdout).hexdigest()]
    return [git('rev-parse', 'HEAD'), git('ls-files', '-s', '-z'), git('rev-parse', '--verify', '-q', 'origin/main')]


def tool_records(name):
    """A tool on PATH: its real file, content and version."""
    path = shutil.which(name)
    if not path:
        return None
    real = Path(path).resolve()
    return [path, str(real), assumptions.file_sha256(real),
            subprocess.run([path, '--version'], capture_output=True, text=True).stdout.strip()]


def python_records():
    """The `python3` the units run: its interpreter and its standard and site libraries."""
    out = subprocess.run(['python3', '-I', '-c', 'import json, sys, sysconfig; print(json.dumps('
                          '[sys.executable, sysconfig.get_paths()["stdlib"], sysconfig.get_paths()["purelib"]]))'],
                         capture_output=True, text=True, check=True).stdout
    executable, stdlib, purelib = json.loads(out)
    return [tool_records('python3'), assumptions.file_sha256(Path(executable).resolve()),
            *(CAS.digest(directory_records(Path(p))) for p in (stdlib, purelib))]


def compiler_root(kind, zig):
    """The installation directory of a Zig binary: its `lib` beside it, or one level up (bin/)."""
    if kind == 'patched':
        return zig.parent.parent
    return zig.parent.parent if zig.parent.name == 'bin' else zig.parent


def compiler_digests(units):
    """(kind, version) -> digest of the content of that Zig compiler's installation, for every
    compiler a unit names and every unit's stock Zig (put first on its PATH, `_stage`); for a
    stock Zig this host cannot provide, the `zig` on PATH the unit then runs (or None)."""
    found = {}
    wanted = {(k, v) for u in units for k, vs in u['toolchains'].items() for v in vs}
    wanted |= {('stock', u['zig']) for u in units}
    for kind, version in sorted(wanted):
        try:
            zig = resolve(kind, version)
        except Unavailable:
            fallback = shutil.which('zig')
            found[kind, version] = fallback and ['path', CAS.digest(directory_records(
                compiler_root('stock', Path(fallback).resolve())))]
            continue
        found[kind, version] = CAS.digest(directory_records(compiler_root(kind, zig)))
    return sorted(found.items())


def run_inputs(units):
    """Everything a unit can read that the run does not choose per unit (`Unkeyable` when it
    cannot be read): every file of the worktree, ignored or not (`worktree_records`), the
    worktree's path and git state, the whole Lean toolchain, every Zig compiler the units run,
    python3 with its libraries, bash and git, the host and the inherited environment (all of it
    but RUN_VARIABLES and RUN_PREFIXES). A unit's own key adds its CI step (`unit_key`)."""
    try:
        sysroot = assumptions.lake_env('LEAN_SYSROOT')
        if not sysroot:
            raise Unkeyable('Lake reports no LEAN_SYSROOT')
        # The components are independent reads of separate trees: hash them at once (hashlib and
        # file reads release the GIL), so the digest takes about as long as the worktree alone.
        with ThreadPoolExecutor() as pool:
            worktree = pool.submit(worktree_records, ROOT)
            lean = pool.submit(directory_records, Path(sysroot).resolve())
            zig = pool.submit(compiler_digests, units)
            python = pool.submit(python_records)
            return {
                'schema': SCHEMA,
                'worktree': [str(ROOT), worktree.result(), git_state(ROOT)],
                'lean': [sysroot, lean.result()],
                'zig': zig.result(),
                'tools': [python.result(), tool_records('bash'), tool_records('git')],
                'host': [platform.platform(), platform.machine(), HOST],
                'environment': {k: v for k, v in os.environ.items()
                                if k not in RUN_VARIABLES and not k.startswith(RUN_PREFIXES)},
            }
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        raise Unkeyable(str(error)) from error


def input_changes(before, after):
    """What differs between two `run_inputs` snapshots: the changed, added or removed worktree
    paths, and the other components that differ ('git state', 'lean', ...)."""
    paths, components = [], []
    for component in sorted(before.keys() | after.keys()):
        if component == 'worktree' and component in before and component in after:
            old, new = ({r[0]: r for r in side[component][1]} for side in (before, after))
            paths = sorted(p for p in old.keys() | new.keys() if old.get(p) != new.get(p))
            if before[component][0] != after[component][0] or before[component][2] != after[component][2]:
                components.append('git state')
        elif before.get(component) != after.get(component):
            components.append(component)
    return paths, components


def changed_inputs(before, after, top=10):
    """The differences of `input_changes` as names, the worktree paths first (AFTER None: the
    inputs could not be read again; at most TOP paths are named)."""
    if after is None:
        return ['the inputs could not be read again']
    paths, components = input_changes(before, after)
    return paths[:top] + ['... (%d paths in all)' % len(paths)] * (len(paths) > top) + components


def outside_build_outputs(before, after):
    """What a shared build changed besides its own outputs (`SHARED_BUILD_OUTPUTS`): a source edited
    while it ran, the git state, any other component. Empty: the inputs are those the units start from."""
    paths, components = input_changes(before, after)
    return [p for p in paths if not p.startswith(SHARED_BUILD_OUTPUTS)] + components


def unit_key(unit, run_digest):
    """The key of UNIT's pass: the run's inputs (`run_inputs`, as RUN_DIGEST) and the CI step it
    is (its rendered script, environment and the native runs it leaves out on this host)."""
    return CAS.digest([SCHEMA, run_digest, unit['name'], unit['zig'], unit['toolchains'], unit['run'],
                       unit['env'], unit['skipped'], unit['error']])


def recorded(directory, key):
    try:
        return json.loads((directory / (key + '.json')).read_text()).get('key') == key
    except (OSError, ValueError, AttributeError):
        return False


def record(directory, key, unit, elapsed, head):
    directory.mkdir(parents=True, exist_ok=True)
    assumptions.write_report(directory / (key + '.json'), {'key': key, 'unit': unit['name'], 'elapsed_s': elapsed,
                                                'head': head, 'recorded': time.strftime('%Y-%m-%dT%H:%M:%S%z')})


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--list', action='store_true', help='print the units, their checks and toolchains')
    parser.add_argument('--build-only', nargs='+', metavar='MODULE', help='build named modules without checking units')
    parser.add_argument('--prepare', action='store_true', help='resolve the units\' toolchains only')
    parser.add_argument('--only', action='append', default=[], help='units whose name or checks contain TEXT')
    phase = parser.add_mutually_exclusive_group()
    phase.add_argument('--alone', action='store_true', help='only the units that run alone')
    phase.add_argument('--together', action='store_true', help='only the units that run beside others')
    parser.add_argument('--list-alone', action='store_true', help='print the names of the units that run alone')
    parser.add_argument('--jobs', type=int)
    parser.add_argument('--adaptive-jobs', action='store_true', help='sample available CPUs after the package build')
    parser.add_argument('--build-lean-threads', type=lambda v: v if v == 'auto' else int(v), metavar='N',
                        help='in an elastic admission, the Lean processes Lake runs at once while it builds '
                        'the proof-fixture package before the units (default: the units\' LEAN_NUM_THREADS)')
    # A unit's peak: three at once reached 10.4 GiB under the full build's 11000 MiB guard.
    parser.add_argument('--mem-mib', type=int, default=5000, help='peak memory of one unit (default 5000)')
    parser.add_argument('--logs', type=Path, help='keep every unit\'s log here')
    parser.add_argument('--report', type=Path, help='write each unit\'s status, wall time, peak RSS and '
                        'wall time by process kind (scripts/par.py) to this JSON file')
    parser.add_argument('--rerun', action='store_true', help='run every unit, also one with a recorded pass')
    parser.add_argument('--pending', action='store_true',
                        help='exit 0 when every unit has a recorded pass of its inputs (nothing to run), else 1')
    a = parser.parse_args(argv)
    if a.build_lean_threads == 'auto':
        a.build_lean_threads = par.build_workers()
    if a.build_only:
        if a.only or a.rerun or a.pending or a.list or a.prepare or a.report:
            parser.error('--build-only excludes unit operations')
        return build_package(a.build_lean_threads, a.build_only)
    tree = Tree()
    units = [u for u in discover(tree)
             if not a.only or any(t in u['name'] or any(t in c for c in u['checks']) for t in a.only)]
    if a.alone or a.together:
        units = [u for u in units if u.get('alone', False) == a.alone]
    if a.list_alone:
        for u in units:
            if u.get('alone'):
                print(u['name'])
        return 0
    if a.list:
        for u in units:
            print('%s\n    checks: %s\n    toolchains: %s' % (
                u['name'], ' '.join(u['checks']),
                ', '.join('%s %s' % (k, v) for k, vs in u['toolchains'].items() for v in vs) or 'none'))
            needs = [name for name, key in (('the generated files', 'generated'), ('the root package', 'package'))
                     if u.get(key)] + list(u.get('tools', ())) + ['%s=%s' % item for item in runners(u).items()]
            if needs:
                print('    needs: %s' % ', '.join(needs))
            for reason in host_missing(u):
                print('    refused on this host: %s' % reason)
            if u.get('alone'):
                print('    runs alone')
            if u.get('uncached'):
                print('    runs without the shared caches')
            if u.get('own_tree'):
                print('    runs in its own copy of the checkout')
            if u['error']:
                print('    fails: %s' % u['error'])
            for s in u['skipped']:
                print('    not on %s (needs %s): %s' % (HOST, u['runner'], s))
        print('fixture-checks: %d units, %d checks' % (len(units), len({c for u in units for c in u['checks']})))
        return 0
    if a.prepare:
        for kind, version in sorted({(k, v) for u in units for k, vs in u['toolchains'].items() for v in vs}):
            try:
                print('fixture-checks: %s Zig %s: %s' % (kind, version, resolve(kind, version)))
            except Unavailable as error:  # the units that need it fail in the run, naming it
                print('fixture-checks: %s' % error, file=sys.stderr)
        return 0
    # Before anything is made, built or reused: a unit this host cannot run is no part of the run.
    refused = {u['name']: '; '.join(reasons) for u in units if (reasons := host_missing(u))}
    for name, reason in refused.items():
        print('fixture-checks: refused: %s: %s on this host (%s)' % (name, reason, HOST), file=sys.stderr, flush=True)
    units = [u for u in units if u['name'] not in refused]
    if not a.pending:  # before the inputs are read: the generated files are some of them
        materialize(units)
    failed, keys, inputs = [], {}, None
    selected = units  # the run's inputs are those of every selected unit, also a reused one
    if units and not IN_CI:
        try:
            # A missing directory can only send us to the guarded run. Every hit
            # still needs the full worktree, toolchains and environment below.
            directory = PASSES / CAS.digest([SCHEMA, str(ROOT), git_state(ROOT)])
            if a.pending and (a.rerun or not directory.is_dir()):
                print('fixture-checks: %d units to run, 0 with a recorded pass' % len(units))
                return 1
            if len({u['name'] for u in units}) != len(units):
                raise Unkeyable('two units have one name')
            snapshot = run_inputs(selected)
            inputs = CAS.digest(snapshot)
            keys = {u['name']: unit_key(u, inputs) for u in units}
        except (OSError, Unkeyable) as error:  # every unit runs, and no pass is recorded
            print('fixture-checks: no pass is reused or recorded: %s' % error, file=sys.stderr)
            inputs = None
    reused = {u['name'] for u in units if inputs and not a.rerun and recorded(directory, keys[u['name']])}
    for name in sorted(reused):
        print('fixture-checks: %s: a pass of the same inputs is recorded (%s)' % (name, keys[name][:16]))
    units = [u for u in units if u['name'] not in reused]
    if a.pending:
        print('fixture-checks: %d units to run, %d with a recorded pass' % (len(units), len(reused)))
        return 1 if units or refused else 0
    if units:
        scratch = Path(tempfile.mkdtemp(prefix='air2lean-fixture-checks.'))
        logs = a.logs or Path(tempfile.mkdtemp(prefix='air2lean-fixture-logs.'))
        logs.mkdir(parents=True, exist_ok=True)
        names = {u['name']: '%02d-%s' % (i, par.safe_name(u['name'])[:80]) for i, u in enumerate(units)}
        try:
            sweep_unit_trees()
            jobs = []
            for u in units:
                command, env = stage(u, scratch / names[u['name']])
                if env is None:  # said now, not only when the run ends
                    print('fixture-checks: refused: %s: %s' % (u['name'], command[-1]), file=sys.stderr, flush=True)
                if env is not None and not u.get('uncached'):  # one build: the units' audits share kernel replays
                    env['AIR2LEAN_FIXTURE_REPLAY_CACHE'] = str(scratch / 'kernel-replay.json')
                jobs.append(par.Job(names[u['name']], command, cwd=str(ROOT), env=env))
            grant = elastic_grant()
            order, requests = schedule(units, a.mem_mib, elastic=bool(grant))
            budget = dispatch_budget(jobs, requests, grant)
            if grant:
                for job, request in zip(jobs, requests):
                    job.argv = admitted(job.argv, request, grant)
            workers = 1 if a.alone else par.workers(a.jobs, None, len(jobs))
            stats, statuses, before = [], None, None
            try:
                # The units' audits share one toolchain-runtime digest, hashed again when they end
                # (assumptions.runtime_run): a toolchain changed during the run fails it.
                with assumptions.runtime_run(), open(os.devnull, 'wb') as null, \
                        (logs / 'progress.txt').open('w') as progress:
                    print(f'preparing shared build for {len(jobs)} units', file=progress, flush=True)
                    # They also share the proof-fixture package and the compiled extractor, built
                    # here, before the units, so no unit builds them under the units that read them.
                    targets = focused_libraries(units) if a.only else ()
                    selection = 'none (standalone)' if targets is None else ' '.join(targets) or 'all'
                    print('shared libraries: ' + selection, file=progress, flush=True)
                    if error := prepare_shared(logs / 'shared-build.log', a.build_lean_threads, targets, units):
                        failed.append(error)
                    else:
                        print('fixture-checks: running %d units, up to %d at once, %s'
                              % (len(units), workers, 'each its own sub-admission' if grant else 'within %d MiB' % budget),
                              flush=True)
                        before = shared_outputs()
                        if inputs is not None:
                            # The shared build writes the worktree's build outputs: the units start
                            # from, and their pass is keyed on, the inputs as it left them.
                            # Anything else that changed (a source edited while it built, so its
                            # outputs may be of the old text) is a concurrent edit: no pass.
                            try:
                                built = run_inputs(selected)
                                if outside := outside_build_outputs(snapshot, built):
                                    print('fixture-checks: the inputs changed during the shared build: '
                                          'no pass is recorded: %s' % ', '.join(outside[:10]))
                                    inputs = None
                                else:
                                    snapshot, inputs = built, CAS.digest(built)
                                    keys = {u['name']: unit_key(u, inputs) for u in units}
                            except Unkeyable as error:
                                print('fixture-checks: no pass is recorded: %s' % error, file=sys.stderr)
                                inputs = None
                        for u, job in zip(units, jobs):
                            if job.env is not None and not u.get('uncached'):
                                job.env[assumptions.RUNTIME_RUN] = os.environ[assumptions.RUNTIME_RUN]
                        try:
                            statuses = par.run(jobs, workers, out=null, err=null, log_dir=logs, stats=stats,
                                               order=order, mem_budget_mib=budget, progress=progress,
                                               adaptive=bool(grant and a.adaptive_jobs and sys.platform == 'darwin'))
                        except (OSError, ValueError) as error:  # a bad order, a job that cannot spawn
                            failed.append('the run: %s' % error)
            except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
                failed.append('the toolchain runtime: %s' % error)
            finally:  # also the finished units of a stopped run (a guard's timeout)
                report(units, statuses or [None] * len(units), stats, a.report)
                write_hints(units, stats)
            if before is not None and (changed := changed_outputs(before, left := shared_outputs())):
                culprits = attributed(changed, left, units,
                                      [logs / (names[u['name']] + '.log') for u in units], stats)
                failed.append('the shared build outputs changed while the units ran (a unit built '
                              'modules of the root or the proof-fixture package, racing the units '
                              'that read them): '
                              + ', '.join(changed[:20]) + (' ...' if len(changed) > 20 else '')
                              + ''.join('\n    ' + line for line in culprits[:20])
                              + ('\n    ...' if len(culprits) > 20 else ''))
            # A pass is recorded only for the inputs the whole run saw: unchanged from its start
            # to its end (a unit that changed an input, or an edit during the run, records none),
            # and only of a run that ran its units and failed no shared step (the shared build,
            # the toolchain runtime, the scheduler). inputs None: in CI, or the inputs were unkeyable.
            elif statuses is not None and not failed and inputs is not None:
                try:
                    after_snapshot = run_inputs(selected)
                    after = CAS.digest(after_snapshot)
                except Unkeyable:
                    after_snapshot = after = None
                if after == inputs:
                    head = assumptions.git_revision(ROOT)['head']
                    for u, status, s in zip(units, statuses, stats):  # stats: one per job, in order
                        if status == 0:
                            record(directory, keys[u['name']], u, (s or {}).get('elapsed_s'), head)
                else:
                    print('fixture-checks: the inputs changed during the run: no pass is recorded: %s'
                          % ', '.join(changed_inputs(snapshot, after_snapshot)))
        finally:
            for u, status in zip(units, statuses or []):  # none: the run did not start
                if status != 0:
                    log = logs / (names[u['name']] + '.log')
                    name_failure(u['name'], status, log, scratch / names[u['name']] / 'failures')
            shutil.rmtree(scratch, ignore_errors=True)
            shutil.rmtree(unit_trees(scratch), ignore_errors=True)
        for u, status in zip(units, statuses or []):  # none: the run did not start
            if status != 0:
                log = logs / (names[u['name']] + '.log')
                failed.append('%s (exit %d, log %s)%s' % (u['name'], status, log, log_tail(log)))
        if not failed and not a.logs:
            shutil.rmtree(logs, ignore_errors=True)
    skipped = sum(len(u['skipped']) for u in units)
    print('fixture-checks: %d units (%d checks) run, %d failed, %d with a recorded pass of the same inputs'
          % (len(units), len({c for u in units for c in u['checks']}), len(failed), len(reused))
          + (', %d refused (this host lacks a program they need)' % len(refused) if refused else ''))
    if skipped:
        print('fixture-checks: %d native runs need their CI host, not %s (--list names them; '
              'scripts/local-ci.sh part PART runs them)' % (skipped, HOST))
    for f in failed:
        print('fixture-checks: FAILED ' + f, file=sys.stderr)
    for name, reason in refused.items():
        print('fixture-checks: NOT RUN %s: %s' % (name, reason), file=sys.stderr)
    return 1 if failed or refused else 0


def normalize_shell(env):
    """Use the same environment for lookup, execution and recording across local shells."""
    env.pop('CODEX_TOOL_CALL_ID', None)
    # fnm creates a fresh symlink for each shell. Pin the tool directory before
    # hashing and launching jobs so a later switch cannot change the chosen path.
    alias = env.get('FNM_MULTISHELL_PATH')
    if not alias or not os.path.isabs(alias) or not os.path.islink(alias):
        return
    try:
        target = Path(alias).resolve(strict=True)
    except (OSError, RuntimeError):
        return
    paths = env.get('PATH', '').split(os.pathsep)
    source = str(Path(alias) / 'bin')
    if source not in paths or not (target / 'bin').is_dir() or os.pathsep in str(target):
        return
    env['PATH'] = os.pathsep.join(str(target / 'bin') if p == source else p for p in paths)
    del env['FNM_MULTISHELL_PATH']


if __name__ == '__main__':
    if not IN_CI:
        normalize_shell(os.environ)
    sys.exit(main())
