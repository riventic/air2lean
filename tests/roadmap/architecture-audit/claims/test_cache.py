#!/usr/bin/env python3
"""build.sh gives the same fixtures and reports with and without the shared artifact cache.

The claim fixtures are the library AuditClaims of the proof-fixture package
(tests/roadmap/lakefile.toml), so Lake's artifact cache (scripts/cas.py run) serves them. This
test runs three steps:
- build.sh with AIR2LEAN_CAS_DIR unset, with Lake compiling every fixture;
- a fill of a new temporary cache (`lake build AuditClaims`);
- build.sh from that cache, with every fixture restored and none compiled. Each run starts
  without the library's build outputs (the package's other libraries keep theirs).
Every fixture .olean, every assurance report and the exposure extraction (snapshot.py) must be
byte-identical between the two build.sh runs. The one exception is the Shadow audits' error
reports, compared up to the name of the extractor's temporary driver file, which differs from
run to run with or without the cache. Needs what check.sh needs.

Before the three runs the check tree builds what the audits read once without the cache
(`settle_root`): Lake without the cache calls a root module stale that the cache restored when one of
its imports was compiled in this checkout, so those modules are rebuilt once in the tree, and both
modes then see the same root build (tests/roadmap/architecture-audit/claims/test_settle.py).

The runs delete and rebuild the library's outputs, so they run in a check tree
(`.lake/check-tree/audit-cache`, scripts/check-tree.py), never in the checkout: there they would
rebuild the shared fixture package under the parallel units of scripts/fixture-checks.py, whose
audits bind every compiled module on their lookup path (a missing `AuditClaims/AsmTotal.olean`,
"compiler-owned Unit imported inputs changed"). Run from the checkout, the test creates the tree
and runs its own copy there.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REPORTS = ROOT / '.lake/architecture-audit/claims'
PACKAGE = ROOT / 'tests/roadmap'
BUILD = PACKAGE / '.lake/build'
FIXTURES = 7
CHECKED_ROOTS = ('Proofs.Asm.Gen',)
DRIVER = re.compile(rb'(?<=/\.lake/assurance/)tmp[A-Za-z0-9_]+\.lean')
BUILT = re.compile(r'Built AuditClaims\.')
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'scripts'))
import assurance_report  # noqa: E402
spec = importlib.util.spec_from_file_location('snapshot', HERE / 'snapshot.py')
snapshot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(snapshot)
spec = importlib.util.spec_from_file_location('check_tree', ROOT / 'scripts/check-tree.py')
check_tree = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_tree)


def run(argv, store, cwd=ROOT):
    """argv without the library's build outputs, with the cache at `store` (None: off); returns
    how many fixtures Lake compiled."""
    for outputs in ('lib/lean/AuditClaims', 'ir/AuditClaims'):
        shutil.rmtree(BUILD / outputs, ignore_errors=True)
    env = plain_env()
    if store:
        env['AIR2LEAN_CAS_DIR'] = str(store)
    done = subprocess.run(argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.write(done.stdout)
    if done.returncode:
        raise SystemExit('%s exited %d' % (' '.join(map(str, argv[:4])), done.returncode))
    return len(BUILT.findall(done.stdout))


def outputs():
    # build.sh's replay cache is no output: it is that run's shared kernel-replay state, and its
    # audits check the root modules through Lake-built receipts, so it often stays unwritten.
    files = [*BUILD.glob('lib/lean/AuditClaims/*.olean'), *REPORTS.glob('assurance-*.json')]
    return {p.name: DRIVER.sub(b'<driver>.lean', p.read_bytes()) for p in sorted(files)}


def plain_env():
    """The environment of an uncached run: no shared artifact cache, no Lake setting of it."""
    return {k: v for k, v in os.environ.items() if k != 'AIR2LEAN_CAS_DIR' and not k.startswith('LAKE_')}


def require_built_root(targets):
    """The checkout's root package (`targets`, scripts/lean-deps.py --all) must be built, in the
    mode its builds use: with the shared artifact cache when AIR2LEAN_CAS_DIR is set (as
    scripts/fixtures.py and every other Lake of the fixture units run), else plain. The check tree
    clones this build; this test rebuilds nothing of the checkout's, which parallel units read."""
    env = os.environ.copy()
    if env.get('AIR2LEAN_CAS_DIR'):
        spec = importlib.util.spec_from_file_location('air2lean_cas', ROOT / 'scripts/cas.py')
        cas = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cas)
        env.update(cas.lake_env())
    done = subprocess.run(['lake', 'build', '--no-build', *targets], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        stale = re.findall(r'Building (\S+)', done.stdout)
        raise SystemExit('the root package is not built (%s); build it first (scripts/full-build.sh), '
                         'this test rebuilds nothing of it' % (', '.join(stale[:10]) or done.stdout[-2000:]))


def settle_root(targets):
    """Make the check tree's root modules agree between the cache and no cache, once, before any run.
    A module restored from the shared cache has a synthetic trace that Lake accepts only with the
    cache: when an import of it was compiled in this checkout (a cache miss at its first build),
    Lake without the cache calls the restored module stale, though the cache calls it up to date. A
    plain build in the tree (never in the checkout) rebuilds exactly the stale modules and leaves
    real traces that both modes accept: the root modules the fixtures import (the fixtures' own
    build), and the generated assembly proofs below `Proofs.Asm.Gen`, which the audit's replay
    checks though no fixture imports them. Without it the uncached run below would rebuild them and
    compare outputs built from two different root builds."""
    run([sys.executable, '-B', str(ROOT / 'scripts/fixtures.py'), 'build', 'AuditClaims'], None)
    run(['lake', 'build', *(t for t in targets if t.startswith(CHECKED_ROOTS))], None)


def differences(a, b, path='$'):
    """Where two JSON values differ (at most 6 paths, each with a clipped pair of values)."""
    if isinstance(a, dict) and isinstance(b, dict):
        return [d for k in sorted(a.keys() | b.keys()) for d in differences(a.get(k), b.get(k), f'{path}.{k}')][:6]
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [d for i, (x, y) in enumerate(zip(a, b)) for d in differences(x, y, f'{path}[{i}]')][:6]
    return [] if a == b else [f'{path}: {str(a)[:100]!r} vs {str(b)[:100]!r}']


def describe(name, plain, cached):
    if not name.endswith('.json'):
        return name
    try:
        return '%s (%s)' % (name, '; '.join(differences(*(assurance_report.decode(json.loads(side.get(name)))
                                                               for side in (plain, cached)))))
    except (TypeError, ValueError):
        return name


def main(argv):
    if not (ROOT / check_tree.MARKER).is_file():  # the checkout: run in a check tree
        # The root's targets come from git (scripts/lean-deps.py), which a check tree is not.
        targets = subprocess.run([sys.executable, '-B', str(ROOT / 'scripts/lean-deps.py'), '--all'], cwd=ROOT,
                                 text=True, stdout=subprocess.PIPE, check=True).stdout.split()
        require_built_root(targets)
        try:
            tree = check_tree.create(ROOT / '.lake/check-tree/audit-cache', [], ROOT)
        except (ValueError, OSError, subprocess.CalledProcessError) as error:
            raise SystemExit(f'check tree: {error}')
        return subprocess.run([sys.executable, '-B', str(tree / Path(__file__).resolve().relative_to(ROOT)),
                               *targets], cwd=tree).returncode
    build = ['bash', str(HERE / 'build.sh')]
    fill = [sys.executable, '-B', str(ROOT / 'scripts/cas.py'), 'run', '--', 'lake', 'build', 'AuditClaims']
    settle_root(argv)
    # The extractor records whether its tool olean was reused; a first audit in a new checkout
    # has no record yet. Make both build.sh runs see the same state, prepared the way the first
    # of them runs, without the cache.
    import assumptions
    environment, plain = dict(os.environ), plain_env()
    os.environ.clear()
    os.environ.update(plain)
    try:
        with assumptions.prepared_tool():
            pass
    finally:
        os.environ.clear()
        os.environ.update(environment)
    with tempfile.TemporaryDirectory(prefix='air2lean-audit-cache.') as store:
        compiled = {'uncached build.sh': run(build, None)}
        plain, extraction = outputs(), json.dumps(snapshot.extract())
        compiled['filling the cache'] = run(fill, store, cwd=PACKAGE)
        compiled['build.sh from the cache'] = run(build, store)
        cached = outputs()
    failures = ['%s: Lake compiled %d fixtures, expected %d' % (name, count, expected)
                for (name, count), expected in zip(compiled.items(), (FIXTURES, FIXTURES, 0)) if count != expected]
    changed = sorted(f for f in cached.keys() | plain.keys() if cached.get(f) != plain.get(f))
    if changed or len(plain) != FIXTURES + 4:  # the oleans and the 4 reports
        failures.append('build.sh from the cache differs from the uncached run: ' + ', '.join([describe(f, plain, cached) for f in changed] or plain))
    if json.dumps(snapshot.extract()) != extraction:
        failures.append('build.sh from the cache: the exposure extraction differs from the uncached run')
    for failure in failures:
        print('FAIL ' + failure, file=sys.stderr)
    if not failures:
        print('audit cache: %d outputs byte-identical with and without the cache; the cached run compiled nothing'
              % len(plain))
    return 1 if failures else 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
