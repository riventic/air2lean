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
DRIVER = re.compile(rb'(?<=/\.lake/assurance/)tmp[A-Za-z0-9_]+\.lean')
BUILT = re.compile(r'Built AuditClaims\.')
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'scripts'))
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
    env = {k: v for k, v in os.environ.items() if k != 'AIR2LEAN_CAS_DIR' and not k.startswith('LAKE_')}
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


def require_built_root(targets):
    """The runs below toggle the cache for the fixtures only; the root package's modules
    (`targets`, scripts/lean-deps.py --all) must be up to date for Lake with and without it, in
    the checkout and in the check tree that clones its build. Otherwise the uncached run would
    rebuild them and compare outputs built from two different root builds."""
    env = {k: v for k, v in os.environ.items() if k != 'AIR2LEAN_CAS_DIR' and not k.startswith('LAKE_')}
    done = subprocess.run(['lake', 'build', '--no-build', *targets], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        stale = re.findall(r'Building (\S+)', done.stdout)
        open('/tmp/tc-precondition-%d.log' % os.getpid(), 'w').write(  # DIAG
            subprocess.run('date; ps -Ao pid,etime,args | grep -E "lake|lean" | cut -c1-200', shell=True, text=True,
                           stdout=subprocess.PIPE).stdout + done.stdout)
        raise SystemExit('the root package is not up to date for Lake without the artifact cache (%s); '
                         'build it first (scripts/full-build.sh), this test rebuilds nothing of it'
                         % (', '.join(stale[:10]) or done.stdout[-2000:]))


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
    require_built_root(argv)  # the clone of the checkout's build, as up to date as the checkout's
    # The extractor records whether its tool olean was reused; a first audit in a new checkout
    # has no record yet. Make both build.sh runs see the same state.
    import assumptions
    with assumptions.prepared_tool():
        pass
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
        failures.append('build.sh from the cache differs from the uncached run: ' + ', '.join(changed or plain))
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
