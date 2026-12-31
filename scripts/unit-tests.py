#!/usr/bin/env python3
"""Every Python unit test that needs no Lean build and no compiler, run locally (scripts/preflight.sh).

    python3 -B scripts/unit-tests.py [--jobs N] [--timeout SECONDS] [--only TEXT]...
    python3 -B scripts/unit-tests.py --list [--only TEXT]...

The tests are found, not listed: every tracked or new `tests/**/test_*.py` and `tests/**/*-tests.py`
(plus `EXTRA`, the test scripts with other names) is run as CI runs it, `python3 -B FILE` from the
repository root. So a new test file is in the light merge gate without an edit here, and one that
cannot run there fails the gate until it is entered in `OUTSIDE` with what it needs. CI does not
gate merges (CLAUDE.md, Workflow): a test that only CI ran stayed red on main unnoticed
(tests/roadmap/gen-integrity, premises, fixture-exports and proof-receipts in 2026-12).

`OUTSIDE` names the tests this run cannot execute: they take a built translator, a compiler or a
report as an argument, start `lake`, or use build outputs when they find them. They stay where
they run today (their CI step, their fixture's check.sh under scripts/fixture-checks.sh, or the
full `scripts/preflight.sh`). Those entered as `SELF_TEST` have an offline mode, `--self-test`,
which is what runs here. An entry that names no test file is an error, so the table cannot go stale.
So is an entry that nothing else runs (`unrun`): a workflow or a script must name the test's path,
a shell script in its directory its file name, or a `unittest discover -s` its directory.

`--list` prints each test with where it stands (`gate`, `gate --self-test` or `outside: NEED`).
`--only TEXT` keeps the tests whose path contains TEXT. Tests run in parallel (--jobs, else
scripts/par.py's worker count, at most MAX_JOBS: the suites are short and the machines are shared).
A test file that runs longer than --timeout (default TIMEOUT_SECONDS) is stopped by scripts/par.py
and has failed (exit 124): a hung test fails the gate, it does not hang it.
Exit status: 0 when every test passed, else 1 after each failure's last lines.
"""

from __future__ import annotations

import argparse
import fnmatch
import io
import json
import math
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import par

ROOT = Path(__file__).resolve().parent.parent
PATTERNS = ('test_*.py', '*-tests.py')
# Test scripts whose names follow neither pattern.
EXTRA = (
    'tests/review/inputs.py',
    'tests/roadmap/allocation-policy/static.py',
    'tests/roadmap/byte-sentinel/static.py',
    'tests/roadmap/weak-cas/Harness.py',
    'tests/roadmap/weak-cas/MutationHarness.py',
    'tests/usability/workflow.py',
)
MAX_JOBS = 8
TIMEOUT_SECONDS = 600  # per test file
SCHEDULE = Path.home() / '.cache' / 'air2lean' / 'unit-tests' / 'schedule.json'
TAIL_LINES = 40

ARGUMENT = 'takes a built translator, a compiler or a report as argument'
SELF_TEST = 'takes a built translator as argument; its offline --self-test runs here'
LAKE = 'starts lake'
BUILT = 'uses build outputs or a compiler when it finds them'
OUTSIDE = {
    'tests/roadmap/aarch64-abi/test_cpu.py': LAKE,
    'tests/roadmap/aarch64-abi/test_cpu_features.py': SELF_TEST,
    'tests/roadmap/aarch64-abi/test_float_align.py': SELF_TEST,
    'tests/roadmap/aarch64-abi/test_float_atomics.py': SELF_TEST,
    'tests/roadmap/aarch64-abi/test_futex.py': LAKE,
    'tests/roadmap/aarch64-abi/test_lowering.py': LAKE,
    'tests/roadmap/aarch64-abi/test_mul_add.py': SELF_TEST,
    'tests/roadmap/aarch64-abi/test_outline_atomics.py': SELF_TEST,
    'tests/roadmap/air-semantics/test_cli.py': ARGUMENT,
    'tests/roadmap/air-semantics/test_lean.py': ARGUMENT,
    'tests/roadmap/air-semantics/test_native_atomics.py': ARGUMENT,
    'tests/roadmap/alloc-arena/test_cli.py': ARGUMENT,
    'tests/roadmap/alloc-translated/test_cli.py': ARGUMENT,
    'tests/roadmap/architecture-audit/claims/test_cache.py': LAKE,
    'tests/roadmap/architecture-audit/claims/test_settle.py': LAKE,
    'tests/roadmap/asm-a64/test_cli.py': ARGUMENT,
    'tests/roadmap/asm-crc32/test_cli.py': ARGUMENT,
    'tests/roadmap/asm-effects/test_cli.py': ARGUMENT,
    'tests/roadmap/asm-effects/test_env_cli.py': ARGUMENT,
    'tests/roadmap/asm-identity/test_cli.py': ARGUMENT,
    'tests/roadmap/big-endian/test_cli.py': ARGUMENT,
    'tests/roadmap/bitops-native/shift-panic/test_cli.py': ARGUMENT,
    'tests/roadmap/blocker-collection/test_cli.py': ARGUMENT,
    'tests/roadmap/callbacks/test_cli.py': ARGUMENT,
    'tests/roadmap/claims/test_allocator_applications.py': ARGUMENT,
    'tests/roadmap/claims/test_allocator_imported.py': ARGUMENT,
    'tests/roadmap/claims/test_claims.py': LAKE,
    'tests/roadmap/const-bases/test_cli.py': ARGUMENT,
    'tests/roadmap/const-locals/test_cli.py': ARGUMENT,
    'tests/roadmap/counterexamples/test_e2e.py': BUILT,
    'tests/roadmap/counterexamples/test_goal.py': BUILT,
    'tests/roadmap/counterexamples/test_real_export.py': BUILT,
    'tests/roadmap/counterexamples/test_row.py': BUILT,
    'tests/roadmap/diagnostics-complete/test_cli.py': ARGUMENT,
    'tests/roadmap/diagnostics/test_cli.py': SELF_TEST,
    'tests/roadmap/emitter-placeholders/test_cli.py': ARGUMENT,
    'tests/roadmap/error-tracing/test_cli.py': ARGUMENT,
    'tests/roadmap/export-names/test_order_cli.py': ARGUMENT,
    'tests/roadmap/extern-abi/test_cli.py': ARGUMENT,
    'tests/roadmap/extern-calls/test_cli.py': ARGUMENT,
    'tests/roadmap/fast-math/test_regions.py': ARGUMENT,
    'tests/roadmap/fixtures-lake/test_fixtures.py': LAKE,
    'tests/roadmap/fixtures-lake/test_needs_race.py': LAKE,
    'tests/roadmap/global-init/test_cli.py': ARGUMENT,
    'tests/roadmap/host-imports/test_cli.py': ARGUMENT,
    'tests/roadmap/input-validation/test_cli.py': ARGUMENT,
    'tests/roadmap/interfaces/test_cli.py': ARGUMENT,
    'tests/roadmap/io-open/test_cli.py': ARGUMENT,
    'tests/roadmap/lang-long-tail/test_cli.py': ARGUMENT,
    'tests/roadmap/models/test_cli.py': ARGUMENT,
    'tests/roadmap/modular-output/test_cli.py': ARGUMENT,
    'tests/roadmap/mul-add-lowering/test_cli.py': SELF_TEST,
    'tests/roadmap/noreturn-memory/test_cli.py': ARGUMENT,
    'tests/roadmap/noreturn-variants/test_cli.py': ARGUMENT,
    'tests/roadmap/op-effects/test_op_table.py': SELF_TEST,
    'tests/roadmap/outcome-accounting/test_native.py': ARGUMENT,
    'tests/roadmap/outcome-accounting/test_parent_oom.py': ARGUMENT,
    'tests/roadmap/outcome-accounting/test_report.py': LAKE,
    'tests/roadmap/packed-fields/test_cli.py': ARGUMENT,
    'tests/roadmap/padded-atomics/test_cli.py': SELF_TEST,
    'tests/roadmap/pointer-width/test_cli.py': ARGUMENT,
    'tests/roadmap/pointer-width/test_memory_model.py': ARGUMENT,
    'tests/roadmap/profiles/test_cli.py': ARGUMENT,
    'tests/roadmap/proof-api/test_cli.py': ARGUMENT,
    'tests/roadmap/proof-api/test_lemmas.py': ARGUMENT,
    'tests/roadmap/registry-width/test_cli.py': ARGUMENT,
    'tests/roadmap/residual-sites/test_residual_sites.py': SELF_TEST,
    'tests/roadmap/stable-generation/test_cli.py': ARGUMENT,
    'tests/roadmap/theorem-universe/test_universe.py': LAKE,
    'tests/roadmap/thread-locals/test_cli.py': ARGUMENT,
    'tests/roadmap/try-pointers/test_compiler_qualification.py': BUILT,
    'tests/roadmap/tuple-memory/test_cli.py': ARGUMENT,
    'tests/roadmap/undef-operands/test_args.py': ARGUMENT,
    'tests/roadmap/undef-operands/test_cli.py': ARGUMENT,
    'tests/roadmap/undef-values/test_rejected.py': ARGUMENT,
    'tests/roadmap/union-bases/test_cli.py': ARGUMENT,
    'tests/roadmap/vector-layouts/test_lane_reads.py': ARGUMENT,
    'tests/roadmap/volatile-effects/test_cli.py': SELF_TEST,
    'tests/roadmap/weak-ordering/test_weak.py': LAKE,
    'tests/roadmap/zig017/test_cli.py': ARGUMENT,
}


def files(*pathspecs: str) -> set[str]:
    """The files of the checkout under PATHSPECS: tracked, or new and not ignored."""
    listed = subprocess.run(['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', *pathspecs],
                            cwd=ROOT, check=True, capture_output=True, text=True).stdout.split('\0')
    return {path for path in listed if path and (ROOT / path).is_file()}


def discover() -> list[str]:
    """The test files of the checkout."""
    present = files('tests')
    stale = sorted((set(EXTRA) | set(OUTSIDE)) - present)
    if stale:
        raise SystemExit('unit-tests: EXTRA or OUTSIDE names no test file: ' + ', '.join(stale))
    nowhere = unrun()
    if nowhere:
        raise SystemExit('unit-tests: OUTSIDE names a test that no workflow, script or check script runs: '
                         + ', '.join(nowhere))
    return sorted(path for path in present
                  if path in EXTRA or any(fnmatch.fnmatch(Path(path).name, pattern) for pattern in PATTERNS))


def unrun() -> list[str]:
    """The `OUTSIDE` tests that no workflow, script or shell script of their directory names."""
    this = str(Path(__file__).resolve().relative_to(ROOT))
    texts = {path: (ROOT / path).read_text(encoding='utf-8', errors='replace')
             for path in files('.github/workflows', 'scripts', 'tests/**/*.sh') if path != this}

    def runs(test: str) -> bool:
        directory, name = test.rsplit('/', 1)
        discover_dir = re.compile(r'discover -s %s(?![\w/.-])' % re.escape(directory))
        return any(test in text or discover_dir.search(text)
                   or (path.startswith(directory + '/') and path.endswith('.sh') and name in text)
                   for path, text in texts.items())

    return sorted(test for test in OUTSIDE if not runs(test))


def never_runs(path: str) -> bool:
    """Run as a script, such a file passes without running one case (`unittest discover` did run them)."""
    text = (ROOT / path).read_text(encoding='utf-8', errors='replace')
    return 'TestCase' in text and '__main__' not in text


def start_order(paths, schedule):
    """Run long suites early. A stale or malformed hint can never add or skip a test."""
    try:
        times = json.loads(schedule.read_text())
    except (OSError, ValueError, RecursionError):
        times = {}
    def priority(i):
        value = times.get(paths[i]) if isinstance(times, dict) else None
        if type(value) in (float, int) and 0 <= value <= TIMEOUT_SECONDS:
            return -value
        return -math.inf
    return sorted(range(len(paths)), key=priority)


def save_times(paths, stats, schedule):
    """Concurrent worktrees publish whole snapshots. No test result is reused."""
    times = {path: stat['elapsed_s'] for path, stat in zip(paths, stats) if stat and not stat['status']}
    try:
        schedule.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=schedule.parent) as folder:
            tmp = Path(folder) / 'schedule.json'
            tmp.write_text(json.dumps(times))
            tmp.replace(schedule)
    except OSError as error:
        print(f'unit-tests: cannot save timings: {error}', file=sys.stderr)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--jobs', type=int)
    parser.add_argument('--timeout', type=lambda v: par.positive_int(v, '--timeout'), default=TIMEOUT_SECONDS,
                        metavar='SECONDS')
    parser.add_argument('--only', action='append', default=[], metavar='TEXT')
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    tests = [path for path in discover() if all(text in path for text in args.only)]
    # What this run passes each test it can execute.
    plan = {path: ['--self-test'] if OUTSIDE.get(path) == SELF_TEST else [] for path in tests
            if OUTSIDE.get(path) in (None, SELF_TEST)}
    if args.list:
        for path in tests:
            print('%s\t%s' % (path, ' '.join(['gate', *plan[path]]) if path in plan else 'outside: ' + OUTSIDE[path]))
        return 0
    if not plan:
        raise SystemExit('unit-tests: no test selected')
    start = time.monotonic()
    # scripts/par.py: each test in a process group of its own, all of them stopped on an interrupt.
    jobs = [par.Job(path.replace('/', '__'), [sys.executable, '-B', path, *argv], cwd=str(ROOT),
                    env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'),  # the tests' own Python children
                    timeout_s=args.timeout)
            for path, argv in plan.items()]
    with tempfile.TemporaryDirectory(prefix='air2lean-unit-tests.') as logs:
        sink = io.BytesIO()
        paths = list(plan)
        stats = []
        statuses = par.run(jobs, min(par.workers(args.jobs, count=len(jobs)), MAX_JOBS), out=sink, err=sink,
                           log_dir=Path(logs), order=start_order(paths, SCHEDULE), stats=stats, wall_only=True)
        if not args.only:
            save_times(paths, stats, SCHEDULE)
        for path, stat in sorted(zip(paths, stats), key=lambda pair: -(pair[1] or {}).get('elapsed_s', 0))[:3]:
            if stat:
                print(f"unit-tests: {stat['elapsed_s']:6.1f}s  {path}")
        failed = []
        for path, job, status in zip(plan, jobs, statuses):
            log = Path(logs, job.name + '.log')
            output = log.read_text(errors='replace') if log.exists() else ''
            if never_runs(path):
                status, output = 1, 'defines test cases but has no `__main__` entry that runs them'
            if status != 0:
                failed.append(path)
                print('== FAILED %s (exit %s); its last lines:' % (path, status))
                print('\n'.join(output.splitlines()[-TAIL_LINES:]))
    print('unit-tests: %d of %d test files passed in %.0f s (%d need a build: --list)' % (
        len(plan) - len(failed), len(plan), time.monotonic() - start, len(tests) - len(plan)))
    if failed:
        print('unit-tests: failed: ' + ' '.join(failed), file=sys.stderr)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
