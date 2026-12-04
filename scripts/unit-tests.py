#!/usr/bin/env python3
"""Every Python unit test that needs no Lean build and no compiler, run locally (scripts/preflight.sh).

    python3 -B scripts/unit-tests.py [--jobs N] [--only TEXT]...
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
full `scripts/preflight.sh`). Those in `SELF_TEST` have an offline mode, `--self-test`, which is
what runs here. An entry that names no test file is an error, so the table cannot go stale.

`--list` prints each test with where it stands (`gate`, `gate --self-test` or `outside: NEED`).
`--only TEXT` keeps the tests whose path contains TEXT. Tests run in parallel (--jobs, else
scripts/par.py's worker count, at most MAX_JOBS: the suites are short and the machines are shared).
Exit status: 0 when every test passed, else 1 after each failure's last lines.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import fnmatch
from pathlib import Path
import subprocess
import sys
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
TIMEOUT_SECONDS = 900
TAIL_LINES = 40

ARGUMENT = 'takes a built translator, a compiler or a report as argument'
LAKE = 'starts lake'
BUILT = 'uses build outputs or a compiler when it finds them'
OUTSIDE = {
    'tests/roadmap/aarch64-abi/test_cpu.py': LAKE,
    'tests/roadmap/aarch64-abi/test_float_atomics.py': ARGUMENT,
    'tests/roadmap/aarch64-abi/test_futex.py': LAKE,
    'tests/roadmap/aarch64-abi/test_mul_add.py': ARGUMENT,
    'tests/roadmap/air-semantics/test_cli.py': ARGUMENT,
    'tests/roadmap/air-semantics/test_lean.py': ARGUMENT,
    'tests/roadmap/alloc-arena/test_cli.py': ARGUMENT,
    'tests/roadmap/alloc-translated/test_cli.py': ARGUMENT,
    'tests/roadmap/architecture-audit/claims/test_cache.py': LAKE,
    'tests/roadmap/asm-effects/test_cli.py': ARGUMENT,
    'tests/roadmap/asm-effects/test_env_cli.py': ARGUMENT,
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
    'tests/roadmap/diagnostics/test_cli.py': ARGUMENT,
    'tests/roadmap/emitter-placeholders/test_cli.py': ARGUMENT,
    'tests/roadmap/error-tracing/test_cli.py': ARGUMENT,
    'tests/roadmap/export-names/test_order_cli.py': ARGUMENT,
    'tests/roadmap/extern-abi/test_cli.py': ARGUMENT,
    'tests/roadmap/extern-calls/test_cli.py': ARGUMENT,
    'tests/roadmap/fixtures-lake/test_fixtures.py': LAKE,
    'tests/roadmap/fixtures-lake/test_needs_race.py': LAKE,
    'tests/roadmap/global-init/test_cli.py': ARGUMENT,
    'tests/roadmap/input-validation/test_cli.py': ARGUMENT,
    'tests/roadmap/interfaces/test_cli.py': ARGUMENT,
    'tests/roadmap/lang-long-tail/test_cli.py': ARGUMENT,
    'tests/roadmap/models/test_cli.py': ARGUMENT,
    'tests/roadmap/modular-output/test_cli.py': ARGUMENT,
    'tests/roadmap/mul-add-lowering/test_cli.py': ARGUMENT,
    'tests/roadmap/noreturn-variants/test_cli.py': ARGUMENT,
    'tests/roadmap/op-effects/test_op_table.py': ARGUMENT,
    'tests/roadmap/outcome-accounting/test_native.py': ARGUMENT,
    'tests/roadmap/outcome-accounting/test_parent_oom.py': ARGUMENT,
    'tests/roadmap/outcome-accounting/test_report.py': LAKE,
    'tests/roadmap/packed-fields/test_cli.py': ARGUMENT,
    'tests/roadmap/padded-atomics/test_cli.py': ARGUMENT,
    'tests/roadmap/pointer-width/test_cli.py': ARGUMENT,
    'tests/roadmap/profiles/test_cli.py': ARGUMENT,
    'tests/roadmap/proof-api/test_cli.py': ARGUMENT,
    'tests/roadmap/proof-api/test_lemmas.py': ARGUMENT,
    'tests/roadmap/stable-generation/test_cli.py': ARGUMENT,
    'tests/roadmap/theorem-universe/test_universe.py': LAKE,
    'tests/roadmap/thread-locals/test_cli.py': ARGUMENT,
    'tests/roadmap/try-pointers/test_compiler_qualification.py': BUILT,
    'tests/roadmap/undef-operands/test_cli.py': ARGUMENT,
    'tests/roadmap/union-bases/test_cli.py': ARGUMENT,
    'tests/roadmap/vector-layouts/test_lane_reads.py': ARGUMENT,
    'tests/roadmap/volatile-effects/test_cli.py': ARGUMENT,
    'tests/roadmap/weak-ordering/test_weak.py': LAKE,
    'tests/roadmap/zig017/test_cli.py': ARGUMENT,
}
SELF_TEST = frozenset({
    'tests/roadmap/aarch64-abi/test_float_atomics.py',
    'tests/roadmap/aarch64-abi/test_mul_add.py',
    'tests/roadmap/diagnostics/test_cli.py',
    'tests/roadmap/mul-add-lowering/test_cli.py',
    'tests/roadmap/op-effects/test_op_table.py',
    'tests/roadmap/padded-atomics/test_cli.py',
    'tests/roadmap/volatile-effects/test_cli.py',
})


def discover() -> list[str]:
    """The test files of the checkout: tracked, or new and not ignored."""
    listed = subprocess.run(['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', 'tests'],
                            cwd=ROOT, check=True, capture_output=True, text=True).stdout.split('\0')
    present = {path for path in listed if path and (ROOT / path).is_file()}
    stale = sorted((set(EXTRA) | set(OUTSIDE) | SELF_TEST) - present) + sorted(SELF_TEST - set(OUTSIDE))
    if stale:
        raise SystemExit('unit-tests: EXTRA, OUTSIDE or SELF_TEST names no test file (or SELF_TEST one not in '
                         'OUTSIDE): ' + ', '.join(stale))
    return sorted(path for path in present
                  if path in EXTRA or any(fnmatch.fnmatch(Path(path).name, pattern) for pattern in PATTERNS))


def arguments(path: str) -> list[str] | None:
    """What this run passes the test, or None when it cannot run it."""
    if path in SELF_TEST:
        return ['--self-test']
    return None if path in OUTSIDE else []


def run_test(path: str) -> tuple[str, bool, float, str]:
    start = time.monotonic()
    try:
        done = subprocess.run([sys.executable, '-B', path, *arguments(path)], cwd=ROOT, text=True, errors='replace',
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=TIMEOUT_SECONDS)
        ok, output = done.returncode == 0, done.stdout
    except subprocess.TimeoutExpired as expired:
        ok, output = False, '%s\ntimed out after %d s' % (expired.stdout or '', TIMEOUT_SECONDS)
    return path, ok, time.monotonic() - start, output


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--jobs', type=int)
    parser.add_argument('--only', action='append', default=[], metavar='TEXT')
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    tests = [path for path in discover() if all(text in path for text in args.only)]
    if args.list:
        for path in tests:
            print('%s\t%s' % (path, 'outside: ' + OUTSIDE[path] if arguments(path) is None
                              else ' '.join(['gate', *arguments(path)])))
        return 0
    selected = [path for path in tests if arguments(path) is not None]
    if not selected:
        raise SystemExit('unit-tests: no test selected')
    start = time.monotonic()
    with ThreadPoolExecutor(min(par.workers(args.jobs, count=len(selected)), MAX_JOBS)) as pool:
        results = list(pool.map(run_test, selected))
    failed = [result for result in results if not result[1]]
    for path, _, seconds, output in failed:
        print('== FAILED %s (%.0f s); its last lines:' % (path, seconds))
        print('\n'.join(output.splitlines()[-TAIL_LINES:]))
    print('unit-tests: %d of %d test files passed in %.0f s (%d need a build: --list)' % (
        len(selected) - len(failed), len(selected), time.monotonic() - start, len(tests) - len(selected)))
    if failed:
        print('unit-tests: failed: ' + ' '.join(result[0] for result in failed), file=sys.stderr)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
