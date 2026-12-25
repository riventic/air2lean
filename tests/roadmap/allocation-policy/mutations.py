#!/usr/bin/env python3
"""Run semantic mutants sequentially in temporary copies; coordinator must guard compilers."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
from mutation_kill_log import killed as log_kill  # noqa: E402
HARNESS = ROOT / 'tests/diff'
ALLOCATOR = 'lists/test_allocator.zig'
MUTANTS = {
    'ignore-failure-trace': (' or std.mem.indexOfScalar(usize, self.failures, k) != null', ''),
    'ignore-request-cap': (' or len > self.request_cap', ''),
    'omit-live-removal': ('                _ = self.live.swapRemove(i);', '                _ = i;'),
    'ignore-failure-oracle': ('self.oracleDenies(k, len) or ', ''),
    'ignore-budget': (' or self.overBudget(len)', ''),
    'budget-ignores-live-bytes': ('return self.liveBytes() +| len > budget;', 'return len > budget;'),
    'oracle-ignores-bytes-upper-bound': (' and bytes <= r.bytes_max;', ';'),
}

def mutated(source, name):
    before, after = MUTANTS[name]
    if source.count(before) != 1:
        raise ValueError(f'{name}: mutation anchor must occur exactly once')
    return source.replace(before, after)


def main():
    source = (HARNESS / ALLOCATOR).read_text()
    zig = os.environ.get('AIR2LEAN_ZIG', 'zig')
    # A compiler/build failure is not mutation detection. Only the fixture's explicit
    # outcome/ownership assertion errors qualify. Time/resource kills also fail the test.
    for name in MUTANTS:
        with tempfile.TemporaryDirectory(prefix='allocation-policy-mutant-') as temp:
            work = Path(temp)
            for file in ('common.zig', 'compat.zig'):
                shutil.copyfile(HARNESS / file, work / file)
            (work / 'lists').mkdir()
            (work / ALLOCATOR).write_text(mutated(source, name))
            binary = work / 'fixture'
            subprocess.run([zig, 'build-exe', '-OReleaseSafe', '-mcpu=baseline',
                f'-femit-bin={binary}', '--dep', 'common',
                '-Mroot=tests/roadmap/allocation-policy/fixture.zig',
                f'-Mcommon={work / "common.zig"}'], cwd=ROOT, check=True)
            result = subprocess.run([str(binary)], capture_output=True, text=True)
            if result.returncode != 1 or 'error: PolicyOrCleanupMismatch' not in result.stderr:
                raise RuntimeError(f'{name}: expected an explicit semantic assertion failure, got {result.returncode}')
            print(f'{name}: detected by fixture outcome/ownership assertion')
            log_kill('tests/roadmap/allocation-policy/mutations.py', name, 'tests/roadmap/allocation-policy/mutations.py')

if __name__ == '__main__':
    main()
