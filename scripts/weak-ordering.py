#!/usr/bin/env python3
"""T04 weak ordering and C10 SC order: run litmus tests natively and check the outcomes against
the model.

  weak-ordering.py observe [--suite SUITE] --zig ZIG --target TRIPLE --output FILE
  weak-ordering.py check [--suite SUITE] FILE...

SUITE is `weak` (T04, the default: tests/roadmap/weak-ordering/litmus.zig, checked by
Litmus.lean; docs/weak-ordering.md) or `sc-order` (C10: tests/roadmap/sc-order/sc.zig, checked by
Sc.lean, which also requires every outcome of an all-`seq_cst` test to be sequentially
consistent; docs/research/C10.md).

`observe` builds the suite's program with the stock compiler ZIG for TRIPLE (ReleaseSafe, LLVM,
baseline CPU) and runs it; it runs only on a host of the triple's own OS and architecture, so a
host exclusion is never an observation. An x86_64-linux run under Rosetta (a `linux/amd64`
container on Apple silicon, docs/rosetta.md) is such a host: source scripts/rosetta.sh first, and
the build gets `$AIR2LEAN_ROSETTA_LINK_FLAGS`. FILE gets a `meta` line (with the host) and one
`litmus` line per test.

`check` runs the suite's Lean file on the files (`lake env lean --run`): every observed outcome
must be an outcome of the model's atomics. Exit 0: every outcome allowed; 1: an outcome the model
does not allow (a soundness finding), or an error; 3: excluded (wrong host).
"""
import argparse
import importlib.util
import os
import platform
import re
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
# suite -> (the native litmus program, the model's check of observation files)
SUITES = {'weak': (ROOT / 'tests/roadmap/weak-ordering/litmus.zig',
                   'tests/roadmap/weak-ordering/Litmus.lean'),
          'sc-order': (ROOT / 'tests/roadmap/sc-order/sc.zig', 'tests/roadmap/sc-order/Sc.lean')}
EXCLUDED = 3


def profiles():
    spec = importlib.util.spec_from_file_location('aarch64_abi', ROOT / 'scripts/aarch64-abi.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.PROFILES


# triple -> (platform.system(), the platform.machine() values of a native host, -mcpu): the
# aarch64 profiles of scripts/aarch64-abi.py and the further Linux triples of the sc-order runs.
HOSTS = {**profiles(),
         'aarch64-linux-musl': ('Linux', ('aarch64', 'arm64'), 'baseline'),
         'x86_64-linux-gnu': ('Linux', ('x86_64',), 'baseline'),
         'x86_64-linux-musl': ('Linux', ('x86_64',), 'baseline')}


def host_label():
    """The host of an observation: the CPU on macOS; OS/machine on Linux, with the CPU's name on
    native x86_64 (aarch64's /proc/cpuinfo has none), marked when the x86_64 code runs under
    Rosetta (not x86 silicon, docs/research/C10.md) or in a container."""
    if platform.system() == 'Darwin':
        return subprocess.run(['sysctl', '-n', 'machdep.cpu.brand_string'], stdout=subprocess.PIPE,
                              text=True, check=True, timeout=60).stdout.strip()
    try:
        cpuinfo = Path('/proc/cpuinfo').read_text(encoding='utf-8', errors='replace')
    except OSError:
        cpuinfo = ''
    label = f'{platform.system().lower()}/{platform.machine()}'
    if 'VirtualApple' in cpuinfo:
        label += '-rosetta'
    if Path('/.dockerenv').exists():
        label = 'docker-' + label
    cpu = re.search(r'^model name\s*:\s*(.+)$', cpuinfo, re.MULTILINE)
    if cpu and 'VirtualApple' not in cpuinfo:
        label += f' ({cpu[1].strip()})'
    return label


def observe(suite, zig, target, output):
    system, machines, cpu = HOSTS[target]
    if platform.system() != system or platform.machine() not in machines:
        print(f'excluded: {target} runs only natively on {system}/{"|".join(machines)}, '
              f'not {platform.system()}/{platform.machine()}', file=sys.stderr)
        return EXCLUDED
    program = SUITES[suite][0]
    zig = str(Path(zig).resolve(strict=True))
    version = subprocess.run([zig, 'version'], stdout=subprocess.PIPE, check=True,
                             timeout=60).stdout.decode().strip()
    link = shlex.split(os.environ.get('AIR2LEAN_ROSETTA_LINK_FLAGS', ''))
    with tempfile.TemporaryDirectory(prefix='air2lean-weak-') as tmp:
        binary = Path(tmp) / 'litmus'
        subprocess.run([zig, 'build-exe', '-fllvm', '-OReleaseSafe', '-target', target,
                        f'-mcpu={cpu}', f'-femit-bin={binary}', *link, str(program)],
                       check=True, timeout=600)
        done = subprocess.run([str(binary)], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              check=True, timeout=600)
    lines = [line for line in done.stderr.decode().splitlines() if line.startswith('litmus ')]
    output.write_text(f'meta zig {version} target {target} mode ReleaseSafe backend llvm '
                      f'host {host_label()}\n' + ''.join(line + '\n' for line in lines),
                      encoding='utf-8')
    print(f'observed {len(lines)} {suite} litmus tests on {target} with Zig {version}: {output}')
    return 0


def check(suite, files):
    return subprocess.run(['lake', 'env', 'lean', '--run', SUITES[suite][1], *map(str, files)],
                          cwd=ROOT).returncode


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    sub = parser.add_subparsers(dest='action', required=True)
    obs = sub.add_parser('observe')
    obs.add_argument('--suite', choices=tuple(SUITES), default='weak')
    obs.add_argument('--zig', required=True)
    obs.add_argument('--target', required=True, choices=tuple(HOSTS))
    obs.add_argument('--output', type=Path, required=True)
    chk = sub.add_parser('check')
    chk.add_argument('--suite', choices=tuple(SUITES), default='weak')
    chk.add_argument('files', type=Path, nargs='+')
    args = parser.parse_args(argv)
    if args.action == 'observe':
        return observe(args.suite, args.zig, args.target, args.output)
    return 1 if check(args.suite, args.files) else 0


if __name__ == '__main__':
    sys.exit(main())
