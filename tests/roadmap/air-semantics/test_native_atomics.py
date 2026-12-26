#!/usr/bin/env python3
"""The literals of the atomic checks of SemArms.lean are what native code gives (V01).

    python3 -B tests/roadmap/air-semantics/test_native_atomics.py ZIG...

Needs `lake build Air2Lean.Sem`. Builds atomics.zig with each given stock Zig for the host, in Debug
and ReleaseFast with the LLVM backend, and runs it: one line `<check> <value>`. `SemArms.lean --native`
prints the same line for each check that a native run on one thread shows (a value, on the
little-endian LLVM profile, at the choice `0`). The two lists must be equal.
"""
import argparse
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def rows(text):
    pairs = [line.split(' ', 1) for line in text.splitlines() if line.startswith('atomic.')]
    found = dict(pairs)
    assert len(found) == len(pairs), 'a check is listed twice'
    return found


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('zig', nargs='+')
    args = parser.parse_args()
    model = subprocess.run(['lake', 'env', 'lean', '--run', str(HERE / 'SemArms.lean'), '--native'],
                           cwd=ROOT, capture_output=True, text=True)
    assert model.returncode == 0, model.stdout + model.stderr
    want = rows(model.stdout)
    assert want, 'SemArms.lean lists no check'
    # The bundled libSystem stubs of an older Zig: the SDK of a newer macOS does not link with it.
    target = ['-target', 'aarch64-macos.15.0'] if (sys.platform, platform.machine()) == ('darwin', 'arm64') else []
    for zig in args.zig:
        version = subprocess.run([zig, 'version'], check=True, capture_output=True, text=True).stdout.strip()
        for mode in ('Debug', 'ReleaseFast'):
            with tempfile.TemporaryDirectory() as tmp:
                env = {**os.environ, 'ZIG_LOCAL_CACHE_DIR': tmp}
                subprocess.run([zig, 'build-exe', str(HERE / 'atomics.zig'), '-O', mode, '-fllvm', *target,
                                f'-femit-bin={tmp}/atomics'], check=True, cwd=tmp, env=env)
                native = subprocess.run([f'{tmp}/atomics'], capture_output=True, text=True)
            assert native.returncode == 0, native.stderr
            got = rows(native.stderr)
            differ = {k: (want.get(k), got.get(k)) for k in want.keys() | got.keys() if want.get(k) != got.get(k)}
            assert not differ, f'Zig {version} {mode}: check -> (model, native): {differ}'
            print(f'Zig {version} {mode} {platform.machine()}-{sys.platform}: {len(got)} values agree')


if __name__ == '__main__':
    main()
