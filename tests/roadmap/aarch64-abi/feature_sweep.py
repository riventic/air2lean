#!/usr/bin/env python3
"""Which aarch64 CPU features change the lowering of an atomic operation beyond what is checked.

  feature_sweep.py record --zig ZIG --target TRIPLE [--output FILE] [--jobs N] [--lean CMD]

`record` compiles `lowering.zig` (every atomic operation, width and ordering; docs/aarch64-abi.md
§Lowering of atomics) to assembly with the stock compiler ZIG at three probed CPUs that span the
features the lowering rules read (`BASES`), and at each such CPU with one feature of Zig's aarch64 feature list switched (`<base>+<f>` where the
base lacks it, `<base>-<f>` where it has it). A switched CPU whose `lower` rows equal its base's is
`same`; otherwise `Lowering.lean` checks its rows (with the switched CPU's own `lse2`), and it is
`checked` when they pass and `unchecked` when the check refuses them (an instruction it does not
know, a weaker ordering, ...). A CPU that does not compile is `no-compile`. One row each:

    feature <f> <base> <+|-> same|checked|unchecked|no-compile

The records describe individual switches, not evidence for a complete CPU profile.
Even "same" only compares instruction streams, not architecture guarantees such as lse2.
A switched feature is resolved by Zig with its dependencies (`+v8_4a` brings `lse2`, `+d128`
brings `lse128`). Run `record` under scripts/build-guard.py (`--jobs` as the guard's): it runs
Zig compilers in parallel and `Lowering.lean` through `--lean` (default `lake env lean`).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
spec = importlib.util.spec_from_file_location('aarch64_abi', ROOT / 'scripts/aarch64-abi.py')
abi = importlib.util.module_from_spec(spec)
spec.loader.exec_module(abi)
# Probed CPUs that span the features the lowering rules read: the two baselines (`generic`: LL/SC,
# no `lse`/`lse2`/`rcpc`; `apple_m1`: `lse`, `lse2`, `rcpc`, `fullfp16`) and the helper path
# (the target's probed outline-atomics CPU). Never reuse another OS's assembly.
BASES = {target: ('generic', 'apple_m1', *(cpu for cpu in cpus if '+outline_atomics' in cpu))
         for target, cpus in abi.CPUS.items()}
RECORD_DIR = HERE / 'features'
FEATURE_NAMES = '''const std = @import("std");
const builtin = @import("builtin");
fn names() []const u8 {
    @setEvalBranchQuota(1_000_000);
    var all: []const u8 = "";
    var on: []const u8 = "";
    for (std.Target.aarch64.all_features) |f| {
        all = all ++ f.name ++ " ";
        if (builtin.cpu.features.isEnabled(f.index)) on = on ++ f.name ++ " ";
    }
    return all ++ "|" ++ on;
}
const text = names();
export const feature_names: [text.len:0]u8 = (text ++ "")[0..text.len :0].*;
'''
RECORDS = sorted(RECORD_DIR.rglob('*.txt'))
ROW = re.compile(r'^feature ([A-Za-z0-9_]+) (\S+) ([+-]) (same|checked|unchecked|no-compile)$')


def workdir(tmp, cpu):
    """A directory of its own for `-mcpu=<cpu>` (`+`/`-` kept apart: `a+b` and `a-b` differ)."""
    work = tmp / cpu.replace('+', '.plus.').replace('-', '.minus.')
    work.mkdir(exist_ok=True)
    return work


def features(zig, target, cpu, tmp):
    """(every aarch64 feature name, the names enabled at `-mcpu=<cpu>`, dependencies resolved)."""
    work = workdir(tmp, cpu)
    src = work / 'names.zig'
    src.write_text(FEATURE_NAMES, encoding='utf-8')
    asm = work / 'names.s'
    done = subprocess.run([zig, 'build-obj', '-OReleaseSafe', '-target', target, f'-mcpu={cpu}',
                           f'-femit-asm={asm}', '-fno-emit-bin', str(src)], capture_output=True,
                          text=True, timeout=600, cwd=work)
    if done.returncode:
        raise ValueError(f'feature names at {cpu}: {done.stderr[:2000]}')
    found = re.search(r'\.asciz\s+"([^"]*)"', asm.read_text())
    every, on = found.group(1).split('|')
    return every.split(), set(on.split())


def lowering(zig, target, cpu, tmp):
    try:
        return abi.lowering_rows(zig, target, 'ReleaseSafe', workdir(tmp, cpu), cpu)
    except ValueError:
        return None


def check(lean, target, paths):
    """Run the existing multi-file checker once. Require an explicit verdict per input."""
    if not paths:
        return {}
    done = subprocess.run(lean + ['--run', str(HERE / 'Lowering.lean'), target, *map(str, paths)],
                          capture_output=True, text=True, cwd=ROOT, timeout=1200)
    verdicts = {}
    for path in paths:
        prefix = f'lowering: {path}: '
        passed = any(re.match(r'\d+ atomic operations at ', line[len(prefix):])
                     for line in done.stdout.splitlines() if line.startswith(prefix))
        refused = [line for line in done.stderr.splitlines() if line.startswith(prefix)]
        if passed == bool(refused) or any(': not a ' in line for line in refused):
            raise SystemExit(f'Lowering.lean: invalid verdict for {path}: {done.stderr[-2000:]}')
        verdicts[path] = passed
    if done.returncode != int(not all(verdicts.values())):
        raise SystemExit(f'Lowering.lean failed (exit {done.returncode}): {done.stderr[-2000:]}')
    return verdicts


def body(rows):
    """The rows without their CPU field, for comparison with the base's."""
    return sorted(' '.join(r.split()[2:]) for r in rows)


def record(zig, target, output, jobs, lean):
    bases = BASES[target]
    zig = str(Path(zig).resolve(strict=True))
    version = subprocess.run([zig, 'version'], capture_output=True, text=True, check=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix='air2lean-feature-sweep-') as tmp:
        tmp = Path(tmp)
        every, _ = features(zig, target, 'generic', tmp)
        cases = []
        for base in bases:
            _, on = features(zig, target, base, tmp)
            for f in every:
                sign = '-' if f in on else '+'
                cases.append((base, f, sign, f'{base}{sign}{f}'))
        # One compile per distinct `-mcpu` value (a switched CPU can spell a base, as
        # `generic` + `outline_atomics`), each in its own directory.
        cpus = sorted(set(bases) | {c[3] for c in cases})
        with ThreadPoolExecutor(jobs) as pool:
            lowered = dict(zip(cpus, pool.map(lambda cpu: lowering(zig, target, cpu, tmp), cpus)))
        for base in bases:
            if lowered[base] is None:
                raise SystemExit(f'the probed base {base} does not compile')
        changed, rows = [], {}
        for base, f, sign, cpu in cases:
            got = lowered[cpu]
            if got is None:
                rows[(base, f)] = (sign, 'no-compile')
            elif body(got) == body(lowered[base]):
                rows[(base, f)] = (sign, 'same')
            else:
                changed.append((base, f, sign, cpu, got))
        # One `Lowering.lean` file per switched CPU that changed: its own rows as the baseline, and
        # its own `lse2` as Zig resolves it (`+v8_4a` brings `lse2` along).
        with ThreadPoolExecutor(jobs) as pool:
            resolved = dict(zip([c[3] for c in changed],
                                pool.map(lambda c: features(zig, target, c[3], tmp)[1], changed)))
        checks = {}
        for base, f, sign, cpu, got in changed:
            path = workdir(tmp, cpu) / 'check.txt'
            lines = [f'meta os {target.split("-")[1]}', f'feature lse2 {int("lse2" in resolved[cpu])}']
            lines += [re.sub(r'^lower \S+ ', 'lower baseline ', r) for r in got]
            path.write_text('\n'.join(lines) + '\n')
            checks[path] = (base, f, sign)
        for path, passed in check(lean, target, checks).items():
            base, f, sign = checks[path]
            rows[(base, f)] = (sign, 'checked' if passed else 'unchecked')
    text = [f'meta zig {version}', f'meta target {target}', f'meta bases {" ".join(bases)}']
    text += [f'feature {f} {base} {sign} {kind}' for (base, f), (sign, kind) in sorted(rows.items(), key=lambda kv: (kv[0][1], kv[0][0]))]
    # Atomic publication lets interrupted batches resume at a target/version boundary.
    path = Path(output) if output else RECORD_DIR / target / f'{version}.txt'
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as stage:
        staged = Path(stage) / 'record'
        staged.write_text('\n'.join(text) + '\n', encoding='utf-8')
        staged.replace(path)
    return rows


def read_record(path):
    """Check the target, version and switch grid. Keep negative outcomes explicit."""
    path = Path(path)
    lines = path.read_text().splitlines()
    target = path.parent.name
    if target not in BASES:
        raise ValueError(f'{path}: unknown sweep target')
    bases = BASES[target]
    header = [f'meta zig {path.stem}', f'meta target {target}', f'meta bases {" ".join(bases)}']
    if not re.fullmatch(r'\d+\.\d+\.\d+', path.stem) or lines[:3] != header or len(lines) == 3:
        raise ValueError(f'{path}: wrong sweep header or empty record')
    kinds = {}
    for line in lines[3:]:
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f'{path}: malformed sweep row: {line}')
        feature, base, sign, kind = match.groups()
        by_base = kinds.setdefault(feature, {})
        if base in by_base:
            raise ValueError(f'{path}: duplicate sweep row for {feature} at {base}')
        by_base[base] = (sign, kind)
    for feature, by_base in kinds.items():
        if by_base.keys() != set(bases):
            raise ValueError(f'{path}: incomplete or unexpected bases for {feature}')
    return kinds


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    sub = parser.add_subparsers(dest='action', required=True)
    rec = sub.add_parser('record')
    rec.add_argument('--zig', required=True)
    rec.add_argument('--target', required=True, choices=sorted(BASES))
    rec.add_argument('--output', help='default: features/<target>/<version>.txt')
    rec.add_argument('--jobs', type=int, default=4)
    rec.add_argument('--lean', default='lake env lean', help='the Lean command (split on spaces)')
    args = parser.parse_args()
    if not os.environ.get('AIR2LEAN_GUARD_ADMISSION'):
        parser.error('run record under scripts/build-guard.py')
    rows = record(args.zig, args.target, args.output, args.jobs, args.lean.split())
    kinds = [k for _, k in rows.values()]
    print({k: kinds.count(k) for k in sorted(set(kinds))})


if __name__ == '__main__':
    main()
