#!/usr/bin/env python3
"""Which aarch64 CPU features change the lowering of an atomic operation beyond what is checked.

  feature_sweep.py record --zig ZIG --output FILE [--jobs N] [--lean CMD]
  feature_sweep.py classify FILE

`record` compiles `lowering.zig` (every atomic operation, width and ordering; docs/aarch64-abi.md
§Lowering of atomics) to assembly with the stock compiler ZIG at three probed CPUs that span the
features the lowering rules read (`BASES`), and at each such CPU with one feature of Zig's aarch64 feature list switched (`<base>+<f>` where the
base lacks it, `<base>-<f>` where it has it). A switched CPU whose `lower` rows equal its base's is
`same`; otherwise `Lowering.lean` checks its rows (the base's `lse2` as the CPU has it), and it is
`checked` when they pass and `unchecked` when the check refuses them (an instruction it does not
know, a weaker ordering, ...). A CPU that does not compile is `no-compile`. One row each:

    feature <f> <base> <+|-> same|checked|unchecked|no-compile

The data of the translator's `Target.unmodelledFeatures` (Air2Lean/Air/Dialect.lean) is
`classify`: every feature with an `unchecked` row at some base, for some recorded version.
`test_cpu_features.py` compares the two and runs the translator on a profile with each feature.
Pairs of features that no probed CPU has are not swept here (a CPU with two new features is a
row of the feature-set table, docs/architecture-audit/unprobed-cpu-feature-sets.md).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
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
TARGET = 'aarch64-linux-gnu'
# Probed CPUs that span the features the lowering rules read: the two baselines (`generic`: LL/SC,
# no `lse`/`lse2`/`rcpc`; `apple_m1`: `lse`, `lse2`, `rcpc`, `fullfp16`) and the helper path
# (`generic+outline_atomics`), as `-mcpu` values for the one aarch64 target that compiles them.
BASES = ('generic', 'apple_m1', 'generic+outline_atomics')
assert all(b in abi.CPUS['aarch64-linux-gnu'] + ('generic', 'apple_m1') for b in BASES)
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
ROW = re.compile(r'^feature (\S+) (\S+) ([+-]) (same|checked|unchecked|no-compile)$')


def features(zig, cpu, tmp):
    """(every aarch64 feature name, the names enabled at `-mcpu=<cpu>`)."""
    src = tmp / f'names-{cpu}.zig'
    src.write_text(FEATURE_NAMES, encoding='utf-8')
    asm = tmp / f'names-{cpu}.s'
    done = subprocess.run([zig, 'build-obj', '-OReleaseSafe', '-target', TARGET, f'-mcpu={cpu}',
                           f'-femit-asm={asm}', '-fno-emit-bin', str(src)], capture_output=True,
                          text=True, timeout=600)
    if done.returncode:
        raise ValueError(f'feature names at {cpu}: {done.stderr[:2000]}')
    found = re.search(r'\.asciz\s+"([^"]*)"', asm.read_text())
    every, on = found.group(1).split('|')
    return every.split(), set(on.split())


def lowering(zig, cpu, tmp):
    work = tmp / re.sub(r'[^\w]', '_', cpu)
    work.mkdir(exist_ok=True)
    try:
        return abi.lowering_rows(zig, TARGET, 'ReleaseSafe', work, cpu)
    except ValueError:
        return None


def body(rows):
    """The rows without their CPU field, for comparison with the base's."""
    return sorted(' '.join(r.split()[2:]) for r in rows)


def record(zig, output, jobs, lean):
    zig = str(Path(zig).resolve(strict=True))
    version = subprocess.run([zig, 'version'], capture_output=True, text=True, check=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix='air2lean-feature-sweep-') as tmp:
        tmp = Path(tmp)
        every, _ = features(zig, 'generic', tmp)
        cases = []
        for base in BASES:
            _, on = features(zig, base, tmp)
            for f in every:
                cases.append((base, f, '-' if f in on else '+', on))
        with ThreadPoolExecutor(jobs) as pool:
            bases = dict(zip(BASES, pool.map(lambda b: lowering(zig, b, tmp), BASES)))
            switched = list(pool.map(lambda c: lowering(zig, f'{c[0]}{c[2]}{c[1]}', tmp), cases))
        changed, rows = [], {}
        for (base, f, sign, on), got in zip(cases, switched):
            if got is None:
                rows[(base, f)] = (sign, 'no-compile')
            elif body(got) == body(bases[base]):
                rows[(base, f)] = (sign, 'same')
            else:
                lse2 = ('lse2' in on) != (f == 'lse2')
                changed.append((base, f, sign, lse2, got))
        # One `Lowering.lean` file per switched CPU that changed: its own rows as the baseline.
        for base, f, sign, lse2, got in changed:
            cpu = f'{base}{sign}{f}'
            path = tmp / f'check-{re.sub(r"[^\w]", "_", cpu)}.txt'
            lines = ['meta os linux', f'feature lse2 {int(lse2)}']
            lines += [re.sub(r'^lower \S+ ', 'lower baseline ', r) for r in got]
            path.write_text('\n'.join(lines) + '\n')
            done = subprocess.run(lean + ['--run', str(HERE / 'Lowering.lean'), TARGET, str(path)],
                                  capture_output=True, text=True, cwd=ROOT, timeout=1200)
            rows[(base, f)] = (sign, 'checked' if done.returncode == 0 else 'unchecked')
    text = [f'meta zig {version}', f'meta target {TARGET}', f'meta bases {" ".join(BASES)}']
    text += [f'feature {f} {base} {sign} {kind}' for (base, f), (sign, kind) in sorted(rows.items(), key=lambda kv: (kv[0][1], kv[0][0]))]
    Path(output).write_text('\n'.join(text) + '\n', encoding='utf-8')
    return rows


def classify(paths):
    """The features with an `unchecked` row in any of the files."""
    out = set()
    for path in paths:
        for line in Path(path).read_text().splitlines():
            m = ROW.match(line)
            if m and m.group(4) == 'unchecked':
                out.add(m.group(1))
    return sorted(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    sub = parser.add_subparsers(dest='action', required=True)
    rec = sub.add_parser('record')
    rec.add_argument('--zig', required=True)
    rec.add_argument('--output', required=True)
    rec.add_argument('--jobs', type=int, default=4)
    rec.add_argument('--lean', default='lake env lean', help='the Lean command (split on spaces)')
    cls = sub.add_parser('classify')
    cls.add_argument('files', nargs='+')
    args = parser.parse_args()
    if args.action == 'record':
        rows = record(args.zig, args.output, args.jobs, args.lean.split())
        kinds = [k for _, k in rows.values()]
        print({k: kinds.count(k) for k in sorted(set(kinds))})
    else:
        print(' '.join(classify(args.files)))


if __name__ == '__main__':
    main()
