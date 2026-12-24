#!/usr/bin/env python3
"""Q02: compiler_rt's software float routines, natively and in the model.

  rt_floats.py native ZIG [--write]   build rt_floats.zig with the stock ZIG for x86_64-linux
                                      -mcpu=baseline (Debug, ReleaseSafe) and run it; the output
                                      must be expected/<version>.txt (--write: rewrite it; both
                                      modes must agree). Off x86_64-linux it runs in a linux/amd64
                                      container; for Rosetta, source scripts/rosetta.sh with
                                      AIR2LEAN_ROSETTA=1 first (docs/rosetta.md)
  rt_floats.py lean [--write]         RtFloats.lean must be rendered from expected/ (--write:
                                      render it)

A line of cases.txt is `<op> <format> <operand bits>...`; expected/<version>.txt appends the native
result (`nan` for a NaN, whose bits Zig leaves open). A baseline x86_64 build has no FMA
instruction and calls compiler_rt whatever CPU runs it, so the rows need no special host. The rows
are chosen where compiler_rt differs from correct rounding or between Zig versions, with some
ordinary ones. RtFloats.lean states, by `decide +kernel`, that the function the emitter selects for
the version in `compiler-rt` mode (MODEL below; docs/floats.md) gives each native result.
"""
import argparse
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CASES = HERE / 'cases.txt'
LEAN = HERE / 'RtFloats.lean'
SOURCE = HERE / 'rt_floats.zig'
# The x86_64-linux translation of examples/floatops in `compiler-rt` mode, per version.
GEN = HERE.parents[2] / 'Proofs/Floatops/Gen'
MODES = ('Debug', 'ReleaseSafe')
WIDTH = {'f16': 16, 'f32': 32, 'f64': 64, 'f80': 80, 'f128': 128}
VERSIONS = ('0.14.1', '0.15.2', '0.16.0', '0.17.1')
# op -> the model function of each version, in the order of VERSIONS (`Air2Lean/Emit.lean`:
# `FCtx.divRtSuffix`, `fmaRtSuffix`, `zigBefore016`; `check_model`). A `Chk` function returns a
# `Result`.
MODEL = {
    'mul': ('mulRt',) * 4,
    'div': ('divRt', 'divRt', 'divRt016', 'divRt016'),
    'rem': ('remRtChk',) * 4,
    'fma': ('fmaRtChk', 'fmaRtChk', 'fmaRtChk', 'fmaRt017Chk'),
    'sqrt': ('sqrtF128ViaF64', 'sqrtF128ViaF64', 'sqrt', 'sqrt'),
    'floor': ('floorRtLegacyChk', 'floorRtLegacyChk', 'floorChk', 'floorChk'),
    'ceil': ('ceilRtLegacyChk', 'ceilRtLegacyChk', 'ceilChk', 'ceilChk'),
    'narrow': ('convRtChk .f16',) * 4,
}


def check_model():
    """MODEL names the emitter's own choice: each version's translation of floatops calls its functions
    and none that MODEL gives another version only (the plain functions also serve other formats)."""
    for i, version in enumerate(VERSIONS):
        text = (GEN / f'V{version.replace(".", "_")}' / f'H_{b"linux".hex()}' / 'Gen.lean').read_text(encoding='utf-8')
        called = set(re.findall(r'Zig\.Float\.(\w+)', text))
        for op, models in MODEL.items():
            others = set(models) - {models[i], 'sqrt', 'floorChk', 'ceilChk'}
            if op != 'narrow' and (models[i] not in called or others & called):  # floatops has no cast
                raise SystemExit(f'error: {version} {op}: the emitter does not select {models[i]} alone')


def native(zig):
    """The output of rt_floats.zig built by ZIG, which both MODES must give."""
    host = platform.system() == 'Linux' and platform.machine() == 'x86_64'
    flags = os.environ.get('AIR2LEAN_ROSETTA_LINK_FLAGS', '').split()  # scripts/rosetta.sh
    with tempfile.TemporaryDirectory(prefix='air2lean-rt-floats-') as tmp:
        outputs = {}
        for mode in MODES:
            exe = Path(tmp) / f'rt-{mode}'
            subprocess.run([zig, 'build-exe', f'-O{mode}', '-target', 'x86_64-linux', '-mcpu=baseline',
                            *flags, f'-femit-bin={exe}', str(SOURCE)], check=True, cwd=tmp)
            run = [str(exe)] if host else ['docker', 'run', '--rm', '--platform', 'linux/amd64',
                                           '-v', f'{tmp}:{tmp}', 'alpine:3', str(exe)]
            outputs[mode] = subprocess.run(run, check=True, capture_output=True, text=True).stderr
    if len(set(outputs.values())) != 1:
        raise SystemExit(f'error: {" and ".join(MODES)} differ')
    return outputs[MODES[0]]


def rows(version):
    """The [op, format, operands..., result] rows of VERSION, one per line of cases.txt."""
    out = (HERE / 'expected' / f'{version}.txt').read_text(encoding='utf-8').splitlines()
    cases = CASES.read_text(encoding='utf-8').splitlines()
    if [line.rsplit(' ', 1)[0] for line in out] != cases:
        raise SystemExit(f'error: expected/{version}.txt does not have the rows of cases.txt')
    return [line.split() for line in out]


def statement(model, fmt, operands, result):
    w = WIDTH[fmt]
    args = ' '.join(f'(⟨BitVec.ofNat {w} 0x{x}⟩ : Float .{fmt})' for x in operands)
    want = 'none' if result == 'nan' else f'(some 0x{result})'
    call = f'(Zig.Float.{model} {args})' if 'Chk' in model else f'(pure (Zig.Float.{model} {args}))'
    return f'agrees {call} {want} = true'


def render():
    check_model()
    out = ['import ZigLean.Float.CompilerRt', '',
           '/-! Generated by `tests/roadmap/compiler-rt-floats/rt_floats.py lean --write` from expected/:',
           "compiler_rt's native results on x86_64-linux at the baseline CPU, and the model function of",
           'each Zig version on the same operands, kernel-checked on every row. -/', '',
           'namespace RtFloats', '', 'open Zig', '',
           '/-- The call returns the native result `want`: its bits, or `none` for any NaN. -/',
           'def agrees {fmt : FloatFmt} (r : Result (Float fmt)) (want : Option Nat) : Bool :=',
           '  match r.run, want with', '  | some (.ok x), some bits => x.bits.toNat == bits',
           '  | some (.ok x), none => x.isNaN', '  | _, _ => false', '']
    table = [rows(version) for version in VERSIONS]
    for i, versions in enumerate(zip(*table)):
        op, fmt, *operands, _ = versions[0]
        stated = {}
        for version, model, row in zip(VERSIONS, MODEL[op], versions):
            stated.setdefault((model, row[-1]), []).append(version)
        for (model, result), at in stated.items():
            name = f'{op}_{fmt}_{i}_' + at[0].replace('.', '_')
            out.append(f'/-- Zig {", ".join(at)}. -/')
            out.append(f'theorem {name} :\n    {statement(model, fmt, operands, result)} := by decide +kernel')
    out += ['', 'end RtFloats', '']
    return '\n'.join(out)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    sub = parser.add_subparsers(dest='command', required=True)
    nat = sub.add_parser('native')
    nat.add_argument('zig')
    nat.add_argument('--write', action='store_true')
    lean = sub.add_parser('lean')
    lean.add_argument('--write', action='store_true')
    args = parser.parse_args(argv)
    if args.command == 'native':
        zig = os.path.abspath(args.zig)
        version = subprocess.run([zig, 'version'], check=True, capture_output=True, text=True).stdout.strip()
        if version not in VERSIONS:
            parser.error(f'Zig {version} is not one of {", ".join(VERSIONS)}')
        path, text = HERE / 'expected' / f'{version}.txt', native(zig)
    else:
        path, text = LEAN, render()
    if args.write:
        path.write_text(text, encoding='utf-8')
        print(f'wrote {path.relative_to(HERE)}')
        return 0
    if path.read_text(encoding='utf-8') != text:
        print(f'error: {path.relative_to(HERE)} is not what `rt_floats.py {args.command}` gives', file=sys.stderr)
        return 1
    print(f'rt_floats: {path.relative_to(HERE)} is current')
    return 0


if __name__ == '__main__':
    sys.exit(main())
