#!/usr/bin/env python3
"""Designated mutants of the compiler_rt float ports in ZigLean/Float (Q02, docs/mutation-map.md).

    mutations.py [--jobs N] [--only NAME]...   run under scripts/build-guard.py, after
                                               `lake build ZigLean.Float.CompilerRt`; at most N
                                               mutants at a time (default: as many as the memory
                                               budget holds, MUTANT_MIB each)
    mutations.py --self-test                   check every anchor

Each mutant changes one step of a port, mostly back to the correctly rounded operation or to
another Zig version's source. The changed module is built alone in front of the built library
(scripts/lean_mutant.py `shadow`), then RtFloats.lean, the kernel check of the model against the
native rows, must fail: every error lies in RtFloats.lean and at least one in a row of the
operation the mutant changes.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
import par  # noqa: E402
from lean_mutant import build_gen, edit, error_decls, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = 'tests/roadmap/compiler-rt-floats/mutations.py'
CHECK = 'tests/roadmap/compiler-rt-floats/check.sh'
ROWS = HERE / 'RtFloats.lean'
# RtFloats.lean peaks at 5388 MiB on x86_64-linux.
MUTANT_MIB = 5632
RT, TARGET_OPS = Path('ZigLean/Float/CompilerRt.lean'), Path('ZigLean/Float/TargetOps.lean')
# name -> (module, old, new, prefix of the names of the rows it breaks)
MUTANTS = {
    # `fmaf` before 0.17.1 rounds once, as a CPU with FMA does.
    'rt-fmaf-rounds-once': (RT, '  if !fixed017 then Float.conv .f32 xyz else\n',
                            '  if !fixed017 then Float.fma x y z else\n', 'fma_f32_'),
    # 0.17.1's midpoint correction of `fmaf` is dropped.
    'rt-fmaf-017-as-legacy': (RT, '  if !fixed017 then Float.conv .f32 xyz else\n',
                              '  if fixed017 || !fixed017 then Float.conv .f32 xyz else\n', 'fma_f32_'),
    # 0.17.1's early return of a far larger addend is dropped: NaN again.
    'rt-fma-017-far-addend': (RT, '    if fixed017 && spread0 < -(fmt.prec : Int) then z else\n', '', 'fma_f'),
    # The early return keeps `z` only where it is the rounded sum, not what 0.17.1 does.
    'rt-fma-017-addend-bound': (RT, 'spread0 < -(fmt.prec : Int) then z', 'spread0 < -(fmt.prec : Int) - 1 then z',
                                'fma_f64_'),
    # The subnormal adjustment uses the other version's condition.
    'rt-fma-denorm-condition': (RT, '(uhii % 2 == 1)) != fixed017 then', '(uhii % 2 == 1)) == fixed017 then',
                                'fma_f'),
    # `f128` multiplication is correctly rounded: the limb sum's lost carry is gone.
    'rt-mulf3-correctly-rounded': (RT, 'then h ▸ mulF128 (h ▸ a) (h ▸ b) else', 'then Float.mul a b else',
                                   'mul_f128_'),
    # 0.16.0 rounds the shifted quotient, not the quotient before the shift. (That a subnormal
    # quotient is flushed before 0.16.0 is a theorem of CompilerRt.lean: no such mutant builds.)
    'rt-divtf3-016-rounds-after-shift': (RT, '  let rounded := (quotient + roundUp) % m128\n',
                                         '  let rounded := (quotient + (1 <<< (shift - 1))) % m128\n', 'div_f128_'),
    # 0.16.0's shift of a deep underflow does not wrap.
    'rt-divtf3-016-shift-unwrapped': (RT, '  let shift := (1 - written).toNat % 128\n',
                                      '  let shift := (1 - written).toNat\n', 'div_f128_'),
    # `f80` to `f16` is correctly rounded.
    'rt-truncxfhf2-correctly-rounded': (RT, 'then h2 ▸ truncF80ToF16 (h ▸ x)', 'then Float.conv fmt2 x', 'narrow_f80_'),
    # `__fmodx` loses its early return of the numerator's bits.
    'rt-fmodx-no-early-return': (RT, '      a.abs.bits.toNat < b.abs.bits.toNat then a\n',
                                 '      false then a\n', 'rem_f80_'),
    # `f80` floor and ceil before 0.16.0 read a pseudo-denormal's value.
    'rt-legacy-round-pseudo-denormal': (RT, '  if x.isPseudoDenormalF80 then\n    Float.roundRat',
                                        '  if false then\n    Float.roundRat', 'ceil_f80_'),
    # `f128` square root before 0.16.0 is correctly rounded.
    'rt-sqrtq-via-f64-dropped': (TARGET_OPS, '  Float.conv .f128 (Float.sqrt (Float.conv .f64 x))\n', '  Float.sqrt x\n',
                                 'sqrt_f128_'),
}


def mutated(name):
    module, old, new, _ = MUTANTS[name]
    return module, edit((ROOT / module).read_text(encoding='utf-8'), [(old, new)], name)


def check(name):
    with tempfile.TemporaryDirectory(prefix='air2lean-rt-mutant-') as tmp:
        target = Path(tmp) / 'lib'
        module, text = mutated(name)
        shadow(ROOT / '.lake/build/lib/lean', module, target)
        build_gen(name, target, module, text, target)
        rc, out = run([ROWS], target)
    prefix = MUTANTS[name][3]
    broken = {d for d in error_decls(out, ROWS)[0] if d.startswith(prefix)}
    reject(name, rc, out, ROWS, broken or {f'{prefix}…'})
    killed(SELF, name, CHECK)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--jobs', type=int)
    parser.add_argument('--only', action='append', default=[], choices=sorted(MUTANTS))
    args = parser.parse_args(argv)
    if args.self_test:
        print(f'compiler-rt-floats mutant self-test: {len([mutated(name) for name in MUTANTS])}')
        return
    names = args.only or list(MUTANTS)
    with ThreadPoolExecutor(par.workers(args.jobs, mem_mib=MUTANT_MIB, count=len(names))) as pool:
        list(pool.map(check, names))


if __name__ == '__main__':
    main()
