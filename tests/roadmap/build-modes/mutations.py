#!/usr/bin/env python3
"""Mutants of the float `@mod` lowerings (T06; Q02, docs/mutation-map.md).

    python3 -B tests/roadmap/build-modes/mutations.py [--list] [--only NAME]...

Each mutant is one well-typed change of a source file, applied in a check tree
(scripts/check-tree.py create --replace), never in the checkout:

- `model`: `ZigLean/Float/Ops.lean`'s self-hosted x86_64 `@mod` step. The tree builds
  `ZigLean.Float.CompilerRt`; then FloatMod.lean (the native rows of float_mod.expected, checked by
  `decide +kernel`) must fail, with every error in FloatMod.lean (scripts/lean_mutant.py `reject`).
- `translator`: the backend selection of a lowering in `Air2Lean` (`@mod`, narrow packed-union
  sign extension). The tree builds the
  translator; then stage2_rules.py, run with that binary, must fail the tests the mutant names.

The unmutated sources pass both checks first (the control). A mutant that passes, or fails for
another reason, aborts the run: a survivor is a finding.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import lean_mutant  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = 'tests/roadmap/build-modes/mutations.py'
FIXTURE = 'tests/roadmap/build-modes/FloatMod.lean'
RULES = 'tests/roadmap/build-modes/stage2_rules.py'
OPS = 'ZigLean/Float/Ops.lean'
# name -> (group, source, old, new, killing stage2_rules tests (translator only))
MUTANTS = {
    'stage2-mod-zero-remainder-added': (
        'model', OPS, '  if r.signBit != b.signBit && (Float.abs r).bits != 0 then Float.add r b else r',
        '  if r.signBit != b.signBit then Float.add r b else r', ()),
    'stage2-mod-sign-test-as-negative': (
        'model', OPS, '  if r.signBit != b.signBit && (Float.abs r).bits != 0 then Float.add r b else r',
        '  if Float.lt r (Float.zero false) then Float.add r b else r', ()),
    'stage2-mod-emitted-as-llvm': (
        'translator', 'Air2Lean/Emit.lean',
        '          let lowering := (fc.dialect.floatModLowering?.getD .select).fnName',
        '          let lowering := FloatModLowering.select.fnName', ('Stage2Rules.test_float_mod_lowering_per_backend',)),
    'float-mod-any-backend': (
        'translator', 'Air2Lean/Check.lean', '  if d.floatModLowering?.isSome then return',
        '  if true then return', ('Stage2Rules.test_float_mod_rejected_without_a_lowering',)),
    'narrow-union-field-any-backend': (
        'translator', 'Air2Lean/Air/Dialect.lean',
        'def signExtendsNarrowUnionFields (d : Dialect) : Bool :=\n  d.llvmLowered',
        'def signExtendsNarrowUnionFields (d : Dialect) : Bool :=\n  d.llvmLowered || d.backendKind != .x86_64',
        ('Stage2Rules.test_rejected_on_stage2_accepted_on_llvm',)),
    'enum-from-int-expansion-unchecked': (
        'translator', 'Air2Lean/Air/Dialect.lean', '  | .x86_64 => d.version == .v0_14_1',
        '  | .x86_64 => false', ('Stage2Rules.test_enum_from_int_expansion_checked',)),
    'enum-from-int-expansion-any-backend': (
        'translator', 'Air2Lean/Air/Dialect.lean', '  | .llvm | .legacy | .c | .wasm | .unrecorded => false',
        '  | .llvm | .legacy | .c | .wasm | .unrecorded => true',
        ('Stage2Rules.test_enum_from_int_expansion_checked',)),
    'enum-cast-check-of-any-cast': (
        'translator', 'Air2Lean/Air/Op.lean', '  guard (c == cast)', '  guard true',
        ('Stage2Rules.test_enum_from_int_expansion_shape_only',)),
    'enum-cast-any-handler-or-condition': (
        'translator', 'Air2Lean/Air/Op.lean',
        '  guard (s.member == "invalidEnumValue" && s.ok == .inst named)', '  guard true',
        ('Stage2Rules.test_enum_from_int_expansion_shape_only',)),
    'enum-cast-check-anywhere-later': (
        'translator', 'Air2Lean/Air/Op.lean',
        '  let s ← (← body[← nextNonDebug body (n + 1)]?).safetyCheck?',
        '  let s ← ((body.extract (n + 1) body.size).filterMap (·.safetyCheck?)).back?',
        ('Stage2Rules.test_enum_from_int_expansion_shape_only',)),
    'wide-mul-0141-admitted': (
        'translator', 'Air2Lean/Air/Dialect.lean', '  | .x86_64 => d.version != .v0_14_1 || bits ≤ 64',
        '  | .x86_64 => true', ('Stage2Rules.test_wide_mul_rejected_at_0141',)),
    'stage2-shl-sat-accepted': (
        'translator', 'Air2Lean/Air/Dialect.lean',
        'def shlSatLowered (d : Dialect) : Bool :=\n  match d.backendKind with\n  | .x86_64 => false',
        'def shlSatLowered (d : Dialect) : Bool :=\n  match d.backendKind with\n  | .x86_64 => true',
        ('Stage2Rules.test_padding_and_shl_sat_rejected',)),
    'stage2-padded-atomic-load-accepted': (
        'translator', 'Air2Lean/Check.lean', '    | .atomicLoad p _ => pure (p, "@atomicLoad", true)\n', '',
        ('Stage2Rules.test_padding_and_shl_sat_rejected',)),
    'stage2-padded-union-accepted': (
        'translator', 'Air2Lean/Check.lean',
        '  | some (.union _ "packed" _ fields) => padded id || fields.any (padded ·.2)\n  | _ => false',
        '  | _ => false && padded id', ('Stage2Rules.test_padding_and_shl_sat_rejected',)),
    'padded-union-tag-accepted': (
        'translator', 'Air2Lean/Check.lean', 'layout != "packed" && (tag.any go || fields.any (go ·.2))',
        '(let _ := tag; layout != "packed") && fields.any (go ·.2)',
        ('Stage2Rules.test_padded_union_tag_rejected',)),
    'mul-sat-0141-any-width': (
        'translator', 'Air2Lean/Air/Dialect.lean',
        'd.version != .v0_14_1 || [8, 16, 32, 64].contains bits', 'd.version != .v0_14_1 || bits ≤ 64',
        ('Stage2Rules.test_packed_padding_rejected',)),
    'c-permute-signed-accepted': (
        'translator', 'Air2Lean/Air/Dialect.lean',
        "d.backendKind != .c || d.version == .v0_17_1 || bits ≤ 64 || bits == 128", 'bits == bits',
        ('Stage2Rules.test_packed_padding_rejected',)),
    'packed-struct-padding-any-backend': (
        'translator', 'Air2Lean/Air/Dialect.lean',
        '  d.llvmLowered || (d.backendKind == .x86_64 && d.version != .v0_14_1)',
        '  d.llvmLowered || d.backendKind == .x86_64 || d.backendKind == .c',
        ('Stage2Rules.test_packed_padding_rejected',)),
    'stage2-error-width-narrow-accepted': (
        'translator', 'Air2Lean/Air/Dialect.lean', '  d.llvmLowered || codeSize == 2',
        '  d.llvmLowered || codeSize ≤ 2', ('Stage2Rules.test_error_width_rejected',)),
    'stage2-error-width-wide-accepted': (
        'translator', 'Air2Lean/Air/Dialect.lean', '  d.llvmLowered || codeSize == 2',
        '  d.llvmLowered || codeSize ≥ 2', ('Stage2Rules.test_error_width_rejected',)),
    'stage2-admitted-any-target': (
        'translator', 'Air2Lean/Air/Profile.lean',
        '      q.target p', '      true',
        ('Stage2Rules.test_stage2_admitted_where_qualified',)),
}


def tree_with(tree, replacements):
    """Recreate TREE as a check tree with each (path, text) of REPLACEMENTS."""
    with tempfile.TemporaryDirectory(prefix='air2lean-bm-mut-') as tmp:
        specs = []
        for i, (path, text) in enumerate(replacements):
            source = Path(tmp) / f'{i}.lean'
            source.write_text(text, encoding='utf-8')
            specs += ['--replace', f'{path}={source}']
        subprocess.run([sys.executable, '-B', 'scripts/check-tree.py', 'create', str(tree), *specs],
                       cwd=ROOT, check=True)


def build(tree, target):
    done = subprocess.run(['lake', 'build', target], cwd=tree, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    if done.returncode:
        sys.stderr.write(done.stdout[-4000:])
        raise SystemExit(f'{tree}: lake build {target} failed (an invalid mutant or a broken control)')


def model_check(tree):
    build(tree, 'ZigLean.Float.CompilerRt')
    done = subprocess.run(['lake', 'env', 'lean', FIXTURE], cwd=tree, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def rules_check(tree, tests=()):
    build(tree, 'air2lean')
    done = subprocess.run([sys.executable, '-B', RULES, str(tree / '.lake/build/bin/air2lean'), *tests],
                          cwd=tree, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--only', action='append', default=[])
    args = parser.parse_args(argv)
    if args.list:
        print('\n'.join(MUTANTS))
        return 0
    names = args.only or list(MUTANTS)
    unknown = sorted(set(names) - set(MUTANTS))
    if unknown:
        parser.error(f'unknown mutants: {unknown}')
    tree = ROOT / '.lake/check-tree/build-modes-mutations'
    groups = {MUTANTS[n][0] for n in names}
    tree_with(tree, [])
    if 'model' in groups and model_check(tree)[0]:
        raise SystemExit('control: FloatMod.lean fails on the unmutated sources')
    if 'translator' in groups and rules_check(tree)[0]:
        raise SystemExit('control: stage2_rules.py fails on the unmutated translator')
    for name in names:
        group, source, old, new, kills = MUTANTS[name]
        text = lean_mutant.edit((ROOT / source).read_text(encoding='utf-8'), [(old, new)], name)
        tree_with(tree, [(source, text)])
        if group == 'model':
            rc, out = model_check(tree)
            lean_mutant.reject(name, rc, out, tree / FIXTURE, [])
            log_kill(SELF, name, FIXTURE)
        else:
            rc, out = rules_check(tree, kills)
            failed = [t for t in kills if f'FAIL: {t.split(".")[1]}' in out]
            if rc == 0 or len(failed) != len(kills) or 'ERROR:' in out:
                sys.stderr.write(out[-4000:])
                raise SystemExit(f'{name}: SURVIVED or rejected for another reason (failed: {failed})')
            print(f'{name}: rejected by {", ".join(kills)}')
            log_kill(SELF, name, RULES)
    shutil.rmtree(tree, ignore_errors=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
