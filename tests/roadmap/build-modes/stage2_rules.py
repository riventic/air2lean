#!/usr/bin/env python3
"""T06: the backend rules of a stage2_x86_64 profile on real exports.

stage2-air/<version>/ holds the patched compilers' exports (`-fno-llvm -target x86_64-linux-gnu
-mcpu=baseline`) of reproducers/stage2-x86_64-divergences.zig's `modF16` (a float `@mod`) and,
where the export has it, `setNib` (an `i4` read from a packed union). The exports are declared
in ../exports.json and pinned by ../exports.lock.json (scripts/fixture-exports.py).

* `setNib` is rejected under its stage2_x86_64 profile with the rule's message
  (`CheckCtx.checkStage2Backend`), and accepted when the profile's backend is stage2_llvm: the
  rule is keyed on the backend, not on the construct.
* `modF16` is translated with the backend's own `@mod` lowering (`Dialect.floatModLowering?`):
  `Zig.Float.modAddOnceChk` under stage2_x86_64, `Zig.Float.modChk` under stage2_llvm, and
  rejected under a backend whose lowering the model does not state (stage2_c,
  `CheckCtx.checkFloatMod`).

Usage: stage2_rules.py [AIR2LEAN_BINARY]  (default .lake/build/bin/air2lean)
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
AIR = ROOT / 'tests/roadmap/build-modes/stage2-air'
# stage2-0141-enum-from-int.zig's self-hosted exports at 0.14.1 (Sema's expanded `@enumFromInt`)
# and 0.15.2 (`intcast_safe`).
ENUM = ROOT / 'tests/roadmap/build-modes/stage2-air-enum'
ENUM_EXHAUSTIVE = ('lightOf', 'smallOf', 'signedOf', 'wideOf', 'lightIf', 'lightSum')
ENUM_FUNCS = ENUM_EXHAUSTIVE + ('openOf',)
BINARY = ROOT / '.lake/build/bin/air2lean'
NIB = "a read of the signed 4-bit field 'signed' of packed union"
NIB_UNRECORDED = 'is outside the stage2_c profile: the model states the sign extension'
MOD_REJECTED = 'a float `@mod` with backend stage2_c is outside the subset'
# The versions whose stage2_x86_64 ReleaseSafe AIR is qualified (`BuildProfile.qualifiedBuilds`):
# those with native (not emulated) ReleaseSafe and Debug run records of the backend.
RUNS = ROOT / 'assurance/build-mode-runs'
QUALIFIED_VERSIONS = {
    path.name.split('--')[0] for path in RUNS.glob('*--x86_64-linux--ReleaseSafe--stage2_x86_64.json')
    if not json.loads(path.read_text())['emulated']
    and not json.loads(path.with_name(path.name.replace('ReleaseSafe', 'Debug')).read_text())['emulated']}
MOD_CALLS = {'stage2_x86_64': 'Zig.Float.modAddOnceChk ', 'stage2_llvm': 'Zig.Float.modChk '}
# stage2-0141-wide-mul.zig exported with its std closure (`exports.json`), at 0.14.1 and 0.15.2.
WIDE_MUL = ROOT / 'tests/roadmap/build-modes/stage2-air-wide-mul'
WIDE_MUL_REJECTED = 'integer multiplication is outside the subset with backend stage2_x86_64 at Zig 0.14.1'


# stage2-padding.zig's self-hosted exports: every `bad` function and the message that rejects it.
PADDING = ROOT / 'tests/roadmap/build-modes/stage2-air-padding'
PADDING_REJECTED = {
    'badShlImm': 'a saturating shift `<<|` is outside the subset with backend stage2_x86_64',
    'badShl': 'a saturating shift `<<|` is outside the subset with backend stage2_x86_64',
    'badRmw': '@atomicRmw on type',
    'badLoad': '@atomicLoad on type',
    'badLoadEnum': '@atomicLoad on type',
    'badPackedMax': '@atomicRmw .Max on type',
    'badPackedMin': '@atomicRmw .Min on type',
    'badUnionCopy': 'packed union with padding bits',
    'badUnionField': 'packed union with padding bits',
    'badUnionPtr': 'packed union with padding bits',
    'badUnionCast': 'packed union with padding bits'}
PADDING_OK = ('okPackedAdd', 'okRmw', 'okStore', 'okUnion', 'okShl')


# packed-padding.zig's exports of the self-hosted x86_64 and the C backend: the functions rejected
# per backend and version, with the message; every other function is accepted.
PACKED = ROOT / 'tests/roadmap/build-modes/packed-padding-air'
STRUCTS = dict.fromkeys(('structEq', 'structEqPtr', 'structCast'),
                        'a packed struct with padding bits, is outside the subset')
MUL_SAT = dict.fromkeys(('mulSat24', 'mulSatI7'), '`*|` is outside the subset')
PERMUTE = dict.fromkeys(('reverseI72', 'swapI72'), '`@byteSwap` or `@bitReverse` of a signed 72-bit integer')
PACKED_REJECTED = {
    ('stage2_x86_64', '0.14.1'): {**STRUCTS, **MUL_SAT},
    ('stage2_x86_64', '0.15.2'): {},
    ('stage2_c', '0.14.1'): {**STRUCTS, **PERMUTE},
    ('stage2_c', '0.15.2'): {**STRUCTS, **PERMUTE},
    ('stage2_c', '0.16.0'): {**STRUCTS, **PERMUTE},
    ('stage2_c', '0.17.1'): STRUCTS}


# union-tag.zig's exports of the C backend, whose rule for padding bits the model does not state: the
# functions with a union of a 2-bit tag in memory: behind a pointer, as a part of each kind of aggregate, and in a local.
UNION_TAG = ROOT / 'tests/roadmap/build-modes/union-tag-air'
UNION_TAG_REJECTED = ('direct', 'switched', 'inStruct', 'inArray', 'inOptional', 'inErrorUnion', 'inLocal')
UNION_TAG_OK = ('okFull', 'okValue')
PADDED = 'an integer with padding bits in memory'


# stage2-error-width.zig's self-hosted exports per error width: every function with an error type is
# rejected where the error code is not 2 bytes.
ERROR_WIDTH = ROOT / 'tests/roadmap/build-modes/stage2-air-error-width'
ERROR_WIDTH_FUNCS = ('constantRet', 'constantLocal', 'constantGlobal', 'constantOptional', 'runtimeRet')


def export(version, name, stem='stage2-x86_64-divergences'):
    return json.loads((version / f'{stem}.{name}.json').read_text())


def enum_export(version, fn):
    return export(ENUM / version, fn, 'stage2-0141-enum-from-int')


def unchecked_enum_casts(doc):
    """The translation's `Zig.enumOf` lines, and those of them that are unchecked."""
    gen, err = translate(doc)
    assert gen is not None, err
    casts = [line for line in gen.splitlines() if 'Zig.enumOf (' in line]
    assert casts, gen
    return casts, [line for line in casts if line.rstrip().endswith('(safe := false)')]


def diagnose(doc):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / 'f.json').write_text(json.dumps(doc), encoding='utf-8')
        return diagnose_dir(tmp)


def diagnose_dir(air, timeout=60):
    """The `--diagnostics-json` report of the AIR directory `air` (under the opt-in)."""
    done = subprocess.run([str(BINARY), '--diagnostics-json', str(air), '--allow-unqualified-build-mode'],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout)
    return json.loads(done.stdout)


def translate(doc, opt_in=True):
    """(the generated module of `doc` or None if the translator rejects it, its stderr)."""
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / 'air').mkdir()
        (Path(tmp) / 'air/f.json').write_text(json.dumps(doc), encoding='utf-8')
        gen = Path(tmp) / 'Gen.lean'
        flags = ['--allow-unqualified-build-mode'] if opt_in else []
        done = subprocess.run([str(BINARY), str(Path(tmp) / 'air'), '-o', str(gen), '--namespace', 'T06', *flags],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
        return (gen.read_text(encoding='utf-8') if done.returncode == 0 else None), done.stderr


class Stage2Rules(unittest.TestCase):
    def test_versions_present(self):
        self.assertEqual(sorted(p.name for p in AIR.iterdir()), ['0.16.0', '0.17.1'])
        for version in AIR.iterdir():
            for name in ('modF16', 'setNib'):
                self.assertTrue((version / f'stage2-x86_64-divergences.{name}.json').is_file(), (version, name))

    def test_rejected_on_stage2_accepted_on_llvm(self):
        for version in sorted(AIR.iterdir()):
            with self.subTest(version=version.name):
                doc = export(version, 'setNib')
                self.assertEqual(doc['profile']['backend'], 'stage2_x86_64')
                report = diagnose(doc)
                self.assertEqual(report['status'], 'rejected', report)
                self.assertTrue(any(NIB in d['message'] for d in report['diagnostics']), report)
                doc['profile']['backend'] = 'stage2_llvm'
                report = diagnose(doc)
                self.assertEqual(report['status'], 'checked', report)
                # A backend whose sign extension is not recorded is rejected too (fail closed).
                doc['profile']['backend'] = 'stage2_c'
                report = diagnose(doc)
                self.assertEqual(report['status'], 'rejected', report)
                self.assertTrue(any(NIB_UNRECORDED in d['message'] for d in report['diagnostics']), report)

    def test_float_mod_lowering_per_backend(self):
        for version in sorted(AIR.iterdir()):
            doc = export(version, 'modF16')
            self.assertEqual(doc['profile']['backend'], 'stage2_x86_64')
            for backend, call in MOD_CALLS.items():
                with self.subTest(version=version.name, backend=backend):
                    doc['profile']['backend'] = backend
                    gen, err = translate(doc)
                    self.assertIsNotNone(gen, err)
                    self.assertIn(call, gen)
                    other, = set(MOD_CALLS.values()) - {call}
                    self.assertNotIn(other, gen)

    def test_float_mod_rejected_without_a_lowering(self):
        for version in sorted(AIR.iterdir()):
            with self.subTest(version=version.name):
                doc = export(version, 'modF16')
                doc['profile']['backend'] = 'stage2_c'
                self.assertIsNone(translate(doc)[0])
                report = diagnose(doc)
                self.assertEqual(report['status'], 'rejected', report)
                self.assertTrue(any(MOD_REJECTED in d['message'] for d in report['diagnostics']), report)

    def test_enum_from_int_expansion_checked(self):
        """Zig 0.14.1's self-hosted x86_64 Sema expands `@enumFromInt` to an exhaustive enum into
        an unchecked `bitcast`, `is_named_enum_value` and an `invalidEnumValue` check
        (`Dialect.enumFromIntExpanded`): the cast is translated as checked (`Zig.enumOf` without
        `safe := false`, an unnamed tag is `.panic`), for every tag width and signedness and in a
        branch and a loop. The non-exhaustive `Open` has no check and keeps its unchecked cast
        at 0.14.1 (0.15.2's `intcast_safe` is checked; it cannot fail for a non-exhaustive enum).
        The rewrite is confined to the Sema lowering that emits the expansion: the same 0.14.1
        AIR under an LLVM profile, whose Sema emits `intcast_safe` and never this shape, keeps
        every cast as it is written (scope, not soundness: the shape alone justifies the read)."""
        self.assertEqual(sorted(p.name for p in ENUM.iterdir()), ['0.14.1', '0.15.2'])
        for version, backend, checked in (('0.14.1', 'stage2_x86_64', True), ('0.14.1', 'stage2_llvm', False),
                                          ('0.15.2', 'stage2_x86_64', True)):
            for fn in ENUM_FUNCS:
                with self.subTest(version=version, backend=backend, fn=fn):
                    doc = enum_export(version, fn)
                    doc['profile']['backend'] = backend
                    casts, unchecked = unchecked_enum_casts(doc)
                    want_checked = version != '0.14.1' if fn == 'openOf' else checked
                    self.assertEqual(unchecked, [] if want_checked else casts, casts)

    def test_enum_from_int_expansion_shape_only(self):
        """A 0.14.1 stage2_x86_64 cast is read as checked only in Sema's exact shape
        (`expandedEnumCast`): edited copies of `lightOf`, each breaking one condition, keep
        every cast unchecked (`.illegal`): the `is_named_enum_value` reads another cast, the
        check calls another handler (`corruptSwitch`), it branches on a constant and not on the
        `is_named_enum_value` result, or another instruction comes between the two."""
        def body(doc):
            return doc['body']

        def other_cast(doc):
            b = body(doc)
            k = next(i for i, inst in enumerate(b) if inst['tag'] == 'bitcast')
            b.insert(k, dict(b[k], id=100))
            b[k + 2]['args'] = [{'inst': 100}]

        def other_handler(doc):
            check = next(inst for inst in body(doc) if inst['tag'] == 'block')
            call = check['body'][0]['else'][0]
            call['callee']['func'] = call['callee']['func'].replace('invalidEnumValue', 'corruptSwitch')

        def constant_condition(doc):
            check = next(inst for inst in body(doc) if inst['tag'] == 'block')
            named = next(inst for inst in body(doc) if inst['tag'] == 'is_named_enum_value')
            check['body'][0]['args'] = [{'ty': named['ty'], 'val': 'true'}]

        def between(doc):
            b = body(doc)
            k = next(i for i, inst in enumerate(b) if inst['tag'] == 'is_named_enum_value')
            b.insert(k + 1, dict(next(inst for inst in b if inst['tag'] == 'intcast'), id=101))

        self.assertEqual(unchecked_enum_casts(enum_export('0.14.1', 'lightOf'))[1], [])
        for edit in (other_cast, other_handler, constant_condition, between):
            with self.subTest(edit=edit.__name__):
                doc = enum_export('0.14.1', 'lightOf')
                edit(doc)
                casts, unchecked = unchecked_enum_casts(doc)
                self.assertEqual(unchecked, casts, casts)

    def test_stage2_admitted_where_qualified(self):
        """ReleaseSafe stage2_x86_64 AIR of a Zig version with native run records, on the target
        those records cover, is translated without the opt-in (`BuildProfile.qualifiedBuilds`);
        another version, mode, backend, OS, ABI, CPU or feature set still needs
        `--allow-unqualified-build-mode`. The input is a function that no backend rule rejects
        (`ascii.isUpper` of the wide-mul closures; 0.16.0 and 0.17.1 profiles from `stage2-air`)."""
        docs = {v: json.loads((WIDE_MUL / v / 'ascii.isUpper.json').read_text()) for v in ('0.14.1', '0.15.2')}
        for version in sorted(AIR.iterdir()):
            doc = json.loads(json.dumps(docs['0.15.2']))
            doc['profile'] = export(version, 'modF16')['profile']
            doc['zig_version'] = version.name
            docs[version.name] = doc
        self.assertEqual(QUALIFIED_VERSIONS, {'0.15.2', '0.16.0', '0.17.1'})
        for version, doc in sorted(docs.items()):
            with self.subTest(version=version):
                gen, err = translate(doc, opt_in=False)
                if version in QUALIFIED_VERSIONS:
                    self.assertIsNotNone(gen, err)
                else:
                    self.assertIsNone(gen)
                    self.assertIn('is not qualified', err)
            if version not in QUALIFIED_VERSIONS:
                continue
            p = doc['profile']
            # Each change leaves the profile self-consistent; the run records cover none of them.
            for change in ({'build_mode': 'Debug'}, {'backend': 'stage2_c'}, {'cpu': 'x86_64_v3'},
                           {'features': p['features'] + ['avx2']}, {'features': p['features'][1:]},
                           {'abi': 'musl', 'target_triple': p['target_triple'].replace('-gnu', '-musl')},
                           {'target_triple': p['target_triple'].replace('x86_64-', 'aarch64-'),
                            'cpu': 'generic', 'features': ['fp_armv8', 'neon']}):
                with self.subTest(version=version, change=change):
                    changed = json.loads(json.dumps(doc))
                    changed['profile'].update(change)
                    gen, err = translate(changed, opt_in=False)
                    self.assertIsNone(gen)
                    self.assertIn('is not qualified', err)
                    # The qualified versions are exactly those with native records.
                    self.assertIn(f"stage2_x86_64 (Zig {', '.join(sorted(QUALIFIED_VERSIONS))}) on "
                                  'x86_64-linux-gnu at -mcpu=baseline', err)

    def test_wide_mul_rejected_at_0141(self):
        """Zig 0.14.1's self-hosted x86_64 backend multiplies integers wider than 64 bits wrongly
        (`Dialect.intMulLowered`): `@mulWithOverflow` on u128, `*%` on u100 and the std
        `parseInt(u128, …)` that multiplies by the radix are rejected there and accepted at
        0.15.2."""
        self.assertEqual(sorted(p.name for p in WIDE_MUL.iterdir()), ['0.14.1', '0.15.2'])
        report = diagnose_dir(WIDE_MUL / '0.14.1', timeout=300)
        self.assertEqual(report['status'], 'rejected', report)
        rejected = {d.get('function') for d in report['diagnostics'] if WIDE_MUL_REJECTED in d['message']}
        for name in ('stage2-0141-wide-mul.mulOvU128', 'stage2-0141-wide-mul.mulWrapU100', 'math.mul'):
            with self.subTest(function=name):
                self.assertTrue(any(f and f.startswith(name) for f in rejected), (name, sorted(map(str, rejected))))
        report = diagnose_dir(WIDE_MUL / '0.15.2', timeout=300)
        self.assertEqual(report['status'], 'checked', report)

    def test_padding_and_shl_sat_rejected(self):
        """The self-hosted x86_64 backend does not mask the padding bits of an atomic's result or of
        a packed union (`Dialect.masksPadding`) and computes `<<|` wrongly
        (`Dialect.shlSatLowered`), at every version: each such function is rejected by name, one
        function at a time (a load in one function sees the RMW of another). LLVM is not affected."""
        self.assertEqual(sorted(p.name for p in PADDING.iterdir()), ['0.14.1', '0.15.2', '0.16.0', '0.17.1'])
        for version in sorted(PADDING.iterdir()):
            for name in (*PADDING_REJECTED, *PADDING_OK):
                with self.subTest(version=version.name, function=name):
                    doc = export(version, name, 'stage2-padding')
                    self.assertEqual(doc['profile']['backend'], 'stage2_x86_64')
                    gen, err = translate(doc)
                    if name in PADDING_OK:
                        self.assertIsNotNone(gen, err)
                    else:
                        self.assertIsNone(gen)
                        self.assertIn(PADDING_REJECTED[name], err)
                        self.assertIn(f'with backend stage2_x86_64 at Zig {version.name}', err)
                        self.assertIn('the LLVM backend is not affected', err)
                    doc['profile']['backend'] = 'stage2_llvm'
                    gen, err = translate(doc)
                    self.assertIsNotNone(gen, err)

    def test_padded_values_rejected_on_c(self):
        """No rule states that the C backend masks padding bits (`Dialect.masksPadding`), so the
        atomics on padded types and the padded packed unions of stage2-padding.zig stay rejected
        there. Accepting its padded integers in memory (`Dialect.intPadding`, L09) must keep this."""
        for version in sorted(PADDING.iterdir()):
            for name, message in PADDING_REJECTED.items():
                if '<<|' in message:
                    continue
                with self.subTest(version=version.name, function=name):
                    doc = export(version, name, 'stage2-padding')
                    doc['profile']['backend'] = 'stage2_c'
                    self.assertIsNone(translate(doc)[0])
            doc = export(version, 'okRmw', 'stage2-padding')
            doc['profile']['backend'] = 'stage2_c'
            gen, err = translate(doc)
            self.assertIsNotNone(gen, err)

    def test_packed_padding_rejected(self):
        """Values of a padded packed struct (`Dialect.masksPackedStruct`), `*|` at a width that is
        not a register's (`Dialect.mulSatLowered`) and a signed `@byteSwap`/`@bitReverse` above 64
        bits (`Dialect.permuteSignExtended`) are rejected exactly on the backends and versions that
        compile them wrongly; the same AIR is accepted under stage2_llvm."""
        found = {(v.parent.name, v.name) for v in PACKED.glob('*/*')}
        self.assertEqual(found, set(PACKED_REJECTED))
        for (backend, version), rejected in PACKED_REJECTED.items():
            files = sorted((PACKED / backend / version).glob('*.json'))
            names = [f.name.split('.')[1] for f in files]
            self.assertEqual(len(names), 13)
            for path, name in zip(files, names):
                with self.subTest(backend=backend, version=version, function=name):
                    doc = json.loads(path.read_text())
                    self.assertEqual(doc['profile']['backend'], backend)
                    gen, err = translate(doc)
                    if name in rejected:
                        self.assertIsNone(gen)
                        self.assertIn(rejected[name], err)
                        self.assertIn(f'with backend {backend} at Zig {version}', err)
                    else:
                        self.assertIsNotNone(gen, err)
                    doc['profile']['backend'] = 'stage2_llvm'
                    gen, err = translate(doc)
                    self.assertIsNotNone(gen, err)

    def test_padded_union_tag_rejected(self):
        """The tag of a union in memory is an integer like any other: where no rule states what a load
        makes of its padding bits (`Dialect.intPadding` `unknown`: the C and wasm backends, a legacy
        profile), a union with a 2-bit tag behind a pointer is rejected, as an `enum(u2)` is
        (`Check.storesPaddedInt`). A tag that fills its byte and a union outside memory are not, nor
        is any under stage2_llvm and stage2_x86_64, whose rule is known."""
        self.assertEqual(sorted(p.name for p in UNION_TAG.iterdir()), ['0.14.1', '0.15.2', '0.16.0', '0.17.1'])
        for version in sorted(UNION_TAG.iterdir()):
            for name in (*UNION_TAG_REJECTED, *UNION_TAG_OK):
                doc = export(version, name, 'union-tag')
                self.assertEqual(doc['profile']['backend'], 'stage2_c')
                for backend in ('stage2_c', 'stage2_wasm', 'stage2_llvm', 'stage2_x86_64'):
                    with self.subTest(version=version.name, function=name, backend=backend):
                        doc['profile']['backend'] = backend
                        gen, err = translate(doc)
                        if name in UNION_TAG_REJECTED and backend in ('stage2_c', 'stage2_wasm'):
                            self.assertIsNone(gen)
                            self.assertIn(PADDED, err)
                        else:
                            self.assertIsNotNone(gen, err)

    def test_error_width_rejected(self):
        """The self-hosted backends write a constant error's code as 2 bytes at every
        `--error-limit` (`Dialect.errorWidthLowered`): a function with an error type is rejected
        where the code is 1 or 4 bytes, by name, on every backend but LLVM, and one without is not.
        At a 10-bit width (2 bytes) and under stage2_llvm the same AIR is accepted, except for the
        stored `?E` that 0.17.1's LLVM sign-extends (`checkErrIntStorage`)."""
        self.assertEqual(sorted(p.name for p in ERROR_WIDTH.iterdir()), ['bits10', 'bits17', 'bits8'])
        for path in sorted(ERROR_WIDTH.glob('*/*')):
            bits, version = int(path.parent.name.removeprefix('bits')), path.name
            for name in (*ERROR_WIDTH_FUNCS, 'okPlain'):
                doc = export(path, name, 'stage2-error-width')
                self.assertEqual((doc['profile']['backend'], doc['profile']['error_set_bits']),
                                 ('stage2_x86_64', bits))
                for backend in ('stage2_x86_64', 'stage2_c', 'stage2_llvm'):
                    with self.subTest(bits=bits, version=version, function=name, backend=backend):
                        doc['profile']['backend'] = backend
                        gen, err = translate(doc)
                        if backend != 'stage2_llvm' and bits != 10 and name != 'okPlain':
                            self.assertIsNone(gen)
                            self.assertIn(f'at a {bits}-bit error width (`--error-limit`) is outside the '
                                          f'subset with backend {backend} at Zig {version}', err)
                        elif (backend, version, name) == ('stage2_llvm', '0.17.1', 'constantOptional') and bits != 8:
                            self.assertIsNone(gen)
                            self.assertIn('sign extension', err)
                        else:
                            self.assertIsNotNone(gen, err)

    def test_unknown_backend_rejected(self):
        """A backend string that is not one of Zig's code generators is rejected by name, even
        under the opt-in (`Target.zigBackends`)."""
        doc = export(sorted(AIR.iterdir())[-1], 'modF16')
        doc['profile']['backend'] = 'stage3_llvm'
        gen, err = translate(doc)
        self.assertIsNone(gen)
        self.assertIn("profile.backend 'stage3_llvm' is not a Zig code generator", err)


if __name__ == '__main__':
    if len(sys.argv) > 1:
        BINARY = Path(sys.argv.pop(1)).resolve()
    unittest.main()
