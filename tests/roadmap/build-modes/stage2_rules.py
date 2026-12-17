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


def export(version, name):
    return json.loads((version / f'stage2-x86_64-divergences.{name}.json').read_text())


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
