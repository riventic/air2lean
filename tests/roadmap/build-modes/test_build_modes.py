#!/usr/bin/env python3
"""T06 build-mode qualification record regressions, with negative controls. No Zig or Lean."""
import contextlib
import copy
import functools
import importlib.util
import io
import json
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]


class RunTranslation(unittest.TestCase):
    """scripts/run-translations.py: only the translation of the run's own profile is substituted."""

    def setUp(self):
        self.rt = runpy.run_path(str(ROOT / 'scripts/run-translations.py'))
        self.norm = self.rt['load_script']('normalize-generated.py')

    def test_llvm_translation_needs_the_committed_profile_in_the_mode(self):
        args = ('floatops', '0.17.1', 'llvm', 'Debug', 'aarch64-linux')
        profile = self.rt['committed_profile']('floatops', '0.17.1', 'aarch64-linux')
        self.assertEqual((profile['build_mode'], profile['backend']), ('ReleaseSafe', 'stage2_llvm'))
        body = b'import ZigLean\n'
        with tempfile.TemporaryDirectory() as tmp:
            gen = Path(tmp) / 'Gen.lean'
            for change, ok in (({'build_mode': 'Debug'}, True), ({}, False),
                               ({'build_mode': 'ReleaseSmall'}, False),
                               ({'build_mode': 'Debug', 'backend': 'stage2_aarch64'}, False),
                               ({'build_mode': 'Debug', 'features': profile['features'] + ['fullfp16']}, False)):
                with self.subTest(change=change):
                    meta = dict(profile=profile | change, correspondence='model', float_semantics='compiler-rt',
                                admission='unqualified-build-mode,no-libc')
                    gen.write_bytes(self.norm.PREFIX + json.dumps(meta).encode() + b'\n' + body)
                    if ok:
                        self.assertEqual(self.rt['own_body'](gen, *args), body)
                    else:
                        with self.assertRaises(RuntimeError):
                            self.rt['own_body'](gen, *args)

    def test_substitute_only_the_requested_backend_and_profile(self):
        norm = self.norm
        own_body = functools.partial(self.rt['own_body'], ex='x', version='0.17.1', backend='stage2_x86_64',
                                     target='x86_64-linux')
        air = Path(__file__).parent / 'stage2-air/0.17.1'
        profile = norm.profile_for_air(json.loads((air / 'stage2-x86_64-divergences.modF16.json').read_text()))
        body = b'import ZigLean\n'
        with tempfile.TemporaryDirectory() as tmp:
            gen = Path(tmp) / 'Gen.lean'
            gen.write_bytes(body)
            with self.assertRaises(RuntimeError):
                own_body(gen, mode='ReleaseSafe')
            for change in ({}, {'backend': 'stage2_llvm'}, {'zig_version': '0.16.0'},
                           {'abi': 'musl', 'target_triple': 'x86_64-linux-musl'},
                           {'features': profile['features'] + ['avx2']}, {'build_mode': 'Debug'}):
                with self.subTest(change=change):
                    meta = dict(profile=profile | change, correspondence='model', float_semantics='ieee')
                    gen.write_bytes(norm.PREFIX + json.dumps(meta).encode() + b'\n' + body)
                    for mode in ('ReleaseSafe', 'Debug'):
                        if (profile | change)['build_mode'] == mode and set(change) <= {'build_mode'}:
                            self.assertEqual(own_body(gen, mode=mode), body)
                        else:
                            with self.assertRaises(RuntimeError):
                                own_body(gen, mode=mode)


spec = importlib.util.spec_from_file_location('build_modes', ROOT / 'scripts/build-modes.py')
bm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bm)

REGISTRY = json.loads((ROOT / bm.REGISTRY).read_text())
# Files the committed registry reads; a fixture tree copies only these.
FILES = {'docs/premises.md', 'compatibility.json', 'README.md', 'docs/build-modes.md', bm.LAYOUT_AUDIT}
FILES.update(path for finding in REGISTRY['findings'] for path in finding['reproducers'])
for record in REGISTRY['records']:
    FILES.update(item['path'] for item in record['evidence'])
    for item in record['evidence']:
        if item['kind'] == 'run':
            run = json.loads((ROOT / item['path']).read_text())
            FILES.update(e['reproducer'] for e in run['triage'] + run['excluded_examples'])
for part in REGISTRY['shipping'].values():
    if isinstance(part, dict):
        FILES.update(part['sources'])
for entry in REGISTRY['changed_semantics']:
    FILES.update(guard['path'] for guard in entry['guards'])


def record(data, mode, backend):
    return next(r for r in data['records'] if r['mode'] == mode and r['backend'] == backend)


class Fixture(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for rel in FILES:
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, self.root / rel)
        self.data = copy.deepcopy(REGISTRY)

    def tearDown(self):
        self.tmp.cleanup()

    def errors(self):
        return bm.validate(self.data, self.root)

    def assertRejects(self, fragment):
        errors = self.errors()
        self.assertTrue(any(fragment in e for e in errors), f'{fragment!r} not in {errors}')


class CommittedRecord(unittest.TestCase):
    def test_repository_passes(self):
        self.assertEqual(bm.validate(REGISTRY, ROOT), [])

    def test_cli_check_and_commands(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(bm.main(['check']), 0)
        self.assertIn('8 records, 4 qualified', out.getvalue())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(bm.main(['commands']), 0)
        self.assertIn('stage2_x86_64', out.getvalue())

    def test_qualified_pairs(self):
        qualified = [(r['mode'], r['backend']) for r in REGISTRY['records'] if r['status'] == 'qualified']
        self.assertEqual(sorted(qualified), sorted((m, b) for m in ('Debug', 'ReleaseSafe') for b in bm.BACKENDS))

    def test_unchecked_modes_claim_nothing(self):
        for mode in bm.UNCHECKED:
            for backend in bm.BACKENDS:
                r = record(REGISTRY, mode, backend)
                self.assertEqual((r['status'], r['claim'], r['findings']), ('unqualified', 'none', ['BM-1', 'BM-4']))

    def test_every_pair_with_a_run_cites_each_target(self):
        for r in REGISTRY['records']:
            cited = sorted({Path(e['path']).name.split('--')[1] for e in r['evidence'] if e['kind'] == 'run'})
            self.assertEqual(cited, sorted(r.get('targets', [])), r['mode'])

    def test_llvm_builds_are_run_on_all_three_targets(self):
        for mode in bm.MODES:
            self.assertEqual(record(REGISTRY, mode, 'llvm')['targets'],
                             ['aarch64-linux', 'aarch64-macos', 'x86_64-linux'])
            run = json.loads((ROOT / bm.RUN_DIR / f'0.16.0--aarch64-linux--{mode}--llvm.json').read_text())
            self.assertEqual((run['target'], run['emulated'], run['host']), ('aarch64-linux', False, 'Linux-aarch64'))
            # The run tests this host's own float translations (Gen-linux-aarch64.lean): no example
            # is left out.
            self.assertEqual(run['excluded_examples'], [])
            self.assertIn('floatops', run['examples'])

    def test_every_run_mismatches_only_on_bm1(self):
        # BM-1's counterexample 3 is recorded, not hidden, wherever an unchecked LLVM build runs
        # `layout.setNum`; no other run has a mismatch.
        for r in REGISTRY['records']:
            for evidence in (e for e in r['evidence'] if e['kind'] == 'run'):
                run = json.loads((ROOT / evidence['path']).read_text())
                want = ({('layout', 'setNum'): 155} if r['mode'] in bm.UNCHECKED and 'layout' in run['examples']
                        else {})
                with self.subTest(run=evidence['path']):
                    self.assertEqual(bm.by_function(run.get('mismatches', [])), want)
                    self.assertEqual({e['classification'] for e in run['triage']}, {'BM-1'} if want else set())

    def test_stage2_records_test_their_own_translation(self):
        # T06: each run excludes exactly the examples the stage2_x86_64 rules reject (and asm,
        # which the backend cannot compile); ReleaseSmall has no run. The Debug and ReleaseSafe runs,
        # which qualify their records, are native. All include floatops (its stage2 `@mod` lowering).
        for mode in ('Debug', 'ReleaseSafe', 'ReleaseFast'):
            stage2 = record(REGISTRY, mode, 'stage2_x86_64')
            self.assertEqual(stage2['targets'], ['x86_64-linux'])
            for evidence in stage2['evidence']:
                run = json.loads((ROOT / evidence['path']).read_text())
                self.assertEqual(run['emulated'], mode == 'ReleaseFast')
                reasons = {e['example']: e['reason'] for e in run['excluded_examples']}
                self.assertEqual(reasons, {'asm': 'compile error', 'layout': 'rejected by the translator'})
                self.assertIn('floatops', run['examples'])


class NegativeControls(Fixture):
    def test_fixture_copy_passes(self):
        self.assertEqual(self.errors(), [])

    def test_missing_pair(self):
        self.data['records'] = [r for r in self.data['records']
                                if (r['mode'], r['backend']) != ('Debug', 'stage2_x86_64')]
        self.assertRejects('no qualification record for Debug/stage2_x86_64')

    def test_duplicate_and_unknown_pair(self):
        self.data['records'].append(copy.deepcopy(self.data['records'][0]))
        self.data['records'].append(dict(self.data['records'][0], backend='stage2_wasm'))
        self.assertRejects('duplicate record ReleaseSafe/llvm')
        self.assertRejects('unknown mode/backend ReleaseSafe/stage2_wasm')

    def test_unknown_status_and_claim(self):
        record(self.data, 'Debug', 'llvm').update(status='partial', claim='binary')
        self.assertRejects('status must be one of')
        self.assertRejects('claim must be one of')

    def test_qualified_without_evidence(self):
        reference = record(self.data, 'ReleaseSafe', 'llvm')
        reference['evidence'] = []
        self.assertRejects('must cite a run for target aarch64-macos')
        reference['targets'] = []
        self.assertRejects('must cite profile evidence')
        self.assertRejects('must cite command evidence')

    def test_qualifying_without_evidence_or_claim(self):
        small = record(self.data, 'ReleaseSmall', 'stage2_x86_64')
        small['status'] = 'qualified'
        self.assertRejects('ReleaseSmall/stage2_x86_64: a qualified record must state its claim')
        self.assertRejects('ReleaseSmall/stage2_x86_64: a qualified record must cite profile evidence')

    def test_missing_evidence_file(self):
        record(self.data, 'ReleaseSafe', 'llvm')['evidence'][0]['path'] = 'tests/golden/none.json'
        self.assertRejects('missing file tests/golden/none.json')

    def test_path_escape(self):
        record(self.data, 'ReleaseSafe', 'llvm')['evidence'][0]['path'] = '../README.md'
        self.assertRejects('invalid repository path')

    def test_profile_mode_mismatch(self):
        # Citing a ReleaseSafe probe for ReleaseFast must not count.
        record(self.data, 'ReleaseFast', 'llvm')['evidence'][0]['path'] = \
            'tests/roadmap/abi-probes/x86_64-linux-gnu-ReleaseSafe.json'
        self.assertRejects("records build_mode 'ReleaseSafe', not 'ReleaseFast'")

    def test_profile_backend_mismatch(self):
        path = self.root / 'tests/roadmap/abi-probes/x86_64-linux-gnu-ReleaseSafe.json'
        profile = json.loads(path.read_text())
        profile['backend'] = 'stage2_x86_64'
        path.write_text(json.dumps(profile))
        self.assertRejects("records backend 'stage2_x86_64', not 'stage2_llvm'")

    def test_profile_evidence_for_wrong_backend_record(self):
        record(self.data, 'ReleaseSafe', 'stage2_x86_64')['evidence'] = [
            {'kind': 'profile', 'path': 'tests/roadmap/abi-probes/x86_64-linux-gnu-ReleaseSafe.json'}]
        self.assertRejects("not 'stage2_x86_64'")

    def test_command_mode_mismatch(self):
        record(self.data, 'ReleaseFast', 'llvm')['evidence'].append(
            {'kind': 'command', 'path': 'scripts/diff.sh', 'text': 'build-exe -OReleaseSafe -mcpu=baseline'})
        self.assertRejects('does not select -OReleaseFast')

    def test_command_backend_mismatch(self):
        record(self.data, 'ReleaseSafe', 'stage2_x86_64')['evidence'] = [
            {'kind': 'command', 'path': 'scripts/diff.sh', 'text': 'build-exe -OReleaseSafe -mcpu=baseline'}]
        self.assertRejects('does not select a non-LLVM backend')

    def test_command_text_absent_from_source(self):
        path = self.root / 'scripts/diff.sh'
        path.write_text(path.read_text().replace('-OReleaseSafe -mcpu=baseline', '-OReleaseFast -mcpu=baseline'))
        self.assertRejects("scripts/diff.sh does not contain 'build-exe -OReleaseSafe -mcpu=baseline'")

    def test_unknown_premise(self):
        record(self.data, 'ReleaseFast', 'llvm')['premises'].append('TRU-99')
        self.assertRejects('unknown premise TRU-99')

    def test_claim_without_premises(self):
        record(self.data, 'ReleaseSafe', 'llvm')['premises'] = []
        self.assertRejects("claim 'analyzed-air-model' must cite the premises")

    def test_unqualified_claim_needs_commands(self):
        stage2 = record(self.data, 'ReleaseSmall', 'stage2_x86_64')
        stage2.update(claim='tested-input-agreement', premises=['TRU-03'])
        del stage2['commands']
        self.assertRejects('must list the commands')

    def test_excluded_cannot_claim(self):
        record(self.data, 'ReleaseSmall', 'stage2_x86_64').update(
            status='excluded', claim='no-illegal-behaviour-transfer', premises=['TRU-03'])
        self.assertRejects('an excluded record cannot support a claim')

    def test_fast_math_must_be_excluded(self):
        self.data['changed_semantics'][0]['status'] = 'unqualified'
        self.assertRejects('changed semantics must be excluded')
        self.data['changed_semantics'] = self.data['changed_semantics'][1:]
        self.assertRejects("missing 'fast-math' treatment")

    def test_mode_dependent_layout_must_be_excluded(self):
        self.data['changed_semantics'] = [e for e in self.data['changed_semantics']
                                          if e['id'] != 'mode-dependent-layout']
        self.assertRejects("missing 'mode-dependent-layout' treatment")

    def test_fast_math_guard_removed(self):
        path = self.root / 'Air2Lean/Air/Normalize.lean'
        path.write_text(path.read_text().replace('optimized float mode is outside the subset', 'accepted'))
        self.assertRejects('guard text')

    def test_shipping_flags_drift(self):
        path = self.root / 'scripts/check.sh'
        path.write_text(path.read_text().replace('-OReleaseSafe -fno-error-tracing', '-OReleaseFast -fno-error-tracing'))
        self.assertRejects("shipping.export: scripts/check.sh does not contain")

    def test_compatibility_mode_drift(self):
        path = self.root / 'compatibility.json'
        compat = json.loads(path.read_text())
        compat['translation']['optimize'] = 'ReleaseFast'
        path.write_text(json.dumps(compat))
        record(self.data, 'ReleaseFast', 'llvm')['status'] = 'unqualified'
        self.assertRejects("translation.optimize is 'ReleaseFast'")
        self.assertRejects('reference build ReleaseFast/llvm is not qualified')

    def test_doc_claim_without_record_link(self):
        (self.root / 'docs/extra.md').write_text(
            '# Extra\n\nIntro.\n\nA proof also covers the ReleaseFast build.\n')
        self.assertRejects('docs/extra.md:5: paragraph names an unchecked release mode')

    def test_readme_link_removed(self):
        path = self.root / 'README.md'
        path.write_text(path.read_text().replace('[docs/build-modes.md](docs/build-modes.md)', 'the docs'))
        self.assertRejects('README.md:')

    def test_doc_with_link_passes(self):
        (self.root / 'docs/extra.md').write_text(
            'ReleaseSmall is unqualified ([build-modes.md](build-modes.md)).\n')
        self.assertEqual(self.errors(), [])


class LayoutFindings(Fixture):
    """An open layout finding (BM-1, BM-4) keeps the modes without safety checks unqualified."""

    OPEN = 'cannot be qualified while the layout finding'

    def qualify(self, mode, backend, claim):
        """The record as it was before the findings applied: qualified by its runs."""
        record(self.data, mode, backend).update(
            status='qualified', claim=claim, premises=['PRF-02', 'SEM-01', 'TRU-02', 'TRU-03'])

    def close(self, *idents):
        """Close findings in the audit's table."""
        path = self.root / bm.LAYOUT_AUDIT
        lines = path.read_text().split('\n')
        for i, line in enumerate(lines):
            if any(line.startswith(f'| {ident} |') for ident in idents):
                lines[i] = line.replace('**open**', '**fixed**')
        path.write_text('\n'.join(lines))

    def test_unchecked_mode_cannot_be_qualified(self):
        for mode in bm.UNCHECKED:
            for backend in bm.BACKENDS:
                for claim in (bm.TRANSFER, 'tested-input-agreement'):
                    with self.subTest(mode=mode, backend=backend, claim=claim):
                        self.data = copy.deepcopy(REGISTRY)
                        self.qualify(mode, backend, claim)
                        for ident in ('BM-1', 'BM-4'):
                            self.assertRejects(f'{mode}/{backend}: {self.OPEN} {ident} is open')

    def test_unqualified_record_cannot_claim_the_transfer(self):
        record(self.data, 'ReleaseFast', 'llvm').update(claim=bm.TRANSFER, premises=['TRU-03'])
        self.assertRejects('ReleaseFast/llvm: cannot claim no-illegal-behaviour-transfer while')

    def test_finding_must_be_listed(self):
        record(self.data, 'ReleaseSmall', 'llvm')['findings'] = ['BM-1', 'BM-9']
        self.assertRejects('ReleaseSmall/llvm: must list the open layout finding BM-4')
        self.assertRejects("ReleaseSmall/llvm: unknown finding 'BM-9'")

    def test_registry_cannot_drop_or_close_an_open_finding(self):
        self.qualify('ReleaseFast', 'llvm', bm.TRANSFER)
        self.data['findings'][1]['status'] = 'fixed'
        self.assertRejects(f'findings.BM-4: {bm.LAYOUT_AUDIT} states it as open')
        self.assertRejects(f'ReleaseFast/llvm: {self.OPEN} BM-4 is open')
        del self.data['findings']
        self.assertRejects('findings: must be a list')
        self.assertRejects(f'findings.BM-1: {bm.LAYOUT_AUDIT} states it as open')
        self.assertRejects(f'ReleaseFast/llvm: {self.OPEN} BM-1 is open')

    def test_audit_table_cannot_disappear(self):
        path = self.root / bm.LAYOUT_AUDIT
        path.write_text(path.read_text().replace('**SOUNDNESS**', 'SOUNDNESS'))
        self.assertRejects('has no SOUNDNESS row')

    def test_one_open_finding_is_enough(self):
        self.close('BM-1')
        self.data['findings'][0]['status'] = 'fixed'
        self.assertEqual(self.errors(), [])
        self.qualify('ReleaseFast', 'stage2_x86_64', bm.TRANSFER)
        errors = self.errors()
        self.assertEqual([e for e in errors if self.OPEN in e],
                         [f'ReleaseFast/stage2_x86_64: {self.OPEN} BM-4 is open'])

    def test_fixed_findings_no_longer_block(self):
        # The gate is the finding, not the mode: with both fixed, the record is judged by its runs.
        self.close('BM-1', 'BM-4')
        for finding in self.data['findings']:
            finding['status'] = 'fixed'
        self.qualify('ReleaseFast', 'stage2_x86_64', bm.TRANSFER)
        self.assertEqual(self.errors(), [])

    def test_finding_needs_its_reproducer(self):
        (self.root / 'tests/roadmap/build-modes/reproducers/safety-layout-probe.zig').unlink()
        self.assertRejects('findings.BM-4: missing file')


class RecordRun(unittest.TestCase):
    """`build-modes.py record` on synthetic differential summaries."""

    TRIAGE = {'example': 'layout', 'function': 'setNum', 'cases': 2, 'modes': ['ReleaseFast'],
              'classification': 'BM-1', 'reproducer': 'r.zig', 'note': 'tag byte'}

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'assurance').mkdir()
        (self.root / bm.REGISTRY).write_text('{}')
        for rel in bm.FLOAT_MODE_SOURCES:
            (self.root / rel).mkdir(parents=True)
        self.triage = self.root / 'triage.json'
        self.triage.write_text(json.dumps([self.TRIAGE]))

    def record(self, *extra, mismatches=(('setNum', 'a'), ('setNum', 'b')), diff_exit=1, mode='ReleaseFast', **summary):
        rows = [{'example': 'layout', 'function': f, 'status': 'mismatch', 'input_sha256': sha}
                for f, sha in mismatches]
        rows.append({'example': 'layout', 'function': 'area', 'status': 'value_match', 'input_sha256': 'c'})
        path = self.root / 'summary.json'
        path.write_text(json.dumps({
            'complete': True, 'setup_failures': 0, 'case_count': len(rows), 'pin_violations': [], 'not_run': [],
            'counts': {'mismatch': len(mismatches), 'value_match': 1}, 'runner_runtime_sources': {},
            'profile': {'optimize': mode, 'backend': 'llvm', 'host': 'Linux-x86_64'}} | summary))
        Path(f'{path}.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in rows))
        self.err = io.StringIO()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(self.err):
            return bm.main(['--root', str(self.root), 'record', '--summary', str(path), '--zig-sha256', '0',
                            '--zig-version', '0.16.0', '--target', 'x86_64-linux', '--mode', mode,
                            '--backend', 'llvm', '--diff-exit', str(diff_exit), *extra])

    def written(self, mode='ReleaseFast'):
        path = self.root / bm.RUN_DIR / f'0.16.0--x86_64-linux--{mode}--llvm.json'
        return json.loads(path.read_text()) if path.is_file() else None

    def with_triage(self, **kwargs):
        return self.record('--triage', str(self.triage), **kwargs)

    def test_triaged_mismatches_are_recorded_and_verified(self):
        self.assertEqual(self.with_triage(), 0, self.err_text())
        run = self.written()
        self.assertEqual(bm.by_function(run['mismatches']), {('layout', 'setNum'): 2})
        self.assertNotIn('modes', run['triage'][0])
        self.assertEqual(self.record('--verify'), 0, self.err_text())

    def err_text(self):
        return self.err.getvalue()

    def test_untriaged_mismatch_writes_nothing(self):
        for mismatches in ((('setNum', 'a'),), (('setNum', 'a'), ('area', 'b')),
                           (('setNum', 'a'), ('setNum', 'b'), ('area', 'd'))):
            with self.subTest(mismatches=mismatches):
                self.assertEqual(self.with_triage(mismatches=mismatches), 1)
                self.assertIn('mismatches without a matching triage entry', self.err_text())
                self.assertIsNone(self.written())
        self.assertEqual(self.record(), 1)
        self.assertIsNone(self.written())

    def test_triage_applies_to_its_modes_only(self):
        self.assertEqual(self.with_triage(mode='Debug'), 1)
        self.assertIsNone(self.written('Debug'))
        self.assertEqual(self.with_triage(mode='Debug', mismatches=(), diff_exit=0), 0, self.err_text())
        self.assertEqual(self.written('Debug')['triage'], [])

    def test_verify_rejects_another_mismatch(self):
        self.assertEqual(self.with_triage(), 0, self.err_text())
        for mismatches in ((('setNum', 'a'), ('setNum', 'other')), (('setNum', 'a'), ('area', 'b')), ()):
            with self.subTest(mismatches=mismatches):
                self.assertEqual(self.record('--verify', mismatches=mismatches, diff_exit=int(bool(mismatches))), 1)
        # The committed record is the only triage of a verification.
        self.assertEqual(self.record('--verify', '--triage', str(self.triage)), 1)

    def test_other_failures_are_never_recorded(self):
        for problem in ({'pin_violations': [{}]}, {'not_run': [{}]}, {'complete': False}, {'setup_failures': 1}):
            with self.subTest(problem=problem):
                self.assertEqual(self.with_triage(**problem), 1)
                self.assertIsNone(self.written())
        self.assertEqual(self.with_triage(mode='Debug', mismatches=(), diff_exit=1), 1)
        self.assertIn('scripts/diff.sh exited 1', self.err_text())


dspec = importlib.util.spec_from_file_location('diff_report', ROOT / 'scripts/diff-report.py')
dr = importlib.util.module_from_spec(dspec)
dspec.loader.exec_module(dr)


class UnsafeModes(unittest.TestCase):
    """scripts/diff-report.py: what ReleaseFast and ReleaseSmall may exclude."""

    def classify(self, native, model, nkind, mkind, exclude_ub):
        return dr.classify(native, model, nkind, mkind, None, False, None, exclude_ub)

    def test_model_throw_is_excluded_only_without_safety_checks(self):
        args = ({'ok': 1}, {'fail': 'Zig.Error.overflow'}, dr.Kind.VALUE, dr.Kind.MODEL_PANIC)
        self.assertEqual(self.classify(*args, True), dr.Status.UB_EXCLUDED)
        self.assertEqual(self.classify(*args, False), dr.Status.MISMATCH)

    def test_value_difference_without_a_model_throw_stays_a_mismatch(self):
        args = ({'ok': 1}, {'ok': 2}, dr.Kind.VALUE, dr.Kind.VALUE)
        self.assertEqual(self.classify(*args, True), dr.Status.MISMATCH)

    def test_unrenderable_result_of_an_illegal_call(self):
        args = ({'fail': 'unknown'}, {'fail': 'Zig.Error.panic'},
                dr.Kind.NATIVE_HARNESS_FAILURE, dr.Kind.MODEL_PANIC)
        self.assertEqual(self.classify(*args, True), dr.Status.UB_EXCLUDED)
        self.assertEqual(self.classify(*args, False), dr.Status.NATIVE_HARNESS_FAILURE)

    def test_harness_failure_with_a_value_model_is_never_excluded(self):
        args = ({'fail': 'unknown'}, {'ok': 1}, dr.Kind.NATIVE_HARNESS_FAILURE, dr.Kind.VALUE)
        self.assertEqual(self.classify(*args, True), dr.Status.NATIVE_HARNESS_FAILURE)

    def test_legacy_bucket(self):
        self.assertEqual(dr.legacy_bucket({'ok': 1}, {'fail': 'Zig.Error.overflow'}, False, None, None, True),
                         'ub_excluded')
        self.assertEqual(dr.legacy_bucket({'ok': 1}, {'fail': 'Zig.Error.overflow'}, False), 'mismatch')


class RunControls(Fixture):
    """Negative controls for the native run records."""

    def run_path(self, mode, backend, target='x86_64-linux'):
        return self.root / bm.RUN_DIR / f'0.16.0--{target}--{mode}--{backend}.json'

    def edit(self, mode, backend, change, target='x86_64-linux'):
        path = self.run_path(mode, backend, target)
        run = json.loads(path.read_text())
        change(run)
        path.write_text(json.dumps(run))

    def test_counts_must_add_up(self):
        self.edit('Debug', 'llvm', lambda r: r['counts'].update(value_match=r['counts']['value_match'] + 1))
        self.assertRejects('counts do not add up to cases')

    def test_safety_checked_mode_cannot_exclude_model_throws(self):
        def change(run):
            run['counts']['value_match'] -= 1
            run['counts']['ub_excluded'] = 1
        self.edit('Debug', 'llvm', change)
        self.assertRejects('Debug keeps safety checks')

    def test_mismatch_needs_triage(self):
        def change(run):
            run['counts']['value_match'] -= 1
            run['counts']['mismatch'] = 1
        self.edit('Debug', 'llvm', change)
        self.assertRejects('mismatches must list every mismatching case by function')
        self.edit('Debug', 'llvm', lambda r: r.update(
            mismatches=[{'example': 'layout', 'function': 'setNum', 'cases': 1}]))
        self.assertRejects('mismatches that the triage entries do not cover')

    def test_triage_names_the_mismatching_function(self):
        # The same total under another function's name hides a mismatch.
        self.edit('ReleaseFast', 'llvm', lambda r: r['triage'][0].update(function='numInt'))
        self.assertRejects('155 mismatches that the triage entries do not cover function by function')

    def test_triage_needs_reproducer_and_stated_exception(self):
        (self.root / 'tests/roadmap/build-modes/reproducers/stage2-x86_64-divergences.zig').unlink()
        self.assertRejects('needs a note and an existing reproducer file')
        # A finding of the unchecked modes excuses no mismatch of a qualified record.
        def triaged(run):
            run['counts']['value_match'] -= 1
            run['counts']['mismatch'] = 1
            entry = {'cases': 1, 'example': 'layout', 'function': 'setNum'}
            run['mismatches'] = [entry]
            run['triage'] = [entry | {'classification': 'BM-1', 'note': 'tag byte',
                                      'reproducer': 'tests/roadmap/build-modes/reproducers/bare-union-safety-tag.zig'}]
        self.edit('ReleaseSafe', 'llvm', triaged)
        self.assertRejects("triage class 'BM-1' is not a stated exception of the record")

    def test_qualified_record_needs_every_target(self):
        record(self.data, 'ReleaseSafe', 'llvm')['evidence'] = [
            e for e in record(self.data, 'ReleaseSafe', 'llvm')['evidence']
            if 'aarch64-macos--ReleaseSafe' not in e['path']]
        self.assertRejects('must cite a run for target aarch64-macos')

    def test_qualified_record_needs_the_aarch64_linux_run(self):
        record(self.data, 'ReleaseSafe', 'llvm')['evidence'] = [
            e for e in record(self.data, 'ReleaseSafe', 'llvm')['evidence']
            if 'aarch64-linux--ReleaseSafe' not in e['path']]
        self.assertRejects('must cite a run for target aarch64-linux')

    def test_run_for_another_pair(self):
        record(self.data, 'ReleaseSafe', 'llvm')['evidence'][-1]['path'] = \
            f'{bm.RUN_DIR}/0.16.0--x86_64-linux--Debug--llvm.json'
        self.assertRejects("records mode 'Debug', not 'ReleaseSafe'")

    def test_flags_must_select_backend(self):
        self.edit('Debug', 'stage2_x86_64', lambda r: r.update(flags='-ODebug -mcpu=baseline'))
        self.assertRejects('do not select -ODebug and the stage2_x86_64 backend')

    def test_stage2_only_on_x86_64(self):
        self.edit('Debug', 'stage2_x86_64', lambda r: r.update(target='aarch64-macos'))
        self.assertRejects('only generates x86_64 code')

    def test_run_of_a_changed_translation_needs_its_own(self):
        entry = {'zig_version': '0.16.0', 'target': 'x86_64-linux', 'mode': 'Debug', 'example': 'floatops',
                 'reason': 'r'}
        self.data['mode_translations'].append(entry)
        self.edit('Debug', 'llvm', lambda r: r.update(own_translations=['floatops']))
        self.assertEqual(self.errors(), [])
        self.edit('Debug', 'llvm', lambda r: r.update(own_translations=[]))
        self.assertRejects('does not compare floatops with the Debug translation')

    def test_mode_translations_are_required_and_safe(self):
        entry = self.data['mode_translations'][0]
        for change in ({'mode': 'ReleaseFast'}, {'target': 'wasm32-wasi'}, {'reason': ''}):
            with self.subTest(change=change):
                self.data['mode_translations'] = [entry | change]
                self.assertRejects('must have the fields')
        del self.data['mode_translations']
        self.assertRejects('mode_translations: must be a list')

    def test_unexplained_skipped_example(self):
        self.edit('Debug', 'stage2_x86_64', lambda r: r.update(excluded_examples=[]))
        self.assertRejects('every example left out of the run must be listed')

    def test_fast_math_in_tested_sources(self):
        (self.root / 'examples').mkdir(exist_ok=True)
        (self.root / 'examples/fm.zig').write_text('comptime { @setFloatMode(.optimized); }\n')
        self.assertRejects('fast-math needs separate treatment')

    def test_pin_violations_and_incomplete_runs(self):
        self.edit('Debug', 'llvm', lambda r: r.update(pin_violations=1))
        self.assertRejects('has pin violations')


if __name__ == '__main__':
    unittest.main()
