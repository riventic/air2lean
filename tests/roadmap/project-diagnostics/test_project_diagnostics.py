"""Bounded mocks only: never execute the AIR translator, Lean, Zig or Lake."""
import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.dont_write_bytecode = True
SCRIPTS = Path(__file__).resolve().parents[3] / 'scripts'
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location('project_diagnostics', SCRIPTS / 'project-diagnostics.py')
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
project = adapter.project


def diagnostic(file, code='JSON_SYNTAX', phase='decode', category='malformed_input', chain=()):
    return dict(code=code, phase=phase, category=category, message='display only', message_truncated=False,
        file=file, function=None, anchor={'id_space': 'unavailable', 'instruction': None, 'type': None,
        'global': None, 'nearest_dbg_line': None}, source_span=None, source_span_status='unavailable_in_AIR',
        dependency_chain=list(chain), dependency_scope=adapter.DEPENDENCIES,
        prerequisites=[], first_error_in_unit=True, fatal=True)


def receipt(files, diagnostics=(), truncated=False, limit=256, unit_limit=64):
    items = list(diagnostics)
    capped = [dict(file=sorted(files)[0] if files else '', dropped=1)] if truncated else []
    return dict(schema=2, kind=adapter.KIND, status='rejected' if items or truncated else 'checked',
        complete=not items and not truncated, truncated=truncated, diagnostic_limit=limit,
        diagnostics_observed=len(items) + int(truncated),
        diagnostic_payload_bytes=sum(adapter.lean_compact_size(d) for d in items),
        caps=dict(adapter.CAPS, diagnostics=limit, diagnostics_per_unit=unit_limit), capped_units=capped,
        diagnostics=items, files=[dict(file=f, function='unit', normalized=True,
        structure_valid=True, local_check='passed') for f in files],
        scope='selected AIR validation; first error within opaque prerequisite units',
        proof_status='not_run', runtime_outcomes='not_observed', source_correspondence='not_attested',
        dependency_completeness='not_attested; direct normalized calls and explicit spawn workers only')


class AdapterTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='air2lean-diagnostic-mock-')
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.tool = self.base / 'producer'
        self.tool.write_text('hashed mock identity; never executed')
        self.air = dict(schema=11, zig_version='0.16.0', name='unit', body=[])
        (self.base / 'air.json').write_text(json.dumps(self.air))
        (self.base / 'profile.json').write_text(json.dumps(dict(name='legacy-abi64-le', zig_version='0.16.0')))
        for name in ('source.zig', 'patch', 'runtime', 'toolchain', 'contract'):
            (self.base / name).write_text('evidence')
        self.root = dict(id='first', function='unit', air=['air.json'], namespace='Unit', prefix='',
                         contracts=['contract'], goals=[], assumptions=[], exclusions=[])
        self.manifest = dict(schema=1, profile='profile.json', float_semantics='ieee',
            source_closure=['source.zig'], components=dict(compiler_patch=['patch'], runtime=['runtime'],
            toolchain=['toolchain']), allowed_assumptions=[], roots=[self.root])
        self.path = self.base / 'project.json'
        self.save()
        self.calls = []
        self.patch = mock.patch.object(project, 'git_state', return_value=dict(revision=None, dirty=None, reason='offline mock'))
        self.patch.start()
        self.addCleanup(self.patch.stop)

    def save(self):
        self.path.write_text(json.dumps(self.manifest))

    def runner(self, argv, cwd, limits):
        self.assertEqual(argv[1], '--diagnostics-json')
        self.assertEqual(argv[3:], ['--profile', 'legacy-abi64-le', '--diagnostic-limit', '256',
                                   '--unit-diagnostic-limit', '64', '--spawn-policy', self.manifest.get('spawn_policy', 'available')])
        self.assertNotIn('-o', argv)
        files = sorted((cwd / 'air').glob('*.json'))
        self.calls.append((cwd.name, [p.read_bytes() for p in files]))
        result = receipt([str(p) for p in files])
        for source in files:
            try:
                json.loads(source.read_bytes())
            except ValueError:
                result = receipt([str(p) for p in files], [diagnostic(str(source))])
                break
        raw = json.dumps(result).encode()
        return dict(returncode=0 if result['status'] == 'checked' else 1, stdout=raw, stderr=b'', failure=None)

    def check(self, runner=None):
        return adapter.check_project(self.path, self.tool, 256, runner or self.runner)[0]

    def test_spawn_policies_forward_without_changing_producer_schema(self):
        for policy in (None, 'available', 'fallible'):
            with self.subTest(policy=policy):
                if policy is None:
                    self.manifest.pop('spawn_policy', None)
                else:
                    self.manifest['spawn_policy'] = policy
                self.save()
                result = self.check()
                expected = 'available' if policy is None else policy
                self.assertEqual(result['evidence']['spawn_policy'], expected)
                checked = result['root_checks'][0]
                self.assertEqual(checked['execution']['argv'][-2:], ['--spawn-policy', expected])
                self.assertNotIn('spawn_policy', checked['producer'])
                self.assertEqual(checked['producer']['schema'], 2)
                self.assertEqual(result['proof_status'], 'not_run')
                self.assertEqual(result['runtime_outcomes'], 'not_observed')
                self.assertEqual(result['source_correspondence'], 'not_attested')
                self.assertFalse(list(self.base.rglob('Gen.lean')))

    def test_invalid_spawn_policy_prevents_producer_invocation(self):
        self.manifest['spawn_policy'] = 'best-effort'
        self.save()
        with self.assertRaises(project.Invalid):
            self.check()
        self.assertEqual(self.calls, [])

    def test_success_preserves_evidence_and_never_emits(self):
        report = self.check()
        self.assertEqual(report['status'], 'checked')
        self.assertTrue(report['complete'])
        self.assertEqual(report['root_checks'][0]['producer']['files'][0]['file'], 'air.json')
        self.assertEqual(report['root_checks'][0]['path_map'][0]['staged'], '000000.json')
        self.assertEqual(report['translator']['sha256'], project.digest(self.tool.read_bytes()))
        for name in project.input_names(self.manifest):
            self.assertEqual(report['evidence']['files']['input/' + name]['sha256'],
                             project.digest((self.base / name).read_bytes()))
        self.assertTrue(all(s['status'] == 'not_run' for s in report['evidence']['roots'][0]['stages'].values()))
        self.assertEqual(report['proof_status'], 'not_run')
        self.assertFalse(list(self.base.rglob('Gen.lean')))

    def test_readable_malformed_unit_does_not_stop_sibling(self):
        (self.base / 'bad.json').write_bytes(b'{')
        self.root['air'] = ['bad.json']
        self.root['function'] = 'unknown'
        self.manifest['roots'].append(dict(self.root, id='sibling', air=['air.json'], function='unit'))
        self.save()
        report = self.check()
        self.assertEqual([c[0] for c in self.calls], ['first', 'sibling'])
        self.assertEqual(self.calls[0][1], [b'{'])
        self.assertEqual([r['status'] for r in report['root_checks']], ['rejected', 'checked'])
        bad = report['root_checks'][0]
        self.assertEqual(bad['producer']['diagnostics'][0]['file'], 'bad.json')
        self.assertEqual(bad['preflight'][0]['stage'], 'import')
        self.assertFalse(report['complete'])

    def test_missing_dependency_blocks_closure_but_not_independent_root(self):
        self.root['air'].append('missing.json')
        self.manifest['roots'].append(dict(self.root, id='sibling', air=['air.json']))
        self.save()
        report = self.check()
        self.assertEqual([r['status'] for r in report['root_checks']], ['blocked', 'checked'])
        self.assertEqual([c[0] for c in self.calls], ['sibling'])
        self.assertIn('AIR_UNAVAILABLE', [d['code'] for d in report['root_checks'][0]['preflight']])

    def test_typed_dependency_chain_and_anchors_retained(self):
        def runner(argv, cwd, limits):
            source = str(cwd / 'air' / '000000.json')
            d = diagnostic(source, 'CALLEE_BLOCKED', 'program', 'validation_failure', ['unit', 'mid', 'bad'])
            d['anchor'] = {'id_space': 'canonical', 'instruction': 42, 'type': None, 'global': None, 'nearest_dbg_line': 7}
            r = receipt([source], [d])
            return dict(returncode=1, stdout=json.dumps(r).encode(), stderr=b'', failure=None)
        result = self.check(runner)['root_checks'][0]['producer']['diagnostics'][0]
        self.assertEqual(result['dependency_chain'], ['unit', 'mid', 'bad'])
        self.assertEqual(result['anchor']['id_space'], 'canonical')
        self.assertEqual(result['anchor']['instruction'], 42)
        self.assertIsNone(result['source_span'])

    def test_profile_schema_and_import_boundaries(self):
        for document, stage in [(dict(self.air, schema=True), 'schema'),
                                (dict(self.air, zig_version='0.15.2'), 'profile')]:
            (self.base / 'air.json').write_text(json.dumps(document))
            report = self.check()
            self.assertEqual(report['root_checks'][0]['status'], 'rejected')
            self.assertEqual(report['root_checks'][0]['preflight'][0]['stage'], stage)
        (self.base / 'profile.json').write_text('{')
        self.calls.clear()
        report = self.check()
        self.assertEqual(report['root_checks'][0]['status'], 'blocked')
        self.assertFalse(self.calls)
        self.assertIn('PROJECT_PROFILE', [d['code'] for d in report['root_checks'][0]['preflight']])

    def test_declared_root_absent_cannot_pass(self):
        self.root['function'] = 'not_in_air'
        self.save()
        r = self.check()['root_checks'][0]
        self.assertEqual(r['status'], 'rejected')
        self.assertIn('PROJECT_ROOT', [d['code'] for d in r['preflight']])

    def test_shared_source_import_failure_retains_air_check_and_hashes(self):
        (self.base / 'source.zig').unlink()
        report = self.check()
        self.assertEqual(report['root_checks'][0]['status'], 'rejected')
        self.assertEqual(len(self.calls), 1)
        self.assertNotIn('input/source.zig', report['evidence']['files'])
        self.assertIn('input/air.json', report['evidence']['files'])

    def test_count_truncation_preserves_rejection(self):
        def runner(argv, cwd, limits):
            r = receipt([str(cwd / 'air' / '000000.json')], truncated=True)
            return dict(returncode=1, stdout=json.dumps(r).encode(), stderr=b'', failure=None)
        report = self.check(runner)
        self.assertTrue(report['truncated'])
        self.assertFalse(report['complete'])
        self.assertEqual(report['status'], 'rejected')

    def test_full_inventory_and_dependency_chain_beyond_256_files(self):
        air_dir = self.base / 'selected'
        mapping = {str(air_dir / f'{i:06}.json'): f'f{i:03}.json' for i in range(300)}
        chain = [f'f{i:03}' for i in range(300)] + ['missing']
        blocker = diagnostic(next(reversed(mapping)), 'CALLEE_MISSING', 'program', 'validation_failure', chain)
        for code, items in [(0, []), (1, [blocker])]:
            report = receipt(mapping, items)
            parsed = adapter.validate_receipt(json.dumps(report).encode(), code, mapping, air_dir, 256)
            self.assertEqual([f['file'] for f in parsed['files']], list(mapping.values()))
            if items:
                self.assertEqual(parsed['diagnostics'][0]['dependency_chain'], chain)
            report['files'] = report['files'][:256]
            with self.assertRaisesRegex(ValueError, 'incomplete or reordered'):
                adapter.validate_receipt(json.dumps(report).encode(), code, mapping, air_dir, 256)

    def test_invalid_protocol_controls(self):
        air_dir = self.base / 'selected'
        mapping = {str(air_dir / '000000.json'): 'air.json'}
        good = receipt(mapping)
        bads = [dict(good, schema=True), dict(good, schema=1), dict(good, proof_status='proved'),
                dict(good, caps=dict(good['caps'], diagnostics_per_unit=65)),
                dict(good, capped_units=[dict(file=next(iter(mapping)), dropped=1)]),
                dict(good, diagnostics_observed=1), dict(good, diagnostic_payload_bytes=1024 * 1024 + 1),
                dict(good, truncated=True), dict(good, files=[]), dict(good, unexpected=1)]
        d = diagnostic(next(iter(mapping)))
        span = dict(file='src/main.zig', module='root', line=12, column=5)
        for field, value in [('code', 'NEW_UNREVIEWED'), ('phase', 'proof'), ('source_span', {}),
                             ('source_span', span), ('fatal', None),
                             ('file', '/different/path'), ('message', 'x' * 2049)]:
            mutated = dict(d, **{field: value})
            bads.append(receipt(mapping, [mutated]))
        for status, bad_span in [('statement', dict(span, line=0)), ('declaration', span),
                                 ('statement', dict(span, column=0)), ('unavailable_in_AIR', span),
                                 ('exact', span), ('statement', dict(span, file=''))]:
            bads.append(receipt(mapping, [dict(d, source_span=bad_span, source_span_status=status)]))
        overfull = receipt(mapping, [d, d])
        bads.append(overfull)
        for r in bads:
            with self.subTest(r=r), self.assertRaises((ValueError, TypeError)):
                adapter.validate_receipt(json.dumps(r).encode(), 0 if r['status'] == 'checked' else 1,
                                         mapping, air_dir, 256, 1 if r is overfull else 64)
        for status, good_span in [('statement', span), ('statement', dict(span, column=None)),
                                  ('declaration', dict(span, column=None))]:
            r = receipt(mapping, [dict(d, source_span=good_span, source_span_status=status)])
            parsed = adapter.validate_receipt(json.dumps(r).encode(), 1, mapping, air_dir, 256)
            self.assertEqual(parsed['diagnostics'][0]['source_span'], good_span)
        understated = receipt(mapping, [d])
        understated['diagnostic_payload_bytes'] = 1
        with self.assertRaisesRegex(ValueError, 'retained diagnostic payload'):
            adapter.validate_receipt(json.dumps(understated).encode(), 1, mapping, air_dir, 256)
        with self.assertRaises(ValueError):
            adapter.validate_receipt(json.dumps(good).encode(), 1, mapping, air_dir, 256)
        for raw in [b'{', b'{"schema":1,"schema":1}', b'\xff']:
            with self.assertRaises((ValueError, UnicodeError)):
                adapter.validate_receipt(raw, 1, mapping, air_dir, 256)

    def test_protocol_error_continues_sibling(self):
        self.manifest['roots'].append(dict(self.root, id='sibling'))
        self.save()
        def runner(argv, cwd, limits):
            if cwd.name == 'first':
                return dict(returncode=0, stdout=b'{}', stderr=b'', failure=None)
            return self.runner(argv, cwd, limits)
        report = self.check(runner)
        self.assertEqual([r['status'] for r in report['root_checks']], ['error', 'checked'])
        self.assertEqual(report['root_checks'][0]['preflight'][-1]['stage'], 'protocol')

    def test_exit_stderr_and_timeout_failure_honesty(self):
        for patch in [dict(returncode=7), dict(stderr=b'unstructured failure'), dict(failure='CHECK_TIMEOUT')]:
            def runner(argv, cwd, limits):
                result = self.runner(argv, cwd, limits)
                result.update(patch)
                return result
            record = self.check(runner)['root_checks'][0]
            self.assertEqual(record['status'], 'error')
            self.assertFalse(record['complete'])

    def test_normalized_reports_deterministic_except_raw_receipt_hash(self):
        first, second = self.check(), self.check()
        for report in (first, second):
            for root in report['root_checks']:
                root['execution'].pop('stdout_sha256')
        self.assertEqual(first, second)

    def test_atomic_no_clobber_and_input_preservation(self):
        destination = self.base / 'report.json'
        destination.write_text('KEEP')
        before = self.path.read_bytes()
        stdout, stderr = io.StringIO(), io.StringIO()
        real_check = adapter.check_project
        def offline(*args, **kwargs):
            return real_check(*args, runner=self.runner, **kwargs)
        with mock.patch.object(adapter, 'check_project', side_effect=offline), \
             mock.patch.object(adapter.signal, 'signal'), contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            result = adapter.main(['check', str(self.path), '--translator', str(self.tool), '--out', str(destination)])
        self.assertEqual(result, 2)
        self.assertEqual(stdout.getvalue(), '')
        self.assertEqual(destination.read_text(), 'KEEP')
        self.assertEqual(self.path.read_bytes(), before)
        self.assertFalse(list(self.base.glob('Gen.lean')))

    def test_report_input_overlap_rejected_before_producer(self):
        with mock.patch.object(adapter, 'check_project') as checker, mock.patch.object(adapter.signal, 'signal'), \
             contextlib.redirect_stderr(io.StringIO()):
            rc = adapter.main(['check', str(self.path), '--translator', str(self.tool), '--out', str(self.path)])
        self.assertEqual(rc, 2)
        checker.assert_not_called()

    def test_changed_producer_not_attested(self):
        def runner(argv, cwd, limits):
            result = self.runner(argv, cwd, limits)
            self.tool.write_text('changed')
            return result
        with self.assertRaisesRegex(ValueError, 'translator changed'):
            self.check(runner)

    def test_project_receipt_budget_skips_remaining_roots(self):
        self.manifest['roots'].append(dict(self.root, id='sibling'))
        self.manifest['limits'] = dict(max_total_output_bytes=1)
        self.save()
        def runner(argv, cwd, limits):
            return dict(returncode=1, stdout=b'x', stderr=b'', failure='CHECK_OUTPUT_LIMIT')
        report = self.check(runner)
        self.assertEqual(report['root_checks'][1]['status'], 'not_run')
        self.assertTrue(report['root_checks'][1]['truncated'])
        self.assertFalse(report['complete'])

    def test_directory_failure_is_typed_producer_evidence(self):
        def runner(argv, cwd, limits):
            d = diagnostic(None, 'INPUT_READ', 'input', 'io_failure')
            r = receipt([], [d])
            return dict(returncode=1, stdout=json.dumps(r).encode(), stderr=b'', failure=None)
        r = self.check(runner)['root_checks'][0]
        self.assertEqual(r['status'], 'rejected')
        self.assertEqual(r['producer']['diagnostics'][0]['code'], 'INPUT_READ')
        self.assertFalse(r['complete'])

    def test_retained_payload_bound_is_checked_independently(self):
        air = self.base / 'air'
        mapping = {str(air / '000000.json'): 'air.json'}
        d = diagnostic(next(iter(mapping)))
        d['message'] = 'x' * 1024
        r = receipt(mapping, [d] * 1100, limit=4096, unit_limit=4096)
        r.update(diagnostic_payload_bytes=1)
        with self.assertRaisesRegex(ValueError, 'retained diagnostic payload'):
            adapter.validate_receipt(json.dumps(r).encode(), 1, mapping, air, 4096, 4096)

    def test_successful_atomic_receipt_matches_stdout(self):
        destination = self.base / 'receipt.json'
        stdout, stderr = io.StringIO(), io.StringIO()
        real_check = adapter.check_project
        def offline(*args, **kwargs):
            return real_check(*args, runner=self.runner, **kwargs)
        with mock.patch.object(adapter, 'check_project', side_effect=offline), \
             mock.patch.object(adapter.signal, 'signal'), contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            status = adapter.main(['check', str(self.path), '--translator', str(self.tool), '--out', str(destination)])
        self.assertEqual(status, 0, stderr.getvalue())
        self.assertEqual(destination.read_bytes(), stdout.getvalue().encode())
        self.assertFalse(list(self.base.rglob('Gen.lean')))

    def test_lean_compact_control_and_unicode_size_vectors(self):
        vectors = [('"', b'"\\\""'), ('\\', b'"\\\\"'), ('\n', b'"\\n"'),
                   ('\r', b'"\\r"'), ('\t', b'"\\u0009"'), ('\b', b'"\\u0008"'),
                   ('\f', b'"\\u000c"'), ('\x00', b'"\\u0000"'),
                   ('\x1f', b'"\\u001f"'), ('😀', b'"\xf0\x9f\x98\x80"'),
                   (r'\t', b'"\\\\t"'), (r'\u0009', b'"\\\\u0009"')]
        for decoded, encoded in vectors:
            with self.subTest(decoded=repr(decoded)):
                self.assertEqual(adapter.lean_compact_size(decoded), len(encoded))
        value = {'a': [None, True, False, 12], 'empty': {}}
        self.assertEqual(adapter.lean_compact_size(value), len(b'{"a":[null,true,false,12],"empty":{}}'))
        for invalid in [-1, 1.0, float('nan'), {'a': -1}, {1: None}, ('tuple',), '\ud800', '\udfff']:
            with self.subTest(invalid=repr(invalid)), self.assertRaises(ValueError):
                adapter.lean_compact_size(invalid)

    def test_control_receipt_literal_backslashes_and_emoji(self):
        air = self.base / 'air'
        mapping = {str(air / '000000.json'): 'air.json'}
        for message in ['\t\b\f\n\r\x00\x1f😀', r'\t\b\f\u0009', '"\\😀']:
            d = diagnostic(next(iter(mapping)))
            d['message'] = message
            r = receipt(mapping, [d])
            python_bytes = len(json.dumps(d, ensure_ascii=False, separators=(',', ':')).encode())
            extra = 4 * sum(message.count(control) for control in ('\t', '\b', '\f'))
            self.assertEqual(r['diagnostic_payload_bytes'], python_bytes + extra)
            parsed = adapter.validate_receipt(json.dumps(r).encode(), 1, mapping, air, 256)
            self.assertEqual(parsed['diagnostics'][0]['message'], message)
            r['diagnostic_payload_bytes'] += 1
            with self.assertRaisesRegex(ValueError, 'retained diagnostic payload'):
                adapter.validate_receipt(json.dumps(r).encode(), 1, mapping, air, 256)
        for invalid in ['\ud800', '\udfff']:
            d['message'] = invalid
            r = receipt(mapping)
            r.update(status='rejected', complete=False, diagnostics=[d], diagnostics_observed=1)
            with self.assertRaises(ValueError):
                adapter.validate_receipt(json.dumps(r).encode(), 1, mapping, air, 256)
        r = receipt(mapping)
        r['files'][0]['normalized'] = 1
        with self.assertRaises(ValueError):
            adapter.validate_receipt(json.dumps(r).encode(), 0, mapping, air, 256)

    def test_interruption_preserves_prior_receipt(self):
        destination = self.base / 'receipt.json'
        destination.write_text('KEEP')
        stdout, stderr = io.StringIO(), io.StringIO()
        real_check = adapter.check_project
        def cancelled(argv, cwd, limits):
            raise KeyboardInterrupt
        def offline(*args, **kwargs):
            return real_check(*args, runner=cancelled, **kwargs)
        with mock.patch.object(adapter, 'check_project', side_effect=offline), \
             mock.patch.object(adapter.signal, 'signal'), contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            rc = adapter.main(['check', str(self.path), '--translator', str(self.tool), '--out', str(destination)])
        self.assertEqual(rc, 130)
        self.assertEqual(destination.read_text(), 'KEEP')
        self.assertEqual(stdout.getvalue(), '')
        self.assertEqual(json.loads(stderr.getvalue())['diagnostics'][0]['code'], 'CANCELLED')

    def test_unfinished_self_expiring_mock_descendant_is_cancelled(self):
        marker = self.base / 'late'
        child = 'import time,pathlib;time.sleep(2);pathlib.Path(' + repr(str(marker)) + ').write_text("late")'
        parent = 'import subprocess,sys;subprocess.Popen([sys.executable,"-c",' + repr(child) + '])'
        result = adapter.invoke([sys.executable, '-c', parent], self.base,
                                dict(project.LIMITS, timeout_seconds=3, max_output_bytes=1024))
        self.assertEqual(result['failure'], 'CHECK_DESCENDANTS')
        time.sleep(2.1)
        self.assertFalse(marker.exists())

    def test_bounded_python_mock_runner_timeout_and_output(self):
        limits = dict(project.LIMITS, timeout_seconds=1, max_output_bytes=1024)
        result = adapter.invoke([sys.executable, '-c', 'import time;time.sleep(2)'], self.base, limits)
        self.assertEqual(result['failure'], 'CHECK_TIMEOUT')
        result = adapter.invoke([sys.executable, '-c', 'print("x"*4096)'], self.base, limits)
        self.assertIsNotNone(result['failure'])
        self.assertLessEqual(len(result['stdout']) + len(result['stderr']), 1024)

    def test_a_group_that_answers_eperm_is_stopped_not_a_crash(self):
        # macOS answers EPERM to killpg for a group that only zombies are left in (gate of #936).
        real = os.killpg
        def eperm(pid, sig):
            real(pid, sig)
            raise PermissionError(1, 'Operation not permitted')
        limits = dict(project.LIMITS, timeout_seconds=1, max_output_bytes=1024)
        with mock.patch.object(os, 'killpg', side_effect=eperm):
            result = adapter.invoke([sys.executable, '-c', 'import time;time.sleep(30)'], self.base, limits)
            self.assertEqual(result['failure'], 'CHECK_TIMEOUT')
            parent = 'import subprocess,sys;subprocess.Popen([sys.executable,"-c","import time;time.sleep(30)"])'
            result = adapter.invoke([sys.executable, '-c', parent], self.base, limits)
            self.assertEqual(result['failure'], 'CHECK_DESCENDANTS')  # a member answering EPERM is still a member

    def test_shared_air_decoded_once_and_schema_independent_of_name(self):
        self.manifest['roots'].append(dict(self.root, id='sibling'))
        self.air.pop('name')
        self.air.update(schema=12, zig_version='0.15.2', profile=None)
        raw = json.dumps(self.air).encode()
        (self.base / 'air.json').write_bytes(raw)
        self.save()
        with mock.patch.object(project, 'bounded_json', wraps=project.bounded_json) as parsed:
            report = self.check()
        self.assertEqual(sum(call.args[0] == raw for call in parsed.call_args_list), 1)
        for record in report['root_checks']:
            self.assertEqual([d['code'] for d in record['preflight']],
                             ['AIR_PROFILE', 'AIR_PROFILE', 'PROJECT_ROOT'])
            self.assertEqual([d['message'] for d in record['preflight'][:2]],
                ['AIR version/endian differs from manifest profile',
                 'profiled AIR cannot use a legacy manifest profile'])
        self.assertEqual([d['message'] for d in report['evidence']['diagnostics'] if d['code'] == 'AIR_JSON'],
                         ['AIR must be an object with a function name'] * 2)

    def test_boundary_schema_and_profile_none_keep_validation_order(self):
        self.air.update(schema=True, zig_version='different')
        (self.base / 'air.json').write_text(json.dumps(self.air))
        first = self.check()['root_checks'][0]
        self.assertEqual([d['code'] for d in first['preflight']], ['AIR_SCHEMA'])
        self.air['schema'] = 11
        (self.base / 'air.json').write_text(json.dumps(self.air))
        (self.base / 'profile.json').write_bytes(b'{')
        second = self.check()['root_checks'][0]
        self.assertEqual([d['code'] for d in second['preflight']], ['PROJECT_PROFILE'])
        self.assertEqual(second['status'], 'blocked')

    def test_profile_shape_and_version_errors_are_both_observed(self):
        profile = dict(name='abi64-le-v1', target_triple='x86_64-linux-gnu', pointer_bits=64,
            endian='little', abi='gnu', zig_version='0.16.0', backend='stage2_llvm', cpu='baseline',
            features=[], build_mode='ReleaseSafe', float_mode='per-instruction', error_set_bits=16,
            error_layout='type-table', export_stage='analyzed-air', error_tracing=False)
        raw = json.dumps(dict(self.air, schema=12, zig_version='wrong', profile={})).encode()
        summary = project.summarize_air(raw, profile, project.LIMITS, include_boundary=True)
        observed = adapter.preflight_air({'air.json': summary[3]})['air.json']
        self.assertEqual([d['code'] for d in observed], ['AIR_PROFILE', 'AIR_PROFILE'])
        self.assertEqual(summary[2][-1][1], 'AIR zig_version differs from declared profile')
        self.assertIn('expected object', observed[1]['message'])

    def test_mapping_occurs_in_owned_receipt_only_after_validation(self):
        air = self.base / 'air'
        source = str(air / '000000.json')
        mapping = {source: 'air.json'}
        d = diagnostic(source)
        d['message'] = 'failure at ' + str(air)
        owned = receipt(mapping, [d])
        raw = json.dumps(owned).encode()
        counters = owned['diagnostic_payload_bytes'], owned['diagnostics_observed']
        with mock.patch.object(project, 'bounded_json', return_value=owned):
            mapped = adapter.validate_receipt(raw, 1, mapping, air, 256)
        self.assertIs(mapped, owned)
        self.assertEqual((mapped['diagnostic_payload_bytes'], mapped['diagnostics_observed']), counters)
        self.assertEqual(mapped['diagnostics'][0]['file'], 'air.json')
        self.assertEqual(mapped['diagnostics'][0]['message'], 'failure at ${SELECTED_AIR}')
        invalid = receipt(mapping, [diagnostic(source)])
        invalid['diagnostic_payload_bytes'] += 1
        before = copy.deepcopy(invalid)
        with mock.patch.object(project, 'bounded_json', return_value=invalid), self.assertRaises(ValueError):
            adapter.validate_receipt(json.dumps(invalid).encode(), 1, mapping, air, 256)
        self.assertEqual(invalid, before)

    def test_shared_runner_keeps_raw_streams_and_legacy_replacement_decode(self):
        argv = [sys.executable, '-c', 'import os;os.write(1,b"\\xffout");os.write(2,b"\\xfeerr")']
        limits = dict(project.LIMITS, timeout_seconds=2, max_output_bytes=1024)
        separate = adapter.invoke(argv, self.base, limits)
        self.assertEqual(separate, dict(returncode=0, stdout=b'\xffout', stderr=b'\xfeerr', failure=None))
        merged = project.run_translation(argv, self.base, limits)
        self.assertEqual(merged, dict(status='passed', code='TRANSLATION_OK', returncode=0,
                                    message='\ufffdout\ufffderr', argv=argv))

    def test_shared_runner_combined_cap_applies_to_two_individually_bounded_streams(self):
        argv = [sys.executable, '-c', 'import os;os.write(1,b"a"*1024);os.write(2,b"b"*1024)']
        result = adapter.invoke(argv, self.base, dict(project.LIMITS, timeout_seconds=2, max_output_bytes=1536))
        self.assertEqual(result['failure'], 'CHECK_OUTPUT_LIMIT')
        self.assertEqual(result['stdout'], b'a' * 1024)
        self.assertEqual(result['stderr'], b'b' * 512)


if __name__ == '__main__':
    unittest.main()
