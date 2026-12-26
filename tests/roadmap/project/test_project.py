import importlib.util
import contextlib
import copy
import io
import json
import os
import py_compile
from pathlib import Path
import signal
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[3] / 'scripts' / 'project.py'
spec = importlib.util.spec_from_file_location('project', SCRIPT)
project = importlib.util.module_from_spec(spec)
spec.loader.exec_module(project)


class ProjectTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        for name in ('source.zig', 'patch.zig', 'runtime.lean', 'toolchain', 'contract.lean'):
            (self.base / name).write_text('declared input\n')
        (self.base / 'profile.json').write_text(json.dumps({'name': 'legacy-abi64-le', 'zig_version': '0.16.0'}))
        self.air = {'schema': 11, 'name': 'example.root', 'zig_version': '0.16.0', 'body': []}
        (self.base / 'air.json').write_text(json.dumps(self.air))
        self.manifest = {'schema': 1, 'profile': 'profile.json', 'float_semantics': 'ieee', 'source_closure': ['source.zig'],
                         'components': {'compiler_patch': ['patch.zig'], 'runtime': ['runtime.lean'], 'toolchain': ['toolchain']},
                         'allowed_assumptions': ['allocator-policy'],
                         'roots': [{'id': 'root', 'function': 'example.root', 'air': ['air.json'],
                                    'namespace': 'Example', 'prefix': 'example.', 'contracts': ['contract.lean'],
                                    'goals': [{'theorem': 'Example.root_spec', 'strength': 'partial_correctness', 'domain': 'all u32 inputs'}],
                                    'assumptions': ['allocator-policy'], 'exclusions': ['backend correspondence unqualified']}]}
        self.path = self.base / 'project.json'
        self.save()
        self.translator = self.base / 'translator with spaces'
        self.mock("import pathlib,sys\npathlib.Path(sys.argv[sys.argv.index('-o')+1]).write_text('namespace Example\\nend Example\\n')")

    def save(self):
        self.path.write_text(json.dumps(self.manifest))

    def mock(self, code):
        self.translator.write_text('#!' + sys.executable + '\n' + code + '\n')
        self.translator.chmod(0o755)

    def cli(self, command='report', *args):
        return subprocess.run([sys.executable, str(SCRIPT), command, str(self.path), *map(str, args)],
                              capture_output=True, text=True, timeout=15)

    def test_report_is_not_proof_or_export(self):
        result = self.cli()
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        root = report['roots'][0]
        self.assertEqual(root['input_validation']['status'], 'passed')
        self.assertTrue(all(root['stages'][s]['status'] == 'not_run' for s in project.STAGES))
        self.assertEqual(root['outcomes']['exact_match'], 0)
        self.assertEqual(root['outcomes']['proof_exclusion'], 1)

    def test_translation_and_stale_hashes(self):
        artifact = self.base / 'artifact'
        result = self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue((artifact / 'root' / 'Gen.lean').is_file())
        self.assertFalse((artifact / 'root' / 'air').exists())
        self.assertEqual(self.cli('verify', '--artifact', artifact).returncode, 0)
        (self.base / 'source.zig').write_text('edited')
        self.assertEqual(self.cli('verify', '--artifact', artifact).returncode, 2)

    def test_tampered_generated_file(self):
        artifact = self.base / 'artifact'
        self.cli('translate', '--translator', self.translator, '--out', artifact)
        (artifact / 'root' / 'Gen.lean').write_text('changed')
        self.assertEqual(self.cli('verify', '--artifact', artifact).returncode, 2)

    def test_immutable_existing_output(self):
        artifact = self.base / 'artifact'
        artifact.mkdir()
        old = artifact / 'sentinel'
        old.write_text('previous verified result')
        self.assertEqual(self.cli('translate', '--translator', self.translator, '--out', artifact).returncode, 2)
        self.assertEqual(old.read_text(), 'previous verified result')

    def test_failed_translation_never_publishes(self):
        self.mock("import pathlib,sys\npathlib.Path(sys.argv[sys.argv.index('-o')+1]).write_text('partial')\nsys.exit(7)")
        artifact = self.base / 'artifact'
        result = self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.assertEqual(result.returncode, 1)
        self.assertFalse(artifact.exists())
        self.assertFalse(list(self.base.glob('.air2lean-*')))
        self.assertEqual(json.loads(result.stdout)['diagnostics'][0]['code'], 'TRANSLATION_FAILED')

    def test_independent_root_failures_collected(self):
        root = dict(self.manifest['roots'][0], id='second')
        self.manifest['roots'].append(root)
        self.save()
        self.mock("import sys\nprint('subset blocker')\nsys.exit(1)")
        result = self.cli('translate', '--translator', self.translator, '--out', self.base / 'artifact')
        report = json.loads(result.stdout)
        self.assertEqual([d['root'] for d in report['diagnostics']], ['root', 'second'])

    def test_independent_malformed_air(self):
        (self.base / 'bad.json').write_text('{')
        (self.base / 'bad2.json').write_text('{')
        self.manifest['roots'][0]['air'] += ['bad.json', 'bad2.json']
        self.save()
        report = json.loads(self.cli().stdout)
        self.assertEqual([d['path'] for d in report['diagnostics']], ['bad.json', 'bad2.json'])

    def test_timeout_and_no_publication(self):
        self.manifest['limits'] = {'timeout_seconds': 1}
        self.save()
        self.mock('import time\ntime.sleep(5)')
        artifact = self.base / 'artifact'
        result = self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(json.loads(result.stdout)['diagnostics'][0]['code'], 'TRANSLATION_TIMEOUT')
        self.assertFalse(artifact.exists())

    def test_sigterm_cancels_child(self):
        pidfile = self.base / 'child.pid'
        self.mock(f'import os,pathlib,time\npathlib.Path({str(pidfile)!r}).write_text(str(os.getpid()))\ntime.sleep(10)')
        artifact = self.base / 'artifact'
        child = subprocess.Popen([sys.executable, str(SCRIPT), 'translate', str(self.path),
                                  '--translator', str(self.translator), '--out', str(artifact)],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(lambda: child.kill() if child.poll() is None else None)
        deadline = time.monotonic() + 5
        while not pidfile.exists() and time.monotonic() < deadline:
            time.sleep(.02)
        self.assertTrue(pidfile.exists())
        child.send_signal(signal.SIGTERM)
        stdout, stderr = child.communicate(timeout=5)
        self.assertEqual(child.returncode, 130, stderr)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(pidfile.read_text()), 0)
        self.assertFalse(artifact.exists())
        self.assertFalse(list(self.base.glob('.air2lean-*')))

    def test_shell_metacharacters_are_literal(self):
        self.manifest['roots'][0]['prefix'] = '$(touch PWNED);`touch PWNED`'
        self.save()
        result = self.cli('translate', '--translator', self.translator, '--out', self.base / 'artifact')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((self.base / 'PWNED').exists())

    def test_no_clobber_report_and_explicit_overwrite(self):
        out = self.base / 'report.json'
        out.write_text('prior result')
        self.assertEqual(self.cli('report', '--out', out).returncode, 2)
        self.assertEqual(out.read_text(), 'prior result')
        self.assertEqual(self.cli('report', '--out', out, '--overwrite').returncode, 0)
        json.loads(out.read_text())

    def test_duplicate_keys_depth_and_invalid_numbers(self):
        for data in (b'{"a":1,"a":2}', b'[[[[]]]]', b'{"a":NaN}', b'{"a":1e309}'):
            with self.assertRaises((ValueError, project.Invalid)):
                project.bounded_json(data, dict(project.LIMITS, max_json_depth=3))
        self.assertEqual(project.bounded_json(b'{"a":"[[[[[["}', dict(project.LIMITS, max_json_depth=3)), {'a': '[[[[[['})

    def test_unknown_manifest_fields_and_boolean_limits(self):
        for value in ({'unknown': 1}, {'limits': {'max_json_depth': True}}, {'schema': True}):
            original = dict(self.manifest)
            self.manifest.update(value)
            self.save()
            self.assertEqual(self.cli().returncode, 2)
            self.manifest = original

    def test_assumption_allowlist(self):
        self.manifest['roots'][0]['assumptions'] = ['unlisted-axiom']
        self.save()
        self.assertEqual(self.cli().returncode, 2)

    def test_escape_and_symlink_rejected(self):
        for name in ('../elsewhere', '/tmp/source.zig'):
            self.manifest['source_closure'] = [name]
            self.save()
            self.assertEqual(self.cli().returncode, 1)
        outside = Path(self.temp.name).parent / (self.base.name + '-outside')
        outside.write_text('outside')
        self.addCleanup(lambda: outside.unlink(missing_ok=True))
        (self.base / 'linked').symlink_to(outside)
        self.manifest['source_closure'] = ['linked']
        self.save()
        self.assertEqual(self.cli().returncode, 1)

    def test_schema12_cannot_use_legacy_profile(self):
        self.air['schema'] = 12
        (self.base / 'air.json').write_text(json.dumps(self.air))
        self.assertEqual(self.cli().returncode, 1)

    def test_profile_conflicts_and_unsupported_export(self):
        self.air['zig_version'] = '0.15.2'
        self.air['body'] = [{'id': 1, 'tag': 'timer', 'unsupported': True}]
        (self.base / 'air.json').write_text(json.dumps(self.air))
        report = json.loads(self.cli().stdout)
        self.assertEqual([d['code'] for d in report['diagnostics']], ['AIR_EXPORT_UNSUPPORTED', 'AIR_JSON'])
        self.assertEqual(report['diagnostics'][0]['category'], 'unsupported_semantics')

    def test_input_and_output_caps(self):
        self.manifest['limits'] = {'max_output_bytes': 512}
        self.save()
        self.mock("import pathlib,sys\npathlib.Path(sys.argv[sys.argv.index('-o')+1]).write_bytes(b'x'*4096)")
        artifact = self.base / 'artifact'
        self.assertEqual(self.cli('translate', '--translator', self.translator, '--out', artifact).returncode, 1)
        self.assertFalse(artifact.exists())

    def test_nonregular_inputs_fail_without_blocking(self):
        fifo = self.base / 'fifo'
        os.mkfifo(fifo)
        with self.assertRaises(project.Invalid):
            project.read_bounded(fifo, 1024)
        result = self.cli('translate', '--translator', fifo, '--out', self.base / 'artifact')
        self.assertEqual(result.returncode, 2)

    def test_independent_roots_keep_independent_input_status(self):
        self.manifest['roots'].append(dict(self.manifest['roots'][0], id='second'))
        self.manifest['roots'][0]['air'] = ['missing.json']
        self.save()
        report = json.loads(self.cli().stdout)
        self.assertEqual([r['input_validation']['status'] for r in report['roots']], ['failed', 'passed'])

    def test_failed_partial_outputs_removed_between_roots(self):
        self.manifest['roots'].append(dict(self.manifest['roots'][0], id='second'))
        self.save()
        self.mock("import pathlib,sys\noutput=pathlib.Path(sys.argv[sys.argv.index('-o')+1])\nprint('previous-root-present=' + str((output.parent.parent / 'root').exists()))\noutput.write_text('partial')\nsys.exit(1)")
        result = self.cli('translate', '--translator', self.translator, '--out', self.base / 'artifact')
        report = json.loads(result.stdout)
        self.assertIn('previous-root-present=False', report['roots'][1]['stages']['translated']['message'])

    def test_aggregate_generated_budget_preserves_transaction(self):
        self.manifest['limits'] = {'max_total_output_bytes': 8192}
        self.manifest['roots'].append(dict(self.manifest['roots'][0], id='second'))
        self.save()
        self.mock("import pathlib,sys\npathlib.Path(sys.argv[sys.argv.index('-o')+1]).write_bytes(b'x'*5000)")
        artifact = self.base / 'artifact'
        result = self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.assertIn(result.returncode, (1, 2))
        self.assertFalse(artifact.exists())

    def test_file_and_root_counts_bounded(self):
        self.manifest['limits'] = {'max_files': 1}
        self.save()
        self.assertEqual(self.cli().returncode, 2)
        self.manifest['limits'] = {'max_roots': 1}
        self.manifest['roots'].append(dict(self.manifest['roots'][0], id='second'))
        self.save()
        self.assertEqual(self.cli().returncode, 2)

    def test_translator_hash_is_verified(self):
        artifact = self.base / 'artifact'
        self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.mock('import sys\nsys.exit(0)')
        self.assertEqual(self.cli('verify', '--artifact', artifact).returncode, 2)

    def test_strict_profile_shape(self):
        for value in ({'name': 'new-target'}, [1], {'x': 1}):
            (self.base / 'profile.json').write_text(json.dumps(value))
            result = self.cli()
            self.assertEqual(result.returncode, 1, result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report['roots'][0]['input_validation']['status'], 'failed')

    def test_invalid_input_cannot_be_overwritten(self):
        source = self.base / 'source.zig'
        source.write_bytes(b'x' * 2048)
        self.manifest['limits'] = {'max_file_bytes': 1024}
        self.save()
        result = self.cli('report', '--out', source, '--overwrite')
        self.assertEqual(result.returncode, 2)
        self.assertEqual(source.read_bytes(), b'x' * 2048)

    def test_unfinished_descendants_fail_and_are_killed(self):
        marker = self.base / 'helper-output'
        code = f"import subprocess,sys\nsubprocess.Popen([sys.executable, '-c', {('import time,pathlib;time.sleep(.5);pathlib.Path(' + repr(str(marker)) + ').write_text(\"late write\")')!r}])\n"
        self.mock(code)
        artifact = self.base / 'artifact'
        result = self.cli('translate', '--translator', self.translator, '--out', artifact)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(json.loads(result.stdout)['diagnostics'][0]['code'], 'TRANSLATION_DESCENDANTS')
        time.sleep(.7)
        self.assertFalse(marker.exists())
        self.assertFalse(artifact.exists())

    def test_verify_rejects_malformed_report_and_missing_inventory(self):
        artifact = self.base / 'artifact'
        self.cli('translate', '--translator', self.translator, '--out', artifact)
        reportpath = artifact / 'report.json'
        original = json.loads(reportpath.read_text())
        for malformed in ([], dict(original, schema=True), dict(original, files={k:v for k,v in original['files'].items() if not k.startswith('generated/')})):
            reportpath.write_text(json.dumps(malformed))
            result = self.cli('verify', '--artifact', artifact)
            self.assertEqual(result.returncode, 2)
            json.loads(result.stderr)

    def test_profiled_air_strict_types_and_versioned_targets(self):
        profile = {'name': 'abi64-le-v1', 'target_triple': 'x86_64-linux.4.19...6.1-gnu.2.28',
                   'pointer_bits': 64, 'endian': 'little', 'abi': 'gnu', 'zig_version': '0.16.0',
                   'backend': 'stage2_llvm', 'cpu': 'baseline', 'features': [], 'build_mode': 'ReleaseSafe',
                   'float_mode': 'per-instruction', 'error_set_bits': 16, 'error_layout': 'type-table',
                   'export_stage': 'analyzed-air', 'error_tracing': False}
        for triple, abi in (('x86_64-linux.4.19...6.1-gnu.2.28', 'gnu'), ('aarch64-macos.14.0...15.0-none', 'none')):
            profile.update(target_triple=triple, abi=abi)
            (self.base / 'profile.json').write_text(json.dumps(profile))
            self.air.update(schema=12, profile=profile)
            (self.base / 'air.json').write_text(json.dumps(self.air))
            self.assertEqual(self.cli().returncode, 0)
        self.air['profile'] = dict(profile, error_tracing=0)
        (self.base / 'air.json').write_text(json.dumps(self.air))
        self.assertEqual(self.cli().returncode, 1)

    def test_shared_air_summary_preserves_each_root_observations_and_errors(self):
        self.air.update(zig_version='0.15.2', padding='x' * (7 * 1024 * 1024),
                        body=[{'id': 1, 'tag': 'first', 'unsupported': True,
                               'nested': {'id': 3, 'tag': 'nested', 'unsupported': True}},
                              {'id': 2, 'tag': 'last', 'unsupported': True}])
        (self.base / 'air.json').write_text(json.dumps(self.air))
        (self.base / 'bad-schema.json').write_text(json.dumps(
            dict(self.air, name='schema.root', schema=True, padding='')))
        (self.base / 'malformed.json').write_text('{')
        original = self.manifest['roots'][0]
        self.manifest['roots'] = [dict(original, id=f'root{i}',
            air=['air.json', 'bad-schema.json', 'malformed.json']) for i in range(256)]
        self.save()
        with mock.patch.object(project, 'bounded_json', wraps=project.bounded_json) as parsed:
            _, _, _, report = project.collect(self.path)
        self.assertEqual(parsed.call_count, 5)  # manifest, profile, and three AIR inputs
        expected = ['AIR_EXPORT_UNSUPPORTED'] * 3 + ['AIR_JSON'] * 3
        for i, record in enumerate(report['roots']):
            self.assertEqual(record['observed_functions'], ['example.root', 'schema.root'])
            self.assertEqual(record['outcomes']['unsupported_semantics'], 3)
            issues = report['diagnostics'][i * 6:(i + 1) * 6]
            self.assertEqual([d['code'] for d in issues], expected)
            self.assertEqual([d['root'] for d in issues], [f'root{i}'] * 6)
            self.assertEqual([d['path'] for d in issues], ['air.json'] * 4 + ['bad-schema.json', 'malformed.json'])
            self.assertEqual([d['message'].split('instruction ')[1].split(' tag')[0] for d in issues[:3]], ['2', '1', '3'])
            self.assertEqual(record['input_validation']['status'], 'failed')

    def test_collect_retains_only_air_profile_but_hashes_overlapping_roles(self):
        self.manifest['source_closure'].append('air.json')
        self.manifest['components']['runtime'].append('air.json')
        self.manifest['roots'][0]['contracts'].append('air.json')
        self.save()
        _, _, data, report = project.collect(self.path)
        self.assertEqual(set(data), {'air.json', 'profile.json'})
        for name in project.input_names(self.manifest):
            content = (self.base / name).read_bytes()
            self.assertEqual(report['files']['input/' + name],
                             {'sha256': project.digest(content), 'bytes': len(content)})
        self.assertFalse(report['diagnostics'])

    def test_hash_bounded_chunks_limits_and_nonregular_files(self):
        path = self.base / 'large-executable'
        content = b'x' * (2 * 1024 * 1024 + 123)
        path.write_bytes(content)
        self.assertEqual(project.hash_bounded(path, len(content)),
                         (project.digest(content), len(content)))
        with self.assertRaisesRegex(project.Invalid, 'input exceeds byte limit: large-executable'):
            project.hash_bounded(path, len(content) - 1)
        fifo = self.base / 'hash-fifo'
        os.mkfifo(fifo)
        with self.assertRaisesRegex(project.Invalid, 'not a regular file'):
            project.hash_bounded(fifo, 1024)

    def test_hash_bounded_detects_growth_past_cap(self):
        path = self.base / 'growing'
        path.write_bytes(b'abc')
        fdopen = os.fdopen
        sizes = []
        class Growing:
            def __init__(self, handle):
                self.handle = handle
            def __enter__(self):
                self.handle.__enter__()
                return self
            def __exit__(self, *args):
                return self.handle.__exit__(*args)
            def fileno(self):
                return self.handle.fileno()
            def read(self, size):
                sizes.append(size)
                result = self.handle.read(size)
                if len(sizes) == 1:
                    with path.open('ab') as writer:
                        writer.write(b'def')
                return result
        with mock.patch.object(project.os, 'fdopen', side_effect=lambda *a: Growing(fdopen(*a))):
            with self.assertRaisesRegex(project.Invalid, 'input exceeds byte limit: growing'):
                project.hash_bounded(path, 4)
        self.assertEqual(sizes, [5, 2])

    @contextlib.contextmanager
    def tracked_input_reads(self, *, short=None, fail_name=None, fail_after=None):
        original_open, original_fdopen = os.open, os.fdopen
        observed = {'opened': [], 'chunks': {}, 'closed': []}
        names = {}
        def opened(path, *args, **kwargs):
            fd = original_open(path, *args, **kwargs)
            names[fd] = Path(path).name
            observed['opened'].append(names[fd])
            return fd
        class Reader:
            def __init__(self, handle):
                self.handle, self.name = handle, names[handle.fileno()]
            def __enter__(self):
                self.handle.__enter__()
                return self
            def __exit__(self, *args):
                observed['closed'].append(self.name)
                return self.handle.__exit__(*args)
            def fileno(self):
                return self.handle.fileno()
            def read(self, size):
                chunks = observed['chunks'].setdefault(self.name, [])
                if self.name == fail_name and len(chunks) == fail_after:
                    raise OSError('injected partial read failure')
                chunk = self.handle.read(min(size, short) if short else size)
                chunks.append(len(chunk))
                return chunk
        with mock.patch.object(project.os, 'open', side_effect=opened), \
             mock.patch.object(project.os, 'fdopen', side_effect=lambda *a: Reader(original_fdopen(*a))):
            yield observed

    def test_shared_readers_preserve_returns_and_charge_short_chunks(self):
        path = self.base / 'short'
        path.write_bytes(b'abcdef')
        for reader, expected in ((project.read_bounded, b'abcdef'),
                                 (project.hash_bounded, (project.digest(b'abcdef'), 6))):
            with self.subTest(reader=reader.__name__):
                self.assertEqual(reader(path, 6), expected)
                charges = []
                with self.tracked_input_reads(short=2) as reads:
                    self.assertEqual(reader(path, 6, charge=charges.append), expected)
                self.assertEqual(charges, [2, 2, 2])
                self.assertEqual(reads['chunks']['short'], [2, 2, 2, 0])
                self.assertEqual(reads['closed'], ['short'])

    def test_shared_readers_charge_before_oversize_and_partial_io_failure(self):
        path = self.base / 'partial'
        path.write_bytes(b'abcdef')
        for reader in (project.read_bounded, project.hash_bounded):
            with self.subTest(reader=reader.__name__):
                charges = []
                with self.tracked_input_reads(short=2):
                    with self.assertRaisesRegex(project.Invalid, 'input exceeds byte limit: partial'):
                        reader(path, 3, charge=charges.append)
                self.assertEqual(charges, [2, 2])  # Includes the detector byte before rejection.
                charges = []
                with self.tracked_input_reads(short=2, fail_name='partial', fail_after=2) as reads:
                    with self.assertRaisesRegex(OSError, 'injected partial read failure'):
                        reader(path, 8, charge=charges.append)
                self.assertEqual(charges, [2, 2])
                self.assertEqual(reads['closed'], ['partial'])

    def budget_inputs(self, sources, air):
        self.manifest['source_closure'] = sources
        self.manifest['profile'] = 'z-profile.json'
        self.manifest['components'] = {key: ['z-profile.json'] for key in self.manifest['components']}
        self.manifest['roots'][0].update(air=air, contracts=[])
        (self.base / 'z-profile.json').write_bytes(b'')
        for name in air:
            (self.base / name).write_bytes(b'')

    def test_collect_charges_oversized_hash_and_retained_inputs_once(self):
        self.budget_inputs(['a-hash', 'c-never'], ['b-air', 'd-air'])
        for name in ('a-hash', 'b-air', 'c-never', 'd-air'):
            (self.base / name).write_bytes(b'x' * 1025)
        self.manifest['limits'] = {'max_file_bytes': 1024, 'max_total_bytes': 2048}
        self.save()
        with self.tracked_input_reads() as reads, mock.patch.object(project, 'git_state', return_value={}):
            result = project.collect(self.path, air_boundaries={})
        self.assertEqual(len(result), 4)
        _, limits, data, report = result
        self.assertEqual(sum(sum(chunks) for chunks in reads['chunks'].values()), limits['max_total_bytes'] + 1)
        self.assertEqual(reads['opened'], ['project.json', 'a-hash', 'b-air'])
        self.assertEqual(data, {})
        self.assertEqual(set(report['files']), {'manifest'})
        failures = [d for d in report['diagnostics'] if d['code'] == 'INPUT_FILE']
        self.assertEqual([d['path'] for d in failures], ['a-hash', 'b-air', 'c-never', 'd-air', 'z-profile.json'])
        self.assertEqual([d['message'] for d in failures[:3]],
                         ['input exceeds byte limit: a-hash', 'input exceeds byte limit: b-air',
                          'input exceeds max_total_bytes'])
        self.assertEqual(report['roots'][0]['input_validation']['status'], 'failed')

    def test_collect_keeps_partial_io_bytes_charged_and_stops_later_opens(self):
        self.budget_inputs(['a-partial', 'b-over', 'c-never'], ['z-air.json'])
        for name in ('a-partial', 'b-over', 'c-never'):
            (self.base / name).write_bytes(b'xyz')
        self.manifest['limits'] = {'max_file_bytes': 2048, 'max_total_bytes': 1027}
        self.path.write_text(json.dumps(self.manifest).ljust(1024))
        with self.tracked_input_reads(short=2, fail_name='a-partial', fail_after=1) as reads, \
             mock.patch.object(project, 'git_state', return_value={}):
            _, _, data, report = project.collect(self.path)
        self.assertEqual(sum(sum(chunks) for chunks in reads['chunks'].values()), 1028)
        self.assertEqual(reads['opened'], ['project.json', 'a-partial', 'b-over'])
        failures = [d for d in report['diagnostics'] if d['code'] == 'INPUT_FILE']
        self.assertEqual(failures[0]['message'], 'injected partial read failure')
        self.assertEqual(failures[1]['message'], 'input exceeds byte limit: b-over')
        self.assertEqual(set(report['files']), {'manifest'})
        self.assertEqual(data, {})

    def test_collect_at_exact_budget_allows_empty_then_one_detector_byte(self):
        self.budget_inputs(['a-empty', 'b-byte', 'c-never'], ['z-air.json'])
        (self.base / 'a-empty').write_bytes(b'')
        (self.base / 'b-byte').write_bytes(b'x')
        (self.base / 'c-never').write_bytes(b'x')
        self.manifest['limits'] = {'max_file_bytes': 2048, 'max_total_bytes': 1024}
        self.path.write_text(json.dumps(self.manifest).ljust(1024))
        with self.tracked_input_reads() as reads, mock.patch.object(project, 'git_state', return_value={}):
            _, _, _, report = project.collect(self.path)
        self.assertEqual(sum(sum(chunks) for chunks in reads['chunks'].values()), 1025)
        self.assertEqual(reads['opened'], ['project.json', 'a-empty', 'b-byte'])
        self.assertEqual(report['files']['input/a-empty'], {'sha256': project.digest(b''), 'bytes': 0})
        self.assertNotIn('input/b-byte', report['files'])
        self.assertEqual([d['path'] for d in report['diagnostics'] if d['code'] == 'INPUT_FILE'],
                         ['b-byte', 'c-never', 'z-air.json', 'z-profile.json'])

    def test_bounded_report_encoding_preserves_exact_legacy_bytes(self):
        vectors = [None, [], {}, {'z': [True, False, None, -3, 1.5], 'a': {'tab': '\t', 'line': '\n'}},
                   {'😀': '€\u0000"\\', 'a': 'plain ASCII'}, {'text': '€' * 65537}]
        literal = {'z': '😀', 'a': [1, None]}
        expected_literal = '{\n  "a": [\n    1,\n    null\n  ],\n  "z": "😀"\n}\n'.encode('utf-8')
        self.assertEqual(project.report_bytes(literal, project.LIMITS), expected_literal)
        for value in vectors:
            expected = (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode('utf-8')
            self.assertEqual(project.report_bytes(value, project.LIMITS), expected)

    def test_report_capacity_counts_utf8_and_final_newline(self):
        for value in ['ASCII', '€😀', {'text': '\t\n\u0000'}, {'text': '€' * 65537}]:
            expected = (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode('utf-8')
            with self.subTest(value=str(value)[:30]):
                exact = dict(project.LIMITS, max_total_output_bytes=len(expected))
                self.assertEqual(project.report_bytes(value, exact), expected)
                for cap in (len(expected) - 1, len(expected) - 2, 0):
                    with self.assertRaisesRegex(project.Invalid, 'report exceeds max_total_output_bytes'):
                        project.report_bytes(value, dict(exact, max_total_output_bytes=cap))

    def test_report_encoder_stops_before_requesting_tail_after_budget_failure(self):
        visited = []
        def chunks(value):
            visited.append('prefix')
            yield '['
            visited.append('oversized')
            yield '"😀",'
            self.fail('encoder requested a later chunk after its UTF-8 byte budget was exhausted')
        with mock.patch.object(project.json, 'JSONEncoder') as encoder:
            encoder.return_value.iterencode.side_effect = chunks
            with self.assertRaisesRegex(project.Invalid, 'report exceeds max_total_output_bytes'):
                project.report_bytes({}, dict(project.LIMITS, max_total_output_bytes=7))
            encoder.assert_called_once_with(sort_keys=True, indent=2, ensure_ascii=False)
        self.assertEqual(visited, ['prefix', 'oversized'])

    def test_report_encoding_reused_for_publication_and_stdout(self):
        out = self.base / 'report.json'
        stdout, stderr = io.StringIO(), io.StringIO()
        with mock.patch.object(project, 'report_bytes', wraps=project.report_bytes) as encoded, \
             mock.patch.object(project.signal, 'signal'), contextlib.redirect_stdout(stdout), \
             contextlib.redirect_stderr(stderr):
            status = project.main(['report', str(self.path), '--out', str(out)])
        self.assertEqual(status, 0, stderr.getvalue())
        self.assertEqual(encoded.call_count, 1)
        self.assertEqual(out.read_bytes(), stdout.getvalue().encode())
        self.assertTrue(stdout.getvalue().endswith('\n'))
        self.assertFalse(stdout.getvalue().endswith('\n\n'))

    def test_translate_encoding_reused_after_stage_mutations(self):
        artifact = self.base / 'artifact'
        stdout, stderr = io.StringIO(), io.StringIO()
        with mock.patch.object(project, 'report_bytes', wraps=project.report_bytes) as encoded, \
             mock.patch.object(project.signal, 'signal'), contextlib.redirect_stdout(stdout), \
             contextlib.redirect_stderr(stderr):
            status = project.main(['translate', str(self.path), '--translator', str(self.translator), '--out', str(artifact)])
        self.assertEqual(status, 0, stderr.getvalue())
        self.assertEqual(encoded.call_count, 1)
        self.assertEqual((artifact / 'report.json').read_bytes(), stdout.getvalue().encode())
        report = json.loads(stdout.getvalue())
        self.assertEqual(report['roots'][0]['stages']['translated']['status'], 'passed')
        self.assertIn('generated/root/Gen.lean', report['files'])

    def test_publication_failure_emits_no_success_report(self):
        out = self.base / 'existing.json'
        out.write_text('unchanged')
        stdout, stderr = io.StringIO(), io.StringIO()
        with mock.patch.object(project.signal, 'signal'), contextlib.redirect_stdout(stdout), \
             contextlib.redirect_stderr(stderr):
            status = project.main(['report', str(self.path), '--out', str(out)])
        self.assertEqual(status, 2)
        self.assertEqual(stdout.getvalue(), '')
        self.assertEqual(out.read_text(), 'unchanged')
        self.assertEqual(json.loads(stderr.getvalue())['diagnostics'][0]['code'], 'PROJECT_INPUT')

    def test_optional_air_boundaries_preserve_four_tuple_and_report(self):
        self.manifest['roots'].append(dict(self.manifest['roots'][0], id='second'))
        self.air.update(schema=12, zig_version='0.15.2', profile=None,
                        body=[{'id': 1, 'tag': 'timer', 'unsupported': True}])
        (self.base / 'air.json').write_text(json.dumps(self.air))
        self.save()
        with mock.patch.object(project, 'git_state', return_value={}):
            default = project.collect(self.path)
            boundaries = {}
            with mock.patch.object(project, 'bounded_json', wraps=project.bounded_json) as parsed:
                observed = project.collect(self.path, air_boundaries=boundaries)
        self.assertEqual(len(observed), 4)
        self.assertEqual(observed, default)
        self.assertEqual(sum(call.args[0] == (self.base / 'air.json').read_bytes()
                             for call in parsed.call_args_list), 1)
        self.assertEqual(boundaries, {'air.json': project.AIRBoundary(None, True, True,
            'profiled AIR cannot use a legacy manifest profile')})
        self.assertEqual([d['code'] for d in observed[3]['diagnostics']],
                         ['AIR_EXPORT_UNSUPPORTED', 'AIR_JSON'] * 2)



class ModuleIdentityTests(unittest.TestCase):
    """Pure path/hash controls and a fully mocked check; no tool process is launched."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name).resolve()
        self.auditor = self.base / 'auditor/assumptions.py'
        self.auditor.parent.mkdir()
        self.auditor.write_text('# custom auditor stub\n')
        self.helper = self.auditor.with_name('lean-deps.py')
        self.tools = dict(project.CHECK_TOOLS, assumptions=self.auditor)
        self.addCleanup(project._lean_deps.cache_clear)

    def test_exact_lean_paths_and_literal_components(self):
        for path, module in (("Cases'/Gen.lean", "Cases'.Gen"),
                             ('Checks!/Contract?.lean', 'Checks!.Contract?')):
            self.assertEqual(project.module_of(path), module)
        for path in ('Contract.txt', 'Contract', 'Contract.lean.bak', '/Contract.lean',
                     'A.B.lean', 'A.B/Contract.lean', '../Contract.lean', 'A/Bad Name.lean'):
            with self.subTest(path=path):
                self.assertIsNone(project.module_of(path))
                with self.assertRaisesRegex(project.Invalid, 'Lean module paths'):
                    project.check_modules({'roots': [{'id': 'r', 'generated': "Cases'/Gen.lean",
                                                     'contracts': [path]}]})
        self.assertEqual(project.check_modules({'roots': [{'id': 'r', 'generated': "Cases'/Gen.lean",
                                                          'contracts': ['Checks!/Contract?.lean']}]}),
                         {'r': {'generated': "Cases'.Gen", 'contracts': ['Checks!.Contract?']}})
        self.assertIsNone(project.IDENT.fullmatch("Cases'"))  # Zig namespaces stay unchanged.

    def test_known_helpers_are_physical_distinct_and_not_overridable(self):
        self.helper.write_text('# external validator\n')
        hashes, identities, errors = project.script_inputs(self.tools)
        own = SCRIPT.resolve().with_name('lean-deps.py')
        self.assertEqual(errors, {})
        self.assertEqual(identities['lean_deps'], own)
        self.assertEqual(identities['assumptions_lean_deps'], self.helper)
        self.assertEqual(hashes['lean_deps'], project.digest(own.read_bytes()))
        self.assertEqual(hashes['assumptions_lean_deps'], project.digest(self.helper.read_bytes()))
        for role in ('lean_deps', 'assumptions_lean_deps'):
            with self.subTest(role=role), self.assertRaisesRegex(project.Invalid, 'derived, not configurable'), \
                 mock.patch.object(project, 'collect') as collect, \
                 mock.patch.object(project, 'run_guarded') as guarded:
                project.project_check(self.base / 'project.json', None, self.base,
                                      tools={role: own})
            collect.assert_not_called()
            guarded.assert_not_called()

    def test_absent_custom_helper_is_not_substituted_and_malformed_fails(self):
        hashes, identities, errors = project.script_inputs(self.tools)
        self.assertEqual(errors, {})
        self.assertNotIn('assumptions_lean_deps', hashes)
        self.assertNotIn('assumptions_lean_deps', identities)
        for kind in ('directory', 'dangling'):
            with self.subTest(kind=kind):
                if kind == 'directory':
                    self.helper.mkdir()
                else:
                    self.helper.symlink_to(self.base / 'missing')
                self.assertIn('assumptions_lean_deps', project.script_inputs(self.tools)[2])
                with mock.patch.object(project, 'collect') as collect, \
                     mock.patch.object(project, 'publish_translation') as publish, \
                     self.assertRaisesRegex(project.Invalid, 'script inputs unavailable'):
                    project.project_check(self.base / 'project.json', None, self.base, tools=self.tools)
                collect.assert_not_called()
                publish.assert_not_called()
                self.helper.rmdir() if kind == 'directory' else self.helper.unlink()

    def checked(self, mutation=lambda: None):
        """Exercise the real validation/snapshot lifecycle with translation/guards mocked."""
        generated, contract = "Cases'/Gen.lean", 'Checks!/Contract?.lean'
        committed = self.base / generated
        committed.parent.mkdir(exist_ok=True)
        committed.write_bytes(b'namespace Example\nend Example\n')
        manifest = {'roots': [{'id': 'r', 'generated': generated, 'contracts': [contract],
                               'goals': [{'theorem': 'Example.spec'}]}], 'float_semantics': 'ieee'}
        report = {'files': {'input/' + generated: {'sha256': project.digest(committed.read_bytes())}},
                  'manifest_sha256': 'f' * 64, 'profile': None, 'diagnostics': [], 'git': {}}
        def publish(manifest, limits, data, report, translator, artifact):
            path = artifact / 'r/Gen.lean'
            path.parent.mkdir(parents=True)
            path.write_bytes(committed.read_bytes())
            report['files']['generated/r/Gen.lean'] = {'sha256': project.digest(committed.read_bytes())}
        def guarded(tools, base, staging, name, phase, timeout, budget, lock, command, lock_wait):
            if name == 'audit':
                (staging / 'assumptions.json').write_text(project.assurance_report.dumps({
                    'status': 'pass', 'modules': ['Checks!.Contract?'], 'theorems': [], 'nodes': []}))
                self.assertEqual(command[1], str(self.auditor.resolve()))
            return {'outcome': 'success', 'exit_code': 0}, {}
        def claims(*args):
            mutation()
            return {'status': 'pass'}
        with tempfile.TemporaryDirectory(dir=self.base) as staging, \
             mock.patch.object(project, 'collect', side_effect=lambda _: (manifest, {}, {}, copy.deepcopy(report))), \
             mock.patch.object(project, 'publish_translation', side_effect=publish), \
             mock.patch.object(project, 'verify'), \
             mock.patch.object(project, 'run_guarded', side_effect=guarded), \
             mock.patch.object(project, 'audit_goal', return_value={'theorem': 'Example.spec', 'status': 'allowed'}), \
             mock.patch.object(project, 'run_claims', side_effect=claims):
            return project.project_check(self.base / 'project.json', None, Path(staging), tools=self.tools)

    def test_check_records_the_effective_auditor_physical_helper(self):
        self.helper.write_text('# custom helper\n')
        alias = self.base / 'alias/assumptions.py'
        alias.parent.mkdir()
        alias.symlink_to(self.auditor)
        alias.with_name('lean-deps.py').write_text('raise RuntimeError("wrong sibling")\n')
        self.tools['assumptions'] = alias
        result = self.checked()
        self.assertEqual(result['status'], 'reproduced', result['failures'])
        self.assertEqual(result['reproducible']['scripts']['assumptions_lean_deps'],
                         project.digest(self.helper.read_bytes()))

    def test_check_detects_helper_bytes_presence_and_physical_identity_changes(self):
        changes = ('bytes', 'removed', 'added', 'retargeted')
        for change in changes:
            with self.subTest(change=change):
                self.helper.unlink(missing_ok=True)
                if change == 'retargeted':
                    first, second = self.base / 'first.py', self.base / 'second.py'
                    first.write_text('# identical\n')
                    second.write_text('# identical\n')
                    self.helper.symlink_to(first)
                    def mutation():
                        self.helper.unlink()
                        self.helper.symlink_to(second)
                else:
                    if change != 'added':
                        self.helper.write_text('# before\n')
                    def mutation():
                        self.helper.unlink() if change == 'removed' else self.helper.write_text('# after\n')
                result = self.checked(mutation)
                self.assertEqual(result['status'], 'failed')
                self.assertEqual(result['reproducible']['stages']['inputs_stable'],
                                 {'status': 'failed', 'changed': ['script/assumptions_lean_deps']})

    def test_each_check_reloads_the_recorded_project_validator(self):
        with mock.patch.object(project.importlib.util, 'spec_from_file_location',
                               wraps=project.importlib.util.spec_from_file_location) as load:
            project._lean_deps.cache_clear()
            for _ in range(2):
                result = self.checked()
                self.assertEqual(result['status'], 'reproduced', result['failures'])
        self.assertEqual([call for call in load.call_args_list if call.args[0] == 'project_lean_deps'],
                         [mock.call('project_lean_deps', SCRIPT.resolve().with_name('lean-deps.py'))] * 2)

    def test_validator_reloads_source_instead_of_timestamp_valid_bytecode(self):
        path = self.base / 'lean-deps.py'
        path.write_text('import re\nMODULE_NAME = re.compile("Alpha")\n')
        py_compile.compile(str(path), doraise=True,
                           invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
        before = path.stat()
        path.write_text('import re\nMODULE_NAME = re.compile("Bravo")\n')
        os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))
        self.assertEqual(path.stat().st_size, before.st_size)
        with mock.patch.object(project, '__file__', str(self.base / 'project.py')):
            project._lean_deps.cache_clear()
            validator = project._lean_deps().MODULE_NAME
        self.assertIsNotNone(validator.fullmatch('Bravo'))
        self.assertIsNone(validator.fullmatch('Alpha'))


class SpawnPolicyTests(unittest.TestCase):
    save = ProjectTests.save
    mock = ProjectTests.mock

    # Reuse only fixture setup; these tests invoke no CLI or process runner.
    def setUp(self):
        ProjectTests.setUp(self)
        patch = mock.patch.object(project, 'git_state', return_value={'revision': None, 'dirty': None})
        patch.start()
        self.addCleanup(patch.stop)

    def artifact(self, policy=None):
        if policy is not None:
            self.manifest['spawn_policy'] = policy
        self.save()
        manifest, limits, data, report = project.collect(self.path)
        staging = self.base / 'artifact'
        staging.mkdir()
        def runner(argv, cwd, controls):
            Path(argv[argv.index('-o') + 1]).write_text('namespace Example\nend Example\n')
            return {'status': 'passed', 'code': 'TRANSLATION_OK', 'returncode': 0,
                    'message': '', 'argv': argv}
        with mock.patch.object(project, 'run_translation', side_effect=runner):
            project.translate(manifest, limits, data, report, self.translator, staging)
        self.write_receipt(staging, report)
        return staging, report

    def write_receipt(self, staging, report):
        (staging / 'report.json').write_text(json.dumps(report))

    def test_policy_report_and_translation(self):
        for policy in (None, 'available', 'fallible'):
            with self.subTest(policy=policy):
                staging, report = self.artifact(policy)
                expected = 'available' if policy is None else policy
                self.assertEqual(report['spawn_policy'], expected)
                self.assertEqual(report['roots'][0]['stages']['translated']['argv'][-2:],
                                 ['--spawn-policy', expected])
                self.assertEqual(report['roots'][0]['stages']['proved']['status'], 'not_run')
                self.assertEqual(project.verify(self.path, staging)['proof_status'], 'not_attested')
                shutil.rmtree(staging)

    def test_flag_shaped_prefixes_verify_as_values(self):
        for prefix in ('--spawn-policy', '--spawn-policy=fallible'):
            for policy in ('available', 'fallible'):
                with self.subTest(prefix=prefix, policy=policy):
                    self.manifest['roots'][0]['prefix'] = prefix
                    staging, report = self.artifact(policy)
                    self.assertEqual(project.verify(self.path, staging)['status'], 'hashes_match')
                    if policy == 'available':
                        del report['spawn_policy']
                        report['roots'][0]['stages']['translated']['argv'] = report['roots'][0]['stages']['translated']['argv'][:-2]
                        self.write_receipt(staging, report)
                        self.assertEqual(project.verify(self.path, staging)['status'], 'hashes_match')
                    shutil.rmtree(staging)

    def test_policy_manifest_validation(self):
        for policy in (None, False, 1, [], {}, '', 'AVAILABLE', 'best-effort'):
            with self.subTest(policy=policy):
                self.manifest['spawn_policy'] = policy
                self.save()
                with self.assertRaises(project.Invalid):
                    project.load_manifest(self.path)
        self.manifest['spawn_policy'] = 'available'
        self.save()
        raw = self.path.read_text().replace('"spawn_policy": "available"',
                                          '"spawn_policy": "available", "spawn_policy": "fallible"')
        self.path.write_text(raw)
        with self.assertRaises(project.Invalid):
            project.load_manifest(self.path)

    def test_historical_available_receipt(self):
        staging, report = self.artifact()
        del report['spawn_policy']
        report['roots'][0]['stages']['translated']['argv'] = report['roots'][0]['stages']['translated']['argv'][:-2]
        self.write_receipt(staging, report)
        self.assertEqual(project.verify(self.path, staging)['status'], 'hashes_match')

    def test_historical_receipt_cannot_hide_contradictory_policy(self):
        staging, report = self.artifact()
        del report['spawn_policy']
        report['roots'][0]['stages']['translated']['argv'][-1] = 'fallible'
        self.write_receipt(staging, report)
        with self.assertRaises(project.Invalid):
            project.verify(self.path, staging)

    def test_policy_receipt_retains_input_hash_guard(self):
        staging, report = self.artifact('fallible')
        (self.base / 'source.zig').write_text('changed source')
        with self.assertRaises(project.Invalid):
            project.verify(self.path, staging)

    def test_fallible_cannot_use_historical_available_receipt(self):
        staging, report = self.artifact('fallible')
        del report['spawn_policy']
        self.write_receipt(staging, report)
        with self.assertRaises(project.Invalid):
            project.verify(self.path, staging)

    def test_policy_receipt_tampering_rejected(self):
        staging, original = self.artifact('fallible')
        for change in ('contradiction', 'missing_flag', 'duplicate_flag', 'roots', 'stages', 'status', 'policy', 'missing_value', 'equals_flag', 'invalid_value'):
            with self.subTest(change=change):
                report = copy.deepcopy(original)
                translated = report['roots'][0]['stages']['translated']
                if change == 'contradiction':
                    translated['argv'][-1] = 'available'
                elif change == 'missing_flag':
                    translated['argv'] = translated['argv'][:-2]
                elif change == 'duplicate_flag':
                    translated['argv'].extend(['--spawn-policy', 'fallible'])
                elif change == 'roots':
                    report['roots'] = []
                elif change == 'stages':
                    report['roots'][0]['stages'] = None
                elif change == 'policy':
                    report['spawn_policy'] = 'available'
                elif change == 'missing_value':
                    translated['argv'].pop()
                elif change == 'equals_flag':
                    translated['argv'][-2:] = ['--spawn-policy=fallible']
                elif change == 'invalid_value':
                    translated['argv'][-1] = 'best-effort'
                else:
                    translated['status'] = 'not_run'
                self.write_receipt(staging, report)
                with self.assertRaises(project.Invalid):
                    project.verify(self.path, staging)


if __name__ == '__main__':
    unittest.main()
