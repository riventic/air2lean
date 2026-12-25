#!/usr/bin/env python3
"""scripts/fixture-exports.py without a compiler: manifest validation, the lock check (each pin
detects its change), the per-file profile checks and the call-closure selection, on synthetic
fixtures; then `check` of every committed manifest."""
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('fixture_exports', ROOT / 'scripts/fixture-exports.py')
fx = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fx)
VERSION = fx.versions()[0]
ARGS = ['-OReleaseSafe', '-fno-error-tracing', '-target', 'x86_64-linux', '-mcpu=baseline']


def document(name, calls=(), version=VERSION, **profile):
    base = {'build_mode': 'ReleaseSafe', 'error_tracing': False, 'target_triple': 'x86_64-linux.5.10-musl',
            'error_set_bits': 16}
    base.update(profile)
    body = [{'tag': 'call', 'func': c} for c in calls]
    return {'schema': 12, 'zig_version': version, 'name': name, 'profile': base, 'body': body}


class Synthetic(unittest.TestCase):
    def setUp(self):
        # A repository of its own, `<top>/repo`, with the fixtures two levels down as in the real
        # one: what lies outside it does not depend on where the temporary directory is.
        self.top = Path(tempfile.mkdtemp(prefix='fixture-exports-test.'))
        self.root = self.top / 'repo' / 'tests' / 'roadmap'
        self.root.mkdir(parents=True)
        (self.top / 'outside.zig').write_text('pub fn add(a: u32) u32 { return a; }\n')
        self.saved = fx.FIXTURES
        fx.FIXTURES = self.root
        self.here = self.root / 'demo'
        (self.here / 'air' / VERSION).mkdir(parents=True)
        (self.here / 'demo.zig').write_text('pub fn add(a: u32) u32 { return a; }\n')
        self.entry = {'out': 'air/{version}', 'source': 'demo.zig', 'filter': 'demo.', 'versions': [VERSION],
                      'args': list(ARGS)}
        self.write_manifest([self.entry])
        self.write_air('demo.add.json', document('demo.add'))
        self.lock()

    def tearDown(self):
        fx.FIXTURES = self.saved
        shutil.rmtree(self.top)

    def write_manifest(self, exports):
        (self.here / fx.MANIFEST).write_text(json.dumps({'exports': exports}))

    def write_air(self, name, doc):
        (self.here / 'air' / VERSION / name).write_text(json.dumps(doc))

    def lock(self):
        data = fx.manifest('demo')
        (self.here / fx.LOCK).write_text(json.dumps(fx.lock_of('demo', data, fx.outputs('demo', data))))

    def test_clean_fixture_passes(self):
        self.assertEqual(fx.check('demo'), [])

    def test_inherited_filter_files_are_inputs_only_for_selected_versions(self):
        with patch.object(fx, 'ROOT', self.top / 'repo'):
            directory = fx.ROOT / 'examples/demo'
            directory.mkdir(parents=True)
            (directory / 'demo.zig').write_text('pub fn add() void {}')
            entry = dict(self.entry, source='../../../examples/demo/demo.zig')
            data = {'exports': [entry]}
            explicit = fx.sources('demo', data)
            del entry['filter']
            (directory / 'filter-other').write_text('unrelated.')
            self.assertEqual(fx.sources('demo', data), explicit)
            for name in ('filter', 'filter-' + VERSION):
                path = directory / name
                path.write_text('foo.')
                before = fx.sources('demo', data)
                self.assertNotEqual(before, explicit)
                path.write_text('bar.')
                self.assertNotEqual(fx.sources('demo', data), before)
                entry['filter'] = 'demo.'
                self.assertEqual(fx.sources('demo', data), explicit)
                del entry['filter']
                path.unlink()
                self.assertEqual(fx.sources('demo', data), explicit)

    def test_an_examples_closure_is_an_input_and_applies(self):
        with patch.object(fx, 'ROOT', self.top / 'repo'):
            directory = fx.ROOT / 'examples/demo'
            directory.mkdir(parents=True)
            (directory / 'demo.zig').write_text('pub fn add() void {}')
            entry = dict(self.entry, source='../../../examples/demo/demo.zig')
            data = {'exports': [entry]}
            explicit = fx.sources('demo', data)
            del entry['filter']
            air = self.top / 'air'
            air.mkdir()
            for name in ('demo.add', 'std.unused'):
                (air / (name + '.json')).write_text(json.dumps(document(name)))
            (air / 'error-table.air2lean').write_text('')
            fx.keep_example_closure(air, 'demo')
            self.assertEqual(len(list(air.iterdir())), 3)  # no closure file: nothing is dropped
            (directory / 'closure').write_text('demo.*\n')
            self.assertNotEqual(fx.sources('demo', data), explicit)
            fx.keep_example_closure(air, 'demo')
            self.assertEqual([p.name for p in air.iterdir()], ['demo.add.json'])

    def fake_export(self, command, *, env, **kwargs):
        target = Path(env['ZIG_AIR_JSON_DIR'])
        (target / 'demo.add.json').write_text(json.dumps(document('demo.add')))
        return subprocess.CompletedProcess(command, 0)

    def test_one_resolution_per_invocation_but_every_export_runs(self):
        shutil.copytree(self.here, self.root / 'second')
        zig = self.top / 'zig'
        zig.touch()
        with patch.object(fx, 'patched_compiler', return_value=zig) as resolve, \
                patch.object(fx.subprocess, 'run', side_effect=self.fake_export) as run:
            for n, action in enumerate(('export', 'verify'), 1):
                with patch.object(sys, 'argv', ['fixture-exports.py', action, 'demo', 'second']):
                    self.assertEqual(fx.main(), 0)
                self.assertEqual(resolve.call_count, n)
                self.assertEqual(run.call_count, 2 * n)
        self.assertEqual(fx.check('demo'), [])
        self.assertEqual(fx.check('second'), [])

    def test_changed_compiler_is_not_reused(self):
        zig = self.top / 'zig'
        zig.touch()
        compilers = {}
        with patch.object(fx, 'patched_compiler', return_value=zig), \
                patch.object(fx.subprocess, 'run', side_effect=self.fake_export) as run:
            self.assertEqual(fx.verify('demo', compilers=compilers), [])
            with patch.object(fx, 'compiler_identity', return_value='new patch'):
                with self.assertRaisesRegex(fx.Error, 'compiler changed'):
                    fx.verify('demo', compilers=compilers)
            zig.write_text('replacement')
            with self.assertRaisesRegex(fx.Error, 'compiler changed'):
                fx.verify('demo', compilers=compilers)
            self.assertEqual(run.call_count, 1)

    def test_selected_version_uses_override_and_detects_its_removal(self):
        other = fx.versions()[1]
        self.write_manifest([dict(self.entry, versions=[VERSION, other])])
        zig = self.top / ('zig-air-' + VERSION) / 'bin/zig'
        zig.parent.mkdir(parents=True)
        zig.touch()
        compilers = {}
        with patch.dict(fx.os.environ, AIR2LEAN_ZIG_AIR=str(self.top)), \
                patch.object(fx.cas, 'zig_air', side_effect=AssertionError('unexpected CAS lookup')), \
                patch.object(fx.subprocess, 'run', side_effect=self.fake_export) as run:
            self.assertEqual(fx.verify('demo', [VERSION], compilers), [])
            self.assertEqual(run.call_args.args[0][0], str(zig))
            del fx.os.environ['AIR2LEAN_ZIG_AIR']
            with self.assertRaisesRegex(fx.Error, 'compiler changed'):
                fx.verify('demo', [VERSION], compilers)
            self.assertEqual(run.call_count, 1)

    def test_input_change_does_not_publish_air_or_lock(self):
        zig = self.top / 'zig'
        zig.touch()
        lock = (self.here / fx.LOCK).read_bytes()
        self.write_air('demo.add.json', document('demo.add', calls=['old']))
        air = fx.outputs('demo', fx.manifest('demo'))

        def change_source(*args, **kwargs):
            (self.here / 'demo.zig').write_text('// changed')
            return self.fake_export(*args, **kwargs)

        with patch.object(fx, 'patched_compiler', return_value=zig), \
                patch.object(fx.subprocess, 'run', side_effect=change_source):
            with self.assertRaisesRegex(fx.Error, 'inputs changed'):
                fx.export('demo')
        with patch.object(fx, 'patched_compiler', return_value=zig), \
                patch.object(fx.subprocess, 'run', side_effect=self.fake_export), \
                patch.object(fx, 'entry_filter', side_effect=['demo.', 'demo.,new.']):
            with self.assertRaisesRegex(fx.Error, 'inputs changed'):
                fx.export('demo')
        self.assertEqual(lock, (self.here / fx.LOCK).read_bytes())
        self.assertEqual(air, fx.outputs('demo', fx.manifest('demo')))

    def test_each_pin_detects_its_change(self):
        self.write_air('demo.add.json', document('demo.add', calls=['demo.add']))
        self.assertTrue(any('committed AIR differs' in p for p in fx.check('demo')))
        self.lock()
        (self.here / 'demo.zig').write_text('pub fn add(a: u32) u32 { return a + 0; }\n')
        self.assertTrue(any('a source changed' in p for p in fx.check('demo')))
        self.lock()
        saved = fx.compiler_identity
        fx.compiler_identity = lambda version: 'another exporter'
        try:
            self.assertTrue(any('exporter (zig-patch/) changed' in p for p in fx.check('demo')))
        finally:
            fx.compiler_identity = saved
        self.write_manifest([dict(self.entry, filter='demo.,mem.')])
        self.assertTrue(any('exports.json changed' in p for p in fx.check('demo')))

    def test_added_or_removed_file_is_detected(self):
        self.write_air('demo.extra.json', document('demo.add'))
        self.assertTrue(any('demo.extra.json' in p for p in fx.check('demo')))

    def test_a_file_must_be_its_versions_export(self):
        cases = [(document('demo.add', version='0.0.0'), 'zig_version'),
                 (document('demo.add', build_mode='ReleaseFast'), 'build_mode'),
                 (document('demo.add', error_tracing=True), 'error_tracing'),
                 (document('demo.add', target_triple='aarch64-linux-gnu'), 'target'),
                 (document('demo.add', error_set_bits=8), 'error_set_bits'),
                 (document('demo.sub'), 'not declared')]
        for doc, what in cases:
            with self.subTest(what):
                self.write_air('demo.add.json', doc)
                self.lock()
                self.assertTrue(any(what in p for p in fx.check('demo')), fx.check('demo'))

    def test_one_version_needs_no_version_directory(self):
        (self.here / 'air' / VERSION).rename(self.root / 'moved')
        (self.root / 'moved').rename(self.here / 'flat')
        self.write_manifest([dict(self.entry, out='flat')])
        self.lock()
        self.assertEqual(fx.check('demo'), [])

    def test_error_limit_sets_the_width(self):
        self.write_manifest([dict(self.entry, args=ARGS + ['--error-limit', '255'])])
        self.write_air('demo.add.json', document('demo.add', error_set_bits=8))
        self.lock()
        self.assertEqual(fx.check('demo'), [])

    def test_safe_is_the_017_spelling(self):
        self.write_air('demo.add.json', document('demo.add', build_mode='safe'))
        self.lock()
        self.assertEqual(fx.check('demo'), [])

    def test_manifest_rejects(self):
        bad = [{'exports': []},
               {'exports': [dict(self.entry, extra=1)]},
               {'exports': [dict(self.entry, out='air', versions=fx.versions()[:2])]},
               {'exports': [dict(self.entry, out='../air/{version}')]},
               {'exports': [dict(self.entry, versions=['0.0.0'])]},
               {'exports': [dict(self.entry, source='missing.zig')]},
               {'exports': [dict(self.entry, args=ARGS + ['-fno-emit-bin'])]},
               {'exports': [dict(self.entry, command='run')]},
               {'exports': [dict(self.entry, closure=[])]},
               {'exports': [dict(self.entry, closure=['*'])]},
               {'exports': [dict(self.entry, stop=['debug.*'])]},
               {'exports': [dict(self.entry, source='../../../../outside.zig')]},
               {'exports': [self.entry, dict(self.entry, out='air/{version}/inner')]},
               {'exports': [self.entry, dict(self.entry)]}]
        for data in bad:
            with self.subTest(data=data):
                (self.here / fx.MANIFEST).write_text(json.dumps(data))
                with self.assertRaises(fx.Error):
                    fx.manifest('demo')

    def test_closure_keeps_what_the_roots_reach(self):
        directory = self.root / 'closure'
        directory.mkdir()
        docs = {'demo.root': ['mem.copy'], 'mem.copy': ['mem.inner'], 'mem.inner': [],
                'debug.panicOnly': ['mem.unused'], 'mem.unused': []}
        for name, calls in docs.items():
            (directory / (name + '.json')).write_text(json.dumps(document(name, calls)))
        (directory / 'error-table.json').write_text(json.dumps({'errors': []}))
        fx.keep_closure(directory, ['demo.*'])
        self.assertEqual(sorted(p.stem for p in directory.glob('*.json')),
                         ['demo.root', 'error-table', 'mem.copy', 'mem.inner'])

    def test_exact_roots_and_stop(self):
        directory = self.root / 'closure'
        directory.mkdir()
        docs = {'demo.read': ['os.linux.read', 'debug.FullPanic(x).call'], 'demo.readAll': ['demo.read'],
                'os.linux.read': ['os.linux.syscall3'], 'os.linux.syscall3': [], 'debug.FullPanic(x).call': [],
                'demo.other': ['mem.unused'], 'mem.unused': []}
        for name, calls in docs.items():
            (directory / (name + '.json')).write_text(json.dumps(document(name, calls)))
        # `demo.read` is exact: `demo.readAll` is no root; the stopped functions and the wrapper
        # below the bound one are neither kept nor followed.
        fx.keep_closure(directory, ['demo.read'], ['os.linux.read', 'debug.FullPanic(*'])
        self.assertEqual(sorted(p.stem for p in directory.glob('*.json')), ['demo.read'])
        with self.assertRaises(fx.Error):
            fx.keep_closure(directory, ['demo.missing'])

    def test_escaped_callee_names(self):
        directory = self.root / 'closure'
        directory.mkdir()
        quoted = 'demo.f("a\\"b")'
        (directory / 'demo.root.json').write_text(json.dumps(document('demo.root', [quoted])))
        (directory / 'callee.json').write_text(json.dumps(document(quoted)))
        fx.keep_closure(directory, ['demo.root'])
        self.assertEqual(sorted(p.stem for p in directory.glob('*.json')), ['callee', 'demo.root'])

    def test_source_outside_the_fixture_is_pinned(self):
        shared = self.root / 'shared'
        shared.mkdir()
        (shared / 'lib.zig').write_text('pub fn add(a: u32) u32 { return a; }\n')
        (shared / 'dep.zig').write_text('pub const x = 1;\n')
        self.write_manifest([dict(self.entry, source='../shared/lib.zig')])
        self.assertEqual(sorted(fx.sources('demo', fx.manifest('demo'))),
                         ['../shared/dep.zig', '../shared/lib.zig', 'demo.zig'])

    def test_a_named_module_is_passed_and_pinned(self):
        shared = self.root / 'shared'
        shared.mkdir()
        (shared / 'dep.zig').write_text('pub const x = 1;\n')
        self.write_manifest([dict(self.entry, modules={'dep': '../shared/dep.zig'})])
        self.assertEqual(sorted(fx.sources('demo', fx.manifest('demo'))), ['../shared/dep.zig', 'demo.zig'])
        # The lock made without the module's source is stale: a module's change is a source change.
        self.assertTrue(any('a source changed' in p for p in fx.check('demo')))
        self.assertEqual(fx.module_args('demo.zig', {}), ['demo.zig'])
        self.assertEqual(fx.module_args('demo.zig', {'dep': ('../shared/dep.zig', []), 'b': ('b.zig', [])}),
                         ['--dep', 'dep', '--dep', 'b', '-Mroot=demo.zig', '-Mdep=../shared/dep.zig', '-Mb=b.zig'])
        for modules in ({}, {'root': 'demo.zig'}, {'dep': 'missing.zig'}, {'a b': 'demo.zig'}, ['demo.zig']):
            with self.subTest(modules=modules):
                self.write_manifest([dict(self.entry, modules=modules)])
                with self.assertRaises(fx.Error):
                    fx.manifest('demo')

    def test_a_module_of_the_compilers_library(self):
        zigc = {'path': '{zig_lib}/c.zig', 'args': ['-fno-stack-check', '-fno-builtin']}
        self.write_manifest([dict(self.entry, args=ARGS + ['-fcompiler-rt'], modules={'zigc': zigc})])
        data = fx.manifest('demo')
        # Not hashed as a source: the compiler identity (versions.toml's pinned tarball and the
        # patch) fixes the library, so a lock made before the module still pins the same sources.
        self.assertEqual(sorted(fx.sources('demo', data)), ['demo.zig'])
        asked = []
        resolved = fx.resolve_modules(data['exports'][0]['modules'], self.here, self.here,
                                      lambda: asked.append(1) or '/zig/lib')
        self.assertEqual(resolved, {'zigc': ('/zig/lib/c.zig', ['-fno-stack-check', '-fno-builtin'])})
        self.assertEqual(asked, [1])
        # Per-module flags come right before the module's -M, after the root's.
        self.assertEqual(fx.module_args('demo.zig', resolved),
                         ['--dep', 'zigc', '-Mroot=demo.zig', '-fno-stack-check', '-fno-builtin',
                          '-Mzigc=/zig/lib/c.zig'])
        self.assertEqual(fx.resolve_modules({'dep': 'demo.zig'}, self.here, self.here, lambda: self.fail('asked')),
                         {'dep': ('demo.zig', [])})
        # The library changes only with the compiler, whose identity the lock pins.
        self.lock()
        self.assertEqual(fx.check('demo'), [])
        saved = fx.compiler_identity
        fx.compiler_identity = lambda version: 'another compiler and library'
        try:
            self.assertTrue(any('exporter (zig-patch/) changed' in p for p in fx.check('demo')))
        finally:
            fx.compiler_identity = saved
        for value in ('{zig_src}/c.zig', '{zig_lib}/', '{zig_lib}/../c.zig', 'x/{zig_lib}/c.zig',
                      '{zig_lib}//tmp/c.zig', {'path': '{zig_lib}/c.zig', 'args': None},
                      {'path': '{zig_lib}/c.zig', 'args': ['-Mx=y.zig']},
                      {'path': '{zig_lib}/c.zig', 'args': ['--dep']},
                      {'path': '{zig_lib}/c.zig', 'args': '-fno-builtin'},
                      {'path': '{zig_lib}/c.zig', 'other': 1}, {'args': []}):
            with self.subTest(value=value):
                self.write_manifest([dict(self.entry, modules={'zigc': value})])
                with self.assertRaises(fx.Error):
                    fx.manifest('demo')


class Committed(unittest.TestCase):
    def test_every_manifest_checks(self):
        done = subprocess.run([sys.executable, '-B', str(ROOT / 'scripts/fixture-exports.py'), 'check'],
                              capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)


if __name__ == '__main__':
    unittest.main()
