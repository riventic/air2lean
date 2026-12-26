#!/usr/bin/env python3
"""D02 theorem inventory regressions: the committed inventory and fail-closed fixtures."""
import contextlib
from copy import deepcopy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest import mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location('theorem_inventory', ROOT / 'scripts/theorem-inventory.py')
ti = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ti)
REGEN_SPEC = importlib.util.spec_from_file_location('inventory_regen', ROOT / 'scripts/regen.py')
regen = importlib.util.module_from_spec(REGEN_SPEC)
REGEN_SPEC.loader.exec_module(regen)

# The 0.15.2 Linux golden of `demo` is checked by the case theorem of `Demo.f_spec`
# (`derived_case`): the same statement over the case's own committed translation.
CASE = 'Demo.CaseContracts.V0_15_2.H_6c696e7578'
CASE_GEN = 'Proofs/Demo/Gen/V0_15_2/H_6c696e7578/Gen.lean'
CASE_GEN_MODULE = 'Proofs.Demo.Gen.V0_15_2.H_6c696e7578.Gen'
CASE_NS = 'Demo.Gen.V0_15_2.H_6c696e7578'
CASE_PROOFS = 'Proofs/Demo/ProofsCases.lean'
CASE_MODULE = 'Proofs.Demo.ProofsCases'


def profile_line(zig, triple='x86_64-linux-musl'):
    return ti.PROFILE_PREFIX + json.dumps({'profile': {'zig_version': zig, 'target_triple': triple}}) + '\n'


def case_files(statement='f x = x', theorems=('f_spec',), zig='0.15.2', opened=CASE_NS, body=''):
    """The 0.15.2 Linux case of `demo`: its committed translation and `Proofs.Demo.ProofsCases`
    with the case theorems of `Proofs.Demo.Proofs` (the same statements in the case's namespace,
    which opens the case's translation). Nothing of it is in the list."""
    return {
        CASE_GEN: f'{profile_line(zig)}namespace {CASE_NS}\ndef f (x : Nat) : Nat := x + 0\nend {CASE_NS}\n',
        CASE_PROOFS: (f'import {CASE_GEN_MODULE}\nnamespace {CASE}\n'
                      + (f'open {opened}\n' if opened else '') + body
                      + ''.join(f'theorem {name} (x : Nat) : {statement} := rfl\n' for name in theorems)
                      + f'end {CASE}\n'),
    }


FILES = {
    'lean-toolchain': 'fixture-toolchain\n',
    'compatibility.json': json.dumps({'zig': {'versions': [{'version': '0.16.0'}, {'version': '0.15.2'}]}}),
    'examples/demo/demo.zig': '',
    'examples/conc/conc.zig': '',
    'examples/conc/zig-versions': '0.16.0\n',
    **case_files(),
    'Proofs/Demo/Gen.lean': 'namespace Demo\ndef f (x : Nat) : Nat := x\nend Demo\n',
    'tests/golden/0.15.2/demo/Gen.lean': 'namespace Demo\ndef f (x : Nat) : Nat := x + 0\nend Demo\n',
    'Proofs/Demo/Proofs.lean': '''\
        import Proofs.Demo.Gen
        namespace Demo
        theorem f_spec (x : Nat) : f x = x := rfl
        end Demo
        ''',
    'Proofs/Conc/Gen.lean': 'namespace Conc\ndef main : Nat := 0\nend Conc\n',
    'Proofs/Conc/Proofs.lean': '''\
        import Proofs.Conc.Gen
        namespace Conc
        /-- **`main` gives 0 under every schedule**. -/
        theorem main_spec {fuel : Nat} {o : Nat → Nat} {v : Nat}
            (h : (Sched.run env dispatch fuel o main mem0).run = some v) : v = 0 := sorry
        /-- One schedule. -/
        theorem main_sc : okVal (Sched.run env dispatch 100 (sched []) main mem0) = some 0 := by
          decide +kernel
        end Conc
        ''',
    'docs/proofs.md': '''\
        # Proofs

        ## Proved examples

        | File | Theorems |
        |---|---|
        | `Proofs/Demo/Proofs.lean` | `f_spec` (the identity) |
        | `Proofs/Conc/Proofs.lean` | `main_spec` (0 under every schedule), `main_sc` (one schedule) |
        ''',
    'docs/vector-proofs.md': '# Checked vector addition proofs\n',
    'docs/theorem-inventory.template.md': f'# Inventory\n\n{ti.BEGIN}\n{ti.END}\n',
    # Stub attestation: exit 0 unless a listed path is named in STALE.
    'scripts/gen-integrity.py': '''\
        import sys
        from pathlib import Path
        stale = (Path(__file__).parent / 'STALE').read_text().split() if (Path(__file__).parent / 'STALE').exists() else []
        assert sys.argv[1] == 'attest'
        bad = [p for p in sys.argv[2:] if p in stale]
        if bad:
            sys.exit('error: ' + ' '.join(bad) + ': not a fresh translation of its committed AIR')
        ''',
}

THEOREMS = [
    {'name': 'Demo.f_spec', 'module': 'Proofs.Demo.Proofs', 'example': 'demo',
     'scope': 'sequential', 'domain': 'every x'},
    {'name': 'Conc.main_spec', 'module': 'Proofs.Conc.Proofs', 'example': 'conc',
     'scope': 'all-schedules', 'domain': 'every fuel and oracle'},
    {'name': 'Conc.main_sc', 'module': 'Proofs.Conc.Proofs', 'example': 'conc',
     'scope': 'single-schedule', 'domain': 'one oracle'},
]


class Fixture:
    def __init__(self, root: Path):
        self.root = root
        for rel, text in FILES.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(textwrap.dedent(text))
        self.lake = (root.parent / 'toolchain/bin/lake').resolve()
        self.lake.parent.mkdir(parents=True)
        self.lake.write_text('#!/bin/sh\nexit 0\n')
        self.lake.chmod(self.lake.stat().st_mode | stat.S_IEXEC)
        self.lake.with_name('lean').write_text('fixture Lean identity only\n')
        self.save({'schema': 1, 'theorems': [dict(t) for t in THEOREMS], 'runs': {}})

    def load(self):
        return json.loads((self.root / ti.INVENTORY).read_text())

    def save(self, inv):
        """The generated inventory, and the committed list it was generated from."""
        for rel, data in ((ti.INVENTORY, inv), (ti.LIST, {k: v for k, v in inv.items() if k != 'runs'})):
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text(json.dumps(data))

    def producer(self):
        return {'path': str(self.lake), 'sha256': hashlib.sha256(self.lake.read_bytes()).hexdigest(),
                'bytes': self.lake.stat().st_size}

    def guard(self, name, command, log_text, outcome='success', exit_code=0, prepare=True):
        """Stub guard metadata; prepare valid commands as a fresh selected-producer run."""
        tools = []
        try:
            build = ti.parse_build_command(self.root, command, lake=str(self.lake))
            if prepare:
                command = build.invocation(self.lake)
            observer = {'path': '/fixture/observer', 'sha256': 'e' * 64, 'bytes': 1}
            tools = [self.producer(), observer, observer]
        except ti.Error:
            pass  # Malformed commands remain malformed for rejection controls.
        log = self.root.parent / f'{name}.log'
        log.write_text(log_text)
        report = self.root.parent / f'{name}.json'
        report.write_text(json.dumps({
            'schema': 1, 'cwd': str(self.root), 'command': command, 'requested_command': command,
            'tools': tools, 'outcome': outcome, 'exit_code': exit_code,
            'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest(), 'log_truncated': False,
            'pins': [{'path': str((self.root / 'lean-toolchain').resolve()),
                      'sha256': ti.sha256(self.root / 'lean-toolchain'),
                      'bytes': (self.root / 'lean-toolchain').stat().st_size}],
            'revision': {'head': 'f' * 40, 'tracked_dirty': False}, 'started_utc': '2026-10-07T00:00:00'}))
        return report, log

    def record(self, run, zig, report, log, target='linux'):
        self.assert_main(['record', '--run', run, '--zig', zig, '--target', target,
                          '--guard-report', str(report), '--guard-log', str(log)])

    def assert_main(self, argv, code=0):
        status = ti.main(['--root', str(self.root), *argv])
        if status != code:
            raise AssertionError(f'{argv}: exit {status}, wanted {code}')

    def record_all(self):
        """The one committed run: every module over its own translation, the 0.15.2 demo golden
        through its case module."""
        self.record('committed', '0.16.0', *self.guard('committed', ['lake', 'build', 'Proofs'], 'Build completed\n'))
        ti.check(self.root, write=True)

    def errors(self):
        return ti.check(self.root)


class FixtureTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.temp.name) / 'repo')
        self.selected_lake_impl = ti.selected_lake
        resolver = mock.patch.object(ti, 'selected_lake', return_value=self.fx.lake)
        self.lake_resolver = resolver.start()
        self.addCleanup(resolver.stop)

    def tearDown(self):
        self.temp.cleanup()

    def assertError(self, fragment):
        errors = self.fx.errors()
        self.assertTrue(any(fragment in e for e in errors), errors)

    def assertRunCurrent(self, run_id, expected):
        with mock.patch.object(regen, 'ROOT', self.fx.root):
            self.assertEqual(regen.run_is_current(ti, self.fx.load()['runs'][run_id]), expected)

    def step_inventory(self, guarded=None):
        """regen.step_inventory over the fixture, with no guard, build, record command or compiler
        executed: only its dispatch (and the inventory file it rewrites, restored afterwards)."""
        path = self.fx.root / ti.INVENTORY
        before = path.read_text()
        calls = {'guarded': mock.Mock(return_value=('report.json', 'guard.log')), 'run': mock.Mock()}
        try:
            with mock.patch.object(regen, 'ROOT', self.fx.root), \
                    mock.patch.object(regen, 'load', return_value=ti), \
                    mock.patch.object(regen, 'guarded', calls['guarded']), \
                    mock.patch.object(regen, 'run', calls['run']), \
                    mock.patch.object(regen, 'lake_env', return_value={}):
                regen.step_inventory(False)
        finally:
            path.write_text(before)
        return calls

    def assertReplayRuns(self, *run_ids):
        """Exactly these planned runs are rebuilt (the others are kept): each one from the plan,
        never from a recorded command."""
        plan = ti.plan(self.fx.root, ti.load_list(self.fx.root))
        order = [name for name in plan if name in run_ids]  # the plan's order
        self.assertEqual(sorted(order), sorted(run_ids), 'not planned runs')
        calls = self.step_inventory()
        guarded = calls['guarded'].call_args_list
        self.assertEqual([call.args[0] for call in guarded], ['inventory-' + name for name in order])
        for call, name in zip(guarded, order):
            command = call.args[1]
            self.assertEqual(ti.parse_build_command(self.fx.root, command, lake=str(self.fx.lake)).modules,
                             plan[name]['modules'])
        records = [mock.call([regen.PY, '-B', 'scripts/theorem-inventory.py', 'record', '--run', name,
                              '--zig', plan[name]['zig'], '--target', plan[name]['target'],
                              '--guard-report', 'report.json', '--guard-log', 'guard.log'])
                   for name in order]
        self.assertEqual(calls['run'].call_args_list,
                         records + [mock.call([regen.PY, '-B', 'scripts/theorem-inventory.py', 'write']),
                                    mock.call([regen.PY, '-B', 'scripts/theorem-inventory.py', 'check'])])
        return guarded

    def assertReplayRejected(self):
        """A recorded command is never replayed: an unsupported one is dropped, and the planned
        runs are rebuilt from the plan."""
        self.assertReplayRuns(*ti.plan(self.fx.root, ti.load_list(self.fx.root)))

    def assertBuildCommandRejected(self, command, run_id, theorem, translation, closure):
        inv = self.fx.load()
        run = inv['runs']['committed']
        run['command'] = command
        inv['runs'] = {'committed': run}
        self.fx.save(inv)
        self.assertIsNone(ti.current_result(self.fx.root, inv, theorem, translation, closure))
        self.assertRunCurrent('committed', False)
        self.assertReplayRejected()
        report, log = self.fx.guard(run_id, command, '')
        with contextlib.redirect_stderr(io.StringIO()):
            self.fx.assert_main(['record', '--run', run_id, '--zig', '0.16.0',
                                 '--guard-report', str(report), '--guard-log', str(log)], code=1)
        self.assertEqual(self.fx.load()['runs'], inv['runs'])

    def test_translations_follow_check_sh(self):
        ti.golden_cases.cache_clear()
        self.assertEqual(ti.translations(self.fx.root, 'demo'), [
            {'zig': '0.16.0', 'target': 'linux', 'gen': 'Proofs/Demo/Gen.lean'},
            {'zig': '0.15.2', 'target': 'linux', 'gen': 'tests/golden/0.15.2/demo/Gen.lean'}])
        self.assertEqual([t['zig'] for t in ti.translations(self.fx.root, 'conc')], ['0.16.0'])
        darwin = self.fx.root / 'tests/golden/0.16.0/conc/Gen-darwin.lean'
        darwin.parent.mkdir(parents=True)
        darwin.write_text('x')
        ti.golden_cases.cache_clear()
        self.assertEqual(ti.translations(self.fx.root, 'conc')[1],
                         {'zig': '0.16.0', 'target': 'darwin', 'gen': str(darwin.relative_to(self.fx.root))})
        # A host from an AIR directory alone takes the version's golden (check.sh's order).
        (self.fx.root / 'tests/golden/0.15.2/demo/air-linux-aarch64').mkdir()
        (self.fx.root / 'tests/golden/0.15.2/demo/air-linux-aarch64/x.air').write_text('')
        ti.golden_cases.cache_clear()
        self.assertEqual(ti.translations(self.fx.root, 'demo')[2],
                         {'zig': '0.15.2', 'target': 'linux-aarch64', 'gen': 'tests/golden/0.15.2/demo/Gen.lean'})
        # An example is a directory with its Zig source: without it, no translation is required.
        (self.fx.root / 'examples/conc/conc.zig').unlink()
        ti.golden_cases.cache_clear()
        self.assertEqual(ti.translations(self.fx.root, 'conc'), [])

    def test_missing_generated_inventory_fails_closed(self):
        (self.fx.root / ti.INVENTORY).unlink()
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            self.fx.assert_main(['check'], code=1)
        self.assertIn('scripts/generated.py materialize', error.getvalue())
        self.assertEqual(ti.check(self.fx.root, list_only=True), [])  # the committed list needs no generated file

    def test_inventory_generated_from_another_list_fails_closed(self):
        inv = self.fx.load()
        inv['theorems'][0]['domain'] = 'a narrower domain'
        (self.fx.root / ti.INVENTORY).write_text(json.dumps(inv))
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            self.fx.assert_main(['check'], code=1)
        self.assertIn('generated from a different', error.getvalue())
        self.assertIn('scripts/generated.py materialize', error.getvalue())

    def test_missing_generated_document_fails_closed(self):
        self.fx.record_all()
        (self.fx.root / ti.DOC).unlink()
        self.assertError('scripts/generated.py materialize')

    def test_plan_is_derived_from_the_list(self):
        # One run: each theorem's module over its own translation and each case module of its
        # case theorems over the case's own translation. No module is built against another one.
        self.assertEqual(ti.plan(self.fx.root, ti.load_list(self.fx.root)), {
            'committed': {'zig': '0.16.0', 'target': 'linux',
                          'modules': ['Proofs.Conc.Proofs', 'Proofs.Demo.Proofs', CASE_MODULE]}})
        # An excluded translation needs no build.
        inv = self.fx.load()
        inv['theorems'][0]['excluded'] = [{'zig': '0.15.2', 'target': 'linux', 'reason': 'differs'}]
        self.fx.save(inv)
        self.assertEqual(ti.plan(self.fx.root, ti.load_list(self.fx.root))['committed']['modules'],
                         ['Proofs.Conc.Proofs', 'Proofs.Demo.Proofs'])
        self.assertEqual(ti.plan(self.fx.root, {'theorems': []}), {})

    def test_no_run_is_no_result(self):
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertError(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)')
        self.assertError('Conc.main_spec: no current check result for 0.16.0/linux')

    def test_recorded_runs_pass(self):
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        runs = self.fx.load()['runs']
        self.assertEqual(list(runs), ['committed'])
        run = runs['committed']
        self.assertIn(CASE_MODULE, run['modules'])
        self.assertEqual(run['gens']['demo']['path'], 'Proofs/Demo/Gen.lean')
        self.assertEqual(run['gens'][CASE_GEN_MODULE]['path'], CASE_GEN)
        self.assertEqual(run['command'], [str(self.fx.lake), 'build', 'Proofs'])
        doc = (self.fx.root / ti.DOC).read_text()
        self.assertIn('`Demo.f_spec`', doc)
        self.assertIn('0.16.0/linux: pass, run `committed`', doc)
        self.assertIn(f'0.15.2/linux: pass via `{CASE}.f_spec`, run `committed`', doc)

    def test_retained_translation(self):
        # A theorem over a retained translation (`gen`): only that file, its version from the
        # profile record; a run records it under its module, and an edit makes the run stale.
        (self.fx.root / 'Proofs/Demo/Iface.lean').write_text(
            f'{profile_line("0.17.1")}namespace Demo.Iface\ndef g : Nat := 0\nend Demo.Iface\n')
        (self.fx.root / 'Proofs/Demo/IfaceProofs.lean').write_text(
            'import Proofs.Demo.Iface\nnamespace Demo\ntheorem g_spec : Iface.g = 0 := rfl\nend Demo\n')
        inv = self.fx.load()
        inv['theorems'].append({'name': 'Demo.g_spec', 'module': 'Proofs.Demo.IfaceProofs', 'example': 'demo',
                                'gen': 'Proofs/Demo/Iface.lean', 'scope': 'sequential', 'domain': 'g'})
        self.fx.save(inv)
        self.assertError('Demo.g_spec: no current check result for 0.17.1/linux (Proofs/Demo/Iface.lean)')
        # Its own retained translation is the only one: no case theorem is derived for it.
        self.assertFalse(any('Demo.g_spec' in e and 'case' in e for e in self.fx.errors()))
        self.assertIn('Proofs.Demo.IfaceProofs',
                      ti.plan(self.fx.root, ti.load_list(self.fx.root))['committed']['modules'])
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        self.assertEqual(self.fx.load()['runs']['committed']['gens']['Proofs.Demo.Iface']['path'],
                         'Proofs/Demo/Iface.lean')
        gen = self.fx.root / 'Proofs/Demo/Iface.lean'
        gen.write_text(gen.read_text() + '\n')
        self.assertError('Demo.g_spec: no current check result for 0.17.1/linux')
        inv = self.fx.load()
        inv['theorems'][-1].update(name='Demo.f_spec', module='Proofs.Demo.Proofs')
        self.fx.save(inv)
        self.assertError('Demo.f_spec: Proofs.Demo.Proofs does not import Proofs.Demo.Iface')

    def test_canonical_and_deeper_gen_coexist_and_invalidate_separately(self):
        profile = {'profile': {'zig_version': '0.16.0', 'target_triple': 'x86_64-linux-musl'}}
        case_path = 'Proofs/Demo/Gen/V0_16_0/Linux/Gen.lean'
        case_module = 'Proofs.Demo.Gen.V0_16_0.Linux.Gen'
        gen = self.fx.root / case_path
        gen.parent.mkdir(parents=True)
        gen.write_text(f'{ti.PROFILE_PREFIX}{json.dumps(profile)}\n'
                       'namespace Demo.Gen.V0_16_0.Linux\ndef g : Nat := 0\nend Demo.Gen.V0_16_0.Linux\n')
        (self.fx.root / 'Proofs/Demo/CaseProofs.lean').write_text(
            f'import Proofs.Demo.Gen\nimport {case_module}\n'
            'namespace Demo\ntheorem case_spec : Gen.V0_16_0.Linux.g = 0 := rfl\nend Demo\n')
        inv = self.fx.load()
        inv['theorems'].append({'name': 'Demo.case_spec', 'module': 'Proofs.Demo.CaseProofs',
                                'example': 'demo', 'gen': case_path,
                                'scope': 'sequential', 'domain': 'g'})
        self.fx.save(inv)
        self.fx.record_all()

        self.assertEqual(self.fx.errors(), [])
        run = self.fx.load()['runs']['committed']
        canonical = 'Proofs/Demo/Gen.lean'
        self.assertEqual(run['gens']['demo'],
                         {'path': canonical, 'sha256': ti.sha256(self.fx.root / canonical)})
        self.assertEqual(run['gens'][case_module], {'path': case_path, 'sha256': ti.sha256(gen)})
        self.assertNotIn(case_module, run['sources'])
        self.assertEqual(run['gens'][CASE_GEN_MODULE], {'path': CASE_GEN, 'sha256': ti.sha256(self.fx.root / CASE_GEN)})

        gen.write_text(gen.read_text() + '\n')
        errors = self.fx.errors()
        self.assertTrue(any('Demo.case_spec: no current check result for 0.16.0/linux' in e
                            for e in errors), errors)
        self.assertFalse(any('Demo.f_spec: no current check result' in e for e in errors), errors)
        self.fx.record('case-refresh', '0.16.0', *self.fx.guard(
            'case-refresh', ['lake', 'build', 'Proofs.Demo.CaseProofs'], 'Build completed\n'))
        ti.check(self.fx.root, write=True)
        self.assertEqual(self.fx.errors(), [])
        self.assertEqual(self.fx.load()['runs']['case-refresh']['gens'][case_module]['sha256'],
                         ti.sha256(gen))

    def test_imported_deeper_gen_without_profile_is_hash_checked(self):
        helper = self.fx.root / 'Proofs/Demo/Helper/Gen.lean'
        helper.parent.mkdir(parents=True)
        helper.write_text('namespace Demo.Helper\ndef g : Nat := 0\nend Demo.Helper\n')
        proof = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proof.write_text('import Proofs.Demo.Helper.Gen\n' + proof.read_text())
        self.fx.record_all()

        self.assertEqual(self.fx.errors(), [])
        run = self.fx.load()['runs']['committed']
        self.assertEqual(run['gens']['Proofs.Demo.Helper.Gen'],
                         {'path': 'Proofs/Demo/Helper/Gen.lean', 'sha256': ti.sha256(helper)})
        self.assertNotIn('Proofs.Demo.Helper.Gen', run['sources'])
        helper.write_text(helper.read_text() + '\n')
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')

    def test_legacy_incomplete_or_foreign_deeper_gen_evidence_is_rejected(self):
        # Stub inventory records, including a legacy-incomplete shape, never real Lean
        # qualification.
        helper_path = 'Proofs/Demo/Aux/Gen.lean'
        helper_module = 'Proofs.Demo.Aux.Gen'
        helper = self.fx.root / helper_path
        helper.parent.mkdir(parents=True)
        helper.write_text('namespace Demo.Aux\ndef g : Nat := 0\nend Demo.Aux\n')
        proof = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proof.write_text(f'import {helper_module}\n' + proof.read_text())
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        self.assertRunCurrent('committed', True)
        canonical_sha = ti.sha256(self.fx.root / 'Proofs/Demo/Gen.lean')
        foreign = 'tests/foreign-gen.lean'
        (self.fx.root / foreign).write_bytes(helper.read_bytes())
        inv = self.fx.load()
        for run in inv['runs'].values():
            run['gens'][helper_module]['path'] = foreign
        self.fx.save(inv)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertRunCurrent('committed', False)
        self.assertReplayRuns('committed')

        for run in inv['runs'].values():
            del run['gens'][helper_module]
        self.fx.save(inv)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertRunCurrent('committed', False)
        self.assertReplayRuns('committed')
        helper.write_text(helper.read_text() + '\n')
        self.assertEqual(ti.sha256(self.fx.root / 'Proofs/Demo/Gen.lean'), canonical_sha)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertRunCurrent('committed', False)
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        self.assertRunCurrent('committed', True)
        self.assertReplayRuns()

    def test_regen_preserves_toolchain_all_entry_hashes_and_module_membership(self):
        self.fx.record_all()
        self.assertRunCurrent('committed', True)
        self.assertReplayRuns()
        with mock.patch.object(regen, 'ROOT', self.fx.root):
            run = self.fx.load()['runs']['committed']
            run['lean_toolchain_sha256'] = '0' * 64
            self.assertFalse(regen.run_is_current(ti, run))
            run = self.fx.load()['runs']['committed']
            run['gens']['extra'] = {'path': 'Proofs/Demo/Gen.lean', 'sha256': '0' * 64}
            self.assertFalse(regen.run_is_current(ti, run))
            run = self.fx.load()['runs']['committed']
            run['sources']['Proofs.Demo.Missing'] = '0' * 64
            self.assertFalse(regen.run_is_current(ti, run))
        (self.fx.root / 'Proofs/Demo/Extra.lean').write_text('def extra : Nat := 0\n')
        self.assertRunCurrent('committed', False)
        self.assertReplayRuns('committed')

    def test_unsupported_recorded_commands_are_noncurrent(self):
        self.fx.record_all()
        theorem = THEOREMS[0]
        translation = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        script = str(self.fx.root / 'scripts/theorem-inventory.py')
        # The removed swap builds are among them: only a direct Lake build is a result.
        for command in (None, [], ['unknown'], ['/bin/echo', 'swap-build', '--', 'Proofs'],
                        ['python3', 'x', 'swap-build', '--', 'Proofs'],
                        ['python3', '-c', 'pass', script, 'swap-build', '--', 'Proofs'],
                        ['env', 'python3', script, 'swap-build', '--', 'Proofs'],
                        ['python3', script, '--root', str(self.fx.root / 'other'), 'swap-build', 'Proofs'],
                        ['python3', script, 'check'], ['python3', script, 'swap-build', '--help'],
                        ['python3', script, 'swap-build', '--swap'],
                        ['python3', script, 'swap-build', '--swap=demo.=Proofs/Demo/Gen.lean', 'Proofs'],
                        ['lake', 'env', 'lean', 'Proofs'], ['lake', 'build'],
                        ['lake', '--help', 'build', 'Proofs'], ['lake', '--version'],
                        ['lake', 'build', '--', 'Proofs']):
            with self.subTest(command=command):
                self.assertBuildCommandRejected(command, 'unsupported', theorem, translation, closure)

    def test_lake_workspace_or_unknown_options_are_rejected_in_every_position(self):
        self.fx.record_all()
        theorem = THEOREMS[0]
        translation = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        for option in (['--dir', 'OTHER'], ['--dir=OTHER'], ['-d', 'OTHER'],
                       ['--file', 'other.toml'], ['-fother.toml'], ['-Kkey=value'],
                       ['--packages', 'other.json'], ['--update'], ['--old'], ['--unknown']):
            for command in (['lake', *option, 'build', 'Proofs'],
                            ['lake', 'build', *option, 'Proofs'],
                            ['lake', 'build', 'Proofs', *option]):
                with self.subTest(command=command):
                    with self.assertRaisesRegex(ti.Error, 'unsupported Lake option'):
                        ti.parse_build_command(self.fx.root, command)
                    self.assertBuildCommandRejected(command, 'workspace', theorem, translation, closure)

    def test_root_preserving_lake_options_record_and_remain_current(self):
        theorem = THEOREMS[0]
        translation = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        for command in (['lake', '--rehash', 'build', 'Proofs.Demo.Proofs'],
                        ['lake', '-H', 'build', 'Proofs.Demo.Proofs'],
                        ['lake', 'build', '-H', 'Proofs.Demo.Proofs'],
                        ['lake', 'build', 'Proofs.Demo.Proofs', '--rehash', '--no-build',
                         '--log-level=error', '--fail-level', 'warning', '--quiet'],
                        ['lake', '--verbose', 'build', 'Proofs', '--json', '--no-ansi', '--offline']):
            with self.subTest(command=command):
                self.fx.record('valid', '0.16.0', *self.fx.guard('valid', command, 'ok\n'))
                inv = self.fx.load()
                self.assertRunCurrent('valid', True)
                self.assertEqual(ti.current_result(self.fx.root, inv, theorem,
                    translation, closure), 'valid')

    def test_build_targets_use_shared_module_spelling_and_keep_path_refusal(self):
        modules = ["Proofs.Demo.Proofs'", 'Proofs.Demo.Proofs!', 'Proofs.Demo.Proofs?']
        build = ti.parse_build_command(self.fx.root, [str(self.fx.lake), 'build', *modules], lake=str(self.fx.lake))
        self.assertEqual(build.modules, modules)
        self.fx.record_all()
        theorem = THEOREMS[0]
        translation = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        for module in ('Proofs..Demo', 'Proofs.Demo.', 'Proofs/Demo', '../Proofs', '/Proofs',
                       '«Proofs»', 'Próofs', 'Proofs Other', 'Proofs\nimport Evil'):
            command = [str(self.fx.lake), 'build', module]
            with self.subTest(command=command):
                self.assertBuildCommandRejected(command, 'invalid-target', theorem, translation, closure)

    def test_no_build_records_renew_with_rebuilding_enabled(self):
        module = 'Proofs.Demo.Proofs'
        self.fx.record('no-build', '0.16.0', *self.fx.guard(
            'no-build', [str(self.fx.lake), '--rehash', 'build', '--no-build', module],
            'already current\n', prepare=False))
        saved = self.fx.load()['runs']['no-build']
        self.assertIn('--no-build', saved['command'])
        self.assertRunCurrent('no-build', True)
        proof = self.fx.root / ti.module_path(module)
        proof.write_text(proof.read_text() + '\n-- source changed\n')
        self.assertRunCurrent('no-build', False)
        calls = self.assertReplayRuns('committed')  # planned afresh, never `--no-build`
        self.assertEqual(calls[0].args[1][1:], ['build', 'Proofs.Conc.Proofs', module, CASE_MODULE])
        self.assertEqual(self.fx.load()['runs']['no-build'], saved)

    def test_renewal_skips_modules_deleted_since_the_recording(self):
        gone = self.fx.root / ti.module_path('Proofs.Demo.Gone')
        gone.write_text('theorem gone : True := trivial\n')
        command = [str(self.fx.lake), 'build', 'Proofs', 'Proofs.Demo.Gone', 'Proofs.Demo.Proofs']
        self.fx.record('committed', '0.16.0', *self.fx.guard('committed', command, 'built\n', prepare=False))
        gone.unlink()
        proof = self.fx.root / ti.module_path('Proofs.Demo.Proofs')
        proof.write_text(proof.read_text() + '\n-- source changed\n')
        self.assertRunCurrent('committed', False)
        calls = self.assertReplayRuns('committed')  # a deleted module is not planned
        self.assertEqual(calls[0].args[1], [str(self.fx.lake), 'build', 'Proofs.Conc.Proofs', 'Proofs.Demo.Proofs',
                                            CASE_MODULE])
        # With every target gone the renewal would be a bare default-target build: refused.
        inv = self.fx.load()
        inv['runs']['committed']['command'] = [str(self.fx.lake), 'build', 'Proofs.Demo.Gone']
        self.fx.save(inv)
        self.assertReplayRejected()

    def test_case_translation_imports_are_recorded_and_checked(self):
        # A case's own translation can import other `Proofs` modules: the case result is current
        # only while they are, and the public result does not depend on them.
        helper_module = 'Proofs.Extra.Helper'
        helper = self.fx.root / ti.module_path(helper_module)
        helper.parent.mkdir(parents=True)
        helper.write_text('def helper : Nat := 0\n')
        gen = self.fx.root / CASE_GEN
        first, rest = gen.read_text().split('\n', 1)
        gen.write_text(f'{first}\nimport {helper_module}\n{rest}')
        self.fx.record_all()  # Stub attestation only; this does not qualify a real translation.
        self.assertEqual(self.fx.errors(), [])
        inv = self.fx.load()
        saved = inv['runs']['committed']
        self.assertIn(helper_module, saved['modules'])
        self.assertEqual(saved['sources'][helper_module], ti.sha256(helper))
        self.assertIn(helper_module, ti.closure(self.fx.root, [CASE_MODULE]))
        self.assertNotIn(helper_module, ti.closure(self.fx.root, [THEOREMS[0]['module']]))
        incomplete = deepcopy(inv)
        incomplete['runs']['committed']['modules'].remove(helper_module)
        with mock.patch.object(regen, 'ROOT', self.fx.root):
            self.assertFalse(regen.run_is_current(ti, incomplete['runs']['committed']))
        self.fx.save(incomplete)
        self.assertError(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)')
        self.fx.save(inv)
        helper.write_text(helper.read_text() + '-- changed dependency\n')
        errors = self.fx.errors()
        self.assertIn(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)',
                      errors)
        self.assertFalse(any('0.16.0/linux' in e for e in errors), errors)
        self.assertRunCurrent('committed', False)
        self.assertReplayRuns('committed')

    def test_translation_classification_reuses_reads_and_invalidates_with_metadata(self):
        source = self.fx.root / 'Proofs/Demo/Extra.lean'
        source.write_text('def extra : Nat := 0\n')
        actual_open = Path.open
        reads = []

        def observed_open(path, *args, **kwargs):
            if path == source and args and args[0] == 'rb':
                reads.append(path)
            return actual_open(path, *args, **kwargs)

        with mock.patch.object(Path, 'open', observed_open):
            self.assertFalse(ti.is_translation(source))
            self.assertFalse(ti.is_translation(source))
            self.assertEqual(len(reads), 1)
            source.write_text(ti.PROFILE_PREFIX + '{}\ndef extra : Nat := 0\n')
            self.assertTrue(ti.is_translation(source))
            self.assertTrue(ti.is_translation(source))
            self.assertEqual(len(reads), 2)
            previous = source.stat()
            text = source.read_text()
            source.write_text(' ' * len(ti.PROFILE_PREFIX) + text[len(ti.PROFILE_PREFIX):])
            os.utime(source, ns=(previous.st_atime_ns, previous.st_mtime_ns + 1_000_000_000))
            self.assertEqual(source.stat().st_size, previous.st_size)
            self.assertNotEqual(source.stat().st_mtime_ns, previous.st_mtime_ns)
            self.assertFalse(ti.is_translation(source))
            self.assertFalse(ti.is_translation(source))
            self.assertEqual(len(reads), 3)

    def test_identical_run_targets_share_only_invocation_local_discovery(self):
        self.fx.record_all()
        inv = self.fx.load()
        inv['runs']['all-copy'] = deepcopy(inv['runs']['committed'])
        inv['runs']['committed']['sources']['Proofs.Demo.Proofs'] = '0' * 64
        with mock.patch.object(ti, 'library_modules', wraps=ti.library_modules) as discover:
            rows, errors = ti.results(self.fx.root, inv)
        self.assertEqual(errors, [])
        self.assertEqual(rows[0]['checks'][0]['run'], 'all-copy')
        self.assertEqual(discover.call_count, 1)
        with mock.patch.object(ti, 'library_modules', wraps=ti.library_modules) as discover:
            self.assertIsNotNone(ti.prepare_run(self.fx.root, inv['runs']['all-copy']))
            self.assertIsNotNone(ti.prepare_run(self.fx.root, inv['runs']['all-copy']))
        self.assertEqual(discover.call_count, 2)

    def test_selected_lake_lookup_fixes_pin_without_running_toolchain(self):
        # Exercise only the resolver's command construction, with Elan itself mocked.
        result = subprocess.CompletedProcess([], 0, str(self.fx.lake) + '\n', '')
        with mock.patch.object(ti.subprocess, 'run', return_value=result) as run:
            self.assertEqual(self.selected_lake_impl(self.fx.root), self.fx.lake)
        run.assert_called_once_with(['elan', 'which', 'lake'], cwd=self.fx.root,
            env={**os.environ, 'ELAN_TOOLCHAIN': 'fixture-toolchain'}, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        for result in (subprocess.CompletedProcess([], 1, '', 'not installed'),
                       subprocess.CompletedProcess([], 0, 'relative/lake\n', ''),
                       subprocess.CompletedProcess([], 0, '/missing-toolchain/bin/lake\n', '')):
            with self.subTest(result=result), mock.patch.object(ti.subprocess, 'run', return_value=result):
                with self.assertRaises(ti.Error):
                    self.selected_lake_impl(self.fx.root)

    def test_regen_guard_passes_explicit_tool_capture_before_command(self):
        # Only guard argv construction runs; its subprocess and admission are mocked.
        with mock.patch.object(regen, 'ROOT', self.fx.root), \
                mock.patch.object(regen, 'WORK', self.fx.root.parent / 'mock-guard'), \
                mock.patch.object(regen, 'run', return_value=subprocess.CompletedProcess([], 0)) as run:
            regen.guarded('nested', ['python3', 'scripts/theorem-inventory.py'], tools=[self.fx.lake])
        argv = run.call_args.args[0]
        self.assertEqual(str(argv[argv.index('--tool') + 1]), str(self.fx.lake))
        self.assertLess(argv.index('--tool'), argv.index('--'))

    def test_selected_lake_entry_resolves_its_own_custom_named_target(self):
        physical = self.fx.root.parent / 'store/lake-4.34'
        physical.parent.mkdir()
        physical.write_bytes(self.fx.lake.read_bytes())
        physical.chmod(self.fx.lake.stat().st_mode)
        linked = self.fx.root.parent / 'linked/bin/lake'
        linked.parent.mkdir(parents=True)
        linked.symlink_to(physical)
        # A Lean sibling can point somewhere unrelated: it must never select Lake's directory.
        linked.with_name('lean').symlink_to(self.fx.lake.with_name('lean'))
        result = subprocess.CompletedProcess([], 0, str(linked) + '\n', '')
        with mock.patch.object(ti.subprocess, 'run', return_value=result) as run:
            self.assertEqual(self.selected_lake_impl(self.fx.root), physical.resolve())
        self.assertEqual(run.call_args.args[0], ['elan', 'which', 'lake'])
        self.fx.lake = physical.resolve()
        with mock.patch.object(ti, 'selected_lake', return_value=self.fx.lake):
            self.fx.record_all()
            self.assertEqual(self.fx.errors(), [])
            for saved in self.fx.load()['runs'].values():
                self.assertEqual(ti.prepare_run(self.fx.root, saved)[0].lake, str(self.fx.lake))
            inv = self.fx.load()
            inv['runs'] = {'committed': inv['runs']['committed']}
            inv['runs']['committed']['command'] = ['/bin/echo', 'build', 'Proofs']
            self.fx.save(inv)
            self.assertRunCurrent('committed', False)
            self.assertReplayRejected()
        with self.assertRaises(ti.Error):
            ti.parse_build_command(self.fx.root, [str(physical), 'build', 'Proofs'])

    def test_run_preparation_is_lazy_invocation_local_and_direct_calls_are_fresh(self):
        self.fx.record_all()
        inv = self.fx.load()
        filtered = deepcopy(inv['runs']['committed'])
        filtered['outcome'] = 'child_failed'
        inv['runs']['00-failed'] = filtered
        with mock.patch.object(ti, 'prepare_run', wraps=ti.prepare_run) as prepare:
            rows, errors = ti.results(self.fx.root, inv)
            self.assertEqual(errors, [])
        # `committed` once for the public and the case result, never the failed run.
        self.assertEqual(prepare.call_count, 1)
        self.assertTrue(all(call.args[1]['outcome'] == 'success' for call in prepare.call_args_list))
        self.assertEqual(rows[0]['checks'][0]['run'], 'committed')
        self.assertEqual(rows[0]['checks'][1], {'zig': '0.15.2', 'target': 'linux',
                                                'gen': 'tests/golden/0.15.2/demo/Gen.lean',
                                                'case': f'{CASE}.f_spec', 'run': 'committed'})
        theorem = THEOREMS[0]
        tr = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        with mock.patch.object(ti, 'prepare_run', wraps=ti.prepare_run) as prepare:
            self.assertEqual(ti.current_result(self.fx.root, inv, theorem, tr, closure), 'committed')
            (self.fx.root / 'Proofs/Demo/Extra.lean').write_text('def extra : Nat := 0\n')
            self.assertIsNone(ti.current_result(self.fx.root, inv, theorem, tr, closure))
        self.assertEqual(prepare.call_count, 2)

    def test_unimported_gen_drift_is_theorem_current_but_whole_run_stale(self):
        unused = self.fx.root / 'Proofs/Unused/Gen.lean'
        unused.parent.mkdir()
        unused.write_text('def unrelated : Nat := 0\n')
        self.fx.record_all()
        unused.write_text('def unrelated : Nat := 1\n')
        self.assertEqual(self.fx.errors(), [])
        self.assertRunCurrent('committed', False)
        self.assertReplayRuns('committed')

    def test_direct_producer_capture_position(self):
        command = ['lake', 'build', 'Proofs']
        report, log = self.fx.guard('producer', command, '')
        good = json.loads(report.read_text())
        for mutation in ('missing', 'path', 'hash', 'bytes', 'position', 'pin', 'command'):
            bad = deepcopy(good)
            if mutation == 'missing':
                del bad['tools']
            elif mutation in ('path', 'hash', 'bytes'):
                key = 'sha256' if mutation == 'hash' else mutation
                bad['tools'][0][key] = {'path': '/foreign/lake', 'sha256': '0' * 64, 'bytes': 0}[key]
            elif mutation == 'position':
                # The producer is the guard's first capture (the command's executable), nowhere else.
                bad['tools'] = [good['tools'][1]] * 3 + [self.fx.producer()]
            elif mutation == 'pin':
                bad['pins'][0]['sha256'] = '0' * 64
            else:
                bad['requested_command'] = ['/bin/echo', 'success']
            report.write_text(json.dumps(bad))
            with self.subTest(mutation=mutation), contextlib.redirect_stderr(io.StringIO()):
                self.fx.assert_main(['record', '--run', 'bad-producer', '--zig', '0.16.0',
                                     '--guard-report', str(report), '--guard-log', str(log)], code=1)
            self.assertNotIn('bad-producer', self.fx.load()['runs'])
        report.write_text(json.dumps(good))
        self.fx.record('producer', '0.16.0', report, log)
        run = self.fx.load()['runs']['producer']
        self.assertEqual(run['producer'], self.fx.producer())
        build = ti.parse_build_command(self.fx.root, run['command'], lake=ti.producer_path(run))
        self.assertEqual(build.lake, str(self.fx.lake))
        self.assertRunCurrent('producer', True)

        for command in (['lake', 'build', 'Proofs'],
                        ['/foreign/toolchain/bin/lake', 'build', 'Proofs'],
                        ['python3', 'scripts/theorem-inventory.py', 'swap-build',
                         '--lake', '/foreign/toolchain/bin/lake', 'Proofs']):
            report, log = self.fx.guard('wrong-producer', command, '', prepare=False)
            with self.subTest(command=command), contextlib.redirect_stderr(io.StringIO()):
                self.fx.assert_main(['record', '--run', 'wrong-producer', '--zig', '0.16.0',
                                     '--guard-report', str(report), '--guard-log', str(log)], code=1)
            self.assertNotIn('wrong-producer', self.fx.load()['runs'])

    def test_old_records_renew_selected_producer_without_metadata_inference(self):
        self.fx.record_all()
        inv = self.fx.load()
        for run in inv['runs'].values():
            del run['producer']
        inv['runs']['committed']['command'] = ['lake', 'build', 'Proofs']
        self.fx.save(inv)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertError(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)')
        self.assertRunCurrent('committed', False)
        calls = self.assertReplayRuns('committed')
        self.assertEqual(calls[0].args[1], [str(self.fx.lake), 'build', 'Proofs.Conc.Proofs', 'Proofs.Demo.Proofs',
                                            CASE_MODULE])
        self.assertEqual(self.fx.load(), inv)  # A mocked rebuild never qualifies or rewrites old success.

    def test_cross_host_producer_paths_are_structural_and_replay_is_local(self):
        self.fx.record_all()
        inv = self.fx.load()
        foreign = '/foreign-host/toolchain/bin/lake-4.34'
        for run in inv['runs'].values():
            plan = ti.parse_build_command(self.fx.root, run['command'], lake=ti.producer_path(run))
            run['command'] = plan.invocation(Path(foreign))
            run['producer']['path'] = foreign
        self.fx.save(inv)
        def checking(operation):
            def checked(path, *args, **kwargs):
                spelling = os.fsdecode(path)
                self.assertFalse(spelling == '/foreign-host' or spelling.startswith('/foreign-host/'),
                                 'reader inspected the historical producer filesystem')
                return operation(path, *args, **kwargs)
            return checked

        resolves = self.lake_resolver.call_count
        with contextlib.ExitStack() as stack:
            for owner, name in ((Path, 'open'), (Path, 'stat'), (Path, 'resolve'),
                                (os, 'stat'), (os, 'lstat'), (os, 'readlink')):
                stack.enter_context(mock.patch.object(owner, name, checking(getattr(owner, name))))
            for predicate in (Path(foreign).is_file, Path(foreign).exists):
                with self.subTest(predicate=predicate.__name__), self.assertRaisesRegex(
                        AssertionError, 'reader inspected the historical producer filesystem'):
                    predicate()
            self.assertEqual(ti.check(self.fx.root, write=True), [])
            self.assertEqual(self.fx.errors(), [])
            self.assertRunCurrent('committed', True)
            self.assertReplayRuns()
        self.assertEqual(self.lake_resolver.call_count, resolves)
        theorem = THEOREMS[0]
        translation = ti.translations(self.fx.root, 'demo')[0]
        closure = ti.closure(self.fx.root, [theorem['module']])
        for mutation in ('missing', 'path', 'hash', 'bytes', 'pin'):
            bad = deepcopy(inv['runs']['committed'])
            if mutation == 'missing':
                del bad['producer']
            elif mutation == 'path':
                bad['producer']['path'] = '/other-host/bin/lake'
            elif mutation == 'hash':
                bad['producer']['sha256'] = 'not-a-digest'
            elif mutation == 'bytes':
                bad['producer']['bytes'] = True
            else:
                bad['lean_toolchain_sha256'] = '0' * 64
            with self.subTest(mutation=mutation), mock.patch.object(regen, 'ROOT', self.fx.root):
                self.assertFalse(regen.run_is_current(ti, bad))
                self.assertIsNone(ti.current_result(self.fx.root, {'runs': {'bad': bad}}, theorem,
                    translation, closure))
        proof = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proof.write_text(proof.read_text() + '\n')
        calls = self.assertReplayRuns('committed')
        for call in calls:
            self.assertEqual(ti.parse_build_command(self.fx.root, call.args[1], lake=str(self.fx.lake)).lake,
                             str(self.fx.lake))
            self.assertNotIn(foreign, call.args[1])

    def test_canonical_and_deeper_gen_keep_separate_keys_and_dependency_hashes(self):
        module = 'Proofs.Demo.Gen.V0_14_1.H_6c696e7578.Gen'
        path = self.fx.root / ti.module_path(module)
        path.parent.mkdir(parents=True)
        path.write_text(profile_line('0.14.1') + 'namespace Demo.Gen.V0_14_1.H_6c696e7578\ndef f : Nat := 0\n'
                        'end Demo.Gen.V0_14_1.H_6c696e7578\n')
        proof = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proof.write_text('import ' + module + '\n' + proof.read_text())
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        run = self.fx.load()['runs']['committed']
        self.assertEqual(run['gens']['demo']['path'], 'Proofs/Demo/Gen.lean')
        self.assertEqual(run['gens'][module]['path'], str(ti.module_path(module)))
        self.assertNotIn(module, run['sources'])
        path.write_text(path.read_text() + '\n')
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')

    def test_incomplete_or_foreign_deeper_gen_cannot_borrow_the_canonical_key(self):
        module = 'Proofs.Demo.Gen.V0_14_1.H_6c696e7578.Gen'
        path = self.fx.root / ti.module_path(module)
        path.parent.mkdir(parents=True)
        path.write_text('namespace Demo.Case\ndef f : Nat := 0\nend Demo.Case\n')
        proof = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proof.write_text('import ' + module + '\n' + proof.read_text())
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        inv = self.fx.load()
        for run in inv['runs'].values():
            run['gens'].pop(module, None)
        self.fx.save(inv)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')

        self.fx.record_all()
        inv = self.fx.load()
        for run in inv['runs'].values():
            if module in run['gens']:
                run['gens'][module]['path'] = 'Proofs/Demo/Gen.lean'
        self.fx.save(inv)
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')

    def test_one_version_missing(self):
        # A build without the case module checks the public translation only.
        self.fx.record('committed', '0.16.0', *self.fx.guard(
            'committed', ['lake', 'build', 'Proofs.Conc.Proofs', 'Proofs.Demo.Proofs'], 'ok\n'))
        errors = self.fx.errors()
        self.assertIn(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)', errors)
        self.assertFalse(any('0.16.0/linux' in e for e in errors), errors)

    def test_failed_run_is_no_result(self):
        self.fx.record('committed', '0.16.0', *self.fx.guard('committed', ['lake', 'build', 'Proofs'], 'error\n',
                                                       outcome='child_failed', exit_code=1))
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        self.assertError('Demo.f_spec: no current check result for 0.15.2/linux')

    def test_edited_proof_or_translation_is_stale(self):
        self.fx.record_all()
        path = self.fx.root / 'Proofs/Demo/Proofs.lean'
        path.write_text(path.read_text() + '\n')
        self.assertError('Demo.f_spec: no current check result for 0.16.0/linux')
        for edited in (CASE_GEN, CASE_PROOFS):
            with self.subTest(edited=edited):
                self.fx.record_all()
                self.assertEqual(self.fx.errors(), [])
                gen = self.fx.root / edited
                gen.write_text(gen.read_text() + '\n')
                errors = self.fx.errors()
                self.assertIn(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)',
                              errors)
                self.assertFalse(any('0.16.0/linux' in e for e in errors), errors)

    def test_excluded_translation_needs_a_reason_and_a_translation(self):
        self.case_fixture(theorems=())
        inv = self.fx.load()
        inv['theorems'][0]['excluded'] = [{'zig': '0.15.2', 'target': 'linux', 'reason': 'differs'}]
        self.fx.save(inv)
        self.assertFalse(any('Demo.f_spec' in e and '0.15.2' in e for e in self.fx.errors()), self.fx.errors())
        inv['theorems'][0]['excluded'] = [{'zig': '0.14.1', 'target': 'linux', 'reason': 'x'}]
        self.fx.save(inv)
        self.assertError('Demo.f_spec: excludes 0.14.1/linux, which is not a translation')

    def case_fixture(self, **kwargs):
        """Rewrite the 0.15.2 Linux case of `demo` (`case_files`)."""
        for rel, text in case_files(**kwargs).items():
            (self.fx.root / rel).write_text(text)

    def test_case_theorem_checks_a_translation(self):
        # The link is derived: the list names no case theorem. The case theorem's own
        # (committed) build is the result: the public module is built only against its own.
        self.assertNotIn('Cases', (self.fx.root / ti.LIST).read_text())
        self.assertEqual(ti.derived_case(THEOREMS[0], ti.translations(self.fx.root, 'demo')[1]), {
            'name': f'{CASE}.f_spec', 'module': CASE_MODULE, 'example': 'demo', 'scope': 'sequential',
            'gen': CASE_GEN, 'contracts': 'CaseContracts', 'stream': 'Gen'})
        self.assertIsNone(ti.derived_case(THEOREMS[0], ti.translations(self.fx.root, 'demo')[0]))
        self.assertError(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)')
        self.fx.record('committed', '0.16.0', *self.fx.guard('committed', ['lake', 'build', 'Proofs'], 'Build completed\n'))
        ti.check(self.fx.root, write=True)
        self.assertEqual(self.fx.errors(), [])
        self.assertIn(f'0.15.2/linux: pass via `{CASE}.f_spec`, run `committed`',
                      (self.fx.root / ti.DOC).read_text())
        # An edit of the case's translation makes the result stale.
        gen = self.fx.root / CASE_GEN
        gen.write_text(gen.read_text() + '\n')
        self.assertError(f'Demo.f_spec: no current check result for 0.15.2/linux (case theorem {CASE}.f_spec)')

    def test_golden_without_its_case_is_an_error_never_a_fallback(self):
        # No module is built against another translation than its own: a golden translation of
        # the example other than its public one needs its case module and case theorem.
        (self.fx.root / CASE_PROOFS).unlink()
        missing = (f'Demo.f_spec: 0.15.2/linux: no case module {CASE_PROOFS} '
                   f'(case theorem {CASE}.f_spec)')
        self.assertIn(missing, ti.check(self.fx.root, list_only=True))
        self.assertIn(CASE_MODULE, ti.plan(self.fx.root, ti.load_list(self.fx.root))['committed']['modules'])
        self.fx.record_all()  # a build of the public module does not stand in for it
        self.assertIn(missing, self.fx.errors())
        self.assertNotIn('0.16.0/linux', ' '.join(self.fx.errors()))
        # Without its case's own translation the case theorem has no translation to be over.
        self.case_fixture()
        (self.fx.root / CASE_GEN).unlink()
        self.assertError(f'Demo.f_spec: 0.15.2/linux: case theorem {CASE}.f_spec: ')
        # Each golden host and version is a case of its own, by the names alone.
        self.case_fixture()
        (self.fx.root / 'tests/golden/0.15.2/demo/Gen-darwin.lean').write_text('x')
        darwin = 'Demo.CaseContracts.V0_15_2.H_64617277696e'
        self.assertError(f'Demo.f_spec: 0.15.2/darwin: no case theorem {darwin}.f_spec in {CASE_PROOFS}')
        (self.fx.root / 'tests/golden/0.15.2/demo/Gen-darwin.lean').unlink()
        # A golden of the version of the committed translation is a case too: only the public
        # `Proofs/Demo/Gen.lean` is checked by the theorem's own module.
        golden = self.fx.root / 'tests/golden/0.16.0/demo/Gen.lean'
        golden.parent.mkdir(parents=True)
        golden.write_text('x')
        self.assertError('Demo.f_spec: 0.16.0/linux: no case theorem '
                         f'Demo.CaseContracts.V0_16_0.H_6c696e7578.f_spec in {CASE_PROOFS}')

    def test_missing_case_theorem(self):
        # A module's listed theorems are per-case all or none: `g_spec` has no case theorem.
        proofs = self.fx.root / 'Proofs/Demo/Proofs.lean'
        proofs.write_text(proofs.read_text().replace(
            'end Demo', 'theorem g_spec (x : Nat) : f x = x := rfl\nend Demo'))
        inv = self.fx.load()
        inv['theorems'].append({'name': 'Demo.g_spec', 'module': 'Proofs.Demo.Proofs', 'example': 'demo',
                                'scope': 'sequential', 'domain': 'every x'})
        self.fx.save(inv)
        missing = f'Demo.g_spec: 0.15.2/linux: no case theorem {CASE}.g_spec in {CASE_PROOFS}'
        self.assertError(missing)
        self.assertIn(missing, ti.check(self.fx.root, list_only=True))  # the list check (preflight) too
        # A recorded build of the public module does not stand in for it.
        self.fx.record_all()
        self.assertError(missing)
        # With both case theorems the module is checked per case; with none, both are errors and
        # the case module is still the build: never the public module against the golden.
        self.case_fixture(theorems=('f_spec', 'g_spec'))
        self.assertEqual(ti.check(self.fx.root, list_only=True), [])
        self.case_fixture(theorems=())
        errors = ti.check(self.fx.root, list_only=True)
        self.assertIn(missing, errors)
        self.assertIn(f'Demo.f_spec: 0.15.2/linux: no case theorem {CASE}.f_spec in {CASE_PROOFS}', errors)
        self.assertEqual(ti.plan(self.fx.root, ti.load_list(self.fx.root)), {
            'committed': {'zig': '0.16.0', 'target': 'linux',
                          'modules': ['Proofs.Conc.Proofs', 'Proofs.Demo.Proofs', CASE_MODULE]}})

    def test_case_theorem_needs_the_same_statement_and_translation(self):
        self.case_fixture(statement='f x = x + 0')
        self.assertError(f"Demo.f_spec: 0.15.2/linux: case theorem {CASE}.f_spec does not have this theorem's statement")
        self.case_fixture(zig='0.16.0')
        self.assertError(f'Demo.f_spec: 0.15.2/linux: case theorem {CASE}.f_spec: {CASE_GEN} is a '
                         'translation for 0.16.0/linux')
        self.case_fixture()
        inv = self.fx.load()
        inv['theorems'][0]['excluded'] = [{'zig': '0.15.2', 'target': 'linux', 'reason': 'x'}]
        self.fx.save(inv)
        self.assertError('Demo.f_spec: excludes 0.15.2/linux, which its case theorem covers')

    def test_hand_entered_case_link_rejected(self):
        # One mechanism: neither a `cases` field nor a listed case theorem.
        inv = self.fx.load()
        inv['theorems'][0]['cases'] = [{'zig': '0.15.2', 'target': 'linux', 'theorem': f'{CASE}.f_spec'}]
        self.fx.save(inv)
        self.assertError('Demo.f_spec: a case theorem is derived from its public theorem (`derived_case`); '
                         'remove its `cases` field')
        del inv['theorems'][0]['cases']
        inv['theorems'].append({'name': f'{CASE}.f_spec', 'module': CASE_MODULE,
                                'example': 'demo', 'gen': CASE_GEN, 'scope': 'sequential',
                                'domain': 'every x'})
        self.fx.save(inv)
        self.assertError(f'{CASE}.f_spec: a case theorem is derived from its public theorem '
                         '(`derived_case`); remove the entry')

    def test_case_theorem_imports_its_translation_and_not_the_public_one(self):
        # Its statement text could otherwise name the public declarations, not the case's.
        cases = self.fx.root / CASE_PROOFS
        text = cases.read_text()
        cases.write_text('import Proofs.Demo.Gen\n' + text)
        self.assertError(f'case theorem {CASE}.f_spec: {CASE_MODULE} imports the public '
                         'translation Proofs.Demo.Gen')
        cases.write_text(text.split('\n', 1)[1])
        self.assertError(f'case theorem {CASE}.f_spec: {CASE_MODULE} does not import {CASE_GEN_MODULE}')

    def test_case_block_opens_its_own_translation_and_names_no_other(self):
        prefix = f'Demo.f_spec: 0.15.2/linux: case theorem {CASE}.f_spec: the case block of {CASE_MODULE}'
        not_opened = f'{prefix} does not open its own translation {CASE_NS}'
        for opened in (None, CASE_NS + '.Sub', CASE_NS + 'x', 'Demo.Gen'):
            with self.subTest(opened=opened):
                self.case_fixture(opened=opened)
                self.assertIn(not_opened, ti.check(self.fx.root, list_only=True))
        for opened in (f'Demo.Gen {CASE_NS}', f'{CASE_NS} Nat'):
            with self.subTest(opened=opened):
                self.case_fixture(opened=opened)
                self.assertEqual(ti.check(self.fx.root, list_only=True), [])
        for other in ('Demo.Gen.V0_16_0.H_6c696e7578', 'Demo.Gen.V0_15_2.H_64617277696e',
                      'Demo.Open.V0_15_2.H_6c696e7578'):
            with self.subTest(other=other):
                self.case_fixture(body=f'open {other}\n')
                self.assertIn(f'{prefix} names {other}, which is not its own translation',
                              ti.check(self.fx.root, list_only=True))
                self.case_fixture(body=f'theorem aux : {other}.f 0 = 0 := rfl\n')
                self.assertIn(f'{prefix} names {other}, which is not its own translation',
                              ti.check(self.fx.root, list_only=True))
        # Another case's block of the same module is its own: its names do not count here.
        self.case_fixture()
        other = 'Demo.CaseContracts.V0_16_0.H_6c696e7578'
        cases = self.fx.root / CASE_PROOFS
        cases.write_text(cases.read_text() + f'namespace {other}\nopen Demo.Gen.V0_16_0.H_6c696e7578\nend {other}\n')
        self.assertEqual(ti.check(self.fx.root, list_only=True), [])
        # The text outside every case block is shared by all cases: it names no case's translation,
        # its own one included (an `open` there would hold in another case's block too).
        for other in (CASE_NS, 'Demo.Gen.V0_16_0.H_6c696e7578'):
            with self.subTest(shared=other):
                self.case_fixture()
                cases.write_text(cases.read_text() + f'open {other}\n')
                self.assertIn(f'Demo.f_spec: 0.15.2/linux: case theorem {CASE}.f_spec: '
                              f'{CASE_MODULE} names {other} outside its case blocks',
                              ti.check(self.fx.root, list_only=True))
        # A theorem of the case outside its block has no block.
        self.case_fixture()
        cases.write_text(cases.read_text().replace(f'namespace {CASE}', 'namespace Demo.CaseContracts')
                         .replace(f'end {CASE}', 'end Demo.CaseContracts'))
        self.assertIn(f'Demo.f_spec: 0.15.2/linux: no case theorem {CASE}.f_spec in {CASE_PROOFS}',
                      ti.check(self.fx.root, list_only=True))

    # Open cases: a public Open module `Proofs/Demo/Open.lean` and the Open case of 0.16.0 Linux
    # (scripts/gen-integrity.py `OPEN_INSTANCES`, patched for the fixture).
    OPEN_CASE = 'Demo.OpenContracts.V0_16_0.H_6c696e7578'
    OPEN_GEN = 'Proofs/Demo/Open/V0_16_0/H_6c696e7578/Gen.lean'
    OPEN_GEN_MODULE = 'Proofs.Demo.Open.V0_16_0.H_6c696e7578.Gen'
    OPEN_NS = 'Demo.Open.V0_16_0.H_6c696e7578'
    OPEN_CASES = 'Proofs/Demo/OpenProofsCases.lean'
    OPEN_CASES_MODULE = 'Proofs.Demo.OpenProofsCases'
    OPEN_THEOREM = {'name': 'Demo.g_spec', 'module': 'Proofs.Demo.OpenProofs', 'example': 'demo',
                    'gen': 'Proofs/Demo/Open.lean', 'scope': 'sequential', 'domain': 'g'}

    def open_instances(self, modules=None):
        """Patch scripts/gen-integrity.py `OPEN_INSTANCES` (the module `ti.GI()` loads)."""
        modules = {'OpenProofs': ('.OpenProofs', ('0.15.2',))} if modules is None else modules
        patch = mock.patch.object(ti.GI(), 'OPEN_INSTANCES', {'demo': ('OpenContracts', modules)})
        patch.start()
        self.addCleanup(patch.stop)

    def open_case_text(self, imports=None, opened=None, body=''):
        imports = self.OPEN_GEN_MODULE if imports is None else imports
        opened = self.OPEN_NS if opened is None else opened
        return (f'import {imports}\nnamespace {self.OPEN_CASE}\nopen {opened}\n{body}'
                f'theorem g_spec : g = 0 := rfl\nend {self.OPEN_CASE}\n')

    def open_fixture(self, listed=True):
        files = {
            'Proofs/Demo/Open.lean': f'{profile_line("0.16.0")}namespace Demo.Open\ndef g : Nat := 0\nend Demo.Open\n',
            'Proofs/Demo/OpenProofs.lean': ('import Proofs.Demo.Open\nnamespace Demo\nopen Demo.Open\n'
                                            'theorem g_spec : g = 0 := rfl\nend Demo\n'),
            self.OPEN_GEN: f'{profile_line("0.16.0")}namespace {self.OPEN_NS}\ndef g : Nat := 0\nend {self.OPEN_NS}\n',
            self.OPEN_CASES: self.open_case_text(),
        }
        for rel, text in files.items():
            (self.fx.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.fx.root / rel).write_text(text)
        if listed:
            inv = self.fx.load()
            inv['theorems'].append(dict(self.OPEN_THEOREM))
            self.fx.save(inv)

    def test_open_theorem_holds_for_each_open_case(self):
        self.open_instances()
        self.open_fixture()
        case = f'{self.OPEN_CASE}.g_spec'
        errors = self.fx.errors()
        self.assertIn('Demo.g_spec: no current check result for 0.16.0/linux (Proofs/Demo/Open.lean)', errors)
        self.assertIn(f'Demo.g_spec: no current check result for 0.16.0/linux Open case (case theorem {case})',
                      errors)
        self.assertFalse(any('0.15.2' in e for e in errors if 'g_spec' in e or 'Open' in e), errors)  # no API
        self.assertEqual(ti.plan(self.fx.root, ti.load_list(self.fx.root))['committed']['modules'],
                         ['Proofs.Conc.Proofs', 'Proofs.Demo.OpenProofs', self.OPEN_CASES_MODULE,
                          'Proofs.Demo.Proofs', CASE_MODULE])
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])
        run = self.fx.load()['runs']['committed']
        self.assertEqual(run['gens'][self.OPEN_GEN_MODULE]['path'], self.OPEN_GEN)
        self.assertIn(f'0.16.0/linux Open case: pass via `{case}`, run `committed`',
                      (self.fx.root / ti.DOC).read_text())
        # An edit of the Open case's translation makes its result stale, not the public one.
        gen = self.fx.root / self.OPEN_GEN
        gen.write_text(gen.read_text() + '\n')
        errors = self.fx.errors()
        self.assertEqual([e for e in errors if 'Demo.g_spec' in e],
                         [f'Demo.g_spec: no current check result for 0.16.0/linux Open case (case theorem {case})'])
        # Every version whose API the module has is a case: 0.15.2 too, once it is not excluded.
        self.open_instances({'OpenProofs': ('.OpenProofs', ())})
        errors = ti.check(self.fx.root, list_only=True)
        self.assertIn('Demo.g_spec: 0.15.2/linux Open case: no case theorem '
                      f'Demo.OpenContracts.V0_15_2.H_6c696e7578.g_spec in {self.OPEN_CASES}', errors)
        self.assertIn(f'{self.OPEN_CASES_MODULE}: Open case 0.15.2/linux: {self.OPEN_CASES} has no case block '
                      '`namespace Demo.OpenContracts.V0_15_2.H_6c696e7578`', errors)

    def test_open_case_modules_are_checked_without_listed_theorems(self):
        self.open_instances()
        self.open_fixture(listed=False)
        self.assertEqual(ti.open_case_errors(self.fx.root), [])
        self.assertEqual(ti.check(self.fx.root, list_only=True), [])
        label = f'{self.OPEN_CASES_MODULE}: Open case 0.16.0/linux'
        cases = self.fx.root / self.OPEN_CASES
        cases.write_text(cases.read_text().replace(self.OPEN_CASE, 'Demo.OpenContracts'))
        self.assertEqual(ti.check(self.fx.root, list_only=True),
                         [f'{label}: {self.OPEN_CASES} has no case block `namespace {self.OPEN_CASE}`'])
        cases.unlink()
        self.assertEqual(ti.check(self.fx.root, list_only=True), [f'{label}: no {self.OPEN_CASES}'])
        # Without a public Open module no Open case is expected.
        (self.fx.root / 'Proofs/Demo/Open.lean').unlink()
        self.assertEqual(ti.open_case_errors(self.fx.root), [])

    def test_open_case_module_checks_only_its_own_translation(self):
        self.open_instances()
        self.open_fixture()
        cases = self.fx.root / self.OPEN_CASES
        prefix = f'{self.OPEN_CASES_MODULE}: Open case 0.16.0/linux: '
        theorem = f'Demo.g_spec: 0.16.0/linux Open case: case theorem {self.OPEN_CASE}.g_spec: '
        for text, problem in (
                (self.open_case_text(imports=f'{self.OPEN_GEN_MODULE}\nimport Proofs.Demo.Open'),
                 f'{self.OPEN_CASES_MODULE} imports the public translation Proofs.Demo.Open'),
                (self.open_case_text(imports='Proofs.Demo.Open'),
                 f'{self.OPEN_CASES_MODULE} does not import {self.OPEN_GEN_MODULE}'),
                (self.open_case_text(body='theorem aux : Demo.Open.g = 0 := rfl\n'),
                 f'the case block of {self.OPEN_CASES_MODULE} names Demo.Open, which is not its own translation'),
                (self.open_case_text(body='open Demo.Open\n'),
                 f'the case block of {self.OPEN_CASES_MODULE} names Demo.Open, which is not its own translation'),
                (self.open_case_text(body='open Demo.Gen.V0_16_0.H_6c696e7578\n'),
                 f'the case block of {self.OPEN_CASES_MODULE} names Demo.Gen.V0_16_0.H_6c696e7578, '
                 'which is not its own translation'),
                (self.open_case_text(opened='Demo.Open'),
                 f'the case block of {self.OPEN_CASES_MODULE} does not open its own translation {self.OPEN_NS}')):
            with self.subTest(problem=problem):
                cases.write_text(text)
                errors = ti.check(self.fx.root, list_only=True)
                self.assertIn(prefix + problem, errors)  # every Open case (`open_case_errors`)
                self.assertTrue(any(e.startswith(theorem) and problem in e for e in errors), errors)
        cases.write_text(self.open_case_text())
        self.assertEqual(ti.check(self.fx.root, list_only=True), [])

    def test_theorem_over_the_open_module_needs_its_open_instances(self):
        self.open_fixture()
        missing = ('Demo.g_spec: Proofs.Demo.OpenProofs is over Proofs/Demo/Open.lean, but '
                   'scripts/gen-integrity.py OPEN_INSTANCES has no Open case instances of OpenProofs')
        self.assertIn(missing, ti.check(self.fx.root, list_only=True))  # no `demo` family at all
        self.open_instances({'Other': ('.Other', ())})
        self.assertIn(missing, ti.check(self.fx.root, list_only=True))
        self.assertIn(f'Proofs.Demo.OtherCases: Open case 0.16.0/linux: no Proofs/Demo/OtherCases.lean',
                      ti.check(self.fx.root, list_only=True))
        with self.assertRaisesRegex(ti.Error, 'no Open case instances of OpenProofs'):
            ti.plan(self.fx.root, ti.load_list(self.fx.root))

    def test_narrow_theorem_labeled_all_schedules_in_docs(self):
        self.fx.record_all()
        doc = self.fx.root / 'docs/proofs.md'
        doc.write_text(doc.read_text().replace('`main_sc` (one schedule)', '`main_sc` (0 under every schedule)'))
        self.assertError('docs/proofs.md:8: says every schedule of `main_sc`, whose scope is single-schedule')

    def test_prose_claim_and_negated_rule(self):
        self.fx.record_all()
        readme = self.fx.root / 'README.md'
        readme.write_text('A one-schedule theorem is not labeled all-schedules; see `main_sc`.\n'
                          '`main_sc` holds under every schedule.\n')
        errors = self.fx.errors()
        self.assertEqual([e for e in errors if 'README.md' in e],
                         ['README.md:2: says every schedule of `main_sc`, whose scope is single-schedule'])

    def test_doc_comment_claim_on_narrow_theorem(self):
        self.fx.record_all()
        path = self.fx.root / 'Proofs/Conc/Proofs.lean'
        path.write_text(path.read_text().replace('/-- One schedule. -/', '/-- 0 under every schedule. -/'))
        self.fx.record_all()
        self.assertError('Conc.main_sc: its doc comment claims every schedule')

    def test_section_comment_is_not_a_doc_comment(self):
        path = self.fx.root / 'Proofs/Conc/Proofs.lean'
        path.write_text(path.read_text().replace(
            '/-- One schedule. -/', '/-! The specs over all schedules are above.\n-/'))
        self.fx.record_all()
        self.assertEqual(self.fx.errors(), [])

    def test_all_schedules_scope_needs_the_statement(self):
        inv = self.fx.load()
        inv['theorems'][2]['scope'] = 'all-schedules'
        self.fx.save(inv)
        self.assertError('Conc.main_sc: scope all-schedules, but its statement does not quantify')

    def test_fair_schedules_scope_needs_the_premise(self):
        inv = self.fx.load()
        inv['theorems'][1]['scope'] = 'fair-schedules'
        self.fx.save(inv)
        self.assertError(f"{inv['theorems'][1]['name']}: scope fair-schedules, but its statement does not assume")

    def test_completion_witness(self):
        ti.check(self.fx.root, write=True)
        table = (self.fx.root / ti.DOC).read_text()
        self.assertIn('| all-schedules (no run shown to complete) |', table)
        inv = self.fx.load()
        inv['theorems'][1]['completes'] = 'Conc.main_sc'
        self.fx.save(inv)
        self.assertFalse(any('completion witness' in e for e in self.fx.errors()))
        ti.check(self.fx.root, write=True)
        self.assertNotIn('no run shown to complete', (self.fx.root / ti.DOC).read_text())
        for witness, fragment in (('Demo.f_spec', 'is not a listed single- or bounded-schedule'),
                                  ('Conc.missing', 'is not a listed single- or bounded-schedule')):
            inv['theorems'][1]['completes'] = witness
            self.fx.save(inv)
            self.assertError(fragment)
        # A witness about another program does not count.
        inv['theorems'][1]['completes'] = 'Conc.main_sc'
        self.fx.save(inv)
        path = self.fx.root / 'Proofs/Conc/Proofs.lean'
        path.write_text(path.read_text().replace('(sched []) main mem0', '(sched []) other mem0'))
        self.assertError('does not show a completed `Sched.run` of the same program')

    def test_unknown_scope_and_missing_theorem(self):
        inv = self.fx.load()
        inv['theorems'][0]['scope'] = 'most-schedules'
        inv['theorems'][1]['name'] = 'Conc.gone_spec'
        self.fx.save(inv)
        self.assertError("Demo.f_spec: unknown scope 'most-schedules'")
        self.assertError('Conc.gone_spec: no `theorem` of this name')

    def test_unlisted_proved_example(self):
        inv = self.fx.load()
        del inv['theorems'][0]
        self.fx.save(inv)
        self.assertError('docs/proofs.md: `f_spec` (Proofs.Demo.Proofs) is not in')

    def test_stale_document(self):
        self.fx.record_all()
        doc = self.fx.root / ti.DOC
        doc.write_text(doc.read_text().replace('every x', 'every y'))
        self.assertError('docs/theorem-inventory.md is stale')

    def test_record_rejects_a_foreign_log(self):
        report, log = self.fx.guard('committed', ['lake', 'build', 'Proofs'], 'ok\n')
        log.write_text('edited\n')
        self.fx.assert_main(['record', '--run', 'x', '--zig', '0.16.0', '--guard-report', str(report),
                             '--guard-log', str(log)], code=1)
        self.assertEqual(self.fx.load()['runs'], {})

    def test_record_rejects_a_translation_that_is_not_fresh(self):
        # A case's own translation is attested like every recorded translation file.
        (self.fx.root / 'scripts/STALE').write_text(CASE_GEN + '\n')
        report, log = self.fx.guard('committed', ['lake', 'build', 'Proofs'], 'ok\n')
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            self.fx.assert_main(['record', '--run', 'x', '--zig', '0.16.0', '--guard-report', str(report),
                                 '--guard-log', str(log)], code=1)
        self.assertIn(CASE_GEN, error.getvalue())
        self.assertEqual(self.fx.load()['runs'], {})


class ApplicabilityTests(unittest.TestCase):
    """`applicability`: the theorems that hold for the module a differential run executed."""
    SPEC = ('theorem main_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} '
            '{o : Nat → Nat}%s {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)\n'
            '    (h : (Sched.run env dispatch fuel o (main io) (mem0 σ)).run = some (.ok (v, m))) : v = .ok 0 := sorry\n')

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.fx = Fixture(Path(temp.name) / 'repo')
        resolver = mock.patch.object(ti, 'selected_lake', return_value=self.fx.lake)
        resolver.start()
        self.addCleanup(resolver.stop)
        self.executed = self.fx.root / 'Proofs/Conc/Gen.lean'
        self.prove()

    def prove(self, extra='', name='main_spec', before=''):
        path = self.fx.root / 'Proofs/Conc/Proofs.lean'
        path.write_text('import Proofs.Conc.Gen\nnamespace Conc\n' + before
                        + (self.SPEC % extra).replace('main_spec', name)
                        + 'theorem main_sc : okVal (Sched.run env dispatch 100 (sched []) main mem0) = some 0 := by\n'
                          '  decide +kernel\nend Conc\n')
        self.fx.record('committed', '0.16.0', *self.fx.guard('committed', ['lake', 'build', 'Proofs'], 'ok\n'))

    def evaluate(self, zig='0.16.0', target='linux'):
        return ti.applicability(self.fx.root, 'conc', zig, target, self.executed)

    def assertProblem(self, fragment, report):
        problems = report['problems'] + report['functions'].get('main', {'problems': []})['problems']
        self.assertTrue(any(fragment in p for p in problems), report)

    def test_a_theorem_with_a_current_build_applies(self):
        report = self.evaluate()
        self.assertEqual((report['problems'], list(report['functions'])), ([], ['main']))
        row = report['functions']['main']
        self.assertEqual((row['problems'], [t['name'] for t in row['theorems']]), ([], ['Conc.main_spec']))
        self.assertEqual((row['theorems'][0]['run'], report['runs']['committed']['outcome']), ('committed', 'success'))
        self.assertEqual(ti.named_theorem_problems(self.fx.root, 'conc', 'main', row['theorems']), [])

    def test_a_missing_module_or_theorem_blocks_the_example(self):
        named = self.evaluate()['functions']['main']['theorems']
        self.prove(name='renamed_spec')
        self.assertProblem('no `theorem` of this name', self.evaluate())
        self.assertIn('no theorem Conc.main_spec', ti.named_theorem_problems(self.fx.root, 'conc', 'main', named)[0])
        (self.fx.root / 'Proofs/Conc/Proofs.lean').unlink()
        self.assertProblem('no module Proofs.Conc.Proofs', self.evaluate())
        self.assertIn('no module Proofs/Conc/Proofs.lean', ti.named_theorem_problems(self.fx.root, 'conc', 'main', named)[0])

    def test_a_changed_statement_is_not_the_recorded_one(self):
        named = self.evaluate()['functions']['main']['theorems']
        self.prove(extra=' {k : Nat}')
        self.assertIn('not the recorded one', ti.named_theorem_problems(self.fx.root, 'conc', 'main', named)[0])

    def test_another_executed_module_is_a_problem(self):
        self.executed = self.fx.root / 'executed.lean'
        self.executed.write_text('namespace Conc\ndef main : Nat := 1\nend Conc\n')
        self.assertProblem('the executed module is not', self.evaluate())

    def test_a_further_hypothesis_is_a_problem(self):
        self.prove(extra=' (hf : fuel < 10)')
        self.assertProblem('assumes `hf : fuel < 10`', self.evaluate())
        for before in ('variable (hz : False)\ninclude hz\n', 'variable (n : Nat)\n  [Fact False]\n'):
            self.prove(before=before)
            self.assertProblem('False`', self.evaluate())

    def test_a_missing_or_stale_build_result_is_a_problem(self):
        self.executed.write_text('namespace Conc\ndef main : Nat := 2\nend Conc\n')
        self.assertProblem('no current check result', self.evaluate())
        (self.fx.root / ti.INVENTORY).unlink()
        self.assertProblem('is missing', self.evaluate())

    def test_a_version_without_a_translation_is_a_problem(self):
        self.assertProblem('no committed translation for 0.15.2/linux', self.evaluate('0.15.2'))

    def test_recognized_hypotheses_are_the_runner_s(self):
        safe = ('theorem s (env : Env) (henv : env.spawn = .available) {e : Error} (io : Io) : e ≠ .stackOverflow → '
                '(Sched.run env dispatch fuel o (main io) (mem0 σ)).run ≠ some (.error e)')
        self.assertEqual(ti.unmet_hypotheses(safe), [])
        self.assertEqual(len(ti.unmet_hypotheses(safe.replace('e ≠ .stackOverflow →', 'e ≠ .deadlock →'))), 1)
        self.assertEqual(ti.unmet_hypotheses(safe.replace('.available', '.any')), ['henv : env.spawn = .any'])
        self.assertEqual(ti.exported_programs(safe), {'main'})
        self.assertEqual(ti.exported_programs(safe.replace('dispatch', 'other')), set())
        self.assertEqual(ti.exported_programs(safe.replace('(mem0 σ)', 'm')), set())
        # A theorem about some arguments only is not about the function.
        for program in ('(main 3)', '(main defaultIo)', '(main io io)', '(main (g io))'):
            self.assertEqual(ti.exported_programs(safe.replace('(main io)', program)), set(), program)
        self.assertEqual(ti.exported_programs(safe.replace('(main io)', 'main')), {'main'})
        unbound = safe.replace(' (io : Io)', '')
        self.assertEqual(ti.exported_programs(unbound), set())
        self.assertEqual(ti.exported_programs(unbound, 'variable (io : Io)\n\n' + unbound), {'main'})


class RepositoryTests(unittest.TestCase):
    def test_all_schedules_theorems_apply_to_their_own_translation(self):
        # The build results are a whole-tree generated file, so only they may be missing here.
        golden = ROOT / 'tests/golden/0.17.1/sync/Gen.lean'
        case_gen = ROOT / ti.GI().case_api('sync', '0.17.1', 'linux')[0]
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        fresh = Path(temp.name) / 'Gen.lean'  # As a run translates it: with a profile record.
        fresh.write_text(case_gen.read_text().split('\n', 1)[0] + '\n' + golden.read_text())
        for zig, gen, case in (('0.17.1', golden, True), ('0.17.1', fresh, True),
                               ('0.16.0', ROOT / 'Proofs/Sync/Gen.lean', False)):
            report = ti.applicability(ROOT, 'sync', zig, 'linux', gen)
            row = report['functions']['rwLockSnapshotPair']
            self.assertEqual([t['name'].rsplit('.', 1)[1] for t in row['theorems']],
                             ['snapshotPair_spec', 'snapshotPair_safe'])
            self.assertEqual([('case' in t) for t in row['theorems']], [case] * 2)
            self.assertEqual([p for p in report['problems'] + row['problems']
                              if 'no current check result' not in p and str(ti.INVENTORY) not in p], [])

    def test_committed_list_is_current(self):
        # The recorded results are a whole-tree generated file (assurance/generated.json): CI's
        # `theorem-inventory` job runs the full check on it. Here the committed list alone.
        self.assertEqual(ti.check(ROOT, list_only=True), [])

    def test_threaded_clients_are_all_schedules_and_facts_are_narrower(self):
        inv = ti.load_list(ROOT)
        scope = {t['name']: t['scope'] for t in inv['theorems']}
        for name in ('Sync.RwLockRead.rwLockRead_spec', 'Sync.RwLockSnapshotPair.snapshotPair_safe',
                     'Threadsync.MutexCounter.mutexCounter_spec', 'Atomics.Stack.stackPush_safe'):
            self.assertEqual(scope[name], 'all-schedules', name)
        for name in ('sb_sc', 'mp_sees_data', 'tryLock_new'):
            self.assertEqual(scope[name], 'single-schedule', name)
        for name in ('Zig.readOpts_zero_of_floor', 'Zig.noRace_of_atomic'):
            self.assertEqual(scope[name], 'single-step', name)

    def test_f05_exclusion_is_in_the_statement_and_the_domain(self):
        inv = ti.load_list(ROOT)
        op128 = next(t for t in inv['theorems'] if t['name'] == 'op128_spec')
        self.assertIn('except 3, 5, 6 and 9', op128['domain'])
        statement = ti.declarations((ROOT / 'Proofs/Floatops/Proofs.lean').read_text())['op128_spec']
        self.assertIn('sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9', statement['statement'])

    def test_f05_full_selector_theorem_is_listed_without_exclusion(self):
        inv = ti.load_list(ROOT)
        full = next(t for t in inv['theorems'] if t['name'] == 'op128_spec_full')
        self.assertIn('every selector', full['domain'])
        statement = ti.declarations((ROOT / 'Proofs/Floatops/Proofs.lean').read_text())['op128_spec_full']
        self.assertNotIn('≠', statement['statement'])
        self.assertIn('opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel', statement['statement'])

    def test_f05_profile_follows_the_version(self):
        # `op128Profile` elaborates either profile, so pin which one each version's `op128` selects:
        # 0.16.0 (the committed Gen) gives `v016`, the 0.14.1/0.15.2 goldens give `legacy`.
        def op128(path):
            text = (ROOT / path).read_text()
            start = text.index('\ndef op128 ')
            end = text.find('\ndef ', start + 1)
            return text[start:end if end >= 0 else len(text)]
        v016 = op128('Proofs/Floatops/Gen.lean')
        self.assertIn('Zig.Float.divRt016', v016)
        self.assertNotIn('sqrtF128ViaF64', v016)
        for version in ('0.14.1', '0.15.2'):
            legacy = op128(f'tests/golden/{version}/floatops/Gen.lean')
            self.assertIn('Zig.Float.sqrtF128ViaF64', legacy, version)
            self.assertNotIn('Rt016', legacy, version)


if __name__ == '__main__':
    unittest.main()
