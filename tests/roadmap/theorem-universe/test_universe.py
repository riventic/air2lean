#!/usr/bin/env python3
"""Offline regressions for the theorem universe (F2), kernel replay (S1) and freshness (H1).

No Lean, Lake or Zig: Lean and leanchecker are replaced by small scripts. The compiled audit
itself runs in CI (`theorem_universe.py audit`) and in tests/roadmap/architecture-audit/claims.
"""
import concurrent.futures
import importlib.util
import contextlib
import io
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))


def load(name, filename):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / filename)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses resolve their defining module
    spec.loader.exec_module(module)
    return module


universe = load('theorem_universe', 'theorem_universe.py')
assumptions = load('assumptions', 'assumptions.py')
premises = load('premises', 'premises.py')


def installed_inputs(root):
    """Synthetic installed inputs; the tests never invoke Lean or Lake."""
    (root / 'bin').mkdir(parents=True)
    for name in ('lean', 'leanchecker'):
        (root / 'bin' / name).write_bytes(name.encode())
    (root / 'lib/lean').mkdir(parents=True)
    for name in ('lib/libleanshared.so', 'lib/lean/Init.olean', 'lib/lean/Init.ir.sig'):
        (root / name).write_bytes(b'original')


class UniverseTests(unittest.TestCase):
    def test_every_indexed_theorem_file_is_audited(self):
        shipped, units = universe.universe()
        self.assertEqual(shipped, assumptions.shipped_modules())
        config = premises.load_config(ROOT / premises.CONFIG)
        repo = premises.load_repository(ROOT, config)
        indexed = {f.rel for f in premises.theorem_files(repo)}
        for unit in units:
            expected = {d.name for d in repo.files[unit.file].decls if d.name}
            self.assertEqual(unit.names, tuple(sorted(expected)), unit.file)
        audited = {u.file for u in units} | {m.replace('.', '/') + '.lean' for m in shipped}
        self.assertEqual(indexed - audited, set())
        controls = {f for f, entry in premises.rejected_files(ROOT).items() if isinstance(entry, dict)}
        self.assertEqual({u.file for u in units if u.rejected}, controls)
        self.assertEqual(controls & indexed, set())
        self.assertIn('tests/roadmap/cond-late/CondLate/Neg.lean', controls)
        self.assertTrue({'tutorials/first-proof/Main.lean', 'tests/roadmap/vcs/Memory.lean',
                         'case-studies/flow-time/FlowTime/Proofs.lean'} <= audited)
        gated = {u.file: u.gate for u in units if u.gate}
        # A file that imports a gated file inherits its gate (`gate_of`), as the strength log of
        # a gated proof does (tests/roadmap/strength-log/DispatchTemplates.lean).
        self.assertEqual({f: g for f, g in gated.items() if f in universe.GATES}, universe.GATES)
        by_file = {u.file: u for u in units}
        for rel, gate in gated.items():
            if rel not in universe.GATES:
                self.assertIn(gate, {gated[d] for d in by_file[rel].deps if d in gated}, rel)

    def test_witness_fixtures_are_registered_universe_files(self):
        # The shipped audit loads them (assurance/witness-fixtures.json): ungated universe units.
        files = assumptions.witness_fixtures()
        self.assertIn('tests/roadmap/lists-fba/ListsFba/Witness.lean', files)
        units = {u.file: u for u in universe.universe()[1]}
        for rel in files:
            self.assertIsNone(units[rel].gate, rel)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'assurance').mkdir()
            for entries, error in (([{'file': 'Proofs/X.lean', 'reason': 'r'}], 'not a test source'),
                                   ([{'file': 'tests/missing.lean', 'reason': 'r'}], 'not a test source'),
                                   ([{'file': 'tests/a.lean'}], 'file, reason')):
                (root / 'assurance/witness-fixtures.json').write_text(
                    json.dumps({'description': 'd', 'fixtures': entries}))
                with self.assertRaisesRegex(ValueError, error):
                    assumptions.witness_fixtures(root)

    def test_witness_theorems_leave_the_audit_scope(self):
        report = {'modules': ['A', 'W'], 'theorem_count': 2,
                  'theorems': [{'name': 'a', 'module': 'A'}, {'name': 'a.nonvacuous', 'module': 'W'}]}
        assumptions.split_witnesses(report, ['A'], ['W'])
        self.assertEqual((report['modules'], report['witness_modules'], report['theorem_count']), (['A'], ['W'], 1))
        self.assertEqual([t['name'] for t in report['witness_theorems']], ['a.nonvacuous'])

    def test_reserved_or_invalid_module_names_are_staged(self):
        units = {u.file: u for u in universe.universe()[1]}
        for rel in ('tests/roadmap/dispatch/Proofs.lean', 'tests/roadmap/local-parent/Proofs.lean'):
            self.assertIsNone(units[rel].root)
            self.assertTrue(units[rel].module.startswith('Universe.'))
        self.assertEqual(units['tests/roadmap/idle-loops/IdleLoop/Gen.lean'].module, 'IdleLoop.Gen')

    def test_fixture_lake_modules_have_their_lake_names(self):
        # A fixture Lake module that nothing imports and that imports no local module was named
        # from its own directory (`Contracts`), so its audit and its float labels disagreed with
        # every Lake-built audit (`Outcomes.Contracts`).
        import fixtures
        lake = fixtures.source_modules(ROOT)  # Lake's own enumeration (`lake query`)
        self.assertEqual(fixtures.source_roots(ROOT), {file: root for file, root in lake.values()})
        units = {u.file: u for u in universe.universe()[1]}
        for module, (file, root) in lake.items():
            if file in units:
                self.assertEqual((units[file].module, units[file].root), (module, root), file)
        self.assertEqual(units['tests/roadmap/outcome-taxonomy/Outcomes/Contracts.lean'].module,
                         'Outcomes.Contracts')

    def test_scan_rejects_kernel_bypass_and_placeholders(self):
        source = ('-- sorry in a comment is fine\n/- set_option debug.skipKernelTC true -/\n'
                  'theorem a : True := by sorry\nset_option debug.skipKernelTC true in\n'
                  'run_cmd withOptions (·.setBool `debug.skipKernelTC true) (pure ())\n'
                  'unsafe def b := 0\n@[extern "c"] opaque c : Nat\n')
        errors, tokens = universe.scan_source('X.lean', source)
        self.assertEqual(errors, ['X.lean:3: sorry', 'X.lean:4: kernel-check bypass (set_option debug.)',
                                  'X.lean:5: kernel-check bypass (debug.skipKernelTC)'])
        self.assertEqual(tokens, {'unsafe': 1, '@[extern': 1})
        self.assertEqual(universe.scan(), [])

    def test_compile_rejects_sorry_warnings(self):
        # `lean` exits 0 on `declaration uses 'sorry'`, and examples never reach the olean.
        outputs = iter([(0, "X.lean:1:0: warning: declaration uses 'sorry'\n"), (0, ''), (1, 'error')])
        original = universe.run
        universe.run = lambda *a, **k: subprocess.CompletedProcess(a, *next(outputs))
        try:
            with tempfile.TemporaryDirectory() as temp:
                base = Path(temp)
                compile_once = lambda: universe.compile_unit('X.lean', '.', base / 'X.olean', [], base / 'x.log')
                self.assertIn("declaration uses 'sorry'", compile_once() or '')
                self.assertIsNone(compile_once())
                self.assertIn('exited 1', compile_once())
        finally:
            universe.run = original

    def test_bundles_never_share_a_declaration_name_or_module_name(self):
        unit = lambda f, root, module, names=(), deps=(): universe.Unit(f, root, module, deps, (), None, names)
        units = [unit('a/Main.lean', 'a', 'Main', ('Ex.t',)), unit('a/Solution.lean', 'a', 'Solution', ('Ex.t',)),
                 unit('b/Main.lean', 'b', 'Main', ('Other.t',)), unit('c/X.lean', 'c', 'X', ('Y.u',))]
        by_file = {u.file: u for u in units}
        bundles = universe.bundles(units, by_file, Path('/out'))
        for bundle in bundles:
            files = {u.file for u in bundle}
            self.assertFalse({'a/Main.lean', 'a/Solution.lean'} <= files)
            self.assertFalse({'a/Main.lean', 'b/Main.lean'} <= files)
        self.assertEqual(sorted(u.file for b in bundles for u in b), sorted(by_file))

    def test_no_run_has_a_unit_and_a_lake_module_that_declare_one_name(self):
        units = universe.universe()[1]
        by_file = {u.file: u for u in units}
        spoof = by_file['tests/roadmap/claims/Fixture.lean']
        name = 'Zig.Conc.Total.ReturnsWithin'
        self.assertIn(name, spoof.names)
        self.assertNotIn(name, spoof.reached)
        real = next(u for u in units if u.gate is None and not u.deps and name in u.reached)
        other = next(u for u in units if u.gate is None and not u.deps and not u.reached and u is not spoof
                     and not set(u.names) & set(spoof.names) and u.root not in (spoof.root, None))
        self.assertEqual(len(universe.bundles([spoof, real], by_file, Path('/out'))), 2)
        self.assertEqual(len(universe.bundles([spoof, other], by_file, Path('/out'))), 1)

    def test_a_clash_splits_the_run_and_an_unsplittable_one_fails_closed(self):
        # `Spoof` declares a name of `Real` that the source parse does not see (one that a command makes):
        # their run clashes and is split.
        # `Twice`'s own closure clashes: it cannot be audited at all.
        unit = lambda f: universe.Unit(f + '.lean', '.', f, (), (), None, ())
        units = [unit('Spoof'), unit('Real'), unit('Twice')]
        clash = "error: import Spoof failed, environment already contains 'N' from M"

        def audit_modules(modules, lean_path, output, cache=None, sources=None, **_):
            collision = clash if {'Spoof', 'Real'} <= set(modules) or 'Twice' in modules else None
            return {'modules': modules, 'report': str(output), 'status': 'fail' if collision else 'pass',
                    'exit_code': 1 if collision else 0, 'collision': collision, 'violations': []}

        with mock.patch.multiple(universe, universe=lambda: ([], units), compile_all=lambda *a, **_: [],
                                 prepare_compilation=lambda *a: {}, seal_compilation=lambda *a: None,
                                 audit_modules=audit_modules, compare_premises=lambda reports: [],
                                 write_report=lambda *a: None), \
                tempfile.TemporaryDirectory() as temp:
            report = universe.audit(Path(temp), False, None, None)
        audited = [r['modules'] for r in report['audits'] if r['status'] == 'pass']
        self.assertEqual(sorted(m for run in audited for m in run), ['Real', 'Spoof'])
        self.assertFalse(any({'Spoof', 'Real'} <= set(run) for run in audited))
        self.assertEqual(report['status'], 'fail')
        self.assertEqual(report['errors'], [f'Twice.lean: cannot be audited, its import closure declares a name '
                                            f'twice ({clash})'])


    def test_a_run_has_a_bounded_number_of_modules(self):
        unit = lambda n, *deps: universe.Unit(f'f{n}/M{n}.lean', f'f{n}', f'M{n}', deps, (), None, ())
        size = universe.BUNDLE_MODULES
        units = [unit(n) for n in range(2 * size + 1)]
        by_file = {u.file: u for u in units}
        packed = universe.bundles(units, by_file, Path('/out'))
        self.assertEqual([len(b) for b in packed], [size, size, 1])
        # What a run imports counts too; a module that alone has more has a run of its own.
        wide = unit('W', *(u.file for u in units[:size + 1]))
        units = [*units[size + 1:size + 4], wide]
        by_file[wide.file] = wide
        packed = universe.bundles(units, by_file, Path('/out'))
        self.assertEqual([len(b) for b in packed], [3, 1])
        units = universe.universe()[1]
        by_file = {u.file: u for u in units}
        packed = universe.bundles([u for u in units if not u.gate and not u.rejected], by_file, Path('/out'))
        self.assertLessEqual(max(len(universe.closure(b, by_file)) for b in packed if len(b) > 1), size)

    def test_the_audit_caps_its_own_memory(self):
        seen = []

        def audit(*a):
            seen.append(os.environ['AIR2LEAN_MEM_MIB'])
            return {'status': 'pass', 'errors': []}
        with tempfile.TemporaryDirectory() as temp, mock.patch.object(universe, 'audit', audit), \
                mock.patch.object(universe.assumptions, 'runtime_run', contextlib.nullcontext), \
                contextlib.redirect_stderr(io.StringIO()):
            for budget in (universe.AUDIT_MIB + 1, universe.AUDIT_MIB - 1):
                with mock.patch.dict(os.environ, {'AIR2LEAN_MEM_MIB': str(budget)}):
                    self.assertEqual(universe.main(['audit', '--output-dir', temp]), 0)
        self.assertEqual(seen, [str(universe.AUDIT_MIB), str(universe.AUDIT_MIB - 1)])


class RejectedTests(unittest.TestCase):
    """The negative controls of the fixtures (assurance/lean-files.json)."""
    REL = 'fix/Neg.lean'
    SOURCE = """import Fix.Client

namespace Fix.Client

/-- The first claim. -/
theorem one : 1 = 2 := by
  skip

theorem two (io : Nat) : io = 3 := by
  skip

def three : Nat := 3

end Fix.Client
"""
    ONE = "fix/Neg.lean:6:23: error: unsolved goals\ncase h\n⊢ 1 =\n    2\n"
    TWO = "fix/Neg.lean:10:2: error(lean.fsym): fsym: no rule for the command\n  load Ptr io✝¹ 8\nio : Nat\n⊢ io = 3\n"

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / 'fix').mkdir()
        (self.root / self.REL).write_text(self.SOURCE)
        self.fails = {'Fix.Client.one': ['⊢ 1 = 2'], 'Fix.Client.two': ['no rule for the command load Ptr io 8']}
        patcher = mock.patch.object(universe, 'ROOT', self.root)
        patcher.start()
        self.addCleanup(patcher.stop)

    def errors(self, output, status=1):
        (self.root / 'assurance').mkdir(exist_ok=True)
        (self.root / premises.REJECTED).write_text(json.dumps(
            {'reject': {self.REL: {'reason': 'r', 'fails': self.fails}}}))
        return universe.rejection_errors(self.REL, status, output)

    def test_every_theorem_has_its_stated_error(self):
        noise = 'fix/Neg.lean:9:15: warning: unused variable `io`\n  ⊢ nothing\n'
        self.assertEqual(self.errors(self.ONE + noise + self.TWO), [])

    def test_another_outcome_is_an_error(self):
        both = self.ONE + self.TWO
        self.assertEqual(self.errors('', 0), ['fix/Neg.lean: Lean accepts this negative control'])
        for status in (-9, 2, 137):  # a signal or a guard is no rejection, whatever was printed
            self.assertEqual(self.errors(both, status), [f'fix/Neg.lean: Lean exited {status}, which is no rejection'])
        for output, text in (
                (self.ONE, "two is not rejected for the stated reason ['no rule for the command load Ptr io 8']: no error"),
                (both.replace('    2', '    2 + 1'), "one is not rejected for the stated reason ['⊢ 1 = 2']"),
                (both.replace('⊢ 1 =', '⊢ 0 + 1 ='), "one is not rejected for the stated reason ['⊢ 1 = 2']"),
                (both + self.TWO, 'two is not rejected for the stated reason'),
                (both + 'fix/Neg.lean:13:0: error: unknown\n', 'an error outside its theorems'),
                (both + 'fix/Neg.lean:1:0: error: unknown module prefix\n', 'an error outside its theorems'),
                (both + 'fix/Client.lean:6:0: error: other file\n', 'an error outside its theorems')):
            with self.subTest(output=output):
                [error] = self.errors(output)
                self.assertIn(text, error)
        with self.assertRaisesRegex(ValueError, 'no negative control of a fixture'):
            universe.rejection_errors('fix/Other.lean', 1, both)

    def test_the_fixtures_own_run_is_judged_by_the_same_rule(self):
        self.errors('')
        log = self.root / 'neg.txt'
        for output, status in ((self.ONE + self.TWO, 0), (self.ONE, 1)):
            log.write_text(output)
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(universe.main(['rejected', self.REL, '--status', '1', '--log', str(log)]), status)

    def audit(self, outcome=(), clash=lambda modules: False):
        """The audit of `Client`, `Other` and the control over both (or over `Client` alone)."""
        unit = lambda name, deps=(), rejected=False: universe.Unit(
            f'fix/{name}.lean', 'fix', name, deps, (), None, (), (), rejected)
        client, other = unit('Client'), unit('Other')
        control = unit('Neg', ('fix/Client.lean', 'fix/Other.lean'), True)
        self.checked = []

        def check(u, by_file, private, context, log):
            self.checked.append((u.file, tuple(sorted(context['modules']))))
            return list(outcome)

        def audit_modules(modules, lean_path, output, cache=None, sources=None, **_):
            self.assertNotIn('Neg', modules)
            collision = 'twice' if clash(modules) else None
            return {'modules': modules, 'report': str(output), 'status': 'fail' if collision else 'pass',
                    'exit_code': 1 if collision else 0, 'collision': collision, 'violations': [], 'kernel_replay': 'pass'}

        def compile_all(units, *a, **_):
            self.assertNotIn(control, units)
            return []
        with mock.patch.multiple(
                universe, universe=lambda: ([], [client, control, other]), compile_all=compile_all,
                prepare_compilation=lambda bundle, *a: {'modules': [u.module for u in bundle]},
                seal_compilation=lambda *a: None, audit_modules=audit_modules, check_control=check,
                compare_premises=lambda reports: [], write_report=lambda *a: None), \
                contextlib.redirect_stderr(io.StringIO()):
            return universe.audit(self.root / 'out', False, None, None)

    def test_the_audit_runs_every_control_beside_its_imports(self):
        report = self.audit()
        self.assertEqual((report['status'], report['errors'], report['rejected']), ('pass', [], ['fix/Neg.lean']))
        self.assertEqual(self.checked, [('fix/Neg.lean', ('Client', 'Other'))])
        self.assertNotIn('Neg', [m for run in report['audits'] for m in run['modules']])
        self.assertEqual(self.audit(['fix/Neg.lean: Lean accepts this negative control'])['errors'],
                         ['fix/Neg.lean: Lean accepts this negative control'])
        # Runs that were split have none of them together: the control gets a run of its imports, and when
        # that one is split too, the audit fails without the control.
        with mock.patch.object(universe, 'BUNDLE_MODULES', 1):
            self.assertEqual(self.audit()['status'], 'pass')
            self.assertEqual(self.checked, [('fix/Neg.lean', ('Client', 'Other'))])

    def test_a_control_that_was_not_run_fails_the_audit(self):
        unit = universe.Unit('fix/Neg.lean', 'fix', 'Neg', ('fix/Client.lean',), (), None, (), (), True)
        client = universe.Unit('fix/Client.lean', 'fix', 'Client', (), (), None, ())
        run = {'status': 'pass', 'exit_code': 0, 'kernel_replay': 'pass', 'files': ['fix/Client.lean']}
        self.assertEqual(universe.coverage_errors([client, unit], [{'audits': [run], 'rejected': [unit.file]}]), [])
        self.assertEqual(universe.coverage_errors([client, unit], [{'audits': [run], 'rejected': []}]),
                         ['fix/Neg.lean: Lean was not seen to reject it'])
        for change in ({'status': 'split'}, {'exit_code': 1}, {'kernel_replay': 'skipped'}, {'files': []}):
            self.assertEqual(universe.coverage_errors([client], [{'audits': [{**run, **change}], 'rejected': []}]),
                             ['fix/Client.lean: no passing, kernel-replayed audit'])

    def test_parts_join_to_the_whole_audit_of_one_commit(self):
        # (Two fixtures may each have a `Runtime`: the audit of one is not that of the other.)
        units = [universe.Unit(f'{f}/Runtime.lean', f, 'Runtime', (), (), None, ()) for f in ('A', 'B')]
        head = {'head': '1' * 40, 'tracked_dirty': False}
        paths = [self.root / name for name in ('one.json', 'two.json')]

        def joined(*parts, revision=head):
            for path, part in zip(paths, parts):
                path.write_text(json.dumps(part))
            with mock.patch.object(universe, 'universe', lambda: ([], units)), \
                    mock.patch.object(universe.assumptions, 'git_revision', lambda: revision):
                return universe.combine(paths[:len(parts)])
        part = lambda fixture, **change: {'status': 'pass', 'revision': head, 'rejected': [], 'audits': [
            {'status': 'pass', 'exit_code': 0, 'kernel_replay': 'pass', 'modules': ['Runtime'],
             'files': [f'{fixture}/Runtime.lean']}], **change}
        self.assertEqual(joined(part('A'), part('B')), [])
        self.assertEqual(joined(part('A')), ['B/Runtime.lean: no passing, kernel-replayed audit'])
        self.assertEqual(len(joined(part('A'), part('B', status='fail'))), 1)
        self.assertEqual(len(joined(part('A'), part('B', revision={**head, 'head': '2' * 40}))), 1)
        self.assertEqual(len(joined(part('A'), part('B', revision={**head, 'tracked_dirty': True}))), 1)
        self.assertEqual(joined(part('A'), part('B'), revision={**head, 'tracked_dirty': True})[0],
                         'the checkout has tracked changes, so no report is of it')
        self.assertEqual([universe.part_of(t) for t in ('1/1', '2/3')], [(1, 1), (2, 3)])
        for text in ('0/1', '3/2', '1', 'a/b'):
            with self.assertRaises(universe.argparse.ArgumentTypeError):
                universe.part_of(text)

    def test_nothing_imports_a_control_and_it_is_no_gates(self):
        repo = premises.source_inventory(ROOT, premises.load_config(ROOT / premises.CONFIG))
        listed = premises.rejected_files(ROOT)
        client = 'tests/roadmap/cond-late/CondLate/Client.lean'
        names = {d.name: ['x'] for d in repo.files[client].decls if d.kind == 'theorem'}
        with mock.patch.object(universe, 'ROOT', ROOT), mock.patch.object(
                premises, 'rejected_files', lambda root: {**listed, client: {'reason': 'r', 'fails': names}}):
            with self.assertRaisesRegex(ValueError, 'imports .*CondLate/Client.lean.*, which Lean must reject'):
                universe.universe(ROOT, repo)


class AuditModulesTests(unittest.TestCase):
    def test_all_declarations_is_opt_in_without_changing_the_audit_context(self):
        modules = ['Example.Main', 'Example.Other']
        self.addCleanup(setattr, universe, 'run', universe.run)
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            libs = [work / 'one', work / 'two']
            cache, sources = work / 'replay.json', work / 'sources.json'
            for flags in ({}, {'all_declarations': False}, {'all_declarations': True}):
                with self.subTest(flags=flags):
                    enabled = flags.get('all_declarations', False)
                    output = work / 'audit.json'
                    report = {'status': 'pass', 'theorem_count': 2,
                              'kernel_replay': {'status': 'pass'}, 'violations': []}
                    if enabled:
                        report.update(selected_declaration_roots=['Example.Main.unused'],
                                      framework_candidates={'complete': False,
                                                            'ordinary_exemptions': [],
                                                            'declarations': [
                                                                {'name': 'Example.Main.unused',
                                                                 'verdict': 'unknown',
                                                                 'ordinary_exemption': False}]})
                    calls = []

                    def run(command, env):
                        calls.append((command, env))
                        output.write_text(universe.assurance_report.dumps(report))
                        return subprocess.CompletedProcess(command, 0, '')

                    universe.run = run
                    result = universe.audit_modules(modules, libs, output, cache, sources, **flags)
                    self.assertEqual(len(calls), 1)
                    command, env = calls[0]
                    self.assertEqual(command.count('--all-declarations'), int(enabled))
                    self.assertEqual([command[i + 1] for i, arg in enumerate(command)
                                      if arg == '--module'], modules)
                    self.assertEqual(command[command.index('--replay-cache') + 1], str(cache))
                    self.assertEqual(command[command.index('--sources') + 1], str(sources))
                    self.assertEqual(command[command.index('--output') + 1], str(output))
                    self.assertIn('--no-build', command)
                    self.assertIn('--allow-no-theorems', command)
                    self.assertEqual(env['LEAN_PATH'], os.pathsep.join(map(str, libs)))
                    self.assertEqual(universe.assurance_report.load(output), report)
                    self.assertEqual(set(result), {'modules', 'report', 'status', 'exit_code',
                                                   'theorem_count', 'seconds', 'kernel_replay',
                                                   'collision', 'violations'})
                    self.assertEqual((result['modules'], result['status'], result['exit_code']),
                                     (modules, 'pass', 0))


class ReplayTests(unittest.TestCase):
    """assumptions.kernel_replay against a stand-in leanchecker that rejects module `Bad`."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.toolchain = Path(self.temp.name)
        installed_inputs(self.toolchain)
        self.calls = self.toolchain / 'calls'
        checker = self.toolchain / 'bin/leanchecker'
        self.threads = self.toolchain / 'threads'
        checker.write_text(f'#!/bin/sh\necho "$1" >> {self.calls}\necho "$LEAN_NUM_THREADS" >> {self.threads}\n'
                           '[ "$1" != Bad ] || { echo rejected; exit 1; }\n[ "$1" != Killed ] || kill -9 $$\n')
        checker.chmod(0o755)
        (self.toolchain / 'bin/lean').write_text('lean')
        # By default Lake resolves another lookup path, so no root-package receipt applies.
        receipts = mock.patch.object(assumptions, 'lake_kernel_replay', return_value=None)
        receipts.start()
        self.addCleanup(receipts.stop)

    def checked(self):
        return sorted(self.calls.read_text().split()) if self.calls.exists() else []

    def test_rejection_is_recorded_and_fails(self):
        record = assumptions.kernel_replay({'Bad': 'b', 'Good': 'g'}, self.toolchain, '')
        self.assertEqual((record['status'], [r['module'] for r in record['rejected']]), ('fail', ['Bad']))
        self.assertEqual(assumptions.replay_record(record), ({'Bad', 'Good'}, {'Bad'}))

    def test_every_checker_runs_on_one_worker_whatever_the_caller_allows(self):
        # `leanchecker M` checks every `M.*` module in a task of its own: its memory grows with its
        # workers, so the replay's parallelism is only its pool (replay_jobs), on every host.
        with mock.patch.dict(os.environ, {'LEAN_NUM_THREADS': '16', 'AIR2LEAN_REPLAY_JOBS': '2'}):
            assumptions.kernel_replay({'A': 'a', 'B': 'b', 'C': 'c'}, self.toolchain, '')
        self.assertEqual(self.threads.read_text().split(), ['1', '1', '1'])

    def test_rejection_records_the_checker_exit_status(self):
        record = assumptions.kernel_replay({'Bad': 'b', 'Good': 'g', 'Killed': 'k'}, self.toolchain, '')
        self.assertEqual(record['status'], 'fail')
        self.assertEqual({r['module']: r['output'] for r in record['rejected']},
                         {'Bad': 'leanchecker exited 1\nrejected\n', 'Killed': 'leanchecker exited -9\n'})
        self.assertEqual(sorted(record['rejected'][0]), ['module', 'output'])

    def test_cache_reuses_only_identical_passed_lake_oleans(self):
        cache, lake = self.toolchain / 'cache.json', frozenset({'Bad', 'Good', 'Other'})
        assumptions.kernel_replay({'Bad': 'b', 'Good': 'g', 'Other': 'o', 'Local': 'l'}, self.toolchain, '', cache, lake)
        self.calls.unlink()
        record = assumptions.kernel_replay({'Bad': 'b', 'Good': 'g', 'Local': 'l', 'New': 'n'},
                                           self.toolchain, '', cache, lake)
        # Rejected and non-Lake modules (test roots reuse names such as `Main`) are re-checked.
        self.assertEqual((record['reused'], self.checked()), (['Good'], ['Bad', 'Local', 'New']))
        self.calls.unlink()
        record = assumptions.kernel_replay({'Good': 'g', 'Other': 'changed'}, self.toolchain, '', cache, lake)
        self.assertEqual((record['reused'], self.checked()), ([], ['Good', 'Other']))

    def test_root_receipts_serve_the_lake_built_modules_only_with_a_cache(self):
        cache, lake = self.toolchain / 'cache.json', frozenset({'Bad', 'Good'})
        digests = {'Bad': 'b', 'Good': 'g', 'Local': 'l'}
        receipts = {'Bad': {'status': 'fail', 'exit_code': 1, 'output': 'rejected'}, 'Good': {'status': 'pass'}}
        with mock.patch.object(assumptions, 'lake_kernel_replay', return_value=receipts) as built:
            record = assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
        modules, package, *_, path = built.call_args.args
        self.assertEqual((modules, package), (['Bad', 'Good'], assumptions.ROOT))
        self.assertEqual(path.split(os.pathsep), [str(assumptions.ROOT / '.lake/build/lib/lean'),
                                                  str(self.toolchain / 'lib/lean')])
        self.assertEqual(self.checked(), ['Local'])  # only the module that is not Lake-built
        # Lake may replay a receipt kept from an earlier build: a passing one counts as reused.
        self.assertEqual(record['reused'], ['Good'])
        self.assertEqual({r['module']: r['output'] for r in record['rejected']}, {'Bad': 'leanchecker exited 1\nrejected'})
        self.calls.unlink()
        # Lake resolves another path: checked afresh. No cache (a fresh replay, as proof receipts
        # require): no receipt at all.
        for allowed, value in ((cache, None), (None, receipts)):
            with mock.patch.object(assumptions, 'lake_kernel_replay', return_value=value) as built:
                record = assumptions.kernel_replay(digests, self.toolchain, '', allowed, lake)
            self.assertEqual((built.called, self.checked(), record['reused'], record['status']),
                             (allowed is not None, ['Bad', 'Good', 'Local'], [], 'fail'))
            self.calls.unlink()

    def test_installed_input_changes_invalidate_cache_with_fixed_project_bytes(self):
        checker = (self.toolchain / 'bin/leanchecker').read_bytes()
        project = self.toolchain / 'project/Lib.olean'
        project.parent.mkdir()
        project.write_bytes(b'fixed project artifact')
        digests, lake = {'Lib': assumptions.file_sha256(project)}, frozenset({'Lib'})
        for index, name in enumerate(('lib/libleanshared.so', 'lib/lean/Init.olean', 'lib/lean/Init.ir.sig')):
            with self.subTest(name=name):
                cache = self.toolchain / f'runtime-cache-{index}.json'
                assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
                self.calls.unlink()
                self.assertEqual(assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)['reused'], ['Lib'])
                self.assertEqual(self.checked(), [])
                changed = self.toolchain / name
                saved = changed.stat()
                changed.write_bytes(b'modified')
                os.utime(changed, ns=(saved.st_atime_ns, saved.st_mtime_ns))
                replay = assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
                self.assertEqual((replay['reused'], self.checked()), ([], ['Lib']))
                self.assertEqual((self.toolchain / 'bin/leanchecker').read_bytes(), checker)
                self.assertEqual(project.read_bytes(), b'fixed project artifact')
                self.calls.unlink()

    def test_missing_runtime_cache_binding_requires_replay(self):
        cache, lake, digests = self.toolchain / 'cache.json', frozenset({'Lib'}), {'Lib': 'fixed'}
        assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
        record = json.loads(cache.read_text())
        del record['toolchain_runtime_sha256']
        cache.write_text(json.dumps(record))
        self.calls.unlink()
        replay = assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
        self.assertEqual((replay['reused'], self.checked()), ([], ['Lib']))

    def test_runtime_mutation_during_replay_does_not_publish_cache(self):
        cache, lake, digests = self.toolchain / 'cache.json', frozenset({'Lib'}), {'Lib': 'fixed'}
        assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
        original_cache = cache.read_bytes()
        runner = subprocess.run

        def changed(*args, **kwargs):
            result = runner(*args, **kwargs)
            (self.toolchain / 'lib/lean/Init.ir.sig').write_bytes(b'modified')
            return result

        with mock.patch.object(assumptions.subprocess, 'run', side_effect=changed):
            with self.assertRaisesRegex(ValueError, 'runtime changed during kernel replay'):
                assumptions.kernel_replay({**digests, 'Local': 'fixed'}, self.toolchain, '', cache, lake)
        self.assertEqual(cache.read_bytes(), original_cache)

    def test_extraction_runtime_mismatch_rejects_before_checker(self):
        expected = assumptions.toolchain_runtime_sha256(self.toolchain)
        (self.toolchain / 'lib/lean/Init.olean').write_bytes(b'modified')
        with self.assertRaisesRegex(ValueError, 'between extraction and replay'):
            assumptions.kernel_replay({'Lib': 'fixed'}, self.toolchain, '', expected_runtime=expected)
        self.assertEqual(self.checked(), [])

    def test_concurrent_audits_replay_each_module_once(self):
        # Two audits of one build at once through one cache (a fixture-checks run): each Lake
        # module is replayed by one of them; a non-Lake module by each; a rejection is not shared.
        checker = self.toolchain / 'bin/leanchecker'
        checker.write_text(checker.read_text().replace('#!/bin/sh\n', '#!/bin/sh\nsleep 0.2\n'))
        cache, lake = self.toolchain / 'cache.json', frozenset({'A', 'B', 'C', 'Bad'})
        digests = {'A': 'a', 'B': 'b', 'C': 'c', 'Bad': 'x', 'Local': 'l'}
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            records = list(pool.map(lambda _: assumptions.kernel_replay(digests, self.toolchain, '', cache, lake),
                                    range(2)))
        self.assertEqual(self.checked(), ['A', 'B', 'Bad', 'Bad', 'C', 'Local', 'Local'])
        self.assertEqual(sorted(m for r in records for m in r['reused']), ['A', 'B', 'C'])
        self.assertEqual([r['status'] for r in records], ['fail', 'fail'])

    def test_gates_share_one_replay_cache(self):
        # Every gate of a build audits through one cache: only changed artifacts replay again.
        cache = self.toolchain / 'gate-cache.json'
        lake = frozenset({'Lib', 'Other'})
        original = (universe.compile_unit, universe.audit_modules)
        digests = {'Lib': 'l1', 'Other': 'o1'}

        def audit(modules, lean_path, output, cache=None, sources=None):
            # What assumptions.py does for the gate's module: the gate-time module is never cacheable.
            assumptions.kernel_replay({**digests, modules[0]: 'g'}, self.toolchain, '', cache, lake)
            return {'status': 'pass', 'exit_code': 0, 'theorem_count': 1, 'violations': []}

        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            _, units = universe.universe()
            by_file = {u.file: u for u in units}
            # A real gate-audited file with Lake imports: gate() checks the copy's bytes.
            gated = next(f for f in sorted(universe.GATES) if by_file[f].lake)
            lake_imports = universe.closure_lake(by_file[gated], by_file)
            source = work / Path(gated).name
            source.write_bytes((ROOT / gated).read_bytes())
            premises = universe.premises_module()
            entries = premises.load_config(ROOT / premises.CONFIG)['generated_imports']
            for made in {m for u in universe.closure([by_file[gated]], by_file) for m in u.made}:
                # gate() reads what the gate-time module binds: nothing, and a record unless it is exempt.
                exempt = isinstance(entries[made], dict) and 'no_record' in entries[made]
                (work / f'{made}.lean').write_text('' if exempt else '-- air2lean-profile: {}\n')
            natives = []
            universe.compile_unit = lambda *a, native=(), **k: natives.append(native)
            universe.audit_modules = audit
            patched = mock.patch.object(universe, 'native_code', lambda lake: [f'--load-dynlib={",".join(lake)}'])
            patched.start()
            compared = {'status': 'pass', 'errors': [], 'wider': {}, 'theorem_count': 1, 'source_gap_count': 0}
            comparison = mock.patch.multiple(premises, compare_gate=lambda *a: compared)
            comparison.start()
            report = mock.patch.object(universe.assurance_report, 'load', lambda path: {})
            report.start()
            try:
                run = lambda name: universe.gate(source, work, work, work / name, cache)
                self.assertEqual(run('a')['status'], 'pass')
                # The gate's copy loads the native code of the gated file's Lake imports.
                self.assertEqual(natives, [[f'--load-dynlib={",".join(lake_imports)}']])
                module = universe.module_of(str(source), str(work))
                self.assertEqual(self.checked(), sorted([module, 'Lib', 'Other']))
                self.calls.unlink()
                self.assertEqual(run('b')['status'], 'pass')  # identical library: only the gate module replays
                self.assertEqual(self.checked(), [module])
                self.calls.unlink()
                digests['Lib'] = 'l2'  # a changed artifact drops the cache: everything replays again
                self.assertEqual(run('c')['status'], 'pass')
                self.assertEqual(self.checked(), sorted([module, 'Lib', 'Other']))
                # A premise that the index lacks fails a gate whose audit passed.
                compared |= {'status': 'fail', 'errors': ['the premise index lacks IOM-01']}
                failed = run('d')
                self.assertEqual((failed['status'], failed['errors']), ('fail', ['the premise index lacks IOM-01']))
            finally:
                report.stop()
                comparison.stop()
                patched.stop()
                universe.compile_unit, universe.audit_modules = original

    def worker_counts(self, env, work):
        """Pool sizes `work()` requests under `env` (stage and build-guard variables otherwise cleared)."""
        import concurrent.futures
        sizes, real = [], concurrent.futures.ThreadPoolExecutor

        def pool(n):
            sizes.append(n)
            return real(n)

        keys = ('AIR2LEAN_JOBS', 'AIR2LEAN_REPLAY_JOBS', 'AIR2LEAN_UNIVERSE_JOBS', 'AIR2LEAN_MEM_MIB')
        saved = {k: os.environ.pop(k, None) for k in keys}
        os.environ.update(env)
        concurrent.futures.ThreadPoolExecutor, universe.ThreadPoolExecutor = pool, pool
        try:
            work()
        finally:
            concurrent.futures.ThreadPoolExecutor, universe.ThreadPoolExecutor = real, real
            for k in keys:
                os.environ.pop(k, None)
            os.environ.update({k: v for k, v in saved.items() if v is not None})
        return sizes

    def test_worker_counts_follow_the_stage_override_then_the_build_budget(self):
        modules = {'A': 'a', 'B': 'b', 'C': 'c'}
        original = universe.compile_unit
        compiled = []
        universe.compile_unit = lambda source, *a, **k: compiled.append(source)
        units = [universe.Unit(f'{m}.lean', 'r', f'ZZ{m}', (), (), None, ()) for m in modules]
        by_file = {u.file: u for u in units}

        def replay():
            self.calls.unlink(missing_ok=True)
            assumptions.kernel_replay(modules, self.toolchain, '')
            self.assertEqual(self.checked(), sorted(modules))  # every requested module is still checked

        def compile_all():
            compiled.clear()
            with mock.patch.object(universe, 'native_code', return_value=[]):
                universe.compile_all(units, by_file, self.toolchain / 'out')
            self.assertEqual(sorted(compiled), sorted(by_file))

        try:
            for stage, work, per in (('AIR2LEAN_REPLAY_JOBS', replay, assumptions.REPLAY_MIB),
                                     ('AIR2LEAN_UNIVERSE_JOBS', compile_all, universe.COMPILE_MIB)):
                def count(jobs, mib=9 * per, work=work, stage=stage):
                    return self.worker_counts({stage: jobs, 'AIR2LEAN_MEM_MIB': str(mib)}, work)
                enough = {'AIR2LEAN_MEM_MIB': str(9 * per)}
                self.assertEqual(self.worker_counts({'AIR2LEAN_JOBS': '1'}, work), [1])
                self.assertEqual(self.worker_counts({'AIR2LEAN_JOBS': '1', stage: '2', **enough}, work), [2])
                self.assertEqual(self.worker_counts(enough, work), [min(4, os.cpu_count() or 1)])
                # The workers also fit the guard's memory budget, `per` each, and at least one runs.
                self.assertEqual(count('4', 2 * per + 1), [2])
                self.assertEqual(count('4', 100), [1])
                self.assertEqual(count('2'), [2])
        finally:
            universe.compile_unit = original

    def test_a_gate_refuses_a_translation_that_binds_something_else(self):
        """The premise index reads the bindings that assurance/premises.json declares, so a gate fails
        before it compiles anything when its translation binds other rows, or when it has no source."""
        gated = 'tests/roadmap/host-imports/HostProofs.lean'
        with tempfile.TemporaryDirectory() as temp, \
                mock.patch.object(universe, 'compile_unit', side_effect=AssertionError('compiled')):
            work = Path(temp)
            source = work / Path(gated).name
            source.write_bytes((ROOT / gated).read_bytes())
            run = lambda **where: universe.gate(source, work, work, work / 'out', **where)
            self.assertRegex(run()['errors'][0], 'no source of HostImports.Gen')
            (work / 'made/HostImports').mkdir(parents=True)
            (work / 'made/HostImports/Gen.lean').write_text(
                '-- air2lean-profile: {}\nimport ZigLean\nimport ZigLean.Env.Boxhub\n')
            report = run(sources=work / 'made')
            self.assertEqual(report['status'], 'fail')
            self.assertEqual(len(report['errors']), 2, report)
            for error, name in zip(report['errors'], ('log', 'panic')):
                self.assertIn(f'declares a binding that the translation does not have: extern:boxhub_{name}', error)

    def test_a_gate_refuses_a_module_that_a_package_directory_hides(self):
        gated = sorted(universe.GATES)[0]
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / 'Proofs' / Path(gated).name
            source.parent.mkdir()
            source.write_bytes((ROOT / gated).read_bytes())
            with self.assertRaisesRegex(ValueError, 'package or toolchain root; rename the file'):
                universe.gate(source, Path(temp), Path(temp), Path(temp) / 'out')

    def test_a_second_gate_run_does_not_reuse_the_first_runs_replay(self):
        # A run's cache is a fresh file in the run's temporary directory; without one nothing is cached.
        self.assertIsNone(universe.gate.__defaults__[0])
        lake, digests = frozenset({'Lib'}), {'Lib': 'l1'}
        for _ in range(2):
            with tempfile.TemporaryDirectory() as run_dir:
                cache = Path(run_dir) / 'replay-cache.json'
                for _ in range(2):  # the second gate of the same run reuses the first one's replay
                    self.calls.unlink(missing_ok=True)
                    assumptions.kernel_replay(digests, self.toolchain, '', cache, lake)
                    self.assertEqual(self.checked(), ['Lib'] if _ == 0 else [])
        self.calls.unlink(missing_ok=True)
        for _ in range(2):  # no cache: every gate replays
            assumptions.kernel_replay(digests, self.toolchain, '', None, lake)
        self.assertEqual(self.checked(), ['Lib', 'Lib'])

    def test_fixture_scripts_keep_their_replay_cache_in_the_run(self):
        # These scripts audit their Lake modules through `fixtures.py audit`, whose replay cache is
        # its own run directory's file or the fixture-checks run's (AIR2LEAN_FIXTURE_REPLAY_CACHE),
        # never one shared across runs; none of them passes a cache of its own.
        fixtures = (ROOT / 'scripts/fixtures.py').read_text()
        self.assertIn('os.environ.get("AIR2LEAN_FIXTURE_REPLAY_CACHE") or work / "replay-cache.json"', fixtures)
        for script in ('nan-bits', 'enc-exactness', 'packed-casts', 'try-pointers/lifetimes'):
            text = (ROOT / 'tests/roadmap' / script / 'check.sh').read_text()
            self.assertIn('scripts/fixtures.py audit', text, script)
            self.assertNotIn('--replay-cache', text, script)


class LakeExtractionTests(unittest.TestCase):
    """assumptions.lake_extraction (--extract-in) with a stand-in Lake: the persistent workspace's
    pin follows the repository's, and the installed runtime is part of the driver's identity."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name)
        self.root, self.package = base / 'root', base / 'package'
        self.root.mkdir()
        self.package.mkdir()
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v1\n')
        (self.package / 'lakefile.toml').write_text('name = "fixtures"\n')
        (self.root / 'lakefile.toml').write_text('name = "air2lean"\n')
        lib = self.package / '.lake/build/lib/lean'
        lib.mkdir(parents=True)
        (lib / 'M.olean').write_bytes(b'olean')  # the audited module, built by the fixtures package
        (self.package / 'M.lean').write_text('')
        self.extraction = self.package / '.lake/extraction'
        self.built, self.workspaces, self.targets = [], [], []
        self.roots = [str(base / 'root/.lake/build/lib/lean'), str(lib)]
        # Lake's order: the required packages' libraries, then the workspace's own (Lean 4.34).
        self.own = 'OWN'
        self.resolved = [*self.roots, self.own]

        def lake(command, cwd, **kwargs):  # what `lake build MODULE` prints for the driver
            if command[-3:] == ['env', 'printenv', 'LEAN_PATH']:
                if self.resolved is None:
                    return subprocess.CompletedProcess(command, 1, '', '')
                own = str(Path(cwd) / '.lake/build/lib/lean')
                entries = [e for e in self.resolved if e != 'OWN'] if Path(cwd) == self.package else [
                    own if e == 'OWN' else e for e in self.resolved]
                return subprocess.CompletedProcess(command, 0, os.pathsep.join(entries) + '\n', '')
            module = command[-1]
            self.targets.append(command[command.index('build') + 1:])
            self.built.append((module, (Path(cwd) / 'lean-toolchain').read_text()))
            self.workspaces.append(Path(cwd))
            path = module.replace('.', '/') + '.lean'
            return subprocess.CompletedProcess(command, 0, f'info: {path}:9:0: {assumptions.MARKER}{{}}\n', '')

        patch = mock.patch.object(assumptions.subprocess, 'run', side_effect=lake)
        patch.start()
        self.addCleanup(patch.stop)

    def extract(self, runtime='a' * 64, binding=None, extractor='e' * 64, library='1' * 64):
        tool = {'toolchain_runtime_sha256': runtime, 'executable_sha256': extractor,
                'lake_trace_sha256': library, 'executable': assumptions.EXTRACTOR, 'lean_sysroot': '/toolchain'}
        return assumptions.lake_extraction(['M'], self.package, tool, self.root, binding, ['M'])

    def test_the_driver_imports_no_audited_module_and_needs_its_traces(self):
        self.assertEqual(self.extract(), ['{}'])
        workspace = self.workspaces[0]
        self.assertTrue(workspace.is_relative_to(self.extraction))
        source = next(workspace.rglob('M*.lean'))
        self.assertNotIn('import M', source.read_text())
        # It runs the compiled extractor, which imports M without running its initializers (E1).
        self.assertEqual([line for line in source.read_text().splitlines() if line.startswith('import ')],
                         ['import tools.AssuranceRun'])
        self.assertIn(f'#eval Air2Lean.AssuranceRun.run "{self.root / assumptions.EXTRACTOR}" '
                      '#["--sysroot", "/toolchain", "M"]\n', source.read_text())
        manifest = tomllib.loads((workspace / 'lakefile.toml').read_text())
        self.assertEqual(manifest['lean_lib'][0]['needs'], ['@fixtures/+M:olean', '@fixtures/+M:depTrace'])
        # The needed olean comes first on the command line (Lake's build thread, ledger
        # `lake-needs-race`), the driver last.
        self.assertEqual(self.targets[0], ['@fixtures/+M:olean', self.built[0][0]])
        (self.package / '.lake/build/lib/lean/M.olean').unlink()  # no package builds it
        self.assertIsNone(self.extract())

    def test_a_bound_lookup_path_is_used_only_as_lake_resolves_it(self):
        binding = {'roots': list(self.roots), 'sha256': 'c' * 64}
        self.assertEqual(self.extract(binding=binding), ['{}'])
        self.assertEqual(len(self.built), 1)
        # A changed bound input (same roots) is another driver: Lake builds another module.
        self.assertEqual(self.extract(binding=dict(binding, sha256='d' * 64)), ['{}'])
        self.assertNotEqual(self.built[0][0], self.built[1][0])
        # One entry of Lake's resolved path differs from the bound one: nothing is built or reused.
        self.resolved[1] = self.resolved[1] + '-other'
        self.assertIsNone(self.extract(binding=binding))
        self.resolved = [self.roots[1], self.roots[0], self.own]  # the same roots, another order
        self.assertIsNone(self.extract(binding=binding))
        self.resolved = None  # Lake resolves nothing
        self.assertIsNone(self.extract(binding=binding))
        self.resolved = [self.own, *self.roots, self.own]  # the driver library twice
        self.assertIsNone(self.extract(binding=binding))
        self.resolved = [*self.roots, self.own]
        (self.workspaces[0] / '.lake/build/lib/lean/Shadow').mkdir(parents=True)  # a name of its own
        self.assertIsNone(self.extract(binding=binding))
        self.assertEqual(len(self.built), 2)

    def test_report_line_and_unchanged_driver(self):
        self.assertEqual(self.extract(), ['{}'])
        source = next(self.extraction.rglob('M*.lean'))
        written = source.stat().st_mtime_ns
        self.assertEqual(self.extract(), ['{}'])  # same inputs: the same driver, not rewritten
        self.assertEqual((self.built[0], source.stat().st_mtime_ns), (self.built[1], written))

    def test_the_child_pin_follows_the_repository(self):
        self.extract()
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v2\n')  # only the root pin changes
        self.extract()
        self.assertEqual([pin for _, pin in self.built], ['leanprover/lean4:v1\n', 'leanprover/lean4:v2\n'])
        self.assertEqual((self.workspaces[1] / 'lean-toolchain').read_text(), 'leanprover/lean4:v2\n')
        self.assertEqual(self.workspaces[0], self.workspaces[1])  # the same driver's workspace

    def test_a_changed_runtime_is_another_driver(self):
        self.extract('a' * 64)
        self.extract('b' * 64)  # only the installed runtime changes: Lake must build another module
        self.assertNotEqual(self.built[0][0], self.built[1][0])
        self.extract('b' * 64, extractor='f' * 64)  # another extractor: another module
        self.assertNotIn(self.built[2][0], (self.built[0][0], self.built[1][0]))
        # The same program, another library it imports at run time (a changed claim head): another module.
        self.extract('b' * 64, extractor='f' * 64, library='2' * 64)
        self.assertNotIn(self.built[3][0], [b[0] for b in self.built[:3]])
        for missing in ({'runtime': None}, {'extractor': None}, {'library': None}):
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                self.extract(**missing)  # an unbound input: fail closed


class LakeKernelReplayTests(unittest.TestCase):
    """assumptions.lake_kernel_replay with a stand-in Lake: one receipt per module, only on
    Lake's exact lookup path, and every receipt accounted for."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name)
        self.root, self.package = base / 'root', base / 'package'
        self.root.mkdir()
        self.package.mkdir()
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v1\n')
        (self.package / 'lakefile.toml').write_text('name = "fixtures"\n')
        (self.root / 'lakefile.toml').write_text('name = "air2lean"\n')
        for owner, module in ((self.root, 'A'), (self.package, 'B')):  # A in the root package, B in the fixtures'
            (owner / '.lake/build/lib/lean').mkdir(parents=True, exist_ok=True)
            (owner / '.lake/build/lib/lean' / (module + '.olean')).write_bytes(b'olean')
            (owner / (module + '.lean')).write_text('')
        self.workspace = self.package / '.lake/replay'
        self.lean_path = os.pathsep.join([str(base / 'root/.lake/build/lib/lean'), str(self.package / '.lake/build/lib/lean')])
        self.resolved = [*self.lean_path.split(os.pathsep), str(self.workspace / '.lake/build/lib/lean')]
        self.builds, self.needed, self.status, self.drop, self.foreign = [], [], {}, set(), {}
        self.transcripts = {}

        def lake(command, cwd, **kwargs):
            if command[-3:] == ['env', 'printenv', 'LEAN_PATH']:
                return subprocess.CompletedProcess(command, 0, os.pathsep.join(self.resolved) + '\n', '')
            targets = command[command.index('build') + 1:]
            needed = [t for t in targets if t.startswith('@')]
            self.assertEqual(targets[:len(needed)], needed)  # the needed oleans first (`lake-needs-race`)
            self.needed.append(needed)
            targets = targets[len(needed):]
            self.builds.append(targets)
            lines = []
            for target in targets:
                path = target.replace('.', '/') + '.lean'
                module = json.loads(re.search(r'KernelReplay\.run (".*")', (Path(cwd) / path).read_text()).group(1))
                if module in self.drop:
                    continue
                record = {'module': self.foreign.get(module, module), 'status': self.status.get(module, 'pass'),
                          'exit_code': 0 if self.status.get(module, 'pass') == 'pass' else 1, 'output': ''}
                checked = assumptions.checked_modules(module, [Path(r) for r in self.resolved])
                record['output'] = self.transcripts.get(module, ''.join(f'replaying {m}\n' for m in reversed(checked)))
                lines.append(f'info: {path}:3:0: {assumptions.REPLAY_MARKER}{json.dumps(record)}')
            return subprocess.CompletedProcess(command, 0, '\n'.join(lines) + '\n', '')

        patch = mock.patch.object(assumptions.subprocess, 'run', side_effect=lake)
        patch.start()
        self.addCleanup(patch.stop)

    def replay(self, modules=('A', 'B'), checker='c' * 64, runtime='a' * 64):
        return assumptions.lake_kernel_replay(list(modules), self.package, checker, runtime, self.lean_path, self.root)

    def test_a_receipt_needs_every_module_its_checker_reads(self):
        # `leanchecker A` also checks every A.* olean on the lookup path, imported by A or not: the
        # receipt needs them all, so Lake refreshes a stale one before the checker reads it.
        built = self.root / '.lake/build/lib/lean'
        for module in ('A/Sub', 'A/Deep/Leaf', 'AB'):  # AB is not below A
            for path in (built / (module + '.olean'), self.root / (module + '.lean')):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b'')
        self.replay(('A',))
        manifest = tomllib.loads((self.workspace / 'lakefile.toml').read_text())
        self.assertEqual([lib['needs'] for lib in manifest['lean_lib']],
                         [[f'@air2lean/+{m}:{t}' for m in ('A', 'A.Deep.Leaf', 'A.Sub') for t in ('olean', 'depTrace')]])
        # An olean whose source was deleted since: Lake cannot build it, so the receipt refuses it.
        (self.root / 'A/Sub.lean').unlink()
        with self.assertRaisesRegex(ValueError, 'A/Sub.olean: compiled module without a source'):
            self.replay(('A',))

    def test_one_receipt_per_module_named_by_checker_and_runtime(self):
        self.status['B'] = 'fail'
        receipts = self.replay()
        self.assertEqual({m: r['status'] for m, r in receipts.items()}, {'A': 'pass', 'B': 'fail'})
        first = self.builds[-1]
        # No receipt imports its module (its `initialize` would run there); each receipt's library
        # needs the module's olean and dependency trace in the package that builds it.
        texts = [p.read_text() for p in (self.workspace / 'KernelReplay').glob('*.lean')]
        self.assertTrue(texts and all('import A' not in t and 'import B' not in t for t in texts))
        manifest = tomllib.loads((self.workspace / 'lakefile.toml').read_text())
        self.assertEqual(sorted(lib['needs'] for lib in manifest['lean_lib']),
                         [['@air2lean/+A:olean', '@air2lean/+A:depTrace'],
                          ['@fixtures/+B:olean', '@fixtures/+B:depTrace']])
        self.assertEqual(self.needed[-1], ['@air2lean/+A:olean', '@fixtures/+B:olean'])
        self.replay()
        self.assertEqual(self.builds[-1], first)  # same inputs: the same receipt modules
        self.replay(checker='d' * 64)
        self.assertFalse(set(self.builds[-1]) & set(first))  # another checker: other receipts
        self.replay(runtime='b' * 64)
        self.assertFalse(set(self.builds[-1]) & set(first))  # another runtime: other receipts

    def test_only_a_verified_passing_prefix_covers_a_child(self):
        built = self.root / '.lake/build/lib/lean'
        for module in ('A/Sub', 'A/Sub/Deep', 'AB'):
            for path in (built / (module + '.olean'), self.root / (module + '.lean')):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b'')
        requested = ['A.Sub.Deep', 'AB', 'A', 'A.Sub']
        receipts = self.replay(requested)
        self.assertEqual(len(self.builds[-1]), 2)
        self.assertEqual(set(receipts), set(requested))
        for module in requested:
            self.assertEqual(receipts[module], dict(module=module, status='pass', output='', exit_code=0))
        self.replay(['A.Sub.Deep', 'A.Sub'])
        self.assertEqual(len(self.builds[-1]), 1)
        self.assertNotIn('@air2lean/+A:olean', self.needed[-1])
        self.status['A'] = 'fail'
        self.status['A.Sub'] = 'fail'
        receipts = self.replay(requested)
        self.assertEqual({m: r['status'] for m, r in receipts.items()},
                         {'A': 'fail', 'A.Sub': 'fail', 'A.Sub.Deep': 'pass', 'AB': 'pass'})

    def test_coverage_is_bound_and_exact(self):
        self.replay(['A'])
        original = self.builds[-1]
        for folder, suffix in [(self.root, '.lean'), (self.root / '.lake/build/lib/lean', '.olean')]:
            (folder / 'A').mkdir()
            (folder / 'A' / ('Child' + suffix)).write_bytes(b'')
        self.replay(['A'])
        self.assertNotEqual(original, self.builds[-1])
        for names in [[], ['A'], ['A.Child'], ['A', 'A.Child', 'A.Child'], ['A', 'A.Child', 'AB']]:
            with self.subTest(names=names), self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                self.transcripts['A'] = ''.join(f'replaying {m}\n' for m in names)
                self.replay(['A', 'A.Child'])

    def test_bad_receipt_fields_are_rejected(self):
        good = dict(module='A', status='pass', exit_code=0, output='replaying A\n')
        for change in [dict(exit_code=1), dict(exit_code=False), dict(status='fail'), dict(output=[]),
                       dict(status='fail', exit_code=137), dict(extra=True), dict(output='replaying A')]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                assumptions.replay_receipt(json.dumps(good | change), 'A', ['A'])
        with self.assertRaises(ValueError):
            assumptions.replay_receipt('{"module":"B",' + json.dumps(good)[1:], 'A', ['A'])

    def test_only_on_lakes_exact_lookup_path(self):
        self.resolved[0] += '-other'
        self.assertIsNone(self.replay())
        self.assertEqual(self.builds, [])  # nothing built
        self.resolved = self.lean_path.split(os.pathsep)  # its own library missing
        self.assertIsNone(self.replay())

    def test_a_missing_or_foreign_receipt_fails(self):
        self.drop.add('B')
        with self.assertRaises(ValueError):
            self.replay()
        self.drop.clear()
        self.foreign['B'] = 'A'
        with self.assertRaises(ValueError):
            self.replay()
        with self.assertRaises(ValueError):
            self.replay(checker=None)  # no checker binding: fail closed


class FreshnessTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.olean = Path(self.temp.name) / 'M.olean'
        self.olean.write_bytes(b'olean')
        self.toolchain = Path(self.temp.name) / 'toolchain'
        installed_inputs(self.toolchain)
        sysroot = mock.patch.object(assumptions, 'lake_env',
                                    side_effect={'LEAN_SYSROOT': str(self.toolchain)}.__getitem__)
        sysroot.start()
        self.addCleanup(sysroot.stop)
        runtime = assumptions.toolchain_runtime_sha256(self.toolchain)
        self.report = {'extractor': {'lean_sysroot': str(self.toolchain), 'toolchain_runtime_sha256': runtime},
                      'freshness': {
            'revision': assumptions.git_revision(), 'lake_trace_check': {'modules': [], 'status': 'up-to-date'},
            'lean_sysroot': str(self.toolchain), 'toolchain_runtime_sha256': runtime,
            'artifacts': [{'module': 'M', 'olean': str(self.olean), 'olean_sha256': assumptions.file_sha256(self.olean),
                           'source': None, 'source_sha256': None}]}}

    def test_installed_input_change_is_stale_with_fixed_report_and_project_artifact(self):
        original_report, original_olean = json.dumps(self.report), self.olean.read_bytes()
        for name in ('lib/libleanshared.so', 'lib/lean/Init.olean', 'lib/lean/Init.ir.sig'):
            with self.subTest(name=name):
                changed = self.toolchain / name
                saved = changed.stat()
                changed.write_bytes(b'modified')
                os.utime(changed, ns=(saved.st_atime_ns, saved.st_mtime_ns))
                try:
                    with self.assertRaisesRegex(ValueError, 'stale: toolchain runtime changed'):
                        assumptions.verify_fresh(self.report, allow_dirty=True)
                    self.assertEqual((json.dumps(self.report), self.olean.read_bytes()), (original_report, original_olean))
                finally:
                    changed.write_bytes(b'original')
                    os.utime(changed, ns=(saved.st_atime_ns, saved.st_mtime_ns))
                self.assertEqual(assumptions.verify_fresh(self.report, allow_dirty=True)['artifacts'], 1)

    def test_missing_or_inconsistent_runtime_bindings_are_rejected(self):
        for section, key in (('freshness', 'lean_sysroot'), ('freshness', 'toolchain_runtime_sha256'),
                             ('extractor', 'lean_sysroot'), ('extractor', 'toolchain_runtime_sha256')):
            with self.subTest(section=section, key=key):
                broken = json.loads(json.dumps(self.report))
                del broken[section][key]
                with self.assertRaisesRegex(ValueError, 'runtime binding'):
                    assumptions.verify_fresh(broken, allow_dirty=True)
        broken = json.loads(json.dumps(self.report))
        broken['extractor']['toolchain_runtime_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'runtime binding'):
            assumptions.verify_fresh(broken, allow_dirty=True)

    def test_changed_selected_sysroot_rejects_the_unchanged_old_bound_tree(self):
        other = Path(self.temp.name) / 'other-toolchain'
        installed_inputs(other)
        self.assertEqual(assumptions.toolchain_runtime_sha256(other),
                         self.report['freshness']['toolchain_runtime_sha256'])
        with mock.patch.object(assumptions, 'lake_env', return_value=str(other)):
            with self.assertRaisesRegex(ValueError, 'runtime root changed'):
                assumptions.verify_fresh(self.report, allow_dirty=True)

    def test_runtime_is_recomputed_after_project_artifact_verification(self):
        digest = assumptions.file_sha256

        def changed(path):
            value = digest(path)
            if path == self.olean:
                (self.toolchain / 'lib/lean/Init.ir.sig').write_bytes(b'modified')
            return value

        with mock.patch.object(assumptions, 'file_sha256', side_effect=changed):
            with self.assertRaisesRegex(ValueError, 'stale: toolchain runtime changed'):
                assumptions.verify_fresh(self.report, allow_dirty=True)

    def test_existing_extractor_runtime_is_forwarded_to_replay_and_freshness(self):
        raw = {'modules': ['M'], 'nodes': [], 'extractor': self.report['extractor']}
        values = {'LEAN_SYSROOT': str(self.toolchain), 'LEAN_PATH': self.temp.name}
        with mock.patch.object(assumptions, 'lake_env', side_effect=values.__getitem__), \
                mock.patch.object(assumptions, 'kernel_replay', return_value={'status': 'pass'}) as replay, \
                mock.patch.object(assumptions, 'library_compiled_inputs', return_value=[]) as inputs:
            freshness = assumptions.replay_and_freshness(raw)
            self.assertEqual(set(replay.call_args.kwargs),
                             {'expected_runtime', 'compiled_inputs_sha256', 'validate_inputs', 'lake_package'})
            self.assertIsNone(replay.call_args.kwargs['lake_package'])  # no package: no package receipts
            self.assertEqual(replay.call_args.kwargs['compiled_inputs_sha256'], universe.input_digest([]))
            validate = replay.call_args.kwargs['validate_inputs']
            validate()
            inputs.return_value = [['changed', 'changed', True, [['changed/M.olean', '', '00']]]]
            with self.assertRaisesRegex(ValueError, 'canonical Lake compiled inputs changed during kernel '
                                                    r'replay: changed \(root\): absent -> .*changed/M.olean'):
                validate()
        runtime = self.report['extractor']['toolchain_runtime_sha256']
        self.assertEqual(replay.call_args.kwargs['expected_runtime'], runtime)
        self.assertEqual((freshness['lean_sysroot'], freshness['toolchain_runtime_sha256']),
                         (str(self.toolchain.resolve()), runtime))

    def test_changed_artifact_or_revision_is_stale(self):
        self.assertEqual(assumptions.verify_fresh(self.report, allow_dirty=True)['artifacts'], 1)
        self.olean.write_bytes(b'other')
        with self.assertRaisesRegex(ValueError, 'stale'):
            assumptions.verify_fresh(self.report, allow_dirty=True)
        self.report['freshness']['revision'] = {'head': '0' * 40, 'tracked_dirty': False}
        with self.assertRaisesRegex(ValueError, 'revision'):
            assumptions.verify_fresh(self.report, allow_dirty=True)

    def test_dirty_report_needs_permission(self):
        self.report['freshness']['revision']['tracked_dirty'] = True
        with self.assertRaisesRegex(ValueError, 'allow-dirty'):
            assumptions.verify_fresh(self.report)
        self.assertTrue(assumptions.verify_fresh(self.report, allow_dirty=True)['dirty_allowed'])


class CompiledUnitTests(unittest.TestCase):
    """Same compiler/audit/freshness flow; all compiler and installation inputs are synthetic."""
    unpatched_native_code = staticmethod(universe.native_code)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.toolchain = self.root / 'toolchain'
        installed_inputs(self.toolchain)
        checker = self.toolchain / 'bin/leanchecker'
        checker.write_text('#!/bin/sh\nexit 0\n')
        checker.chmod(0o755)
        self.built = self.root / '.lake/build/lib/lean'
        for rel, data in {'ZigLean/Basic.lean': b'import Init\n',
                          '.lake/build/lib/lean/ZigLean/Basic.olean': b'canonical Lake output',
                          'local/Owned/Basic.lean': b'import ZigLean.Basic\n',
                          'local/Owned/Main.lean': b'import Owned.Basic\ntheorem p : True := trivial\n',
                          'other/Owned/Main.lean': b'import ZigLean.Basic\ntheorem q : True := trivial\n',
                          'local-parent/Proofs.lean': b'theorem staged : True := trivial\n',
                          'lean-toolchain': b'synthetic installation',
                          'lakefile.toml': b'name = "synthetic"\n',
                          'assurance/policy.json': b'{}'}.items():
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        self.basic = universe.Unit('local/Owned/Basic.lean', 'local', 'Owned.Basic', (),
                                   ('ZigLean.Basic',), None, ())
        self.main = universe.Unit('local/Owned/Main.lean', 'local', 'Owned.Main',
                                  (self.basic.file,), (), None, ('p',))
        self.other = universe.Unit('other/Owned/Main.lean', 'other', 'Owned.Main',
                                   (), ('ZigLean.Basic',), None, ('q',))
        self.staged = universe.Unit('local-parent/Proofs.lean', None, 'Universe.Staged', (), (), None, ())
        self.units = [self.basic, self.main, self.other, self.staged]
        self.headers = {'Owned.Main': ['Owned.Basic'], 'Owned.Basic': ['ZigLean.Basic'],
                        'Universe.Staged': ['Init'], 'ZigLean.Basic': ['Init'], 'Init': []}
        self.cache = self.root / 'replay-cache.json'
        self.paths = [self.built, self.toolchain / 'lib/lean']
        self.expected_witnesses = []
        self.patch(universe, 'ROOT', self.root)
        self.patch(assumptions, 'ROOT', self.root)
        self.patch(universe, 'assumptions', assumptions)
        self.patch(universe, 'universe', lambda: ([], self.units))
        prepare = universe.prepare_compilation

        def preparing(*args, **kwargs):
            self.active_context = prepare(*args, **kwargs)
            return self.active_context

        self.patch(universe, 'prepare_compilation', preparing)
        # Lake's precompiled libraries for a closure importing ZigLean.Basic (`lake setup-file`).
        self.dynlib = self.root / '.lake/build/lib/libsynthetic_Native.so'
        self.dynlib.write_bytes(b'native code')
        self.patch(universe, 'native_code', lambda lake: [f'--load-dynlib={self.dynlib}']
                   if 'ZigLean.Basic' in lake else [])
        self.patch(universe, 'run', self.compiler)
        self.patch(assumptions, 'run', lambda command: '')
        self.patch(assumptions, 'lake_env', {'LEAN_SYSROOT': str(self.toolchain),
                                          'LEAN_PATH': os.pathsep.join(map(str, self.paths))}.__getitem__)
        self.patch(assumptions, 'library_roots', lambda root: ['ZigLean'])
        self.patch(assumptions, 'prepared_tool', contextlib.nullcontext)
        self.patch(assumptions, 'git_revision', lambda: {'head': '1' * 40, 'tracked_dirty': False})
        self.patch(assumptions, 'load_policy', lambda path: {})
        self.registry_files = assumptions.witness_fixtures
        self.patch(assumptions, 'witness_fixtures', lambda: [])
        self.patch(assumptions, 'float_semantics', lambda: mock.Mock(load_registry=lambda *a, **k: {}))
        self.patch(assumptions, 'extract', self.extract)
        self.patch(assumptions, 'apply_policy', lambda raw, *a: {
            'status': 'pass', 'theorem_count': 0, 'theorems': [], 'violations': [],
            'modules': raw['modules'], 'module_imports': raw['module_imports'],
            'kernel_replay': raw['kernel_replay']})
        environment = mock.patch.dict(os.environ, {'AIR2LEAN_UNIVERSE_JOBS': '1', 'AIR2LEAN_REPLAY_JOBS': '1'})
        environment.start()
        self.addCleanup(environment.stop)

    def patch(self, obj, name, value):
        patcher = mock.patch.object(obj, name, value)
        patcher.start()
        self.addCleanup(patcher.stop)

    def compiler(self, command, env=None):
        if command == ['lake', 'env', 'printenv', 'LEAN_PATH']:
            return subprocess.CompletedProcess(command, 0,
                                               os.pathsep.join([*map(str, self.paths),
                                                                *filter(None, [env['LEAN_PATH']])]) + '\n')
        # This is the existing explicit-path Lean invocation, not an executable compiler.
        self.assertEqual(command[:3], ['lake', 'env', 'env'])
        self.assertEqual(command[3], 'LEAN_PATH=' + self.active_context['lean_path'])
        self.assertEqual(command[4], 'lean')
        unit = next(record for record in self.active_context['units'].values()
                    if record['compiler_source']['path'] == command[-1])
        self.assertEqual(command[command.index('-R') + 1], unit['compiler_root'])
        # The native code Lake loads into a build with this unit's Lake imports, recorded at preparation.
        self.assertEqual(command[5:command.index('-R')], [option for option, _ in unit['native']])
        output, source = Path(command[command.index('-o') + 1]), self.root / command[-1]
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(b'compiled: ' + source.read_bytes())
        return subprocess.CompletedProcess(command, 0, '')

    def extract(self, modules, build, witnesses, *, all_declarations=False, lean_path=None, extract_in=None):
        self.assertFalse(build)
        self.assertIsNone(extract_in)
        self.assertEqual(witnesses, self.expected_witnesses)
        self.assertEqual(lean_path, self.active_context['lean_path'])
        audited = sorted({*modules, *witnesses})
        headers, pending = {}, list(audited)
        while pending:
            module = pending.pop()
            if module in headers or module not in self.headers:
                continue
            headers[module] = list(self.headers[module])
            pending.extend(headers[module])
        return {'modules': audited, 'nodes': [{'module': module} for module in modules],
                'module_imports': headers,
                'extractor': {'lean_sysroot': str(self.toolchain),
                              'toolchain_runtime_sha256': assumptions.toolchain_runtime_sha256(self.toolchain)}}

    def compiled(self, selected=None, *, output=None, extra_outputs=None):
        selected = selected or [self.main]
        by_file = {unit.file: unit for unit in self.units}
        output = output or Path(tempfile.mkdtemp(prefix='owned-', dir=self.root))
        context = universe.prepare_compilation(selected, by_file, output)
        for relative, content in (extra_outputs or {}).items():
            extra = universe.lib_of(output, selected[0].root) / relative
            extra.parent.mkdir(parents=True, exist_ok=True)
            extra.write_bytes(content)
        self.assertEqual(universe.compile_all(universe.closure(selected, by_file), by_file, output,
                                             compiled_units=context), [])
        universe.seal_compilation(context)
        return context

    def audited(self, context=None):
        context = context or self.compiled()
        output = Path(context['output_dir']) / 'audit.json'
        result = universe.audit_modules(context['selected_modules'], [], output, self.cache,
                                        compiled_units=context)
        self.assertEqual((result['status'], result['exit_code']), ('pass', 0), result)
        report = universe.assurance_report.load(output)
        assumptions.verify_fresh(report, allow_dirty=True)
        return report

    def test_default_audit_binds_unused_header_closure_and_preserves_safe_reuse(self):
        # Main's declaration graph deliberately has no Basic node. The header still owns it.
        context = self.compiled(extra_outputs={'Owned/Private.olean': b'private dependency'})
        report = self.audited(context)
        rows = {row['module']: row for row in report['freshness']['artifacts']}
        self.assertIn('Owned.Basic', rows)
        self.assertEqual(rows['Owned.Basic']['source'], self.basic.file)
        repeated = self.audited()
        self.assertEqual(repeated['kernel_replay']['reused'], ['ZigLean.Basic'])
        self.assertTrue({'Owned.Main', 'Owned.Basic'} <= set(repeated['kernel_replay']['modules']))
        self.assertEqual(assumptions.cacheable_modules(
            {**self.headers, 'ZigLean.Basic': ['Owned.Private'], 'Owned.Private': ['Init']}, ['ZigLean.Basic'],
            [*self.paths, universe.lib_of(Path(context['output_dir']), 'local')],
            self.toolchain), frozenset())

    def test_the_audit_fails_on_a_premise_that_the_index_lacks(self):
        premises = universe.premises_module()
        gap, seen, repo = 'local/Owned/Main.lean: the premise index lacks premises of p: IOM-01', [], mock.Mock(errors=[])

        def compare(given, report, source_files):
            self.assertIs(given, repo)
            seen.append((report['modules'], source_files))
            errors = [gap] if 'Owned.Main' in source_files else []
            return {'status': 'fail' if errors else 'pass', 'errors': errors, 'wider': {}, 'theorem_count': 1,
                    'source_gap_count': len(errors)}

        load = mock.Mock(return_value=repo)
        with mock.patch.multiple(premises, load_config=lambda path: {}, load_repository=load, compare_audit=compare), \
                mock.patch.object(self, 'units', [self.basic, self.main, self.staged]):
            report = universe.audit(self.root / 'default-audit', False, None, self.cache)
        self.assertEqual((report['status'], report['errors']), ('fail', [gap]))
        # Every audited module is compared, with the sources it was compiled from; they are loaded once.
        self.assertEqual(sorted(m for modules, _ in seen for m in modules),
                         ['Owned.Basic', 'Owned.Main', 'Universe.Staged'])
        self.assertEqual({m: rel for _, files in seen for m, rel in files.items()},
                         {u.module: u.file for u in (self.basic, self.main, self.staged)})
        load.assert_called_once()

    def test_default_owner_forwards_binding_and_uses_fresh_output_namespaces(self):
        output = self.root / 'default-audit'
        self.patch(universe, 'compare_premises', lambda reports: [])
        with mock.patch.object(self, 'units', [self.basic, self.main, self.staged]):
            first = universe.audit(output, False, None, self.cache)
            self.assertEqual(first['status'], 'pass', first)
            first_report = universe.assurance_report.load(first['audits'][0]['report'])
            assumptions.verify_fresh(first_report, allow_dirty=True)
            second = universe.audit(output, False, None, self.cache)
            self.assertEqual(second['status'], 'pass', second)
            second_report = universe.assurance_report.load(second['audits'][0]['report'])
            assumptions.verify_fresh(second_report, allow_dirty=True)
            self.assertNotEqual(first_report['freshness']['compiled_units']['output_dir'],
                                second_report['freshness']['compiled_units']['output_dir'])
            assumptions.verify_fresh(first_report, allow_dirty=True)

    def test_fixed_report_and_outputs_reject_original_and_unused_helper_source_mutation(self):
        report = self.audited()
        fixed = json.dumps(report)
        outputs = {row['olean']: assumptions.file_sha256(self.root / row['olean'])
                   for row in report['freshness']['artifacts']}
        for unit in (self.main, self.basic):
            with self.subTest(module=unit.module):
                path, original = self.root / unit.file, (self.root / unit.file).read_bytes()
                try:
                    path.write_bytes(original + b'-- changed source only\n')
                    with self.assertRaisesRegex(ValueError, f'{unit.module} source changed'):
                        assumptions.verify_fresh(report, allow_dirty=True)
                    self.assertEqual(json.dumps(report), fixed)
                    self.assertEqual(outputs, {path: assumptions.file_sha256(self.root / path) for path in outputs})
                finally:
                    path.write_bytes(original)
                assumptions.verify_fresh(report, allow_dirty=True)

    def test_units_load_the_native_code_of_their_closures_lake_imports(self):
        # Owned.Main imports no Lake module itself, but Owned.Basic does: Lake would load its
        # precompiled libraries, so the universe compile does too (the compiler stub checks the
        # command line); a changed library after compilation makes the report stale.
        context = self.compiled()
        option = f'--load-dynlib={self.dynlib}'
        self.assertEqual({module: [o for o, _ in unit['native']] for module, unit in context['units'].items()},
                         {'Owned.Main': [option], 'Owned.Basic': [option]})
        report = self.audited(context)
        original = self.dynlib.read_bytes()
        try:
            self.dynlib.write_bytes(b'other native code')
            with self.assertRaisesRegex(ValueError, 'native code changed: Owned.(Main|Basic)'):
                assumptions.verify_fresh(report, allow_dirty=True)
        finally:
            self.dynlib.write_bytes(original)
        assumptions.verify_fresh(report, allow_dirty=True)
        staged = self.compiled([self.staged])  # no Lake import: no native code
        self.assertEqual(staged['units']['Universe.Staged']['native'], [])

    def test_native_code_is_lakes_module_setup_in_its_order(self):
        calls = []

        def setup(command, **kwargs):
            calls.append(command)
            header = json.loads(command[-1])
            self.assertEqual([i['module'] for i in header['imports']], ['A.B', 'Z.Y'])
            return subprocess.CompletedProcess(command, 0, json.dumps(
                {'name': '_unknown', 'dynlibs': ['.lake/build/lib/libDeps.so', '/abs/libTop.so'],
                 'plugins': [{'path': 'p/libPlug.so', 'initFn?': None}]}), '')

        native = self.unpatched_native_code
        lean_deps = assumptions.lean_deps()  # the implementation (scripts/lean-deps.py)
        with mock.patch.object(lean_deps, '_NATIVE', {}), \
                mock.patch.object(lean_deps, 'ROOT', self.root), \
                mock.patch.object(lean_deps.subprocess, 'run', side_effect=setup):
            self.assertEqual(native(['Z.Y', 'A.B', 'A.B']),
                             [f'--load-dynlib={self.root}/.lake/build/lib/libDeps.so', '--load-dynlib=/abs/libTop.so',
                              f'--plugin={self.root}/p/libPlug.so'])
            self.assertEqual(native(['A.B', 'Z.Y']), native(['Z.Y', 'A.B']))
            self.assertEqual(len(calls), 1)  # one Lake query per import set
            self.assertEqual(calls[0][:3], ['lake', 'setup-file', 'universe-unit.lean'])
        for answer in ((1, ''), (0, 'not json'), (0, json.dumps({'dynlibs': []})),
                       (0, json.dumps({'dynlibs': [], 'plugins': [{'path': 'x', 'initFn?': 'init'}]}))):
            with self.subTest(answer=answer), mock.patch.object(lean_deps, '_NATIVE', {}), \
                    mock.patch.object(lean_deps.subprocess, 'run',
                                      return_value=subprocess.CompletedProcess([], answer[0], answer[1], 'e')):
                with self.assertRaisesRegex(RuntimeError, 'no supported module setup'):
                    native(['A.B'])

    def test_missing_transplanted_or_stripped_context_is_refused_by_generic_admission(self):
        report = self.audited()
        missing = json.loads(json.dumps(report))
        del missing['freshness']['compiled_units']
        for row in missing['freshness']['artifacts']:
            if row['module'].startswith('Owned.'):
                row.update(source=None, source_sha256=None)
        for selection in (None, [], ['Unrelated']):
            with self.subTest(selection=selection):
                if selection is None:
                    missing.pop('modules', None)
                else:
                    missing['modules'] = selection
                with self.assertRaisesRegex(ValueError, 'no compiler-owned run binding'):
                    assumptions.verify_fresh(missing, allow_dirty=True)
        header_only = json.loads(json.dumps(missing))
        header_only.update(modules=['Unrelated'], module_imports={'Unrelated': ['Owned.Main']})
        for row in header_only['freshness']['artifacts']:
            if row['module'].startswith('Owned.'):
                row['module'] = 'Unrelated.' + row['module']
        with self.assertRaisesRegex(ValueError, 'no compiler-owned run binding'):
            assumptions.verify_fresh(header_only, allow_dirty=True)
        other = self.compiled([self.other])
        transplanted = json.loads(json.dumps(report))
        transplanted['freshness']['compiled_units'] = other
        with self.assertRaisesRegex(ValueError, 'report source/output differs'):
            assumptions.verify_fresh(transplanted, allow_dirty=True)
        stripped = json.loads(json.dumps(report))
        next(row for row in stripped['freshness']['artifacts']
             if row['module'] == self.basic.module).update(source=None, source_sha256=None)
        with self.assertRaisesRegex(ValueError, 'report source/output differs'):
            assumptions.verify_fresh(stripped, allow_dirty=True)

    def test_staged_input_does_not_substitute_for_original_source_identity(self):
        report = self.audited(self.compiled([self.staged]))
        unit = report['freshness']['compiled_units']['units'][self.staged.module]
        unit['source'] = dict(unit['compiler_source'])
        row = next(row for row in report['freshness']['artifacts'] if row['module'] == self.staged.module)
        row.update(source=unit['source']['path'], source_sha256=unit['source']['sha256'])
        original = self.root / self.staged.file
        original.write_bytes(original.read_bytes() + b'-- original-only mutation\n')
        with self.assertRaisesRegex(ValueError, 'Universe.Staged source changed'):
            assumptions.verify_fresh(report, allow_dirty=True)

    def test_missing_changed_or_added_output_companion_is_refused(self):
        context = self.compiled()
        output = Path(context['units'][self.basic.module]['output_path'])
        original = output.read_bytes()
        for kind in ('missing', 'changed', 'added'):
            with self.subTest(kind=kind):
                companion = output.with_suffix('.ir')
                try:
                    if kind == 'missing':
                        output.unlink()
                    elif kind == 'changed':
                        output.write_bytes(b'replaced after compilation')
                    else:
                        companion.write_bytes(b'new loader input')
                    with self.assertRaises(ValueError):
                        universe.verify_compilation(context)
                finally:
                    output.write_bytes(original)
                    companion.unlink(missing_ok=True)
                universe.verify_compilation(context)

    def test_later_compiler_action_cannot_replace_an_earlier_captured_output(self):
        by_file = {unit.file: unit for unit in self.units}
        output = self.root / 'later-action'
        context = universe.prepare_compilation([self.main], by_file, output)
        compiler = self.compiler

        def replace_earlier(command, env=None):
            result = compiler(command, env)
            if command[-1] == self.main.file:
                Path(context['units'][self.basic.module]['output_path']).write_bytes(b'replacement')
            return result

        with mock.patch.object(universe, 'run', side_effect=replace_earlier):
            self.assertEqual(universe.compile_all([self.basic, self.main], by_file, output,
                                                 compiled_units=context), [])
        with self.assertRaisesRegex(ValueError, 'Unit output changed: Owned.Basic'):
            universe.seal_compilation(context)

    def test_unowned_or_missing_actual_header_import_is_refused(self):
        for headers, diagnostic in (({key: value for key, value in self.headers.items() if key != 'Owned.Basic'},
                                     'incomplete import headers: Owned.Basic'),
                                    ({**self.headers, 'Owned.Basic': ['Foreign.Unused'], 'Foreign.Unused': []},
                                     'unowned private import: Foreign.Unused')):
            with self.subTest(headers=headers), mock.patch.object(self, 'headers', headers):
                context = self.compiled(extra_outputs={'Foreign/Unused.olean': b'existing foreign output'})
                output = Path(context['output_dir']) / 'audit.json'
                result = universe.audit_modules(context['selected_modules'], [], output, compiled_units=context)
                self.assertEqual((result['status'], result['exit_code']), ('error', 2))
                self.assertFalse(universe.assurance_report.load(output).get('freshness'))
                self.assertIn(diagnostic, result['violations'][0])

    def registered(self, files=None):
        """The real registry reader and the same producer; only compiler/installation are fake."""
        files = [self.main.file] if files is None else files
        registry = self.root / assumptions.WITNESS_FIXTURES
        # Use valid test-source locations under the real registry's existing validation rule.
        for unit in self.units:
            source = self.root / unit.file
            target = self.root / 'tests' / unit.file
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())
        self.units = [universe.Unit('tests/' + unit.file, 'tests/' + unit.root if unit.root else None,
                                    unit.module, tuple('tests/' + dep for dep in unit.deps),
                                    unit.lake, unit.gate, unit.names) for unit in self.units]
        self.main, self.basic = (next(unit for unit in self.units if unit.file == 'tests/' + original.file)
                                 for original in (self.main, self.basic))
        registry.write_text(json.dumps({'description': 'Synthetic registered witnesses',
                                        'fixtures': [{'file': 'tests/' + file, 'reason': 'test'} for file in files]}))
        self.patch(assumptions, 'witness_fixtures', lambda: self.registry_files(self.root))
        self.patch(assumptions, 'shipped_modules', lambda: ['ZigLean.Basic'])
        self.patch(universe, 'shipped_modules', lambda: ['ZigLean.Basic'])
        by_file = {unit.file: unit for unit in self.units}
        self.expected_witnesses = sorted(unit.module for unit in universe.closure(
            [by_file[file] for file in assumptions.witness_fixtures()], by_file))
        self.patch(assumptions, 'apply_policy', lambda raw, *args: {
            'status': 'pass', 'theorem_count': len(raw['modules']), 'violations': [],
            'theorems': [{'name': module + '.proof', 'module': module} for module in raw['modules']],
            'modules': raw['modules'], 'module_imports': raw['module_imports'],
            'kernel_replay': raw['kernel_replay']})
        return registry

    def shipped(self):
        output = self.root / 'shipped.json'
        code = assumptions.main(['--no-build', '--replay-cache', str(self.cache), '--output', str(output)])
        report = universe.assurance_report.load(output)
        self.assertEqual(code, 0, report)
        assumptions.verify_fresh(report, allow_dirty=True)
        return report

    def test_registered_witness_default_flow_binds_unused_imports_and_splits_companions(self):
        self.registered()
        report = self.shipped()
        self.assertEqual(report['modules'], ['ZigLean.Basic'])
        self.assertEqual(report['witness_modules'], ['Owned.Basic', 'Owned.Main'])
        self.assertEqual([row['module'] for row in report['theorems']], ['ZigLean.Basic'])
        self.assertEqual([row['module'] for row in report['witness_theorems']], self.expected_witnesses)
        # Neither private module is in the fake declaration graph. Both actual headers own rows.
        rows = {row['module']: row for row in report['freshness']['artifacts']}
        self.assertEqual(rows['Owned.Basic']['source'], self.basic.file)
        self.assertEqual(rows['Owned.Main']['source'], self.main.file)
        self.assertEqual(self.shipped()['kernel_replay']['reused'], ['ZigLean.Basic'])

    def test_registered_witness_postcompile_source_change_cannot_be_stamped_as_current(self):
        self.registered()
        report = self.shipped()
        fixed = json.dumps(report)
        compiler = assumptions.compile_witness_fixtures
        for unit in (self.main, self.basic):
            source, original = self.root / unit.file, (self.root / unit.file).read_bytes()
            outputs = {}

            def changed(build):
                sources, context = compiler(build)
                outputs.update({record['output_path']: Path(record['output_path']).read_bytes()
                                for record in context['units'].values()})
                source.write_bytes(original + b'-- source-only change after compiler completion\n')
                return sources, context

            try:
                with self.subTest(module=unit.module), \
                        mock.patch.object(assumptions, 'compile_witness_fixtures', side_effect=changed):
                    output = self.root / 'changed.json'
                    self.assertEqual(assumptions.main(['--no-build', '--output', str(output)]), 2)
                    self.assertIn(f'{unit.module} source changed', universe.assurance_report.load(output)['error'])
                    self.assertEqual(outputs, {path: Path(path).read_bytes() for path in outputs})
                    self.assertEqual(json.dumps(report), fixed)
            finally:
                source.write_bytes(original)
            assumptions.verify_fresh(report, allow_dirty=True)

    def test_witness_registry_changes_and_missing_or_transplanted_context_are_refused(self):
        registry = self.registered()
        report = self.shipped()
        original = registry.read_bytes()
        try:
            registry.write_bytes(original + b'\n')
            with self.assertRaisesRegex(ValueError, 'witness registry changed'):
                assumptions.verify_fresh(report, allow_dirty=True)
        finally:
            registry.write_bytes(original)
        assumptions.verify_fresh(report, allow_dirty=True)
        missing = json.loads(json.dumps(report))
        del missing['freshness']['compiled_units']
        with self.assertRaisesRegex(ValueError, 'no compiler-owned run binding'):
            assumptions.verify_fresh(missing, allow_dirty=True)
        for field in ('witness_registry', 'selected_files'):
            changed = json.loads(json.dumps(report))
            del changed['freshness']['compiled_units'][field]
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'run binding|report selection'):
                assumptions.verify_fresh(changed, allow_dirty=True)
        replaced = json.loads(json.dumps(report))
        replaced['freshness']['compiled_units']['witness_registry']['sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'witness registry changed'):
            assumptions.verify_fresh(replaced, allow_dirty=True)
        hybrid = json.loads(json.dumps(report))
        hybrid['freshness']['compiled_units']['fixture_package'] = 'tests/roadmap'
        with self.assertRaisesRegex(ValueError, 'fixture package/output selection changed'):
            assumptions.verify_fresh(hybrid, allow_dirty=True)
        other = self.compiled()
        transplanted = json.loads(json.dumps(report))
        transplanted['freshness']['compiled_units'] = other
        with self.assertRaisesRegex(ValueError, 'report selection'):
            assumptions.verify_fresh(transplanted, allow_dirty=True)
        source = next(row for row in missing['freshness']['artifacts'] if row['module'] == 'Owned.Basic')
        source.update(source=None, source_sha256=None)
        missing.pop('scope')
        missing.pop('witness_modules')
        with self.assertRaisesRegex(ValueError, 'no compiler-owned run binding'):
            assumptions.verify_fresh(missing, allow_dirty=True)

    def test_registered_witness_headers_outputs_and_resolved_source_plan_are_required(self):
        self.registered()
        report = self.shipped()
        missing_header = json.loads(json.dumps(report))
        del missing_header['module_imports']['Owned.Basic']
        with self.assertRaisesRegex(ValueError, 'incomplete import headers: Owned.Basic'):
            assumptions.verify_fresh(missing_header, allow_dirty=True)
        context = report['freshness']['compiled_units']
        output = Path(context['units']['Owned.Basic']['output_path'])
        original = output.read_bytes()
        # An older alternative is present, but this producer's exact expected output is required.
        alternative = self.root / 'old/Owned/Basic.olean'
        alternative.parent.mkdir(parents=True)
        alternative.write_bytes(original)
        try:
            output.unlink()
            with self.assertRaisesRegex(ValueError, 'Owned.Basic|compiler-owned Unit input/output'):
                assumptions.verify_fresh(report, allow_dirty=True)
        finally:
            output.write_bytes(original)
        assumptions.verify_fresh(report, allow_dirty=True)
        # The existing resolver now returns a nearer source with identical bytes. Context cannot
        # retain the old source/output pairing merely because registry/helper/report bytes match.
        lean = premises.parse_file(self.root / self.main.file, self.root)
        self.assertEqual(premises.resolve_import('Owned.Basic', lean, self.root), self.root / self.basic.file)
        nearer = self.root / 'tests/local/Owned/Owned/Basic.lean'
        nearer.parent.mkdir(parents=True)
        nearer.write_bytes((self.root / self.basic.file).read_bytes())
        self.assertEqual(premises.resolve_import('Owned.Basic', lean, self.root), nearer)
        changed_basic = universe.Unit(nearer.relative_to(self.root).as_posix(), 'tests/local/Owned', 'Owned.Basic',
                                       (), self.basic.lake, None, ())
        changed_main = universe.Unit(self.main.file, self.main.root, self.main.module,
                                      (changed_basic.file,), self.main.lake, None, self.main.names)
        with mock.patch.object(self, 'units', [changed_basic, changed_main]):
            with self.assertRaisesRegex(ValueError, 'compiled witness closure differs from the registry'):
                assumptions.verify_fresh(report, allow_dirty=True)
        assumptions.verify_fresh(report, allow_dirty=True)

    def test_shipped_build_precedes_witness_input_snapshot_and_extraction(self):
        self.registered()
        events = []
        prepare, compiler, extract = universe.prepare_compilation, universe.run, self.extract

        def preparing(*args, **kwargs):
            events.append('snapshot')
            return prepare(*args, **kwargs)

        def building(command, env=None):
            if command[:2] == ['lake', 'build']:
                self.assertEqual(command[2:], ['ZigLean.Basic'])
                events.append('import build')
                return subprocess.CompletedProcess(command, 0, '')
            return compiler(command, env)

        def extracting(*args, **kwargs):
            events.append('extract')
            return extract(*args, **kwargs)

        def lake(command):
            if command == ['lake', 'build', 'ZigLean.Basic']:
                events.append('shipped build')
            else:
                self.assertEqual(command, ['lake', '--rehash', 'build', '--no-build', 'ZigLean.Basic'])
                events.append('trace check')
            return ''

        with mock.patch.object(assumptions, 'run', side_effect=lake), \
                mock.patch.object(universe, 'run', side_effect=building), \
                mock.patch.object(universe, 'prepare_compilation', side_effect=preparing), \
                mock.patch.object(assumptions, 'extract', side_effect=extracting):
            output = self.root / 'built-shipped.json'
            self.assertEqual(assumptions.main(['--output', str(output)]), 0)
        self.assertEqual(events, ['shipped build', 'import build', 'snapshot', 'extract', 'trace check'])
        self.assertTrue(universe.assurance_report.load(output)['build_checked'])

    def test_registered_witness_cannot_compile_through_a_shadowing_library(self):
        self.registered()
        self.shipped()
        stray = self.built / 'Owned/Main.olean'
        stray.parent.mkdir(parents=True)
        stray.write_bytes(b'older shadowing artifact')
        output = self.root / 'shadowed.json'
        self.assertEqual(assumptions.main(['--no-build', '--output', str(output)]), 2)
        report = universe.assurance_report.load(output)
        self.assertIn('would shadow theorem-universe modules', report['error'])
        self.assertFalse(report.get('freshness'))
        self.assertEqual(stray.read_bytes(), b'older shadowing artifact')

    def test_empty_registry_still_binds_default_shipped_audit_without_changing_explicit_scope(self):
        registry = self.registered([])
        report = self.shipped()
        self.assertEqual(report['witness_modules'], [])
        self.assertEqual(report['freshness']['compiled_units']['units'], {})
        for removed in ('compiled_units', 'witness_registry'):
            changed = json.loads(json.dumps(report))
            if removed == 'compiled_units':
                del changed['freshness'][removed]
            else:
                del changed['freshness']['compiled_units'][removed]
            with self.subTest(removed=removed), self.assertRaisesRegex(ValueError, 'run binding'):
                assumptions.verify_fresh(changed, allow_dirty=True)
        original = registry.read_bytes()
        try:
            registry.write_bytes(original + b'\n')
            with self.assertRaisesRegex(ValueError, 'witness registry changed'):
                assumptions.verify_fresh(report, allow_dirty=True)
        finally:
            registry.write_bytes(original)
        explicit = json.loads(json.dumps(report))
        del explicit['freshness']['compiled_units']
        explicit['scope'] = 'explicit-modules'
        assumptions.verify_fresh(explicit, allow_dirty=True)

    def test_changed_compiled_input_does_not_publish_a_replay_cache_entry(self):
        report = self.audited()
        original_cache = self.cache.read_bytes()
        original_run = subprocess.run
        companion = self.built / 'ZigLean/Basic.ir'

        def changed(*args, **kwargs):
            result = original_run(*args, **kwargs)
            companion.write_bytes(b'changed while checking')
            return result

        context = report['freshness']['compiled_units']
        raw = self.extract(context['selected_modules'], False, [], lean_path=context['lean_path'])
        with mock.patch.object(assumptions.subprocess, 'run', side_effect=changed):
            with self.assertRaisesRegex(ValueError, 'canonical Lake compiled inputs changed'):
                assumptions.replay_and_freshness(raw, self.cache, compiled_units=context)
        self.assertEqual(self.cache.read_bytes(), original_cache)

    def test_native_top_level_lookup_does_not_fall_back_to_a_later_child(self):
        first, second = self.root / 'first', self.root / 'second'
        (first / 'Foo').mkdir(parents=True)
        (second / 'Foo').mkdir(parents=True)
        (second / 'Foo/Child.olean').write_bytes(b'later child')
        with self.assertRaisesRegex(ValueError, 'Foo.Child'):
            assumptions.locate('Foo.Child', [first, second])


class FixtureCompilationTests(unittest.TestCase):
    """Canonical fixture producer; synthetic files, mocked Lake/compiler/extractor only.

    This class never runs the real fixture/Lake test classes. The only executable is the
    existing tiny synthetic leanchecker from CompiledUnitTests, not an installed toolchain.
    """

    patch = CompiledUnitTests.patch
    compiler = CompiledUnitTests.compiler

    def setUp(self):
        prepare = universe.prepare_compilation
        CompiledUnitTests.setUp(self)
        self.fx = load('fixtures', 'fixtures.py')
        self.package = self.root / 'tests/roadmap'
        self.fixture_lib = self.package / '.lake/build/lib/lean'
        self.fixture_lib.mkdir(parents=True)
        self.patch(self.fx, 'ROOT', self.root)
        self.patch(self.fx, 'PACKAGE', self.package)
        for relative, text in {
                'lakefile.toml': 'name = "fixtures"\n[[lean_lib]]\nname = "Fx"\nsrcDir = "src"\n',
                'src/Fx/Main.lean': 'import Fx.Helper\nimport ZigLean.Basic\ntheorem fix_p : True := trivial\n',
                'src/Fx/Helper.lean': 'import ZigLean.Basic\n',
                'src/Fx/Unused.lean': 'def unused := 1\n',
                '.lake/build/lib/lean/Fx/Unused.olean': 'unowned fixed input'}.items():
            path = self.package / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.patch(self.fx, 'lake_modules', lambda package, libs: {'Fx': ['Fx.Main', 'Fx.Helper', 'Fx.Unused']})
        self.patch(self.fx, 'lake', self.lake)
        self.paths = [self.built, self.fixture_lib, self.toolchain / 'lib/lean']
        self.headers = {'Fx.Main': ['Fx.Helper', 'ZigLean.Basic'], 'Fx.Helper': ['ZigLean.Basic'],
                        'ZigLean.Basic': ['Init'], 'Init': []}
        self.units = [universe.Unit('tests/roadmap/src/Fx/Main.lean', 'tests/roadmap/src',
                                    'Fx.Main', ('tests/roadmap/src/Fx/Helper.lean',),
                                    ('ZigLean.Basic',), None, ('fix_p',)),
                      universe.Unit('tests/roadmap/src/Fx/Helper.lean', 'tests/roadmap/src',
                                    'Fx.Helper', (), ('ZigLean.Basic',), None, ())]
        self.patch(universe, 'premises_module', lambda: premises)
        self.patch(assumptions, 'framework_candidates', lambda raw: {})
        self.patch(assumptions, 'apply_policy', lambda raw, *a: {
            'status': 'pass', 'theorem_count': len(raw['theorems']), 'theorems': raw['theorems'],
            'violations': [], 'nodes': raw['nodes'], 'modules': raw['modules'],
            'module_imports': raw['module_imports'], 'kernel_replay': raw['kernel_replay']})

        def preparing(*args, **kwargs):
            self.active_context = prepare(*args, **kwargs)
            return self.active_context

        self.patch(universe, 'prepare_compilation', preparing)
        self.commands = []
        self.after_build = lambda: None
        self.effective_paths = list(map(str, self.paths))

    def lake(self, package, args, capture=False):
        self.assertEqual(package, self.package)
        self.commands.append(args)
        if args == ['env', 'printenv', 'LEAN_PATH']:
            return subprocess.CompletedProcess(args, 0, os.pathsep.join(self.effective_paths) + '\n')
        self.assertEqual(args[:2], ['--rehash', 'build'])
        if '--no-build' not in args and any(module.startswith('Fx.') for module in args[2:]):
            for unit in self.active_context['units'].values():
                output = Path(unit['output_path'])
                output.write_bytes(b'compiled: ' + (self.root / unit['compiler_source']['path']).read_bytes())
            self.after_build()
        return subprocess.CompletedProcess(args, 0, '')

    def extract(self, modules, build, witnesses, *, all_declarations=False, lean_path=None, extract_in=None):
        self.assertTrue(all_declarations)
        # The fixture package may build the driver, still bound to the compiled lookup path
        # (lake_extraction's resolved-roots controls: LakeExtractionTests).
        self.assertIn(extract_in and Path(extract_in), (None, Path(self.package)))
        self.assertIsNotNone(lean_path)
        raw = CompiledUnitTests.extract(self, modules, build, witnesses,
                                        all_declarations=all_declarations, lean_path=lean_path)
        # Helper has no declaration-graph node: only its unused header import reveals it.
        nodes = [{'name': 'fix_p' if module == 'Fx.Main' else 'root_p', 'module': module,
                  'kind': 'theorem', 'dependencies': [], 'axioms': []} for module in modules]
        raw.update(nodes=nodes, theorems=nodes,
                   selected_declaration_roots=[row['name'] for row in nodes])
        return raw

    def audited(self, modules=None):
        modules = modules or ['Fx.Main']
        output = self.root / 'fixture-report.json'
        self.assertEqual(self.fx.audit(modules, ['fix_p'], output), 0)
        report = universe.assurance_report.load(output)
        assumptions.verify_fresh(report, allow_dirty=True)
        return report

    def test_default_producer_preserves_canonical_identity_scope_headers_and_cache(self):
        report = self.audited(['Fx.Main', 'ZigLean.Basic'])
        context = report['freshness']['compiled_units']
        self.assertEqual(report['modules'], ['Fx.Main', 'ZigLean.Basic'])
        self.assertEqual(context['selected_modules'], report['modules'])
        self.assertEqual(set(context['units']), {'Fx.Main', 'Fx.Helper'})
        self.assertEqual(report['selected_declaration_roots'], ['fix_p', 'root_p'])
        rows = {row['module']: row for row in report['freshness']['artifacts']}
        self.assertEqual(rows['Fx.Helper']['source'], 'tests/roadmap/src/Fx/Helper.lean')
        self.assertEqual((self.root / rows['Fx.Main']['olean']).resolve(), self.fixture_lib / 'Fx/Main.olean')
        self.assertIn(['--rehash', 'build', '--no-build', 'Fx.Main', 'ZigLean.Basic'], self.commands)
        for index in range(2):
            output = self.root / f'repeated-{index}.json'
            result = universe.audit_modules(report['modules'], [], output, self.cache,
                                            all_declarations=True, compiled_units=context)
            self.assertEqual((result['status'], result['exit_code']), ('pass', 0), result)
        repeated = universe.assurance_report.load(output)
        self.assertEqual(repeated['kernel_replay']['reused'], ['ZigLean.Basic'])

    def test_relative_lookup_entries_use_the_actual_fixture_compiler_cwd(self):
        self.effective_paths = [os.path.relpath(path, self.package) for path in self.paths]
        report = self.audited()
        context = report['freshness']['compiled_units']
        self.assertEqual([Path(path).resolve() for path in context['lean_path'].split(os.pathsep)], self.paths)

    def test_failed_producer_clears_previous_success_before_build(self):
        self.audited()
        output = self.root / 'fixture-report.json'
        with mock.patch.object(universe, 'prepare_fixture_compilation',
                               side_effect=ValueError('source plan failed')):
            self.assertEqual(self.fx.audit(['Fx.Main'], ['fix_p'], output), 1)
        self.assertFalse(output.exists())

    def test_source_comment_change_rejects_fixed_report_and_outputs_then_restores(self):
        report = self.audited()
        fixed = json.dumps(report)
        outputs = {path: path.read_bytes() for path in self.fixture_lib.rglob('*.olean')}
        source = self.package / 'src/Fx/Main.lean'
        before = source.read_bytes()
        source.write_bytes(before + b'\n-- source-only change\n')
        with self.assertRaisesRegex(ValueError, 'Fx.Main source changed'):
            assumptions.verify_fresh(report, allow_dirty=True)
        self.assertEqual(json.dumps(report), fixed)
        self.assertEqual({path: path.read_bytes() for path in outputs}, outputs)
        source.write_bytes(before)
        assumptions.verify_fresh(report, allow_dirty=True)

    def test_postcompile_source_change_refuses_before_extraction_with_fixed_outputs(self):
        report = self.audited()
        report_file = self.root / 'fixture-report.json'
        fixed_report = report_file.read_bytes()
        outputs = {path: path.read_bytes() for path in self.fixture_lib.rglob('*.olean')}
        source = self.package / 'src/Fx/Main.lean'
        original = source.read_bytes()
        self.after_build = lambda: source.write_bytes(original + b'\n-- changed after compilation\n')
        diagnostic = io.StringIO()
        try:
            with mock.patch.object(universe, 'audit_modules') as audit, contextlib.redirect_stderr(diagnostic):
                self.assertEqual(self.fx.audit(['Fx.Main'], ['fix_p'], self.root / 'rejected.json'), 1)
            audit.assert_not_called()
            self.assertIn('Fx.Main source changed', diagnostic.getvalue())
            self.assertEqual(report_file.read_bytes(), fixed_report)
            self.assertEqual({path: path.read_bytes() for path in outputs}, outputs)
        finally:
            source.write_bytes(original)
        assumptions.verify_fresh(report, allow_dirty=True)

    def test_shared_library_remainder_is_not_a_mutable_subtree(self):
        self.audited()
        unowned = self.fixture_lib / 'Fx/Unused.olean'
        original = unowned.read_bytes()
        added = self.fixture_lib / 'Fx/Unplanned.olean'
        for action in ('change', 'add', 'remove'):
            with self.subTest(action=action):
                def mutate():
                    if action == 'add':
                        added.write_bytes(b'new unowned artifact')
                    elif action == 'remove':
                        unowned.unlink()
                    else:
                        unowned.write_bytes(b'changed unowned artifact')
                self.after_build = mutate
                diagnostic = io.StringIO()
                with mock.patch.object(universe, 'audit_modules') as audit, \
                        contextlib.redirect_stderr(diagnostic):
                    self.assertEqual(self.fx.audit(['Fx.Main'], ['fix_p'], None), 1)
                audit.assert_not_called()
                self.assertIn('compiler-owned Unit imported inputs changed', diagnostic.getvalue())
                added.unlink(missing_ok=True)
                unowned.write_bytes(original)

    def test_changed_configuration_or_context_cannot_rebind_saved_outputs(self):
        report = self.audited()
        config = self.package / 'lakefile.toml'
        original = config.read_bytes()
        config.write_bytes(original + b'\n# configuration changed\n')
        with self.assertRaisesRegex(ValueError, 'fixture configuration changed'):
            assumptions.verify_fresh(report, allow_dirty=True)
        config.write_bytes(original)
        for mutation, diagnostic in (
                ('strip', 'no compiler-owned run binding'),
                ('private-output', 'fixture package/output selection changed'),
                ('scope', 'differs from the report selection'),
                ('source', 'import/source resolution changed')):
            with self.subTest(mutation=mutation):
                broken = json.loads(json.dumps(report))
                context = broken['freshness']['compiled_units']
                if mutation == 'strip':
                    del broken['freshness']['compiled_units']
                elif mutation == 'private-output':
                    context['output_dir'] = str(self.root / 'private-lib')
                elif mutation == 'scope':
                    broken['modules'] = sorted([*broken['modules'], 'Fx.Helper'])
                else:
                    context['units']['Fx.Main']['file'] = 'tests/roadmap/src/Fx/Helper.lean'
                with self.assertRaisesRegex(ValueError, diagnostic):
                    assumptions.verify_fresh(broken, allow_dirty=True)
        assumptions.verify_fresh(report, allow_dirty=True)

    def test_missing_shadowed_and_unowned_header_outputs_refuse(self):
        report = self.audited()
        context = report['freshness']['compiled_units']
        owned = self.fixture_lib / 'Fx/Main.olean'
        original = owned.read_bytes()
        owned.unlink()
        with self.assertRaisesRegex(ValueError, 'Fx.Main|missing compiler-owned'):
            assumptions.verify_fresh(report, allow_dirty=True)
        owned.write_bytes(original)
        shadow = self.built / 'Fx'
        shadow.mkdir()
        with self.assertRaisesRegex(ValueError, 'compiler-owned Unit imported inputs changed'):
            universe.verify_compilation(context)
        shadow.rmdir()
        shadow.mkdir()  # A namespace already present before the next producer snapshot.
        diagnostic = io.StringIO()
        try:
            with mock.patch.object(universe, 'audit_modules') as audit, contextlib.redirect_stderr(diagnostic):
                self.assertEqual(self.fx.audit(['Fx.Main'], ['fix_p'], None), 1)
            audit.assert_not_called()
            self.assertIn('no compiled module for Fx.', diagnostic.getvalue())
        finally:
            shadow.rmdir()
        broken = json.loads(json.dumps(report))
        broken['module_imports']['Fx.Helper'].append('Fx.Unused')
        with self.assertRaisesRegex(ValueError, 'unowned private import: Fx.Unused'):
            assumptions.verify_fresh(broken, allow_dirty=True)
        assumptions.verify_fresh(report, allow_dirty=True)


if __name__ == '__main__':
    unittest.main()
