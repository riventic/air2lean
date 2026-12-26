#!/usr/bin/env python3
"""The runner of the fixtures' mutant tables (scripts/fixture_mutants.py) and the tables themselves.

`Runner` runs the real runner and the real `scripts/fixtures.py mutant` in a scratch repository
with a stand-in for `lake`, which rejects a module by a word in its source. `Tables` checks every
table of the repository: each edit applies to the committed sources, and the CI steps run each
mutant exactly once, so none can drop out silently. Offline: no Lean.
"""
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'scripts'))
import fixture_mutants as fm  # noqa: E402


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# `lake query --json Mutant:modules` and `lake build MODULE` of a mutant workspace, printing what Lake 5 prints. A
# module is built after its imports; REJECTED is Lean's error, KILLED a Lean process that the system killed.
LAKE = r'''#!/usr/bin/env python3
import json, pathlib, re, sys, tomllib
if sys.argv[1] == 'query':
    print(json.dumps(tomllib.loads(pathlib.Path('lakefile.toml').read_text())['lean_lib'][0]['globs']))
    sys.exit()
def build(module):
    path = 'src/' + module.replace('.', '/') + '.lean'
    text = pathlib.Path(path).read_text()
    for imported in re.findall(r'^import (\S+)', text, re.M):
        if failed := build(imported):
            return failed
    if 'REJECTED' in text:
        print(f'error: {path}:3:0: unsolved goals')
        return module
    if 'KILLED' in text:
        print('error: Lean exited with code 137')
        return module
if failed := build(sys.argv[2]):
    print(f'Some required targets logged failures:\n- {failed}\nerror: build failed')
    sys.exit(1)
'''
TABLE = '''import sys
sys.path.insert(0, 'scripts')
import fixture_mutants
CODE = 'Fix/Code.lean'
MUTANTS = {
    'rejected': {'group': 'good', 'edits': [('Fix/Proof.lean', None, 'fine', 'REJECTED')], 'fails': 'Fix.Proof',
                 'expect': ['unsolved goals']},
    'other-rejected': {'group': 'good', 'edits': [('Fix/Proof.lean', 'proof', 'fine', 'REJECTED')], 'fails': 'Fix.Proof'},
    'survivor': {'group': 'survivor', 'edits': [(CODE, 'code', 'one', 'two')], 'fails': 'Fix.Proof'},
    'wrong-module': {'group': 'wrong', 'edits': [(CODE, 'code', 'one', 'REJECTED')], 'fails': 'Fix.Proof'},
    'memory-kill': {'group': 'killed', 'edits': [('Fix/Proof.lean', None, 'fine', 'KILLED')], 'fails': 'Fix.Proof'},
    'other-message': {'group': 'message', 'edits': [('Fix/Proof.lean', None, 'fine', 'REJECTED')], 'fails': 'Fix.Proof',
                      'expect': ['did not evaluate to']},
    'no-anchor': {'group': 'anchor', 'edits': [(CODE, 'code', 'absent', 'two')], 'fails': 'Fix.Proof'},
}
if __name__ == '__main__':
    sys.exit(fixture_mutants.main(__file__, MUTANTS))
'''


class Runner(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix='air2lean-fixture-mutants-test.')
        self.addCleanup(scratch.cleanup)
        self.repo = Path(scratch.name).resolve()
        (self.repo / 'scripts').mkdir()
        for name in ('fixture_mutants', 'fixtures', 'cas', 'par', 'mutation_kill_log', 'lean-deps'):
            shutil.copy(ROOT / f'scripts/{name}.py', self.repo / 'scripts')
        for name, text in {
                'lakefile.toml': 'name = "air2lean"\n[[lean_lib]]\nname = "Lib"\n', 'lean-toolchain': '', 'bin/lake': LAKE,
                'tests/roadmap/fix/mutants.py': TABLE, 'tests/roadmap/fix/check-mutants.sh': '',
                'tests/roadmap/fix/Fix/Code.lean': 'def other := absent\n\ndef code := one\n\ndef next := one\n',
                'tests/roadmap/fix/Fix/Proof.lean': 'import Fix.Code\n\n@[simp] def proof := fine\n'}.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        (self.repo / 'bin/lake').chmod(0o755)

    def run_table(self, *args):
        log = self.repo / 'kills.log'
        log.unlink(missing_ok=True)
        env = {k: v for k, v in os.environ.items() if not k.startswith(('AIR2LEAN_', 'LAKE_')) and k != 'RUNNER_TEMP'}
        env |= {'PATH': f'{self.repo / "bin"}{os.pathsep}{env["PATH"]}', 'AIR2LEAN_MUTATION_KILL_LOG': str(log)}
        done = subprocess.run([sys.executable, '-B', 'tests/roadmap/fix/mutants.py', *args], cwd=self.repo, env=env,
                              text=True, capture_output=True, timeout=120)
        kills = re.findall(r'^tests/roadmap/fix/mutants\.py#(\S+) killed check tests/roadmap/fix/check-mutants\.sh$',
                           log.read_text() if log.exists() else '', re.M)
        return done.returncode, done.stdout + done.stderr, kills

    def fails(self, name, reason):
        status, output, kills = self.run_table('--only', name, '--only', 'rejected', '--jobs', '2')
        self.assertEqual((status, kills), (1, ['rejected']), output)
        self.assertRegex(output, rf'(?m)^fix mutant {name}: FAILED: ')
        self.assertIn('fix mutant rejected: rejected (Fix.Proof fails for it; ', output)
        self.assertIn(reason, output)
        self.assertIn('fix mutants: 1 of 2 rejected', output)

    def test_all_rejected(self):
        for jobs in ('1', '2'):
            status, output, kills = self.run_table('--group', 'good', '--jobs', jobs)
            self.assertEqual((status, kills), (0, ['rejected', 'other-rejected']), output)
            self.assertIn('fix mutants: 2 of 2 rejected', output)

    def test_a_survivor_fails_the_run_and_the_others_are_reported(self):
        self.fails('survivor', 'Fix.Proof still builds')

    def test_a_failure_in_another_module_is_no_kill(self):
        self.fails('wrong-module', "failed targets ['Fix.Code'], not Fix.Proof alone")

    def test_a_memory_kill_is_no_kill(self):
        self.fails('memory-kill', 'no error reported in src/Fix/Proof.lean')

    def test_another_message_is_no_kill(self):
        self.fails('other-message', "no 'did not evaluate to' in the build output")

    def test_an_edit_that_does_not_apply_fails(self):
        self.fails('no-anchor', 'the mutated text occurs 0 times in code, not 1')

    def test_a_units_job_count_is_not_the_mutants(self):
        # fixture-checks.py passes the number of units on: with it as the default, units ran 8 mutants in the
        # charge of one and were stopped at 11 GiB (2026-12-26).
        with mock.patch.dict(os.environ, AIR2LEAN_JOBS='8'), mock.patch.object(fm, 'run', return_value=0) as run:
            fm.main(str(ROOT / 'tests/roadmap/alloc-arena/mutants.py'), {'a': {'group': 'g', 'edits': [()], 'fails': 'A'}}, [])
        self.assertEqual(run.call_args.args[2:], (['a'], 1))

    def test_an_unknown_name_or_group_runs_nothing(self):
        for option, what in (('--only', 'mutants'), ('--group', 'groups')):
            status, output, kills = self.run_table(option, 'absent', '--only', 'rejected')
            self.assertEqual((status, kills), (2, []), output)
            self.assertIn(f'unknown {what}: absent', output)

    def test_without_a_selection_every_mutant_runs(self):
        status, output, kills = self.run_table('--jobs', '3')
        self.assertEqual((status, kills), (1, ['rejected', 'other-rejected']), output)
        self.assertIn('fix mutants: 2 of 7 rejected', output)


class Edits(unittest.TestCase):
    TEXT = 'def f (x) := a a\n\n@[simp] def g__anon_12 := a\n\nprivate theorem t := a\n'

    def test_scope_and_count(self):
        self.assertEqual(fm.edited(self.TEXT, 'f', 'a', 'b', 2), self.TEXT.replace('a a', 'b b'))
        self.assertEqual(fm.edited(self.TEXT, 'g', ':= a\n\np', ':= b\n\np'), self.TEXT.replace('12 := a', '12 := b'))
        for definition, count in (('f', 1), ('h', 1), (None, 3)):
            with self.subTest(definition=definition), self.assertRaises(ValueError):
                fm.edited(self.TEXT, definition, 'a', 'b', count)

    def test_form(self):
        good = {'group': 'g', 'edits': [('A.lean', None, 'a', 'b')], 'fails': 'A'}
        self.assertEqual(fm.problems({'a-b': good}), [])
        for name, mutant in (('a b', good), ('a', good | {'extra': 1}), ('a', good | {'edits': []}),
                             ('a', {k: v for k, v in good.items() if k != 'group'})):
            self.assertEqual(len(fm.problems({name: mutant})), 1)


class Tables(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables = {path.parent.name: load('mutant_table_' + path.parent.name.replace('-', '_'), path).MUTANTS
                      for path in sorted((ROOT / 'tests/roadmap').glob('*/mutants.py'))
                      if 'fixture_mutants.main(' in path.read_text(encoding='utf-8')}

    def test_every_table_has_its_check(self):
        self.assertTrue(self.tables)
        checks = {p.parent.name for p in (ROOT / 'tests/roadmap').glob('*/check-mutants.sh')}
        self.assertEqual(checks, set(self.tables))

    def test_every_edit_applies(self):
        for fixture, table in self.tables.items():
            self.assertEqual(fm.problems(table), [])
            for name, mutant in table.items():
                with self.subTest(fixture=fixture, mutant=name):
                    fm.mutated(ROOT / 'tests/roadmap' / fixture, mutant)

    def test_the_ci_steps_run_each_mutant_once(self):
        """As units of the local runs (`discover`), so a step whose `if:` no job row meets does not count."""
        fc = load('air2lean_fixture_checks', ROOT / 'scripts/fixture-checks.py')
        with mock.patch.object(fc, 'HOST', 'x86_64-linux'):
            units = [u for u in fc.discover(fc.Tree()) if 'check-mutants.sh' in u['run']]
        ran = []
        for unit in units:
            self.assertIsNone(unit['error'], unit['name'])
            step = re.fullmatch(r'bash tests/roadmap/([\w-]+)/check-mutants\.sh --group ([\w-]+)\s*', unit['run'])
            self.assertIsNotNone(step, f'{unit["name"]}: a step runs one group and nothing else')
            self.assertEqual(len(unit['rows']), 1, unit['name'])
            ran.append(step.groups())
        self.assertCountEqual(ran, {(fixture, mutant['group']) for fixture, table in self.tables.items()
                                    for mutant in table.values()})


if __name__ == '__main__':
    unittest.main()
