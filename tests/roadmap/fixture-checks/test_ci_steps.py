#!/usr/bin/env python3
"""Every check that a CI step runs also runs locally (scripts/ci_steps.py).

CI does not gate merges (CLAUDE.md, Workflow), so a check that only a workflow step runs can stay
red on main unnoticed: tests/roadmap/error-storage/Qualifier.lean did from 2026-12-24 (#1421).
Here each step of the workflow with a check that scripts/preflight.sh, scripts/regen.sh,
scripts/unit-tests.py and the full build do not run must be a unit of scripts/fixture-checks.py on the kind of host its job
runs on; a step for which that fails is named. There is no list of exceptions. The steps that are
units only on another kind of host than this one are printed with that host.
Offline: no toolchain, no Lean.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


FC = load('air2lean_fixture_checks_steps', 'scripts/fixture-checks.py')
CI = FC.CI_STEPS
TREE = FC.Tree()


def units(host, workflow=None):
    """The units on HOST, of the repository's workflow or of WORKFLOW."""
    with mock.patch.object(FC, 'HOST', host), mock.patch.object(
            FC.CR, 'load_workflow', (lambda root: workflow) if workflow else FC.CR.load_workflow):
        return FC.discover(TREE)


def job(*steps, runs_on='ubuntu-24.04'):
    return {'jobs': {'test': {'runs-on': runs_on, 'steps': [{'name': n, 'run': r} for n, r in steps]}}}


class Coverage(unittest.TestCase):
    def test_every_step_with_a_check_is_a_unit_on_its_host(self):
        steps = CI.steps()
        self.assertGreater(len(steps), 100)  # the workflow was read
        on = {host: units(host) for host in {FC.HOST, *(host for *_, host in steps if host)}}
        # A step may render as several units, and one unit may hold several steps.
        held = {host: {(u['job'], name) for u in found for name in u['steps']} for host, found in on.items()}
        for job_id, step, checks, host in steps:
            with self.subTest(step='%s: %s' % (job_id, step), host=host):
                self.assertIn((job_id, step), held.get(host, ()), 'only CI runs %s' % ', '.join(checks))
        for host, found in on.items():
            for unit in found:
                if unit['runner'] == host:
                    with self.subTest(unit=unit['name'], host=host):
                        self.assertIsNone(unit['error'])
                        # `toolchains` provides the compilers that the text names.
                        self.assertNotRegex(unit['run'], r'(?:zig-air|host-zig)-["\']*\$')
                        # The tree that a golden step built is read in that step's unit.
                        if '/build-tree)' in unit['run']:
                            self.assertIn('scripts/check.sh', unit['checks'])
        print('\nsteps that no unit runs on this kind of host, %s:' % FC.HOST)
        for job_id, step, _, host in steps:
            if (job_id, step) not in held[FC.HOST]:
                print('  needs %s  %s: %s' % (host, job_id, step))

    def test_a_new_step_is_a_unit_and_one_without_a_host_is_found(self):
        new = job(('new', 'python3 -B scripts/new-check.py --strict\n'), ('covered', 'lake env lean New.lean\n'))
        self.assertEqual([(u['name'], u['checks']) for u in units('x86_64-linux', new)],
                         [('test: new', ['scripts/new-check.py'])])
        self.assertEqual(units('aarch64-macos', new), [])
        with mock.patch.object(FC.CR, 'load_workflow', lambda root: job(('new', 'scripts/new.sh'), runs_on='own')), \
                mock.patch.object(CI, 'load', lambda name, path: FC):
            self.assertEqual(CI.steps(), [('test', 'new', ['scripts/new.sh'], None)])

    def test_the_helpers_are_used(self):
        workflow = ''.join(p.read_text(encoding='utf-8') for p in (ROOT / '.github/workflows').glob('*.yml'))
        for script in CI.HELPERS:
            self.assertTrue((ROOT / script).is_file() and script in workflow, script)


class Unchecked(unittest.TestCase):
    def test_what_the_other_gates_run_is_no_unit(self):
        for script in ('lake build Proofs', 'lake env lean tests/roadmap/build-modes/FloatMod.lean',
                       'scripts/preflight.sh --no-translator', 'python3 scripts/compat.py check',
                       'python3 scripts/provenance-evidence.py --fixture all check --strict',  # regen.sh
                       'python3 -B tests/roadmap/fixture-checks/test_ci_steps.py -v',
                       '# python3 scripts/new-check.py', 'echo done',
                       'python3 scripts/check-tree.py create .lake/check-tree/new'):
            with self.subTest(script=script):
                self.assertEqual(CI.unchecked(script), [])

    def test_what_they_do_not_run_is(self):
        for script, found in (
                ('lake env lean --run tests/roadmap/error-storage/Qualifier.lean',
                 'tests/roadmap/error-storage/Qualifier.lean'),  # elaborated, not run
                ('lake env lean -R "$dir" --run "tests/a/$file.lean"', 'tests/a/$file.lean'),
                ('python3 scripts/compat.py new-mode', 'scripts/compat.py'),  # another mode
                ('X=1 \\\n  python3 -I \\\n  scripts/new-check.py', 'scripts/new-check.py'),
                ('cat <<EOF\npython3 scripts/a.py\nEOF\nbash scripts/new.sh', 'scripts/new.sh'),
                ('lake env lean New.lean > log\npython3 - log <<EOF\nEOF', 'python3 -'),  # judges the log
                ('lake build A\ncd "$tree"\nlake build Proofs 2>&1 | tee log', 'lake build Proofs')):
            with self.subTest(script=script):
                self.assertEqual(CI.unchecked(script), [found])


class Joined(unittest.TestCase):
    def test_steps_that_share_state_are_one_unit_in_order(self):
        workflow = job(('write', 'scripts/a.sh > "$RUNNER_TEMP/report.json"'),
                       ('alone', 'scripts/b.sh "$RUNNER_TEMP/other.json"'),
                       ('read', 'scripts/c.sh "${{ runner.temp }}/report.json"'),
                       ('compiler', 'scripts/d.sh "$RUNNER_TEMP/host-zig-0.16.0/zig" "$RUNNER_TEMP/last"'))
        self.assertEqual([(u['name'], u['checks']) for u in units('x86_64-linux', workflow)], [
            ('test: alone', ['scripts/b.sh']), ('test: compiler', ['scripts/d.sh']),
            ('test: write + read', ['scripts/a.sh', 'scripts/c.sh'])])

    def test_each_step_runs_in_its_own_shell_and_a_failure_does_not_hide_the_next(self):
        def unit(step, name, run, **env):
            return {'name': 'test: ' + name, 'job': 'test', 'rows': ['row'], 'env': env, 'checks': [name],
                    'run': run, 'error': None, 'step': step, 'steps': [name], 'state': {'shared'}}
        [merged] = CI.joined([dict(unit(1, 'second', 'echo "2 $A $B"', B='x y'), tools=['node']),
                              dict(unit(0, "it's first", 'false; echo hidden', A='one'), alone=True, tools=['rg'])])
        self.assertEqual((merged['alone'], merged['uncached'], merged['tools']), (True, False, ['node', 'rg']))
        out = subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', merged['run']], capture_output=True, text=True)
        self.assertEqual((out.returncode, out.stdout), (1, "== test: it's first\n== test: second\n2  x y\n"))
        self.assertEqual(out.stderr, "failed: test: it's first\n")
        self.assertEqual(merged['steps'], ["it's first", 'second'])


if __name__ == '__main__':
    unittest.main()
