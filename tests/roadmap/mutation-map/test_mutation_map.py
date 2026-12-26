#!/usr/bin/env python3
"""Q02 mutation-map checker and Python mutant runner regressions, with negative controls.

No Lean, Lake or Zig: the checker reads committed text; the runner tests run only the
float-semantics label tests in memory.
"""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import re
import os
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


mm = load('mutation_map', 'scripts/mutation-map.py')
runner = load('q02_mutants', 'tests/roadmap/mutation-map/mutants.py')
helper = load('mutation_kill_log', 'scripts/mutation_kill_log.py')
lean_mutant = load('lean_mutant', 'scripts/lean_mutant.py')


def mock_env(**values):
    return unittest.mock.patch.dict(os.environ, values)

REGISTER = {'T01': ('Profiles', 'complete'), 'L02': ('Bit operations', 'partial')}


def write_register(root, register=REGISTER):
    for rid, (title, status) in register.items():
        write(root / 'assurance/register' / f'{rid}.md',
              f'id: {rid}\ntitle: {title}\nstatus: {status}\nrow: text\n---\nacceptance\n')
MUTATE = 'echo "== mutation (a) one"\necho "== mutation (b) two"\n'
PY_MUTANTS = "MUTANTS = {\n    'pm': (\n    ),\n}\n"
GEN = "MUTANTS = {'swap': 1, \"drop\": 2}\n"


CI = '.github/workflows/ci.yml'
CHECK = {'kind': 'check', 'target': 'tests/x/check.sh'}
FIXTURE = {'tests/x/mutations.py#swap', 'tests/x/mutations.py#drop', 'tests/x/check.sh#inline'}


def mutant(name, category, path='tests/x/mutations.py', **extra):
    return dict(name=name, path=path, category=category, **extra)


def scratch_map():
    neg = {'path': 'tests/x/test_neg.py', 'anchor': 'def test_neg'}
    return {'schema': mm.SCHEMA, 'requirements': {
        'T01': {'categories': ['profile-selection'], 'negative_tests': [neg],
                'mutants': [mutant('pm', 'profile-selection', mm.PY_MUTANTS),
                            mutant('a', 'forwarding', mm.MUTATE_SH)]},
        'L02': {'categories': ['layout'], 'negative_tests': [],
                'mutants': [mutant('b', 'layout', mm.MUTATE_SH), mutant('swap', 'operand-order'),
                            mutant('drop', 'failure-cleanup'),
                            mutant('inline', 'invariant-transfer', 'tests/x/check.sh', anchor='capture2 capture1')]}}}


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


class Scratch(unittest.TestCase):
    """A private repository holding exactly the files the checker reads."""

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='air2lean-mutation-map-')
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        write_register(self.root)
        write(self.root / mm.MUTATE_SH, MUTATE)
        write(self.root / mm.SHARDS, 'a\nb\n')
        write(self.root / mm.PY_MUTANTS, PY_MUTANTS)
        write(self.root / 'tests/x/mutations.py', GEN)
        write(self.root / 'tests/x/check.sh', 'worker capture0 capture2 capture1\n')
        write(self.root / 'tests/x/test_neg.py', 'def test_neg(self): pass\n')
        write(self.root / 'examples/ex/ex.zig', '')
        write(self.root / 'Proofs/Mod/Thm.lean', '')
        write(self.root / CI, 'steps:\n  - run: bash tests/x/check.sh\n  - run: tests/a-b/check.sh --native\n')
        write(self.root / 'tests/a-b/check.sh', '')
        self.data = scratch_map()
        write(self.root / mm.MAP, json.dumps(self.data))  # `kills record|verify` read the map's mutants
        self.record()

    def record(self, **changes):
        """Write the kill ledger: mutate.sh a is killed by a diff, b by a proof build, and the
        fixture-local mutants by the CI check tests/x/check.sh."""
        blocks = mm.mutant_blocks(self.root, FIXTURE)
        by = {'a': {'kind': 'diff', 'target': 'ex'}, 'b': {'kind': 'proof', 'target': 'Proofs.Mod.Thm'},
              **{k: CHECK for k in FIXTURE}}
        mutants = {n: {'killed_by': by[n], **blocks[n]} for n in blocks if n in by}
        mutants.update(changes)
        write(self.root / mm.KILLS, json.dumps({'schema': mm.KILLS_SCHEMA, 'mutants': mutants}))

    def problems(self, data=None):
        return mm.analyze(self.root, self.data if data is None else data)['problems']

    def assertProblem(self, needle, data=None):
        problems = self.problems(data)
        self.assertTrue(any(needle in p for p in problems), problems)


class Committed(unittest.TestCase):
    def test_committed_map_passes(self):
        report = mm.analyze(ROOT)
        self.assertEqual(report['problems'], [])
        for category in mm.CATEGORIES:
            self.assertTrue(report['categories'][category], category)

    def test_committed_map_names_every_register_id_once(self):
        data = json.loads((ROOT / mm.MAP).read_text())
        self.assertEqual(list(data['requirements']), [rid for rid, _ in mm.register(ROOT)])

    def test_cli_exit_codes(self):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            self.assertEqual(mm.main(['check']), 0)
            self.assertEqual(mm.main(['check', '--root', str(ROOT / 'tests')]), 2)
        self.assertIn('mutation map ok', out.getvalue())


class Kills(Scratch):
    def test_positive_control(self):
        self.assertEqual(self.problems(), [])

    def test_designated_mutant_without_recorded_kill_fails(self):
        ledger = json.loads((self.root / mm.KILLS).read_text())
        del ledger['mutants']['a']
        write(self.root / mm.KILLS, json.dumps(ledger))
        self.assertEqual(self.problems(), [f'{mm.KILLS}: a: designated mutant has no recorded kill'])
        (self.root / mm.KILLS).unlink()
        self.assertProblem(f'{mm.KILLS}: expected schema')

    def test_killer_must_exist_and_be_well_formed(self):
        blocks = mm.mutation_blocks(self.root)
        for by, needle in (({'kind': 'diff', 'target': 'gone'}, "regression 'gone' does not exist"),
                           ({'kind': 'proof', 'target': 'Proofs.Mod.Gone'}, 'does not exist'),
                           ({'kind': 'diff', 'target': '../ex'}, 'does not exist'),
                           ({'kind': 'survived', 'target': 'ex'}, 'needs killed_by'),
                           ({'kind': 'diff'}, 'needs killed_by')):
            self.record(a={'killed_by': by, 'block_sha256': blocks['a']})
            self.assertProblem(needle)

    def test_kill_of_a_changed_mutation_is_stale(self):
        write(self.root / mm.MUTATE_SH, MUTATE.replace('one', 'one, edited'))
        self.assertEqual(self.problems(), [f'{mm.KILLS}: a: kill recorded for a different version of the mutation; '
                                           'rerun it and `kills record`'])

    def test_ledger_entry_for_a_removed_mutation_fails(self):
        self.record(gone={'killed_by': {'kind': 'diff', 'target': 'ex'}, 'block_sha256': 'x'})
        self.assertProblem('kill recorded for gone')

    def run_kills(self, command, lines):
        write(self.root / 'kill.log', lines)
        err = io.StringIO()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            code = mm.main(['kills', command, '--root', str(self.root), '--log', str(self.root / 'kill.log')])
        return code, err.getvalue()

    def test_record_refuses_a_survivor_and_verify_fails_on_it(self):
        before = (self.root / mm.KILLS).read_text()
        for command in ('record', 'verify'):
            code, err = self.run_kills(command, 'a survived diff ex\nb killed proof Proofs.Mod.Thm\n')
            self.assertEqual(code, 1)
            self.assertIn('a: survived', err)
        self.assertEqual((self.root / mm.KILLS).read_text(), before)

    def test_verify_requires_the_recorded_killer(self):
        self.assertEqual(self.run_kills('verify', 'a killed diff ex\nb killed proof Proofs.Mod.Thm\n'), (0, ''))
        code, err = self.run_kills('verify', 'a killed proof Proofs.Mod.Thm\n')
        self.assertEqual(code, 1)
        self.assertIn('a: killed by proof Proofs.Mod.Thm, ledger records', err)
        self.assertEqual(self.run_kills('verify', 'zz killed diff ex\n')[0], 1)

    def test_record_merges_kills_and_check_then_passes(self):
        (self.root / mm.KILLS).unlink()
        self.assertEqual(self.run_kills('record', 'a killed diff ex\n'), (0, ''))
        self.assertProblem('b: designated mutant has no recorded kill')
        self.assertEqual(self.run_kills('record', 'b killed proof Proofs.Mod.Thm\n'), (0, ''))
        self.assertEqual(self.problems(), [f'{mm.KILLS}: {k}: designated mutant has no recorded kill' for k in sorted(FIXTURE)])
        self.assertEqual(self.run_kills('record', ''.join(f'{k} killed check tests/x/check.sh\n' for k in FIXTURE)), (0, ''))
        self.assertEqual(self.problems(), [])

    def test_unrecorded_entry_is_a_listed_gap_until_a_kill_is_recorded(self):
        blocks = mm.mutation_blocks(self.root)
        self.record(b={'unrecorded': 'x86_64 only', 'block_sha256': blocks['b']})
        report = mm.analyze(self.root, self.data)
        self.assertEqual((report['problems'], report['kill_gaps']), ([], ['b: x86_64 only']))
        self.assertEqual(self.run_kills('verify', 'b killed proof Proofs.Mod.Thm\n'), (0, ''))
        self.assertEqual(self.run_kills('record', 'b killed proof Proofs.Mod.Thm\n'), (0, ''))
        self.assertEqual(mm.analyze(self.root, self.data)['kill_gaps'], [])
        self.record(b={'unrecorded': 'x86_64 only', 'block_sha256': 'stale'})
        self.assertProblem('unrecorded entry is for a different version')

    def test_complete_row_cannot_rely_on_an_unrecorded_kill(self):
        # T01 is complete: its mutate.sh mutant a, and a fixture mutant once T01 designates one.
        blocks = mm.mutant_blocks(self.root, FIXTURE)
        self.record(a={'unrecorded': 'x86_64 only', **blocks['a']})
        self.assertEqual(self.problems(), ['T01: complete row relies on mutant a, whose kill is unrecorded'])
        self.record(**{'tests/x/mutations.py#swap': {'unrecorded': 'no CI check runs it', **blocks['tests/x/mutations.py#swap']}})
        self.assertEqual(self.problems(), [])  # swap belongs to the partial row L02: a gap
        self.data['requirements']['T01']['mutants'].append(mutant('swap', 'operand-order'))
        self.assertEqual(self.problems(), ['T01: complete row relies on mutant tests/x/mutations.py#swap, whose kill is unrecorded'])

    def test_fixture_mutant_without_recorded_kill_fails(self):
        ledger = json.loads((self.root / mm.KILLS).read_text())
        del ledger['mutants']['tests/x/mutations.py#swap']
        write(self.root / mm.KILLS, json.dumps(ledger))
        self.assertEqual(self.problems(), [f'{mm.KILLS}: tests/x/mutations.py#swap: designated mutant has no recorded kill'])

    def test_edit_of_a_file_without_a_table_makes_its_kills_stale(self):
        write(self.root / 'tests/x/check.sh', 'worker capture0 capture2 capture1\n# edited\n')
        self.assertEqual(self.problems(), [
            f'{mm.KILLS}: tests/x/check.sh#inline: kill recorded for a different version of the mutation; '
            'rerun it and `kills record`'])

    def test_ledger_entry_for_an_undesignated_fixture_mutant_fails(self):
        self.record(**{'tests/x/mutations.py#gone': {'killed_by': CHECK, 'block_sha256': 'x'}})
        self.assertProblem('kill recorded for tests/x/mutations.py#gone, which is no longer a designated mutant')

    def test_check_killer_is_a_ci_run_script_also_in_a_hyphenated_fixture(self):
        blocks = mm.mutant_blocks(self.root, FIXTURE)
        swap = 'tests/x/mutations.py#swap'
        # The widened rule: a hyphenated tests/roadmap/<a-b> fixture's check names a killer.
        self.record(**{swap: {'killed_by': {'kind': 'check', 'target': 'tests/a-b/check.sh'}, **blocks[swap]}})
        self.assertEqual(self.problems(), [])
        write(self.root / 'tests/x/other.sh', '')
        write(self.root / 'tests/a-b/check.sh.orig', '')
        for target in ('tests/x/other.sh',          # exists, but no workflow step runs it
                       'tests/a-b/check.sh.orig',   # a CI-named path is not a prefix match
                       'tests/x/gone.sh', '/tmp/check.sh', 'tests/x/../x/check.sh', 'examples/ex/ex.zig'):
            self.record(**{swap: {'killed_by': {'kind': 'check', 'target': target}, **blocks[swap]}})
            self.assertProblem(f'killing check regression {target!r} does not exist')

    def test_fixture_kill_log_records_and_verifies(self):
        (self.root / mm.KILLS).unlink()
        lines = ''.join(f'{k} killed check tests/x/check.sh\n' for k in sorted(FIXTURE))
        self.assertEqual(self.run_kills('record', 'a killed diff ex\nb killed proof Proofs.Mod.Thm\n')[0], 0)
        self.assertEqual(self.run_kills('record', lines), (0, ''))
        self.assertEqual(self.problems(), [])
        self.assertEqual(self.run_kills('verify', lines), (0, ''))
        code, err = self.run_kills('verify', 'tests/x/mutations.py#swap killed check tests/a-b/check.sh\n')
        self.assertEqual(code, 1)
        self.assertIn('ledger records', err)
        # Only a designated fixture mutant and an existing CI check can be recorded.
        for line, needle in (('tests/x/mutations.py#nope killed check tests/x/check.sh\n', 'designated fixture mutant'),
                             ('tests/x/mutations.py#swap killed check tests/x/gone.sh\n', 'does not exist')):
            code, err = self.run_kills('record', line)
            self.assertEqual(code, 1)
            self.assertIn(needle, err)

    def test_runner_helper_writes_the_ledger_format(self):
        log = self.root / 'helper.log'
        with mock_env(**{helper.ENV: str(log)}):
            helper.killed('tests/roadmap/mutation-map/test_mutation_map.py', ['m1', 'm2'], 'scripts/mutation-map.py')
        self.assertEqual(log.read_text().splitlines(), [
            f'tests/roadmap/mutation-map/test_mutation_map.py#{n} killed check scripts/mutation-map.py' for n in ('m1', 'm2')])
        self.assertEqual(sorted(mm.read_kill_log(log)), ['tests/roadmap/mutation-map/test_mutation_map.py#m1',
                                                         'tests/roadmap/mutation-map/test_mutation_map.py#m2'])
        with mock_env(**{helper.ENV: ''}):
            helper.killed('scripts/mutation-map.py', 'm', 'scripts/mutation-map.py')  # unset: nothing written
        for path, name, check in (('tests/gone.py', 'm', 'scripts/mutation-map.py'),
                                  ('scripts/mutation-map.py', 'm', '/etc/passwd'),
                                  ('scripts/mutation-map.py', 'a b', 'scripts/mutation-map.py'),
                                  ('scripts/mutation-map.py', 'a#b', 'scripts/mutation-map.py')):
            with mock_env(**{helper.ENV: str(log)}), self.assertRaises(ValueError):
                helper.killed(path, [name], check)

    def test_malformed_log_is_an_input_error(self):
        err = io.StringIO()
        write(self.root / 'kill.log', 'a maybe diff ex\n')
        with contextlib.redirect_stderr(err):
            self.assertEqual(mm.main(['kills', 'verify', '--root', str(self.root), '--log', str(self.root / 'kill.log')]), 2)


TABLE = '''"""Two tables."""
import helper  # the harness

LIMIT = 1

ONE = {
    'swap': helper.edit('a', 'b'),
    'drop': ('c', LIMIT),
}
TWO = {'late': 3}


def run(name):
    """Run NAME."""
    return {**ONE, **TWO}[name]
'''
NAMES = {'swap', 'drop', 'late'}


class Binding(Scratch):
    """What a fixture mutant's kill is bound to: its table entry and the harness, or its whole file."""

    def changed(self, *edits, text=TABLE, names=NAMES):
        """The mutants whose digest differs, or is gone, once each (old, new) of EDITS is applied."""
        before, after = mm.entry_digests(text, names), text
        self.assertEqual(before.keys(), names)
        for old, new in edits:
            self.assertEqual(after.count(old), 1, old)
            after = after.replace(old, new)
        then = mm.entry_digests(after, names)
        return {name for name in names if then.get(name) != before[name]}

    def unbound(self, text, names=NAMES):
        """The mutants of TEXT that have no entry digest, so that `file_bindings` binds the whole file."""
        bindings = mm.file_bindings('tests/x/mutations.py', text.encode(), names)
        whole = {mm.BLOCK: mm.sha256(text)}
        self.assertTrue(all(b == whole or b.keys() == {mm.ENTRY} for b in bindings.values()))
        return {name for name, b in bindings.items() if b == whole}

    def test_a_changed_entry_changes_only_its_own_digest(self):
        self.assertEqual(self.changed(("edit('a', 'b')", "edit('a', 'c')")), {'swap'})
        self.assertEqual(self.changed(("('c', LIMIT)", "('c', LIMIT + 1)")), {'drop'})

    def test_a_changed_harness_changes_every_digest(self):
        for edit in (('LIMIT = 1', 'LIMIT = 2'), ('import helper', 'import helper2 as helper'),
                     ('**ONE, **TWO', '**TWO, **ONE'), ('ONE = {\n', 'ONE = FIRST = {\n'), ('LIMIT = 1', '')):
            self.assertEqual(self.changed(edit), NAMES, edit)

    def test_comments_layout_and_docstrings_change_nothing(self):
        self.assertEqual(self.changed(('# the harness', '# edited'), ('Two tables.', 'Edited.'), ('"""Run NAME."""', '"""Edited."""'),
                                      ("('c', LIMIT)", "(\n        'c',\n        LIMIT)"), ("TWO = {'late': 3}", "TWO = {\n  'late': 3,\n}")), set())

    def test_an_added_designated_entry_changes_nothing(self):
        added = ("    'drop': ('c', LIMIT),\n", "    'new': 7,\n    'drop': ('c', LIMIT),\n")
        digests = mm.entry_digests(TABLE, NAMES | {'new'})
        self.assertEqual(digests, mm.entry_digests(TABLE, NAMES))  # the map may name it first
        then = mm.entry_digests(TABLE.replace(*added), NAMES | {'new'})
        self.assertEqual({n: then[n] for n in NAMES}, digests)
        self.assertIn('new', then)
        # Not designated, it may be a setting of the harness.
        self.assertEqual(self.changed(added), NAMES)

    def test_an_entry_moved_to_another_table_changes(self):
        self.assertEqual(self.changed(("    'drop': ('c', LIMIT),\n", ''), ("{'late': 3}", "{'late': 3, 'drop': ('c', LIMIT)}")), {'drop'})

    def test_an_entry_that_others_may_read_stays_in_the_harness(self):
        for use in ("BASE = ONE['late2'] = ONE['swap']", "SHARED = 'x swap'.split()"):
            text = TABLE.replace('LIMIT = 1', f'LIMIT = 1\n{use}')
            self.assertEqual(self.changed(("edit('a', 'b')", "edit('a', 'c')"), text=text), NAMES, use)
            self.assertEqual(self.changed(("('c', LIMIT)", "('d', LIMIT)"), text=text), {'drop'}, use)
        text = TABLE.replace("'late': 3", "'late': dict(base='swap')")
        self.assertEqual(self.changed(("edit('a', 'b')", "edit('a', 'c')"), text=text), NAMES)
        text = TABLE.replace("edit('a', 'b')", "edit(A := 'a', 'b')")
        self.assertEqual(self.changed(("A := 'a'", "A := 'c'"), text=text), NAMES)

    def test_a_name_without_exactly_one_literal_entry_is_bound_to_the_file(self):
        self.assertEqual(self.unbound(TABLE), set())
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': 3, 'swap': 4}")), {'swap'})  # two tables
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': 3, 'late': 4}")), {'late'})  # twice in one
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{f'la{x}': x for x in ['te']}")), {'late'})  # a loop
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': 3, **ONE}")), {'late'})
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': 3, LIMIT: 4}")), {'late'})
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': 3, **ONE, 'swap': 4}")), {'late', 'swap'})
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'t': {'late': 3}}")), {'late'})  # nested
        self.assertEqual(self.unbound(TABLE.replace("TWO = {'late': 3}", "if LIMIT:\n    TWO = {'late': 3}")), {'late'})
        self.assertEqual(self.unbound(TABLE.replace("{'late': 3}", "{'late': [ONE[n] for n in ONE]}")), {'late'})
        self.assertEqual(self.unbound(TABLE + 'def ('), NAMES)  # no Python this version can parse
        self.assertEqual(mm.file_bindings('tests/x/check.sh', TABLE.encode(), {'swap'}), {'swap': {mm.BLOCK: mm.sha256(TABLE)}})

    def test_the_digest_does_not_depend_on_the_python_version(self):
        # `ast.dump` does: from Python 3.13 it leaves out empty fields.
        self.assertEqual(mm.syntax(mm.ast.parse('f(1, None, "\\u00e9")').body[0]),
                         "Expr(value=Call(func=Name(id='f', ctx=Load()), args=[Constant(value=1), Constant(value=None), "
                         "Constant(value='\\xe9')]))")

    def test_a_record_with_the_field_of_the_other_binding_fails(self):
        swap, inline = 'tests/x/mutations.py#swap', 'tests/x/check.sh#inline'
        self.record(**{swap: {'killed_by': CHECK, mm.BLOCK: mm.sha256(GEN)}})
        self.assertEqual(self.problems(), [f'{mm.KILLS}: {swap}: recorded with block_sha256, but the mutant is bound to its entry '
                                           '(entry_sha256); `kills rebind`, or rerun it and `kills record`'])
        blocks = mm.mutant_blocks(self.root, FIXTURE)
        self.record(**{inline: {'killed_by': CHECK, mm.ENTRY: blocks[inline][mm.BLOCK]}})
        self.assertProblem(f'{inline}: kill recorded for a different version')
        for both in ({**blocks[swap], mm.BLOCK: mm.sha256(GEN)}, {}):
            self.record(**{swap: {'killed_by': CHECK, **both}})
            self.assertProblem(f'{swap}: needs killed_by')


class History(Scratch):
    """`kills record --at` and `kills rebind` compare the mutants of a past commit."""

    SWAP, DROP = 'tests/x/mutations.py#swap', 'tests/x/mutations.py#drop'

    def git(self, *args):
        return subprocess.run(['git', '-C', str(self.root), '-c', 'user.name=t', '-c', 'user.email=t@localhost',
                               '-c', 'commit.gpgsign=false', *args], check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, text):
        write(self.root / 'tests/x/mutations.py', text)
        self.git('add', '-A')
        self.git('commit', '-q', '--allow-empty', '-m', 'step')
        return self.git('rev-parse', 'HEAD')

    def setUp(self):
        super().setUp()
        self.git('init', '-q')
        self.first = self.commit(GEN)

    def ledger(self):
        return json.loads((self.root / mm.KILLS).read_text())['mutants']

    def run_kills(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = mm.main(['kills', args[0], '--root', str(self.root), *args[1:]])
        return code, err.getvalue()

    def old_records(self, *names, sha):
        self.record(**{name: {'killed_by': CHECK, mm.BLOCK: sha} for name in names})

    def test_record_at_keeps_the_unchanged_mutants_and_rejects_the_others(self):
        self.commit("# edited\n" + GEN.replace('2', '3'))
        self.record()
        ledger = self.ledger()
        del ledger[self.SWAP], ledger[self.DROP]
        write(self.root / mm.KILLS, json.dumps({'schema': mm.KILLS_SCHEMA, 'mutants': ledger}))
        log = self.root / 'kill.log'
        write(log, ''.join(f'{k} killed check tests/x/check.sh\n' for k in sorted(FIXTURE)) + 'a killed diff ex\n')
        code, err = self.run_kills('record', '--log', str(log), '--at', self.first)
        self.assertEqual((code, err), (1, f'error: {self.DROP}: changed since {self.first}; not recorded, rerun it\n'))
        self.assertEqual(self.problems(), [f'{mm.KILLS}: {self.DROP}: designated mutant has no recorded kill'])
        # A changed harness, shell file or mutate.sh block rejects its mutants.
        self.commit(GEN + 'LIMIT = 2\n')
        write(self.root / 'tests/x/check.sh', 'worker capture0 capture2 capture1 \n')
        write(self.root / mm.MUTATE_SH, MUTATE.replace('one', 'one, edited'))
        before = self.ledger()
        code, err = self.run_kills('record', '--log', str(log), '--at', self.first)
        self.assertEqual((code, err.count('changed since')), (1, 4))
        self.assertEqual(self.ledger(), before)

    def test_record_at_needs_a_commit_and_a_log_without_survivors(self):
        log = self.root / 'kill.log'
        write(log, 'a survived diff ex\n')
        self.assertIn('survived', self.run_kills('record', '--log', str(log), '--at', self.first)[1])
        write(log, 'a killed diff ex\n')
        code, err = self.run_kills('record', '--log', str(log), '--at', 'gone')
        self.assertEqual((code, err), (2, 'error: --at gone: no such commit\n'))
        for args in (('verify', '--log', str(log), '--at', self.first), ('rebind', '--log', str(log)), ('record',)):
            with self.assertRaises(SystemExit):
                self.run_kills(*args)

    def test_rebind_converts_records_of_the_same_mutant_and_harness(self):
        self.commit(GEN.replace('2', '3') + '# edited\n')
        self.old_records(self.SWAP, self.DROP, sha=mm.sha256(GEN))
        code, err = self.run_kills('rebind')
        self.assertEqual((code, err.count('\n')), (1, 1))
        self.assertIn(f'{self.DROP}: the recorded version differs', err)
        self.assertEqual(self.ledger()[self.SWAP], {'killed_by': CHECK, **mm.mutant_blocks(self.root, FIXTURE)[self.SWAP]})
        self.assertEqual(self.ledger()[self.DROP], {'killed_by': CHECK, mm.BLOCK: mm.sha256(GEN)})
        # The content of the working tree counts too, committed or not.
        text = GEN + '# not committed\n'
        write(self.root / 'tests/x/mutations.py', text)
        self.old_records(self.SWAP, self.DROP, sha=mm.sha256(text))
        self.assertEqual(self.run_kills('rebind'), (0, ''))
        self.assertEqual(self.problems(), [])

    def test_rebind_leaves_everything_else(self):
        self.commit(GEN + 'LIMIT = 2\n')
        for sha in (mm.sha256(GEN), 'x'):  # another harness; a content that no commit has
            self.old_records(self.SWAP, sha=sha)
            before = self.ledger()
            self.assertEqual(self.run_kills('rebind')[0], 1)
            self.assertEqual(self.ledger(), before)
        # No recorded kill, none afterwards.
        self.record(**{self.SWAP: {'unrecorded': 'no CI check runs it', mm.BLOCK: mm.sha256(GEN + 'LIMIT = 2\n')}})
        ledger = self.ledger()
        del ledger[self.DROP]
        write(self.root / mm.KILLS, json.dumps({'schema': mm.KILLS_SCHEMA, 'mutants': ledger}))
        self.assertEqual(self.run_kills('rebind'), (0, ''))
        self.assertEqual(self.ledger(), ledger)


class NoOpMutation(unittest.TestCase):
    """mutate.sh aborts, instead of reporting a result, when a mutation changed no source."""

    PAIRS = (('gen_file', 'gen_backup'), ('options_gen', 'options_backup'), ('variants_gen', 'variants_backup'),
             ('layout_gen', 'layout_backup'), ('slices_gen', 'slices_backup'), ('basic_lean', 'basic_backup'),
             ('lemmas_lean', 'lemmas_backup'), ('round_lean', 'round_backup'), ('mem_lean', 'mem_backup'),
             ('enc_lean', 'enc_backup'), ('lists_gen', 'lists_backup'),
             ('lists_environment', 'lists_environment_backup'), ('asm_zig', 'asm_backup'),
             ('vec_lean', 'vec_backup'), ('endian_lean', 'endian_backup'),
             ('thread_lean', 'thread_backup'), ('sched_lean', 'sched_backup'),
             ('allowed_lean', 'allowed_backup'))

    def run_helper(self, changed):
        text = (ROOT / mm.MUTATE_SH).read_text()
        body = text[text.index('require_mutated() {'):]
        body = body[:body.index('\n}\n') + 3]
        with tempfile.TemporaryDirectory(prefix='air2lean-noop-') as tmp:
            lines = []
            for source, backup in self.PAIRS:
                write(Path(tmp) / source, 'changed\n' if source == changed else 'same\n')
                write(Path(tmp) / backup, 'same\n')
                lines += [f'{source}={tmp}/{source}', f'{backup}={tmp}/{backup}']
            script = '\n'.join(lines) + '\n' + body + '\nrequire_mutated "mutation (z)"\necho reached\n'
            return subprocess.run(['bash', '-c', script], capture_output=True, text=True)

    def test_unchanged_sources_abort(self):
        result = self.run_helper(None)
        self.assertEqual(result.returncode, 1)
        self.assertIn('mutation (z): the mutation changed no source file', result.stderr)
        self.assertNotIn('reached', result.stdout)

    def test_a_changed_source_continues(self):
        for source, _ in self.PAIRS:
            result = self.run_helper(source)
            self.assertEqual((result.returncode, result.stdout.strip()), (0, 'reached'), source)

    def test_every_reporting_path_requires_a_mutation(self):
        text = (ROOT / mm.MUTATE_SH).read_text()
        for function in ('proof_report', 'run_and_report'):
            body = text[text.index(f'\n{function}() {{'):]
            self.assertIn('require_mutated "$1"', body[:body.index('\n}\n')], function)

    def test_pairs_match_the_backups_mutate_sh_makes(self):
        text = (ROOT / mm.MUTATE_SH).read_text()
        self.assertEqual(set(self.PAIRS), set(re.findall(r'^cp "\$(\w+)" "\$(\w+_backup)"$', text, re.M)))


class Map(Scratch):
    def test_positive_control(self):
        report = mm.analyze(self.root, self.data)
        self.assertEqual(report['problems'], [])
        self.assertEqual(report['gaps'], [{'id': 'L02', 'status': 'partial', 'lacks': ['negative tests']}])

    def test_complete_row_without_mutant_fails(self):
        self.data['requirements']['T01']['mutants'] = []
        self.data['requirements']['L02']['mutants'] += [mutant('pm', 'profile-selection', mm.PY_MUTANTS),
                                                        mutant('a', 'forwarding', mm.MUTATE_SH)]
        self.assertEqual(self.problems(), ['T01: complete row lacks designated mutants; mutants for profile-selection'])

    def test_complete_row_without_negative_test_fails(self):
        self.data['requirements']['T01']['negative_tests'] = []
        self.assertEqual(self.problems(), ['T01: complete row lacks negative tests'])

    def test_declared_category_gap_fails_only_complete_rows(self):
        self.data['requirements']['T01']['categories'].append('layout')
        self.assertEqual(self.problems(), ['T01: complete row lacks mutants for layout'])
        self.data['requirements']['T01']['categories'].pop()
        self.data['requirements']['L02']['categories'].append('forwarding')
        report = mm.analyze(self.root, self.data)
        self.assertEqual(report['problems'], [])
        self.assertEqual(report['gaps'][0]['lacks'], ['negative tests', 'mutants for forwarding'])

    def test_register_classification_comes_from_roadmap(self):
        write_register(self.root, {**REGISTER, 'L02': ('Bit operations', 'complete')})
        self.assertEqual(self.problems(), ['L02: complete row lacks negative tests'])

    def test_missing_test_file_or_anchor_fails(self):
        self.data['requirements']['T01']['negative_tests'] = [{'path': 'tests/x/test_gone.py', 'anchor': 'def test_neg'}]
        self.assertProblem('missing file tests/x/test_gone.py')
        self.data['requirements']['T01']['negative_tests'] = [{'path': 'tests/x/test_neg.py', 'anchor': 'def test_other'}]
        self.assertProblem("anchor 'def test_other' not in tests/x/test_neg.py")
        self.data['requirements']['T01']['negative_tests'] = [{'path': 'tests/x/test_neg.py'}]
        self.assertProblem('needs exactly a path and a nonempty anchor')

    def test_missing_mutant_fails(self):
        cases = [
            (mutant('c', 'forwarding', mm.MUTATE_SH), 'has no sharded mutation (c)'),
            (mutant('nope', 'forwarding', mm.PY_MUTANTS), 'has no mutant nope'),
            (mutant('absent', 'forwarding'), "no mutant named 'absent'"),
            (mutant('inline', 'forwarding', 'tests/x/check.sh', anchor='capture1 capture2 capture0'), 'anchor'),
            (mutant('x', 'forwarding', 'tests/x/missing.py'), 'missing file tests/x/missing.py'),
        ]
        for extra, needle in cases:
            data = copy.deepcopy(self.data)
            data['requirements']['L02']['mutants'].append(extra)
            self.assertProblem(needle, data)

    def test_unsharded_mutate_sh_label_fails(self):
        write(self.root / mm.SHARDS, 'a\n')
        self.assertProblem('has no sharded mutation (b)')

    def test_unmapped_mutation_fails(self):
        write(self.root / mm.MUTATE_SH, MUTATE + 'echo "== mutation (c) three"\n')
        write(self.root / mm.SHARDS, 'a\nb\nc\n')
        self.record()
        self.assertEqual(self.problems(), [f'{mm.MUTATE_SH}: mutation c is mapped to no register ID'])
        # However the key is written: the unmapped gate reads the dictionary literal.
        write(self.root / mm.PY_MUTANTS, PY_MUTANTS.replace("}\n", '    "qm":\n        (),\n}\n'))
        self.assertProblem(f'{mm.PY_MUTANTS}: mutation qm is mapped to no register ID')

    def test_category_without_any_mutant_fails(self):
        self.data['requirements']['L02']['mutants'][1]['category'] = 'other'
        self.assertEqual(self.problems(), ['category operand-order: no designated mutant in the map'])

    def test_register_id_mismatch_fails(self):
        entry = self.data['requirements'].pop('L02')
        self.assertProblem(f'L02: register ID missing from {mm.MAP}')
        self.data['requirements']['L02'] = entry
        self.data['requirements']['Z99'] = {'categories': [], 'negative_tests': [], 'mutants': []}
        self.assertProblem('Z99: not a register ID')

    def test_malformed_entries_fail(self):
        cases = [
            (lambda r: r['L02']['mutants'].append(mutant('swap', 'renaming')), "unknown category 'renaming'"),
            (lambda r: r['L02']['mutants'].append(mutant('swap', 'layout')), 'duplicate mutant swap'),
            (lambda r: r['L02']['mutants'].append(mutant('swap', 'layout', '../x/mutations.py')), 'repository-relative'),
            (lambda r: r['L02']['mutants'].append(mutant('swap', 'layout', '/etc/passwd')), 'repository-relative'),
            (lambda r: r['L02']['mutants'].append({'name': 'swap', 'path': 'tests/x/mutations.py'}), 'needs name, path, category'),
            (lambda r: r['L02']['categories'].append('renaming'), 'categories must be distinct names'),
            (lambda r: r['L02'].update(status='complete'), 'entry must be an object'),
            (lambda r: r['L02'].update(mutants=5), 'entry must be an object'),
            (lambda r: r['L02'].update(categories='layout'), 'entry must be an object'),
            (lambda r: r['L02']['mutants'].append(mutant('swap', 'layout', ['tests/x/mutations.py'])), 'needs name, path, category'),
            (lambda r: r['L02']['mutants'].append(mutant('swap', ['layout'])), 'needs name, path, category'),
        ]
        for change, needle in cases:
            data = copy.deepcopy(self.data)
            change(data['requirements'])
            self.assertProblem(needle, data)
        self.assertProblem('expected schema', {'schema': 'other', 'requirements': {}})


FLOAT_TEST = 'tests/roadmap/float-semantics/test_labels.py'
FLOAT_KILL = ('SourceTests.test_compiler_rt_label_needs_compiler_rt_translation',)
ARGS_RETURN = "            return tokens[i + 1]\n"


def float_mutant(replacement, anchor=ARGS_RETURN):
    return {'probe': ('scripts/float-semantics.py', anchor, replacement, FLOAT_TEST, 'fs', FLOAT_KILL)}


class Runner(unittest.TestCase):
    def test_premise_source_gap_mutant_is_killed_by_a_named_failure(self):
        killed = runner.run_mutant('premises-compiled-source-gap-hidden')
        self.assertEqual([k.rsplit('.', 1)[-1] for k in killed], ['test_compiled_source_gaps'])

    def test_real_mutant_is_killed_by_a_named_failure(self):
        killed = runner.run_mutant('float-args-selection-ignored')
        self.assertEqual([k.rsplit('.', 1)[-1] for k in killed], ['test_compiler_rt_label_needs_compiler_rt_translation'])

    def test_crashing_mutant_is_not_a_kill(self):
        with self.assertRaisesRegex(AssertionError, 'errors only'):
            runner.run_mutant('probe', float_mutant("            raise RuntimeError('crash')\n"))

    def test_equivalent_mutant_survives(self):
        with self.assertRaisesRegex(AssertionError, 'no failing test'):
            runner.run_mutant('probe', float_mutant("            return tokens[i+1]\n"))

    def test_missing_or_ambiguous_anchor_is_rejected(self):
        with self.assertRaisesRegex(ValueError, 'exactly once'):
            runner.run_mutant('probe', float_mutant('x', anchor='no such source text'))
        with self.assertRaisesRegex(ValueError, 'exactly once'):
            runner.run_mutant('probe', float_mutant('x', anchor='return'))

    def test_failing_control_is_rejected(self):
        mutants = float_mutant("            return 'ieee'\n")
        script, anchor, replacement, test, binding, _ = mutants['probe']
        mutants['probe'] = (script, anchor, replacement, test, binding, ('SourceTests.test_no_such_test',))
        with self.assertRaisesRegex(AssertionError, 'control does not pass'):
            runner.run_mutant('probe', mutants)

    def test_every_mutant_targets_one_anchor_and_existing_tests(self):
        for name, (script, anchor, _, test, binding, kills) in runner.MUTANTS.items():
            self.assertEqual((ROOT / script).read_text().count(anchor), 1, name)
            module = runner.load_test_module(test)
            self.assertTrue(hasattr(module, binding), name)
            for kill in kills:
                cls, method = kill.split('.')
                self.assertTrue(hasattr(getattr(module, cls), method), (name, kill))


class LeanMutant(unittest.TestCase):
    def test_error_belongs_to_the_declaration_of_its_command(self):
        lines = ['theorem a : p := by', '  tac', '', '/-- The doc of', '`b`. -/', '@[simp]',
                 'theorem b : q := by', '  tac', '', 'set_option maxHeartbeats 1 in', 'def c := 1']
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'M.lean'
            source.write_text('\n'.join(lines) + '\n', encoding='utf-8')
            for line, name in [(1, 'a'), (2, 'a'), (4, 'b'), (6, 'b'), (7, 'b'), (8, 'b'), (10, 'c'), (11, 'c')]:
                self.assertEqual(lean_mutant.error_decls(f'{source}:{line}:0: error: x', source),
                                 ({name}, []), line)
            self.assertEqual(lean_mutant.error_decls('N.lean:1:0: error: x', source)[0], set())


if __name__ == '__main__':
    unittest.main()
