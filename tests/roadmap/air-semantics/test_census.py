"""census.py without a translator: the options of every committed export, and the comparison.

    python3 -B tests/roadmap/air-semantics/test_census.py

Every tracked AIR file has a translation; an export without options, a row without an export and a
second compiler version of a fixture with files of its own fail or resolve as documented. On
fabricated records, a function that leaves the covered set, loses its certificate, trusts one more
rewrite or is rejected fails `check` by name, and `update` does not raise the bound unasked. The
translator's side (`--semantics-census-json`) is in test_cli.py.
"""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('census', HERE / 'census.py')
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)

AIR = census.exports()
FILES = ('tests/roadmap/demo/air/0.17.1/demo.f.json', 'tests/roadmap/demo/air/0.17.1/demo.g.json')
DEMO = census.Translation(FILES, (), None)
COVERED = {'outside': [], 'certificate': None, 'trusted_canon': [], 'generated': 'built'}
RECORDS = {'demo.f.json': COVERED,
           'demo.g.json': {**COVERED, 'outside': ['shl: a vector shift'], 'certificate': 'a loop in `demo.g`'}}


class Options(unittest.TestCase):
    def test_no_export_is_elsewhere(self):
        self.assertEqual(census.exports(['.']), AIR)

    def test_every_export_has_a_translation(self):
        found = census.translations(AIR)
        self.assertEqual({f for t in found for f in t.files}, {f for files in AIR.values() for f in files})
        self.assertEqual(len({(t.files, t.args) for t in found}), len(found))

    def test_an_export_without_options_fails(self):
        with self.assertRaisesRegex(census.Error, r'^1 AIR files are in no translation.*OPTIONS.*new-fixture/air'):
            census.translations({**AIR, 'tests/roadmap/new-fixture/air/0.17.1': [
                'tests/roadmap/new-fixture/air/0.17.1/new.f.json']})

    def test_an_export_outside_the_fixtures_fails(self):
        with self.assertRaisesRegex(census.Error, 'in no translation.*tests/elsewhere'):
            census.translations({**AIR, 'tests/elsewhere': ['tests/elsewhere/f.json']})

    def test_a_removed_row_fails(self):
        rows = [row for row in census.OPTIONS if row[0] != 'mul-add-lowering/*']
        self.assertEqual(len(rows), len(census.OPTIONS) - 1)
        with self.assertRaisesRegex(census.Error, 'in no translation.*mul-add-lowering'):
            census.translations(AIR, rows)

    def test_a_row_without_an_export_fails(self):
        for options, extra in (([*census.OPTIONS, ('gone/*', [()])], None), (None, [*census.EXTRA, ('gone/*', [()])])):
            with self.assertRaisesRegex(census.Error, r"rows without an export.*'gone/\*'"):
                census.translations(AIR, options, extra)

    def test_each_option_set_is_a_translation(self):
        found = {(t.group, t.args) for t in census.translations(AIR)}
        for group, args in (('mul-add-lowering', ('--float-semantics', 'ieee')),
                            ('mul-add-lowering', ('--float-semantics', 'compiler-rt')),
                            ('map-adt', ()), ('futures', census.FALLIBLE), ('examples/slices', ())):
            self.assertIn((group, args), found)

    def test_a_mixed_overlay_is_split_by_profile(self):
        """An overlay of several exports has no profile of its own: it is one translation only where a
        call goes from one export to another (`atomic.Value(u32).init`)."""
        mixed = {t.label for t in census.translations(AIR)
                 if t.group.startswith('examples/') and len(census.by_profile(t.files)) > 1}
        self.assertEqual(mixed, {f'tests/golden/{version}/{name}/air+tests/golden/{name}/air' for version, name in (
            ('0.15.2', 'atomics'), ('0.17.1', 'atomics'), ('0.15.2', 'threads'), ('0.17.1', 'threads'))})

    def test_a_version_takes_its_own_files(self):
        registry = 'tests/roadmap/callbacks/registry-0.17.1.json'
        args = ('--model-registry', registry)
        self.assertEqual(census.sibling_args(args, 'tests/roadmap/callbacks/air/0.16.0'),
                         ('--model-registry', registry.replace('0.17.1', '0.16.0')))
        self.assertIsNone(census.sibling_args(args, 'tests/roadmap/callbacks/air/0.1.0'))


class Reasons(unittest.TestCase):
    def test_a_class_has_no_names(self):
        for one, other in (('calls `demo.f`, which is outside the fragment',
                            'calls `g`, which is outside the fragment'),
                           ('inst 3: an indirect call', 'inst 12: an indirect call'),
                           ('can call `f` through a pointer, which is outside the fragment',
                            'can call `demo.g` through a pointer, which is outside the fragment'),
                           ('a parameter of the struct `A`, whose field `x` has a type outside the fragment',
                            'a parameter of the struct `B`, whose field `y` has a type outside the fragment')):
            self.assertEqual(census.reason_class(one), census.reason_class(other))
        kept = '`@returnAddress`: the return-address oracle `Zig.returnAddress` (not staged)'
        self.assertEqual(census.reason_class(kept), kept)

    def test_a_function_counts_once_per_reason(self):
        record = {**COVERED, 'outside': ['add: a vector operand', 'sub: a vector operand', 'shl: a shift']}
        found = [row[:3] for row in census.rows(DEMO, {'demo.f.json': record}, {})]
        self.assertEqual(found, [('semantics', 'a vector operand', 'demo.f.json'),
                                 ('semantics', 'a shift', 'demo.f.json')])


class Check(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.pin = Path(tmp.name) / 'census.json'
        self.assertEqual(self.main(RECORDS, 'update', '--accept-rise')[0], 0)
        self.first = self.pin.read_bytes()

    def main(self, records, *args):
        out = io.StringIO()
        with mock.patch.object(census, 'PIN', self.pin), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out), mock.patch.object(census, 'exports', dict), \
                mock.patch.object(census, 'translations', lambda air: [DEMO]), \
                mock.patch.object(census.Census, 'functions', lambda self, translation: records):
            status = census.main([*args, '--translator', sys.executable])
        return status, out.getvalue()

    def changed(self, **fields):
        records = copy.deepcopy(RECORDS)
        records['demo.f.json'].update(fields)
        return records

    def test_the_same_tree_passes(self):
        status, out = self.main(RECORDS, 'check')
        self.assertEqual(status, 0, out)
        self.assertIn('1 covered by Sem and 1 not; 1 with a certificate', out)

    def test_each_rise_fails_by_name(self):
        for table, records in {
                'semantics': self.changed(outside=['mul: a new hole']),
                'certificates': self.changed(certificate='no rule'),
                'trusted-canon': self.changed(trusted_canon=['itemReads']),
                'rejected': {**RECORDS, 'demo.f.json': {'rejected': 'NEW_CODE'}}}.items():
            with self.subTest(table):
                for command in ('check', 'update'):
                    status, out = self.main(records, command)
                    self.assertEqual(status, 1, out)
                    self.assertRegex(out, rf'census: {table}, demo: 1 functions, 0 allowed')
                    self.assertRegex(out, r'tests/roadmap/demo/air/0\.17\.1: demo\.f: ')
                    self.assertEqual(self.pin.read_bytes(), self.first)

    def test_a_rise_beside_a_fall_fails(self):
        records = {'demo.f.json': RECORDS['demo.g.json'], 'demo.g.json': {**COVERED, 'outside': ['shl: another']}}
        status, out = self.main(records, 'check')
        self.assertEqual(status, 1, out)
        self.assertIn('another', out)

    def test_another_first_reason_is_no_rise(self):
        """A better rule moves a function to its next reason; every reason in `Sem` counts by itself."""
        records = copy.deepcopy(RECORDS)
        records['demo.g.json']['certificate'] = 'a later reason'
        status, out = self.main(records, 'check')
        self.assertEqual(status, 0, out)
        self.assertIn('2 counts differ', out)
        self.assertEqual(self.main(records, 'update')[0], 0)
        records['demo.g.json']['outside'] = ['mul: a later reason']
        self.assertEqual(self.main(records, 'check')[0], 1)

    def test_a_rise_is_written_on_request_only(self):
        records = self.changed(outside=['mul: a new hole'])
        self.assertEqual(self.main(records, 'update', '--accept-rise')[0], 0)
        self.assertEqual(self.main(records, 'check')[0], 0)
        self.assertNotEqual(self.pin.read_bytes(), self.first)

    def test_a_trusted_canonicalizer_step_never_passes(self):
        records = self.changed(trusted_canon=['itemReads'])
        status, out = self.main(records, 'update', '--accept-rise')
        self.assertEqual(status, 1, out)
        self.assertIn('demo.f: itemReads', out)
        self.assertEqual(self.pin.read_bytes(), self.first)

    def test_a_fall_passes_and_update_lowers(self):
        fallen = {name: COVERED for name in RECORDS}
        status, out = self.main(fallen, 'check')
        self.assertEqual(status, 0, out)
        self.assertIn('2 counts differ', out)
        self.assertEqual(self.main(fallen, 'update')[0], 0)
        self.assertEqual(self.main(RECORDS, 'check')[0], 1)

    def test_a_damaged_file_fails(self):
        document = json.loads(self.first)
        for bad in ({**document, 'schema': 'other'}, {k: v for k, v in document.items() if k != 'rejected'}):
            self.pin.write_text(json.dumps(bad))
            status, out = self.main(RECORDS, 'check')
            self.assertEqual(status, 1)
            self.assertIn('want the schema', out)

    def test_a_missing_file_allows_nothing(self):
        self.pin.unlink()
        self.assertEqual(self.main(RECORDS, 'check')[0], 1)


class Committed(unittest.TestCase):
    def test_the_file_has_known_groups_and_its_own_format(self):
        pinned = census.read_pin(census.PIN)
        groups = {census.group_of(f) for files in AIR.values() for f in files}
        for table, reasons in pinned.items():
            for reason, counts in reasons.items():
                self.assertLessEqual(set(counts), groups, (table, reason))
                self.assertTrue(all(n > 0 for n in counts.values()), (table, reason))

    def test_no_canonicalizer_step_is_trusted(self):
        self.assertEqual(census.read_pin(census.PIN)['trusted-canon'], {})


if __name__ == '__main__':
    unittest.main()
