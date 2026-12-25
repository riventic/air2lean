"""The assurance report's file format (scripts/assurance_report.py): exact, and refused when it is not."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import assumptions  # noqa: E402
import assurance_report as ar  # noqa: E402

REPORT = {'schema_version': 1, 'status': 'pass', 'violations': [],
          'theorems': [{'name': 'A.a', 'dependencies': ['A.b', 'Nat'], 'allowed': True},
                       {'name': 'A.b', 'dependencies': ['Nat'], 'allowed': True}],
          'nodes': [{'name': 'A.a', 'dependencies': ['A.b', 'Nat'], 'backing': None}]}


def same(left, right):
    """Equal including the types (1, 1.0 and True are `==`) and the key order."""
    return json.dumps(left) == json.dumps(right)


class RoundTrip(unittest.TestCase):
    def test_every_value_kind_survives(self):
        values = [REPORT, {}, {'a': {}}, {'a': [[], [[]], {}]}, {'a': [1, 1.0, True, '1', 'true', None, 'null', 0, False, -0.0, 0.0]},
                  {'': '', 'ü«»': '\u2028"\\', 'n': [10**30, -1, 1e-300]}, {'b': 1, 'a': 1, 'c': {'a': 1, 'b': 1}}]
        for name in ('claims/fixture-report.json', 'coverage-report/statement-binding.json',
                     'architecture-audit/claims/exposure-report.json'):
            values.append(json.loads((ROOT / 'tests/roadmap' / name).read_text()))
        for value in values:
            document = json.loads(json.dumps(ar.encode(value)))
            self.assertTrue(same(ar.decode(document), value), str(value)[:80])

    def test_a_repeated_value_is_written_once(self):
        document = ar.encode(REPORT)
        self.assertEqual(document['atoms'].count('A.b'), 1)
        report = ar.decode(document)
        theorem, node = report['theorems'][0], report['nodes'][0]
        self.assertIs(theorem['dependencies'], node['dependencies'])

    def test_the_writer_and_the_reader_agree(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'new/report.json'
            assumptions.write_audit(path, REPORT)
            self.assertTrue(same(ar.load(path), REPORT))
            self.assertTrue(same(ar.plain(json.loads(path.read_text())), REPORT))
        receipt = {'schema': 3, 'status': 'audited'}
        self.assertIs(ar.plain(receipt), receipt)

    def test_a_value_json_cannot_hold_is_not_written(self):
        for value in ({'a': float('nan')}, {1: 'a'}, {'a': {1: 'a'}}):
            with self.subTest(value), self.assertRaises(ValueError):
                ar.encode(value)


class Refused(unittest.TestCase):
    def refuse(self, message, change):
        document = ar.encode(REPORT)
        self.assertTrue(same(ar.decode(copy.deepcopy(document)), REPORT))
        document = change(document) or document
        with self.assertRaisesRegex(ValueError, '^assurance report file: .*' + message):
            ar.decode(document)

    @staticmethod
    def index(document, name):
        return document['atoms'].index(name)

    def test_plain_report_and_other_values(self):
        for value in (REPORT, [], None, 'x', {'format': 'other'}):
            with self.subTest(str(value)[:20]), self.assertRaisesRegex(ValueError, 'not in the .* format'):
                ar.decode(value)

    def test_schema_version(self):
        for version in (1, 3, '2', 2.0, True, None):
            with self.subTest(version):
                self.refuse('unsupported schema version', lambda document: document.update(schema_version=version))
        self.refuse('unsupported schema version', lambda document: {k: v for k, v in document.items() if k != 'schema_version'})

    def test_missing_or_unknown_field(self):
        for field in ('atoms', 'shapes', 'rows'):
            with self.subTest(field):
                self.refuse('missing or unknown fields', lambda document: document.pop(field) and None)
                self.refuse('not an array', lambda document: document.update({field: {}}))
        self.refuse('missing or unknown fields', lambda document: document.update(extra=1))

    def test_unknown_index(self):
        def last(value):
            return lambda document: document['rows'][-1].__setitem__(1, value(document))
        count = lambda document: len(document['atoms']) + len(document['rows'])
        self.refuse('unknown index', last(count))
        self.refuse('unknown index', last(lambda document: count(document) - 1))  # the row itself
        self.refuse('unknown index', last(lambda document: -1))  # Python would read the last entry
        self.refuse('unknown shape index', lambda document: document['rows'][-1].__setitem__(0, len(document['shapes']) + 1))
        self.refuse('unknown shape index', lambda document: document['rows'][-1].__setitem__(0, -1))
        for value in (True, 1.0, '1', None, [0]):
            with self.subTest(value):
                self.refuse('not a nonempty list of indices', last(lambda document: value))

    def test_duplicate_entry(self):
        self.refuse('duplicate atom', lambda document: document['atoms'].append('Nat'))
        self.refuse('duplicate atom', lambda document: document['atoms'].append(None))
        self.refuse('duplicate shape', lambda document: document['shapes'].append(document['shapes'][0]))
        self.refuse('duplicate row', lambda document: document['rows'].append(document['rows'][0]))

    def test_malformed_entry(self):
        self.refuse('atom is an array', lambda document: document['atoms'].append([]))
        self.refuse('not a list of distinct keys', lambda document: document['shapes'].append(['a', 'a']))
        self.refuse('not a list of distinct keys', lambda document: document['shapes'].append([1]))
        self.refuse('not a nonempty list', lambda document: document['rows'].append([]))
        self.refuse('not a nonempty list', lambda document: document['rows'].append({}))

    def test_object_with_a_missing_or_extra_value(self):
        self.refuse("does not match its shape's fields", lambda document: document['rows'][-1].pop() and None)
        self.refuse("does not match its shape's fields", lambda document: document['rows'][-1].append(0))

    def test_no_report_row(self):
        self.refuse('last row is not an object', lambda document: document.update(rows=[]))
        self.refuse('last row is not an object', lambda document: document['rows'].append([0, 0]))

    def test_a_small_file_cannot_hold_a_huge_or_deep_report(self):
        def doubling(document):
            document.update(atoms=[''], shapes=[], rows=[[0, 0, 0]])
            document['rows'] += [[0, i, i] for i in range(1, 40)]
        def nested(document):
            document.update(atoms=[''], shapes=[], rows=[[0, i] for i in range(ar.MAX_DEPTH + 1)])
        self.refuse('value or nesting bound', doubling)
        self.refuse('value or nesting bound', nested)

    def test_capacity(self):
        """The writer refuses what its readers would."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'report.json'
            assumptions.write_audit(path, REPORT)
            before = path.read_bytes()
            for limit, value in (('THEOREM_CAPACITY', 1), ('MAX_BYTES', len(before) - 1)):
                with self.subTest(limit), mock.patch.object(ar, limit, value):
                    with self.assertRaisesRegex(ValueError, 'more than 1 theorems|over .* bytes'):
                        assumptions.write_audit(path, REPORT)
                    self.assertEqual(path.read_bytes(), before)
            with mock.patch.object(ar, 'MAX_BYTES', len(before)):
                ar.load(path)
            with mock.patch.object(ar, 'MAX_BYTES', len(before) - 1), self.assertRaisesRegex(ValueError, 'over .* bytes'):
                ar.load(path)


if __name__ == '__main__':
    unittest.main()
