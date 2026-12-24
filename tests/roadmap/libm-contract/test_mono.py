#!/usr/bin/env python3
"""mono.py's judgement of single rows, its pairs and what mono.json claims. No compiler."""
import importlib.util
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('libm_mono', HERE / 'mono.py')
mono = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(mono)

ONE, TWO, NAN = '3ff0000000000000', '4000000000000000', '7ff8000000000000'
ZERO, MINUS_ONE, THREE = '0', 'bff0000000000000', '4008000000000000'


def refutes(op, name, *row):
    return mono.refutes(op, name, row)


class Judge(unittest.TestCase):
    def test_wrong_order_where_the_function_rises(self):
        for op in ('sin', 'tan', 'exp', 'exp2', 'log', 'log2', 'log10'):
            with self.subTest(op):
                self.assertTrue(refutes(op, 'f64', ZERO, ONE, TWO, ONE))
                self.assertFalse(refutes(op, 'f64', ZERO, ONE, ONE, TWO))
                self.assertFalse(refutes(op, 'f64', ZERO, ONE, ONE, ONE))

    def test_wrong_order_where_the_function_falls(self):
        """`cos` on `[0, 1]` and `sin` on `[2, 3]`; `cos` rises on `[-1, 0]`."""
        self.assertTrue(refutes('cos', 'f64', ZERO, ONE, ONE, TWO))
        self.assertFalse(refutes('cos', 'f64', ZERO, ONE, TWO, ONE))
        self.assertTrue(refutes('sin+', 'f64', TWO, THREE, ONE, TWO))
        self.assertTrue(refutes('cos', 'f64', MINUS_ONE, ZERO, TWO, ONE))

    def test_an_interval_across_a_turning_point_or_a_pole_refutes_nothing(self):
        """`[1, 2]` contains `pi / 2`."""
        for op in ('sin', 'tan'):
            with self.subTest(op):
                self.assertFalse(refutes(op, 'f64', ONE, TWO, TWO, ONE))
                self.assertFalse(refutes(op, 'f64', ONE, TWO, ONE, TWO))

    def test_operands_in_the_wrong_order_or_outside_the_domain_refute_nothing(self):
        self.assertFalse(refutes('exp', 'f64', ONE, ZERO, TWO, ONE))
        self.assertFalse(refutes('log', 'f64', MINUS_ONE, ONE, NAN, ONE))

    def test_a_nan_has_no_order(self):
        self.assertTrue(refutes('exp', 'f64', ZERO, ONE, ONE, NAN))
        self.assertTrue(refutes('cos', 'f64', ZERO, ONE, NAN, ONE))

    def test_zeros_are_equal(self):
        self.assertFalse(refutes('sin', 'f64', ZERO, ONE, ZERO, '8000000000000000'))


class Records(unittest.TestCase):
    RECORDS = mono.bounds.load(mono.RECORDS)

    def violations(self, entry, name):
        """The operations of a format with a violation. A missing result is an error, never a pass."""
        return {op for op in mono.OPS
                if self.RECORDS['results'][f'{name} {op}'][entry['results'][f'{name} {op}']]['violations']}

    def test_f16_f32_and_f64_have_no_violation(self):
        for entry in self.RECORDS['builds']:
            for name in ('f16', 'f32', 'f64'):
                with self.subTest(name, **{k: entry[k] for k in mono.bounds.KEYS}):
                    self.assertEqual(self.violations(entry, name), set())

    def test_every_recorded_violation_is_one(self):
        for at, verdicts in self.RECORDS['results'].items():
            name, op = at.split()
            for digest, verdict in verdicts.items():
                with self.subTest(at, digest=digest):
                    self.assertEqual('row' in verdict, verdict['violations'] > 0)
                    if verdict['violations']:
                        x, y, _, fx, fy = verdict['row'].split()
                        self.assertTrue(refutes(op, name, x, y, fx, fy))

    def test_the_builds_are_those_of_the_error_bounds(self):
        def builds(records):
            return {tuple(entry[k] for k in mono.bounds.KEYS) for entry in records['builds']}
        self.assertEqual(builds(self.RECORDS), builds(mono.bounds.load()))

    def test_the_documentation_has_the_recorded_table(self):
        self.assertIn(mono.table(self.RECORDS), (HERE.parents[2] / 'docs/floats.md').read_text())


class Pairs(unittest.TestCase):
    def test_f16_and_f32_have_every_pair_of_neighbours(self):
        """All finite floats in order have `2 * (infinity - 1)` pairs, and the two zeros one more in each order."""
        for name in ('f16', 'f32'):
            with self.subTest(name):
                last = mono.FORMATS[name].infinity - 1
                self.assertEqual(mono.pairs(name, 'exp'), 2 * last + 2)
                self.assertEqual(mono.pairs(name, 'log'), last + 2)

    def test_a_window_is_on_one_side_of_the_turning_points(self):
        for line in mono.windows():
            name, family, start, count, turns, _ = line.split()
            if family == 'trig':
                low, high = (mono.magnitude(name, int(start, 16) + k) for k in (0, int(count)))
                self.assertEqual({v // mono.RIGHT % 4 for v in (low, high)}, {int(turns)})


if __name__ == '__main__':
    unittest.main()
