#!/usr/bin/env python3
"""bounds.py's judgement of single results, and what bounds.json claims. No compiler."""
import importlib.util
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('libm_bounds', HERE / 'bounds.py')
bounds = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(bounds)

ONE = {'f16': '3c00', 'f32': '3f800000', 'f64': '3ff0000000000000', 'f80': '3fff8000000000000000',
       'f128': '3fff0000000000000000000000000000'}
SIN_ONE = {'f16': '3abb', 'f32': '3f576aa4', 'f64': '3feaed548f090cee', 'f80': '3ffed76aa47848677021',
           'f128': '3ffeaed548f090cee0418dd3d2138a1f'}


def least(op, name, x, r):
    return bounds.least_bound(op, name, bounds.ieee(name, x), bounds.ieee(name, r))


def step(name, text, by):
    return bounds.text(name, bounds.ieee(name, text) + by)


class LeastBound(unittest.TestCase):
    def test_the_two_neighbours_are_faithful_in_every_format(self):
        for name, r in SIN_ONE.items():
            with self.subTest(name):
                self.assertEqual(least('sin', name, ONE[name], r), 0)
                other = [least('sin', name, ONE[name], step(name, r, by)) for by in (-1, 1)]
                self.assertEqual(sorted(other), [0, 1])

    def test_the_bound_counts_the_units_passed(self):
        """`sin 1` is above 1/2, where a float is 2^-53 wide and a unit `sin 1 * 2^-52`, about 1.7 of them."""
        self.assertEqual([least('sin', 'f64', ONE['f64'], step('f64', SIN_ONE['f64'], by)) for by in (2, 3, 4, 8)],
                         [1, 2, 2, 5])

    def test_recorded_rows(self):
        """libSystem's `tan`; the `f64` sine as an `f128` result; one unit past 1."""
        self.assertEqual(least('tan', 'f64', '402dd9cbdf639d5c', 'bfefd1f3c7235da7'), 2)
        self.assertGreater(least('sin', 'f128', ONE['f128'], '3ffeaed548f090cee000000000000000'), 2 ** 40)
        self.assertGreater(least('sin', 'f64', '3ff921fb54442d18', '3ff0000000000001'), 0)

    def test_special_values(self):
        nan, infinity = '7ff8000000000000', '7ff0000000000000'
        for op in bounds.OPS:
            self.assertEqual(least(op, 'f64', infinity, nan), 0)
            self.assertIsNone(least(op, 'f64', infinity, '0'))
            self.assertIsNone(least(op, 'f64', ONE['f64'], nan))
        self.assertIsNone(least('sin', 'f64', '8000000000000000', '0'))
        self.assertEqual(least('cos', 'f64', '0', ONE['f64']), 0)

    def test_an_overflow_is_faithful_only_past_the_greatest_float(self):
        self.assertEqual(least('tan', 'f16', '598c', 'fc00'), 0)
        self.assertGreater(least('tan', 'f16', '3c00', '7c00'), bounds.LIMIT)


class Operands(unittest.TestCase):
    def test_the_hardest_reduction_is_sampled(self):
        """`6381956970095103 * 2^797` is the `f64` nearest to a multiple of `pi / 2`."""
        self.assertIn(bounds.encode('f64', 6381956970095103 << 797),
                      [bounds.ieee('f64', line.split()[1]) & ~bounds.FORMATS['f64'].sign
                       for line in bounds.operands() if line.startswith('f64')])


if __name__ == '__main__':
    unittest.main()
