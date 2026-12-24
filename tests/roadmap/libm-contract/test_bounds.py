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


class Records(unittest.TestCase):
    RECORDS = bounds.load()

    def bounds_of(self, entry, name):
        """The recorded bounds of a format, by operation. A missing result is an error, never a bound."""
        return {op: self.RECORDS['results'][f'{name} {op}'][entry['results'][f'{name} {op}']]['bound']
                for op in bounds.OPS}

    def test_f16_f32_and_f64_are_faithful_but_for_the_tangent_of_libsystem(self):
        for entry in self.RECORDS['builds']:
            system = entry['libc'] == 'system' and entry['zig'] in ('0.14.1', '0.15.2')
            for name in ('f16', 'f32', 'f64'):
                with self.subTest(name, **{k: entry[k] for k in bounds.KEYS}):
                    self.assertEqual(self.bounds_of(entry, name),
                                     dict.fromkeys(bounds.OPS, 0) | {'tan': 2 if system and name == 'f64' else 0})

    def test_only_the_long_double_of_musl_has_a_bound_past_f64(self):
        """musl's `sinl` and `cosl` serve the `f80` of x86_64 and the `f128` of aarch64 before 0.16.0."""
        musl = {(zig, target, 'musl', name): k for zig in ('0.14.1', '0.15.2')
                for target, name, k in (('x86_64-linux', 'f80', 0), ('aarch64-linux', 'f128', 1))}
        for entry in self.RECORDS['builds']:
            for name in ('f80', 'f128'):
                k = musl.get((entry['zig'], entry['target'], entry['libc'], name))
                with self.subTest(name, **{key: entry[key] for key in bounds.KEYS}):
                    self.assertEqual(self.bounds_of(entry, name), dict.fromkeys(bounds.OPS, k) | {'tan': None})

    def test_every_version_and_architecture_has_records(self):
        self.assertEqual({(r['zig'], r['target']) for r in self.RECORDS['builds']},
                         {(zig, target) for zig in ('0.14.1', '0.15.2', '0.16.0', '0.17.1')
                          for target in ('aarch64-linux', 'aarch64-macos', 'x86_64-linux')})

    def test_the_documentation_has_the_recorded_table(self):
        self.assertIn(bounds.table(self.RECORDS), (HERE.parents[2] / 'docs/floats.md').read_text())


class Operands(unittest.TestCase):
    def test_the_hardest_reduction_is_sampled(self):
        """`6381956970095103 * 2^797` is the `f64` nearest to a multiple of `pi / 2`."""
        self.assertIn(bounds.encode('f64', 6381956970095103 << 797),
                      [bounds.ieee('f64', line.split()[1]) & ~bounds.FORMATS['f64'].sign
                       for line in bounds.operands() if line.startswith('f64')])


if __name__ == '__main__':
    unittest.main()
