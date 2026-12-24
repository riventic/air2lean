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
        for op in bounds.FAMILIES['trig']:
            self.assertEqual(least(op, 'f64', infinity, nan), 0)
            self.assertIsNone(least(op, 'f64', infinity, '0'))
            self.assertIsNone(least(op, 'f64', ONE['f64'], nan))
        self.assertIsNone(least('sin', 'f64', '8000000000000000', '0'))
        self.assertEqual(least('cos', 'f64', '0', ONE['f64']), 0)

    def test_an_overflow_is_faithful_only_past_the_greatest_float(self):
        self.assertEqual(least('tan', 'f16', '598c', 'fc00'), 0)
        self.assertGreater(least('tan', 'f16', '3c00', '7c00'), bounds.LIMIT)

    def test_exponentials_and_logarithms(self):
        """The two neighbours of an irrational value are faithful, the next floats are not."""
        for op, x, r in (('exp', ONE['f64'], '4005bf0a8b145769'), ('exp2', '3fe0000000000000', '3ff6a09e667f3bcd'),
                         ('log', '4000000000000000', '3fe62e42fefa39ef'), ('log2', '4008000000000000', '3ff95c01a39fbd68'),
                         ('log10', '4000000000000000', '3fd34413509f79ff')):
            with self.subTest(op):
                found = [least(op, 'f64', x, step('f64', r, by)) for by in (-2, -1, 0, 1, 2)]
                self.assertEqual(found[2], 0)
                self.assertEqual(sorted((found[1], found[3])), [0, 1])
                self.assertGreater(min(found[0], found[4]), 0)

    def test_a_rational_value_has_one_faithful_result(self):
        for op, x, r in (('exp', '0', ONE['f64']), ('exp2', 'c008000000000000', '3fc0000000000000'),
                         ('exp2', 'c090c80000000000', '1'), ('log2', '1', 'c090c80000000000'),
                         ('log10', '408f400000000000', '4008000000000000'), ('log', ONE['f64'], '0')):
            with self.subTest(op, x=x):
                self.assertEqual(least(op, 'f64', x, r), 0)
                self.assertGreater(least(op, 'f64', x, step('f64', r, 1)), 0)

    def test_an_exponential_next_to_one(self):
        """`e^x` is above 1 for the least `x > 0`, by less than any arithmetic resolves."""
        after, before = step('f128', ONE['f128'], 1), step('f128', ONE['f128'], -1)
        for op in ('exp', 'exp2'):
            self.assertEqual([least(op, 'f128', '1', r) for r in (before, ONE['f128'], after)], [1, 0, 0])
            self.assertEqual([least(op, 'f128', f'{1 << 127 | 1:x}', r) for r in (before, ONE['f128'], after)], [0, 0, 1])

    def test_a_value_nearer_to_a_float_than_the_arithmetic_resolves(self):
        x = '00010000000000000000000000000001'  # 2^-16382, where `sin x < x < tan x` and `cos x < 1`
        self.assertEqual([least('sin', 'f128', x, step('f128', x, by)) for by in (-1, 0, 1)], [0, 0, 1])
        self.assertEqual([least('tan', 'f128', x, step('f128', x, by)) for by in (-1, 0, 1)], [1, 0, 0])
        self.assertEqual([least('cos', 'f128', x, step('f128', ONE['f128'], by)) for by in (-1, 0, 1)], [0, 0, 1])
        # musl's `f80` `@exp`: `e^-16445` is far below the least float, so `2 * 2^-16445` passes one float
        self.assertEqual([least('exp', 'f80', 'c00d8079ffffffffffff', r) for r in ('0', '1', '2', '3')], [0, 0, 1, 2])

    def test_special_values_of_exponentials_and_logarithms(self):
        nan, infinity, minus = '7ff8000000000000', '7ff0000000000000', 'fff0000000000000'
        zero, negative = '8000000000000000', 'bff0000000000000'
        for op in bounds.FAMILIES['exp']:
            self.assertEqual([least(op, 'f64', x, r) for x, r in ((nan, nan), (infinity, infinity), (minus, '0'))], [0, 0, 0])
            self.assertEqual([least(op, 'f64', x, r) for x, r in ((minus, zero), (infinity, nan), ('0', nan))], [None] * 3)
        for op in bounds.FAMILIES['log']:
            self.assertEqual([least(op, 'f64', x, r) for x, r in
                              ((nan, nan), (infinity, infinity), (minus, nan), ('0', minus), (zero, minus), (negative, nan))], [0] * 6)
            self.assertEqual([least(op, 'f64', x, r) for x, r in
                              ((infinity, nan), ('0', infinity), (negative, '0'), (ONE['f64'], nan))], [None] * 4)

    def test_an_exponential_overflows_only_past_the_greatest_float(self):
        thousand, greatest = '408f400000000000', '7fefffffffffffff'
        for op in ('exp', 'exp2'):
            self.assertEqual([least(op, 'f64', thousand if op == 'exp' else '4090000000000000', r)
                              for r in ('7ff0000000000000', greatest)], [0, 0])
            self.assertGreater(least(op, 'f64', ONE['f64'], '7ff0000000000000'), bounds.LIMIT)

    def test_a_recorded_logarithm_of_a_subnormal(self):
        """compiler_rt's `f64` `@log2` keeps the low word of the operand before its scaling."""
        self.assertEqual(least('log2', 'f64', '4ff5281570', 'c0902eb720c64925'), 0)
        self.assertGreater(least('log2', 'f64', '4ff5281570', 'c0902eb720810ee9'), 2 ** 20)


class Records(unittest.TestCase):
    RECORDS = bounds.load()

    def bounds_of(self, entry, name, *families):
        """The recorded bounds of a format, by operation. A missing result is an error, never a bound."""
        return {op: self.RECORDS['results'][f'{name} {op}'][entry['results'][f'{name} {op}']]['bound']
                for family in families for op in bounds.FAMILIES[family]}

    def assert_bounds(self, entry, name, expected):
        """The bounds of the exponentials and logarithms: 0 but for the `expected` ones."""
        with self.subTest(name, **{k: entry[k] for k in bounds.KEYS}):
            self.assertEqual(self.bounds_of(entry, name, 'exp', 'log'),
                             dict.fromkeys(bounds.FAMILIES['exp'] + bounds.FAMILIES['log'], 0) | expected)

    def test_f16_f32_and_f64_exponentials_and_logarithms(self):
        """Only compiler_rt's routines break the contract, never those that premise MTH-08 is about."""
        for entry in self.RECORDS['builds']:
            old = entry['zig'] in ('0.14.1', '0.15.2')
            platform = entry['libc'] in ('system', 'musl') and old
            self.assert_bounds(entry, 'f16', {})
            self.assert_bounds(entry, 'f32', {'exp2': None} if entry['zig'] == '0.14.1' and not platform else {})
            self.assert_bounds(entry, 'f64', {} if platform else {'log2': None, 'log10': None} | ({'log': None} if old else {}))

    def test_f80_and_f128_exponentials_and_logarithms(self):
        """compiler_rt's compute in `f64` before 0.17.1. musl has its own `f80` on x86_64, and an `f128` on aarch64
        that breaks the contract at every version."""
        none = dict.fromkeys(bounds.FAMILIES['exp'] + bounds.FAMILIES['log'])
        for entry in self.RECORDS['builds']:
            musl = entry['libc'] == 'musl' and entry['target']
            rt = {} if entry['zig'] == '0.17.1' else none
            self.assert_bounds(entry, 'f80', {'exp': 1, 'log10': 1} if musl == 'x86_64-linux' else rt)
            self.assert_bounds(entry, 'f128', none if musl == 'aarch64-linux' else rt)

    def test_f16_f32_and_f64_are_faithful_but_for_the_tangent_of_libsystem(self):
        for entry in self.RECORDS['builds']:
            system = entry['libc'] == 'system' and entry['zig'] in ('0.14.1', '0.15.2')
            for name in ('f16', 'f32', 'f64'):
                with self.subTest(name, **{k: entry[k] for k in bounds.KEYS}):
                    self.assertEqual(self.bounds_of(entry, name, 'trig'),
                                     dict.fromkeys(bounds.FAMILIES['trig'], 0) | {'tan': 2 if system and name == 'f64' else 0})

    def test_only_the_long_double_of_musl_has_a_bound_past_f64(self):
        """musl's `sinl` and `cosl` serve the `f80` of x86_64 and the `f128` of aarch64 before 0.16.0."""
        musl = {(zig, target, 'musl', name): k for zig in ('0.14.1', '0.15.2')
                for target, name, k in (('x86_64-linux', 'f80', 0), ('aarch64-linux', 'f128', 1))}
        for entry in self.RECORDS['builds']:
            for name in ('f80', 'f128'):
                k = musl.get((entry['zig'], entry['target'], entry['libc'], name))
                with self.subTest(name, **{key: entry[key] for key in bounds.KEYS}):
                    self.assertEqual(self.bounds_of(entry, name, 'trig'),
                                     dict.fromkeys(bounds.FAMILIES['trig'], k) | {'tan': None})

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

    def test_every_f16_is_an_operand(self):
        for family in ('exp', 'log'):
            self.assertEqual([int(x, 16) for x in bounds.rows(family, 'f16')], list(range(1 << 16)))


class Incomplete(unittest.TestCase):
    """A program that skips an operand, an operation or a family without a recorded result has no record."""
    KEY = dict(zip(bounds.KEYS, ('0.17.1', 'aarch64-macos', 'system', 'Debug')))
    ROWS = [f'row {name} {op} {x} 0' for family in ('exp', 'log') for name in bounds.FORMATS
            for op in bounds.FAMILIES[family] for x in bounds.rows(family, name)]

    def refused(self, lines, records, message):
        with self.assertRaisesRegex(SystemExit, message):
            bounds.record(lines, self.KEY, records)

    def test_an_operand_or_an_operation(self):
        self.refused([line for line in self.ROWS if line != 'row f16 log2 3c00 0'], bounds.load(), 'not the operands of f16 log2')
        self.refused([line for line in self.ROWS if not line.startswith('row f80 log10')], bounds.load(), 'miss .* of log')

    def test_a_family_without_a_record(self):
        self.refused(self.ROWS, {'results': {}, 'builds': []}, 'miss .* of trig')


if __name__ == '__main__':
    unittest.main()
