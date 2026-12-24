#!/usr/bin/env python3
"""native.py's judgement of single results, with recorded wrong ones. No compiler."""
import importlib.util
import json
from pathlib import Path
import struct
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('libm_native', HERE / 'native.py')
native = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(native)

NAN, INF = float('nan'), float('inf')


def bits(name, value):
    encoding, integer = {'f32': ('<f', '<I'), 'f64': ('<d', '<Q')}[name]
    return struct.unpack(integer, struct.pack(encoding, value))[0]


def judge(op, name, x, r):
    """The verdict on the result R at X: encodings as integers, or floats."""
    x, r = (v if isinstance(v, int) else bits(name, v) for v in (x, r))
    return native.judge(op, native.Format(name), x, r)[0]


class Judge(unittest.TestCase):
    def test_correct_results_are_accepted(self):
        for op, x, r in [('exp', 0.0, 1.0), ('exp', -INF, 0.0), ('exp', INF, INF), ('exp', 1.0, 2.718281828459045),
                         ('exp', 1000.0, INF), ('exp', -1000.0, 0.0), ('exp2', -3.0, 0.125), ('log', 1.0, 0.0),
                         ('log', 0.0, -INF), ('log', INF, INF), ('log', -1.0, NAN), ('log2', 8.0, 3.0),
                         ('log10', 1000.0, 3.0), ('sin', -0.0, -0.0), ('cos', 0.0, 1.0), ('tan', INF, NAN),
                         ('sin', 1e300, -0.8178819121159085), ('cos', NAN, NAN)]:
            with self.subTest(op=op, x=x):
                self.assertIsNone(judge(op, 'f64', x, r))

    def test_wrong_special_values_are_rejected(self):
        for op, x, r in [('exp', -INF, -0.0), ('exp', NAN, 1.0), ('exp', 1.0, NAN), ('log', -INF, -INF),
                         ('log', 0.0, INF), ('sin', -0.0, 0.0), ('cos', INF, 1.0), ('log2', 8.0, INF)]:
            with self.subTest(op=op, x=x):
                self.assertIsNotNone(judge(op, 'f64', x, r))

    def test_log_domain_condition(self):
        """A logarithm of a negative number is a NaN, not the logarithm of its magnitude."""
        self.assertEqual(judge('log', 'f64', -1.0, 0.0), 'expected a NaN outside the domain')
        self.assertEqual(judge('log2', 'f32', -8.0, 3.0), 'expected a NaN outside the domain')

    def test_unfaithful_results_are_rejected(self):
        """The next float but one is not faithful, nor are the recorded results of Zig 0.14.1's
        compiler_rt: `@exp2` flushed to zero and `@log` of the smallest subnormals."""
        e = bits('f64', 2.718281828459045)  # below e, so the float above it is faithful too
        self.assertIsNone(judge('exp', 'f64', 1.0, e + 1))
        for r in (e - 1, e + 2):
            self.assertEqual(judge('exp', 'f64', 1.0, r), 'not faithfully rounded')
        self.assertEqual(judge('exp2', 'f32', 0xc3000000, 0), 'not faithfully rounded')
        self.assertEqual(judge('log', 'f64', 1, 0xc0875427f6acad6f), 'not faithfully rounded')
        self.assertEqual(judge('exp2', 'f64', 3.0, bits('f64', 8.0) + 1), 'not faithfully rounded')

    def test_overflow_condition(self):
        """`tan 177.5` is about -66350, past the least `f16`: `-inf` is right there and `+inf` is not
        (`LibmClient.tan_f16_overflow`, `tan_f16_overflow_sign`). An infinity inside the format is wrong."""
        self.assertIsNone(judge('tan', 'f16', 0x598c, 0xfc00))
        for op, name, x, r in [('tan', 'f16', 0x598c, 0x7c00), ('tan', 'f16', 0x3c00, 0x7c00),
                               ('tan', 'f64', 1.0, -INF), ('log', 'f64', 0.5, -INF), ('exp', 'f64', 1.0, INF)]:
            with self.subTest(op=op, x=x):
                self.assertEqual(judge(op, name, x, r), 'infinite result')

    def test_records_cover_the_admitted_profiles(self):
        """Each profile that `--assume-platform-libm` admits runs its own routines, which violate
        nothing in `f32` and `f64`; every program from 0.16.0 on runs compiler_rt's."""
        records = {(r['zig'], r['target'], r['libc']): r for r in json.loads(native.RECORDS.read_text())}
        for key in [('0.14.1', 'x86_64-linux', 'musl'), ('0.14.1', 'aarch64-linux', 'musl'),
                    ('0.14.1', 'aarch64-macos', 'system'), ('0.15.2', 'aarch64-macos', 'system')]:
            self.assertIs(records[key]['compiler_rt'], False, key)
            self.assertFalse([v for v in records[key]['violates'] if not v.startswith('f128')], key)
        for (version, target, libc), entry in records.items():
            if version in ('0.16.0', '0.17.1') or libc == 'gnu':
                self.assertIs(entry['compiler_rt'], True, (version, target, libc))


if __name__ == '__main__':
    unittest.main()
