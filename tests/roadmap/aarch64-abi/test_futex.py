#!/usr/bin/env python3
"""Tests of the futex check (Futex.lean) on the recorded `futex` rows: the recorded files pass; a
value the model's OS rows do not allow, and a missing, repeated, unknown or malformed row, fail;
a call the model refuses is reported as refused, never as a match. No compiler runs here, so
nothing qualifies a profile. Needs `lake build ZigLean.Os ZigLean.Os.Mmap ZigLean.Conc.Sched ZigLean.Conc.Call`."""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
VERSIONS = ('0.17.1', '0.16.0', '0.15.2', '0.14.1')
TRIPLES = ('aarch64-linux-gnu', 'aarch64-macos-none')


def expected(version, triple):
    return ROOT / f'tests/roadmap/aarch64-abi/expected/{version}/{triple}-ReleaseSafe.txt'


def check(triple, path):
    done = subprocess.run(['lake', 'env', 'lean', '--run', 'tests/roadmap/aarch64-abi/Futex.lean',
                           triple, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True)
    return done.returncode, done.stdout + done.stderr


def check_text(triple, text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'observed.txt'
        path.write_text(text, encoding='utf-8')
        return check(triple, path)


def edited(triple, changes, drop=(), extra=(), kind='futex'):
    """The 0.17.1 file of `triple` with the value of each `kind` case in `changes` replaced, the
    cases in `drop` removed and the lines `extra` appended."""
    lines = []
    for line in expected('0.17.1', triple).read_text(encoding='utf-8').splitlines():
        words = line.split()
        if words[:1] == [kind] and words[1] in drop:
            continue
        if words[:1] == [kind] and words[1] in changes:
            line = f'{kind} {words[1]} {changes[words[1]]}'
        lines.append(line)
    return '\n'.join([*lines, *extra]) + '\n'


class Futex(unittest.TestCase):
    def test_every_version_records_the_same_rows_per_profile(self):
        for triple, count in zip(TRIPLES, (88, 53)):
            rows = {version: [line for line in expected(version, triple).read_text().splitlines()
                              if line.startswith(('futex ', 'unfair '))] for version in VERSIONS}
            self.assertEqual(len(rows['0.17.1']), count, triple)
            for version in VERSIONS:
                self.assertEqual(rows[version], rows['0.17.1'], (version, triple))
            # No threaded case ran into its bound.
            self.assertNotIn('stuck', '\n'.join(rows['0.17.1']))

    def test_recorded_rows_are_model_outcomes(self):
        for triple, matched, refused, files, unfair in zip(TRIPLES, (72, 37), (11, 2), (5, 0),
                                                            ((0, 0, 0, 0), (6, 2, 3, 3))):
            code, out = check(triple, expected('0.17.1', triple))
            self.assertEqual(code, 0, out)
            self.assertIn(f'{matched} native futex results are outcomes of the model', out)
            self.assertEqual(out.count('refused by the model (.illegal, not a match)'), refused, out)
            self.assertEqual(out.count('refused by the model (.unspecified, not a match) futex file_'),
                             files, out)
            # OSL-01: matches, held words the model leaves opaque, misuses it refuses, native only.
            self.assertIn(f'{unfair[0]} native os_unfair_lock results are outcomes of the model', out)
            for message, count in zip(('opaque in the model (.unspecified, OSL-01; not a match) unfair word_',
                                       'refused by the model (.illegal, a misuse; not a match) unfair ',
                                       'not modelled (native only, not a match) unfair '), unfair[1:]):
                self.assertEqual(out.count(message), count, out)

    def test_unfair_values_outside_the_model_fail(self):
        # The audit's finding (2026-12-08): a held word of 0 is no lock in use, and a misuse that
        # returns is not the model's refusal.
        changes = {'word_held': '0', 'word_free': 'port', 'trylock_held': 'true', 'lock_recursive': 'exit0'}
        code, out = check_text('aarch64-macos-none', edited('aarch64-macos-none', changes, kind='unfair'))
        self.assertEqual(code, 1, out)
        for name, value in changes.items():
            self.assertIn(f'unfair {name}: native `{value}`', out)
        self.assertEqual(out.count("is not the model's only outcome"), len(changes), out)

    def test_eintr_values_outside_the_model_fail(self):
        # An untimed wait does not time out.
        for triple, name, value in (('aarch64-linux-gnu', 'eintr_private', '-110'),
                                    ('aarch64-macos-none', 'eintr_wait2', '-60')):
            code, out = check_text(triple, edited(triple, {name: value}))
            self.assertEqual(code, 1, out)
            self.assertIn(f'{name}: native `{value}` is not an outcome of the model', out)

    def test_unfair_rows_are_required_and_well_formed(self):
        text = edited('aarch64-macos-none', {'word_held': 'owner'}, drop=('trylock_other',),
                      extra=('unfair lock_twice signal9', 'unfair mutex 4x20000=80000'),
                      kind='unfair')
        code, out = check_text('aarch64-macos-none', text)
        self.assertEqual(code, 1, out)
        for message in ('unfair word_held: malformed value `owner`', 'unfair trylock_other: not in the file',
                        'unfair unknown case `lock_twice`', 'unfair more than one row for `mutex`'):
            self.assertIn(message, out)
        # No `unfair` row on aarch64-linux-gnu.
        code, out = check_text('aarch64-linux-gnu', edited('aarch64-linux-gnu', {},
                                                           extra=('unfair mutex 4x20000=80000',)))
        self.assertEqual(code, 1, out)
        self.assertIn('unfair unknown case `mutex`', out)

    def test_linux_values_outside_the_model_fail(self):
        changes = {
            'wait_private_mismatch': '0',               # a sleep and wake instead of EAGAIN
            'wait_shared_bad_nsec_kernel': '-14',       # the timeout is validated first
            'wake_private_unaligned': '0',
            'wake3_private_val1': '2,1/0,0,0',          # a wake above its limit
            'wake3_private_val0': '1,1,1/0,0,-110',     # a woken waiter that timed out
            'wake3_private_val7fffffff': 'sum=2,above=0/0,0,0',
            'domain_shared_waiter': '1,0/0',            # a private wake of a shared waiter
            'mutex': '4x20000=79999',                   # a lost increment
        }
        code, out = check_text('aarch64-linux-gnu', edited('aarch64-linux-gnu', changes))
        self.assertEqual(code, 1, out)
        for name, value in changes.items():
            self.assertIn(f'{name}: native `{value}` is not an outcome of the model', out)
        self.assertEqual(out.count('is not an outcome of the model'), len(changes), out)

    def test_macos_values_outside_the_model_fail(self):
        changes = {
            'wait2_timeout': '0',
            'wait_null': '-14',
            'wake_one_null': '-2',
            'wake1_all_wait2': '0/-60',
            'wake3_one': '0,0,0/n,n,-60',
            'mutex': '4x20000=80001',
        }
        code, out = check_text('aarch64-macos-none', edited('aarch64-macos-none', changes))
        self.assertEqual(code, 1, out)
        for name, value in changes.items():
            self.assertIn(f'{name}: native `{value}` is not an outcome of the model', out)
        self.assertEqual(out.count('is not an outcome of the model'), len(changes), out)

    def test_missing_repeated_unknown_and_malformed_rows_fail(self):
        text = edited('aarch64-linux-gnu', {'wait_private_null': 'EFAULT'}, drop=('wake_shared_none',),
                      extra=('futex wake_private_none 0', 'futex wake_private_some 1',
                             'futex wait_private_timeout -110 -4', 'futex mutex'))
        code, out = check_text('aarch64-linux-gnu', text)
        self.assertEqual(code, 1, out)
        for message in ('wake_shared_none: not in the file', 'more than one row for `wake_private_none`',
                        'unknown case `wake_private_some`',
                        'malformed row `futex wait_private_timeout -110 -4`', 'malformed row `futex mutex`',
                        'wait_private_null: `EFAULT` is not a return code'):
            self.assertIn(message, out)

    def test_another_profiles_file_fails(self):
        code, out = check('aarch64-macos-none', expected('0.17.1', 'aarch64-linux-gnu'))
        self.assertEqual(code, 1, out)
        self.assertIn('no `meta os macos` line', out)


if __name__ == '__main__':
    unittest.main()
