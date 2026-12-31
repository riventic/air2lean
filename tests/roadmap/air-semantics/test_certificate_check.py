#!/usr/bin/env python3
"""Unit tests of certificate_check.py: no translator, no Lean (test_lean.py `check_runner` runs both on a
good and a broken certificate)."""
import hashlib
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402
import certificate_check as check  # noqa: E402


def air(name, stem):
    return (f'/-- The decoded canonical AIR of `{name}` in the original program. -/\n'
            f'def air_{stem} : _root_.Air2Lean.Func := source_0\n')


CERT = '\n'.join([
    'theorem policies : p := by decide', air('m.f', 'f'), air('m.f_g', 'f_g'), 'theorem lookup_f : a := rfl',
    'def helper : Nat := 0', 'theorem f_step (x : Nat) :', '    a := by simp', 'theorem f_run : a := f_step 0',
    'theorem f_g_step : a := rfl', 'private theorem completeHelpers.f_g.loop_3_complete : a := rfl',
    'theorem f_g_eq : a := rfl', ''])
NAMES = [name for _, name in check.theorems(CERT)]


def result(bad=(), missing=(), errors=(), status=None, module=(), axioms=True, stopped=None):
    reported = {f'Census.AirCert.{n}': ['propext', *(['sorryAx'] if n in bad else [])] for n in NAMES
                if n not in missing}
    status = int(bool(errors or module)) if status is None else status
    return dict(status=status, stopped=stopped, module=list(module), errors=[list(e) for e in errors],
                axioms=reported if axioms else None)


class Verdict(unittest.TestCase):
    def test_names(self):
        self.assertEqual(NAMES, ['policies', 'lookup_f', 'f_step', 'f_run', 'f_g_step',
                                 'completeHelpers.f_g.loop_3_complete', 'f_g_eq'])
        self.assertEqual(dict(check.stems(CERT)), {'m.f': 'f', 'm.f_g': 'f_g'})

    def test_a_good_certificate(self):
        self.assertEqual(check.verdict(CERT, result()), {'m.f': [], 'm.f_g': []})

    def test_a_failing_proof_and_what_rests_on_it(self):
        got = check.verdict(CERT, result(bad=('f_step', 'f_run'), errors=[(9, 'unsolved goals')]))
        self.assertEqual(got, {'m.f': ['f_step', 'f_run'], 'm.f_g': []})
        got = check.verdict(CERT, result(bad=('completeHelpers.f_g.loop_3_complete',), errors=[(9, 'x')]))
        self.assertEqual(got, {'m.f': [], 'm.f_g': ['completeHelpers.f_g.loop_3_complete']})

    def test_a_theorem_whose_statement_fails_is_missing(self):
        self.assertEqual(check.verdict(CERT, result(missing=('f_g_eq',), errors=[(1, 'x')]))['m.f_g'], ['f_g_eq'])

    def test_a_sorry_without_an_error(self):
        self.assertEqual(check.verdict(CERT, result(bad=('f_run',)))['m.f'], ['f_run'])

    def test_another_axiom(self):
        bad = result()
        bad['axioms']['Census.AirCert.f_run'] = ['Lean.ofReduceBool']
        self.assertEqual(check.verdict(CERT, bad)['m.f'], ['f_run'])

    def test_no_evidence_fails_every_function(self):
        for bad in (None, result(axioms=False), result(module=[(1, 'x')]), result(status=1),
                    result(errors=[(7, 'x')]), result(stopped='more than 1 s')):
            self.assertTrue(all(check.verdict(CERT, bad).values()), bad)

    def test_no_final_theorem(self):
        cert = CERT.replace('theorem f_run', 'theorem f_other')
        bad = result()
        bad['axioms']['Census.AirCert.f_other'] = []
        self.assertEqual(check.verdict(cert, bad), {'m.f': ['(no final theorem)'], 'm.f_g': []})


class Output(unittest.TestCase):
    def test_a_character_cut_in_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            stand_in = Path(tmp) / 'lean'
            stand_in.write_text("#!/bin/sh\nprintf 'first\\n\\342\\212'\nprintf '\\342' >&2\nexit 1\n")
            stand_in.chmod(0o755)
            with mock.patch.dict(os.environ, AIR2LEAN_LEAN_BIN=str(stand_in)):
                status, errors, output, stopped, _ = check.lean(Path(tmp), 1000)
        self.assertEqual((status, errors, stopped), (1, [[0, 'status 1: \ufffd']], None))
        self.assertIn('first', output)


class Pin(unittest.TestCase):
    found = {('t', 'a.json'): [], ('t', 'b.json'): ['b_step'], ('u', 'a.json'): ['a_step']}

    def test_a_new_failure_a_fixed_one_and_a_gone_one(self):
        pinned = {('t', 'b.json'): 'c', ('u', 'a.json'): 'c'}
        self.assertEqual(check.compare(self.found, pinned, {'t', 'u'}), [])
        (message,) = check.compare(self.found, {('t', 'b.json'): 'c'}, {'t', 'u'})
        self.assertIn('u: a: does not check: a_step', message)
        (message,) = check.compare(self.found, {**pinned, ('t', 'a.json'): 'c'}, {'t', 'u'})
        self.assertIn('t: a: checks', message)
        gone = {**pinned, ('t', 'c.json'): 'c'}
        (message,) = check.compare(self.found, gone, {'t', 'u'})
        self.assertIn('t: c: has no certificate any more', message)
        self.assertEqual(check.compare(self.found, gone), [])  # a shard does not see the others

    def test_update_only_shrinks(self):
        pinned = {('t', 'b.json'): 'cause'}
        with self.assertRaisesRegex(census.Error, 'may only shrink'):
            check.update(self.found, pinned, False)
        self.assertEqual(check.update(self.found, pinned, True),
                         {'cause': {'t': ['b.json']}, check.UNCLASSIFIED: {'u': ['a.json']}})
        self.assertEqual(check.update({('t', 'b.json'): []}, pinned, False), {})

    def test_the_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'pin.json'
            census.write_failures({'b "c"': {'t [--x y]': ['a.json', 'b.json'], 'u': ['a.json']}, 'a': {'v': ['c.json']}}, path)
            self.assertEqual(census.read_failures(path), {
                ('t [--x y]', 'a.json'): 'b "c"', ('t [--x y]', 'b.json'): 'b "c"', ('u', 'a.json'): 'b "c"',
                ('v', 'c.json'): 'a'})
            census.write_failures({}, path)
            self.assertEqual(census.read_failures(path), {})
        committed = census.read_failures()
        self.assertNotIn(check.UNCLASSIFIED, committed.values())

    def test_the_census_does_not_count_a_pinned_function(self):
        translation = census.Translation(('tests/roadmap/x/a.json',), ('--weak',), None)
        record = {'outside': [], 'certificate': None, 'trusted_canon': [], 'generated': 'built'}
        key = census.key_of(translation)
        self.assertEqual(list(census.rows(translation, {'a.json': record}, {})), [])
        ((table, reason, file, _),) = census.rows(translation, {'a.json': record}, {(key, 'a.json'): 'cause'})
        self.assertEqual((table, reason, file), ('certificates', census.REJECTED_CERTIFICATE, 'a.json'))


class Models(unittest.TestCase):
    def test_places(self):
        def places(*args):
            return check.model_places([census.Translation(('a.json',), args, None)])
        self.assertIn(check.ROOT / 'tests/roadmap/registry-width',
                      places('--model-registry', '@tests/roadmap/registry-width/bindings.json'))
        self.assertNotIn(check.ROOT / 'tests/roadmap/registry-width', places('--assume-weak-exports'))
        # The registry of tests/roadmap/interfaces names a module of the package's library Callbacks.
        self.assertIn(check.ROOT / 'tests/roadmap/callbacks', places())

    def test_every_registry_of_the_census(self):
        translations = census.translations(census.exports())
        places = check.model_places(translations)
        registries = {arg for t in translations
                      for arg in census.split_args(t.args, {'--model-registry': 1})[0][1::2]}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'Imports.lean'
            for registry in sorted(registries):
                text = (check.ROOT / registry.removeprefix('@')).read_text()
                path.write_text('\n'.join(f'import {name}' for name in re.findall(r'"import": *"([^"]+)"', text)))
                with self.subTest(registry):
                    check.model_modules([path], places)

    def test_modules_and_the_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            one, two, unit = (Path(tmp) / name for name in ('one', 'two', 'unit'))
            for path, text in ((one / 'Model.lean', 'import ZigLean.External\nimport shared.Base\n'),
                               (two / 'shared/Base.lean', 'import Lean\n'), (unit / 'x', '')):
                path.parent.mkdir(parents=True)
                path.write_text(text)
            own = check.Unit.of('import ZigLean\nimport Model\n', f'import Air2Lean\nimport {check.GEN}\n')
            own.write(unit)

            def key():
                return check.key_of(own, unit, [one, two], b'', {})
            self.assertEqual(check.model_modules(check.files_of(unit), [one, two]), [('shared.Base', two), ('Model', one)])
            before = key()
            self.assertEqual(key(), before)
            (two / 'shared/Base.lean').write_text('import Lean\ndef other := 0\n')
            self.assertNotEqual(key(), before)
            with self.assertRaisesRegex(census.Error, 'shared.Base, which has 0 sources'):
                check.model_modules(check.files_of(unit), [one])
            (two / 'Model.lean').write_text('')
            with self.assertRaisesRegex(census.Error, 'Model, which has 2 sources'):
                check.model_modules(check.files_of(unit), [one, two])


class Shards(unittest.TestCase):
    def test_shard_of(self):
        self.assertEqual(check.shard_of('2/3'), (2, 3))
        for bad in ('0/3', '4/3', '3', 'a/b'):
            with self.assertRaises(Exception):
                check.shard_of(bad)

    def test_each_unit_is_in_one_shard(self):
        for key in (hashlib.sha256(bytes([n])).hexdigest() for n in range(40)):
            self.assertEqual(sum(check.in_shard(key, index, 3) for index in (1, 2, 3)), 1)


if __name__ == '__main__':
    unittest.main()
