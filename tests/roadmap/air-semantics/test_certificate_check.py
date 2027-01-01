#!/usr/bin/env python3
"""Unit tests of certificate_check.py: no translator, no Lean (test_lean.py `check_runner` runs both on a
good and a broken certificate)."""
import hashlib
import json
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


def result(bad=(), missing=(), errors=(), status=None, module=(), axioms=True, stopped=None,
           left_out=None):
    reported = {f'Census.AirCert.{n}': ['propext', *(['sorryAx'] if n in bad else [])] for n in NAMES
                if n not in missing}
    status = int(bool(errors or module)) if status is None else status
    return dict(status=status, stopped=stopped, module=list(module), errors=[list(e) for e in errors],
                axioms=reported if axioms else None, left_out=left_out or {})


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

    def test_a_theorem_above_the_limits(self):
        got = check.verdict(CERT, result(missing=('f_step',), bad=('f_run',), left_out={'f_step': 'more than 1 s'}))
        self.assertEqual(got, {'m.f': ['f_step (more than 1 s)', 'f_run'], 'm.f_g': []})

    def test_a_missing_theorem_with_an_attribute(self):
        cert = CERT.replace('theorem f_run', '@[local simp] theorem f_run')
        self.assertEqual(check.verdict(cert, result(missing=('f_run',)))['m.f'], ['f_run'])

    def test_no_final_theorem(self):
        cert = CERT.replace('theorem f_run', 'theorem f_other')
        bad = result()
        bad['axioms']['Census.AirCert.f_other'] = []
        self.assertEqual(check.verdict(cert, bad), {'m.f': ['(no final theorem)'], 'm.f_g': []})


PARTED = """-- Generated.
import Air2Lean.Sem
import CertGen
set_option maxRecDepth 1000

noncomputable section
namespace Census.AirCert
open Air2Lean
/-! Certified:
theorem words of a comment -/
set_option maxRecDepth 2000 in
/-- A quoted function. -/
noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
"theorem")

attribute [local air_sem] source_0
section
variable [Ext]
theorem f_step : a := by
  simp
@[local air_sem] theorem f_at (x : Nat) : a := rfl
private theorem completeHelpers.f.loop_1_complete : a := rfl
end
instance : Models program := .empty rfl
seal f in
theorem g_step : a := rfl
theorem g_run : a := g_step
end Census.AirCert
"""
OWNERS = {'m.f': 'f', 'm.g': 'g'}


class Parts(unittest.TestCase):
    def setUp(self):
        self.parts = check.commands(PARTED)
        self.owners = [check.owner(OWNERS, command.name) for command in self.parts]

    def test_commands(self):
        self.assertEqual('\n'.join(command.text for command in self.parts), PARTED)
        self.assertEqual([(c.keyword, c.name) for c in self.parts[4:-1]], [
            ('namespace', 'Census.AirCert'), ('open', 'Air2Lean'), ('def', 'source_0'), ('attribute', 'source_0'),
            ('section', ''), ('variable', ''), ('theorem', 'f_step'), ('theorem', 'f_at'),
            ('theorem', 'completeHelpers.f.loop_1_complete'), ('end', ''), ('instance', ''), ('theorem', 'g_step'),
            ('theorem', 'g_run')])
        self.assertEqual(self.owners[10:13] + self.owners[15:17], ['m.f'] * 3 + ['m.g'] * 2)
        for command in self.parts:
            self.assertEqual(PARTED.split('\n')[command.line - 1], command.text.split('\n')[0])

    def test_a_text_without_a_command(self):
        for text in ('', '/-- a comment -/\n', 'simp\n'):
            with self.assertRaisesRegex(census.Error, 'begins no command'):
                check.commands(text)

    def test_comments_at_the_end(self):
        text = PARTED + '\n/-! The exported functions:\n\n* `f` raw: no theorem -/\n-- Another.\n'
        found = check.commands(text)
        self.assertEqual('\n'.join(command.text for command in found), text)
        self.assertEqual([c.line for c in found], [c.line for c in self.parts])
        with self.assertRaisesRegex(census.Error, 'begins no command'):
            check.commands(text + 'simp\n')

    def test_the_cuts_are_the_whole_and_small(self):
        for weight in (1, 300, 1000, 10 ** 6):
            _, _, cuts = check.cuts(PARTED, weight)
            self.assertEqual([2, *(last for _, last in cuts)], [*(first for first, _ in cuts), len(self.parts)])
            for first, last in cuts:
                self.assertTrue(last - first == 1 or sum(c.weight for c in self.parts[first:last]) <= weight)
        self.assertEqual(len(check.cuts(PARTED, 10 ** 6)[2]), 1)

    def test_a_cut_at_a_function(self):
        def parts(*names):
            return [check.Command(n, 'x' * 10, '', 'theorem', name) for n, name in enumerate(names)]
        for names, place in ((('f_1', 'f_2', 'f_3', 'g_1', 'g_2', 'g_3', 'g_4', 'g_5'), 3),
                             (('f_1',) + ('g_1',) * 7, 4), (('f_1',) * 4, 2), (('f_1', 'g_1'), 1)):
            commands = parts(*names)
            self.assertEqual(check.halves(commands, 0, len(names), [check.owner(OWNERS, c.name) for c in commands]), place)

    def part(self, name, previous, end=''):
        first = next(i for i, c in enumerate(self.parts) if c.name == name)
        text, lines = check.part_text(self.parts, first, first + 1, previous, Path('r'), end)
        self.assertEqual(len(lines), text.count('\n') + 1)
        mark = check.REACHED.format(path='"r"', index=first)
        self.assertIn(mark, text)
        return [line for line in text.split('\n') if line and line != mark], text, lines

    def test_what_a_later_part_repeats(self):
        common = ['-- Generated.', 'import Air2Lean.Sem', 'import CertGen', 'import CertPart3', 'set_option maxRecDepth 1000',
                  'noncomputable section', 'namespace Census.AirCert', 'open Air2Lean', 'attribute [local air_sem] source_0']
        lines, _, _ = self.part('completeHelpers.f.loop_1_complete', 'CertPart3')
        self.assertEqual(lines, common + ['section', 'variable [Ext]', 'attribute [local air_sem] f_at',
                                          'theorem completeHelpers.f.loop_1_complete : a := rfl'])
        lines, _, _ = self.part('g_step', 'CertPart3', 'the end')
        self.assertEqual(lines, common + ['seal f in', 'theorem g_step : a := rfl', 'the end'])

    def test_the_lines_of_the_certificate(self):
        _, text, lines = self.part('g_step', 'CertPart3', 'the end')
        whole = PARTED.split('\n')
        for line, source in zip(text.split('\n'), lines):
            if line not in ('import CertPart3', 'the end') and not line.startswith('run_cmd '):
                self.assertEqual(line, whole[source - 1])

    def run_parts(self, above, limit=check.MEMORY_MIB, lost=(), weight=600):
        """`elaborate_parts` with a stand-in for Lean that is stopped at a part with a text of `above`, and reports the
        theorems that it reaches through the imports."""
        modules, runs = {}, []

        def lean(directory, limit_mib, _, path):
            text = path.read_text()
            runs.append(text)
            if places := [text.index(name) for name in above if name in text]:
                mark = re.findall(r'run_cmd .* "(\d+)"\n', text[:min(places)])[-1]
                (directory / 'reached').write_text(mark)
                return -9, [], [], f'more than {limit_mib} MiB', 1
            previous = re.search(r'^import (CertPart\d+)$', text, re.M)
            if previous and previous[1] not in modules:
                return 1, [[1, 'no such module']], [], None, 1
            reached = {**(modules[previous[1]] if previous else {}),
                       **{f'Census.AirCert.{name}': [] for _, name in check.theorems(text)}}
            if path.stem not in lost:
                modules[path.stem] = reached
            return 0, [], [check.MARKER + json.dumps(reached)] if text.endswith(check.AUDIT) else [], None, 1
        record = result() | {'errors': [], 'axioms': None, 'parts': [], 'cert_s': 0}
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(check, 'lean', lean):
            record['status'], record['stopped'] = check.elaborate_parts(Path(tmp), CERT, limit, weight, record)
            if limit < check.MEMORY_MIB:  # the next pass
                self.assertEqual((record['stopped'], record['left_out']), (f'more than {limit} MiB', {}))
                names, above, count = above, (), len(runs)
                record |= {'errors': [], 'parts': []}
                record['status'], record['stopped'] = check.elaborate_parts(Path(tmp), CERT, check.MEMORY_MIB, weight, record)
                self.assertEqual(len(record['parts']), len(runs))
                self.assertTrue(any(name in runs[count] for name in names))  # no part before it again
        return record, runs

    def test_every_part_is_audited(self):
        record, runs = self.run_parts(())
        self.assertGreater(len(runs), 2)
        self.assertEqual(check.verdict(CERT, record), {'m.f': [], 'm.f_g': []})

    def test_a_part_that_is_lost(self):
        record, runs = self.run_parts((), lost=('CertPart1',))
        self.assertTrue(all(check.verdict(CERT, record).values()))

    def test_a_theorem_alone_above_the_limit(self):
        for name, function in (('theorem f_run ', 'm.f'), ('theorem f_g_eq ', 'm.f_g')):  # within, and the last one
            record, _ = self.run_parts((name,))
            self.assertEqual(list(record['left_out']), [name.split()[1]])
            found = check.verdict(CERT, record)
            self.assertEqual([f for f, bad in found.items() if bad], [function])
            self.assertIn('more than 12000 MiB', found[function][0])

    def test_a_stopped_part_is_cut_where_it_was(self):
        record, _ = self.run_parts(('theorem f_g_step ',), weight=10 ** 6)
        (whole, *before, alone, rest) = ((count, bool(stopped)) for _, count, _, stopped in record['parts'])
        self.assertEqual((alone, [stop for _, stop in before], rest[1]), ((1, True), [False] * 2, False))
        self.assertEqual(whole, (sum(count for count, _ in before) + 1 + rest[0], True))
        self.assertEqual(check.verdict(CERT, record), {'m.f': [], 'm.f_g': ['f_g_step (more than 12000 MiB)']})

    def test_a_definition_alone_above_the_limit(self):
        record, _ = self.run_parts(('def helper',))
        self.assertTrue(all('stopped' in bad[0] for bad in check.verdict(CERT, record).values()))

    def test_an_audit_above_the_limit(self):
        record, _ = self.run_parts(('def certificatePart',), weight=10 ** 6)
        whole = record['parts'][0][1]
        self.assertEqual([(n, bool(stop)) for _, n, _, stop in record['parts']], [(whole, True), (whole, False), (0, True)])
        self.assertEqual(record['left_out'], {})
        self.assertTrue(all('stopped' in bad[0] for bad in check.verdict(CERT, record).values()))

    def test_a_smaller_limit_leaves_the_rest_to_the_next_pass(self):
        for name in ('theorem f_run ', 'def helper', 'theorem f_g_eq '):
            record, _ = self.run_parts((name,), 100)
            self.assertEqual((record['stopped'], check.verdict(CERT, record)), (None, {'m.f': [], 'm.f_g': []}))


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
        # Nothing is known of `u`: it is no new failure, and a pinned function of it stays.
        self.assertEqual(check.update(self.found, pinned, False, {('u', 'a.json')}), {'cause': {'t': ['b.json']}})
        self.assertEqual(check.update(self.found, {**pinned, ('u', 'a.json'): 'other'}, False, {('u', 'a.json')}),
                         {'cause': {'t': ['b.json']}, 'other': {'u': ['a.json']}})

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
            own = check.Unit.of('import ZigLean\nimport Model\n', f'import Air2Lean\nimport {check.GEN}\ndef a := 0\ndef b := 0\n')
            own.write(unit)

            def key():
                return check.key_of(own, unit, [one, two], b'', {})
            self.assertEqual(check.model_modules(check.files_of(unit), [one, two]), [('shared.Base', two), ('Model', one)])
            before = key()
            self.assertEqual(key(), before)
            with mock.patch.object(check, 'PART_WEIGHT', 1):
                self.assertNotEqual(key(), before)
            (two / 'shared/Base.lean').write_text('import Lean\ndef other := 0\n')
            self.assertNotEqual(key(), before)
            with self.assertRaisesRegex(census.Error, 'shared.Base, which has 0 sources'):
                check.model_modules(check.files_of(unit), [one])
            (two / 'Model.lean').write_text('')
            with self.assertRaisesRegex(census.Error, 'Model, which has 2 sources'):
                check.model_modules(check.files_of(unit), [one, two])


class Collected(unittest.TestCase):
    translation = census.Translation(('tests/roadmap/x/a.json',), (), None)

    def test_a_counted_function_has_a_certificate(self):
        def records(**record):
            return [(self.translation, {'a.json': {'certificate': None, 'name': 'a', 'generated': 'selected', **record},
                                        'b.json': {'certificate': 'a reason', 'name': 'b'}, 'c.json': {'rejected': 'x'}})]
        unit, other = (check.Unit.of('', name) for name in 'ab')
        self.assertEqual(check.units_of(records(unit='u'), {'u': unit, 'v': other}), [unit])
        self.assertEqual(unit.users, [(self.translation, 'a.json', 'a')])
        for record in ({}, {'unit': 'w'}):
            with self.assertRaisesRegex(census.Error, 'a.json: the census counts a certificate that was not collected'):
                check.units_of(records(**record), {'u': unit})

    def test_the_certificate_of_a_compiled_module_is_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / 'air').mkdir()
            (work / 'air/a.json').write_text('{}')
            (work / 'Gen.lean').write_text('import ZigLean\n')
            (work / 'binary').write_text('1')

            def texts(alone=False, args=()):
                found = check.Certificates(work / 'binary', work / 'state')
                with mock.patch.object(found, 'translate', return_value=['gen', 'cert']) as translate:
                    self.assertEqual(found.texts(work / 'air', args, work, alone), ['gen', 'cert'])
                return translate.call_count
            self.assertEqual([texts(), texts(), texts(alone=True), texts(alone=True)], [1, 0, 1, 1])
            (work / 'registry').write_text('1')
            for args in (('--x',), ('--x', f"@{work / 'registry'}")):
                self.assertEqual([texts(args=args), texts(args=args)], [1, 0])
            (work / 'registry').write_text('2')
            self.assertEqual(texts(args=args), 1)
            for name in ('air/a.json', 'Gen.lean', 'binary'):
                (work / name).write_text('import ZigLean\n ')
                self.assertEqual([texts(), texts()], [1, 0], name)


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
