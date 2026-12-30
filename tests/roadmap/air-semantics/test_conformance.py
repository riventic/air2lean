"""conformance.py's comparison on fabricated outcomes (V01 stage 7): the causal controls.

    python3 -B tests/roadmap/air-semantics/test_conformance.py

No Lean and no Zig: `compare` gets interpreter records and a differential output directory
written here. An agreement of the three sides is counted by its kind; each single change of one
side (a value, a buffer byte, a panic kind, a returned error, a stuck run, an interpreter
`.illegal` on an input that is not pinned) is a disagreement or a stuck case, never an
agreement; and a differential summary of another Zig version or host is refused.
"""
import hashlib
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


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


conformance = load(HERE / 'conformance.py', 'conformance')
dr = conformance.load_script('diff-report')

HOST, VERSION = 'Linux-x86_64', '0.17.1'
# (input line, native line, native kind, model line, model kind): one case of each agreement kind.
CASES = [
    ('[1,2]', '{"ok":3}', 'value', '{"ok":3}', 'value'),
    ('[250,9]', '{"fail":"integerOverflow"}', 'native_panic', '{"fail":"Zig.Error.overflow"}', 'model_panic'),
    ('[0,0]', '{"ok":{"err":"Zero"}}', 'error_return', '{"ok":{"err":"Zero"}}', 'error_return'),
    ('{"bufs":[[1,2]],"args":[]}', '{"ok":null,"bufs":["0102"]}', 'value', '{"ok":null,"bufs":["01??"]}', 'value'),
]


class Compare(unittest.TestCase):
    def run_compare(self, sem, *, version=VERSION, cases=CASES, pins=''):
        """`compare` on `cases` with the interpreter outcomes `sem` ((line, kind) per case)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inputs = root / 'tests/diff/ex/inputs'
            inputs.mkdir(parents=True)
            (inputs / 'f.jsonl').write_text(''.join(c[0] + '\n' for c in cases))
            (root / 'tests/diff/ex/unspecified.txt').write_text(pins)
            out = root / 'out'
            for side, line, kind in (('zig', 1, 2), ('lean', 3, 4)):
                directory = out / side / 'ex'
                directory.mkdir(parents=True)
                (directory / 'f.jsonl').write_text(''.join(c[line] + '\n' for c in cases))
                (directory / 'f.jsonl.outcomes').write_text(''.join(
                    json.dumps({'schema': 1, 'kind': c[kind], 'legacy_line': c[line]}) + '\n' for c in cases))
            (out / 'report.json').write_text(json.dumps(
                {'complete': True, 'profile': {'host': HOST, 'zig_version': version}}))
            records = {('ex', 'f'): {'status': 'run', 'outcomes': [{'line': l, 'kind': k} for l, k in sem]}}
            saved, conformance.ROOT = conformance.ROOT, root
            try:
                return conformance.compare(dr, VERSION, records, [('ex', 'f')], out, out / 'report.json',
                                           HOST, io.StringIO())
            finally:
                conformance.ROOT = saved

    def agreeing(self):
        return [(c[3], c[4]) for c in CASES]

    def test_agreement_is_counted_by_kind(self):
        agreed, disagreements, stuck = self.run_compare(self.agreeing())
        self.assertEqual((disagreements, dict(stuck)), ([], {}))
        self.assertEqual(dict(agreed), {'value_match': 2, 'panic_match': 1, 'error_return_match': 1})

    def test_each_single_change_is_a_disagreement(self):
        changes = {
            0: ('{"ok":4}', 'value'),                                    # another value
            1: ('{"fail":"Zig.Error.outOfBounds"}', 'model_panic'),      # another panic kind
            2: ('{"ok":{"err":"Other"}}', 'error_return'),               # another returned error
            3: ('{"ok":null,"bufs":["0103"]}', 'value'),                 # another buffer byte
        }
        for index, change in changes.items():
            sem = self.agreeing()
            sem[index] = change
            agreed, disagreements, stuck = self.run_compare(sem)
            self.assertEqual([d['input_line'] for d in disagreements], [index + 1], change)
            self.assertEqual(sum(agreed.values()), len(CASES) - 1)
        # The interpreter fully defines a byte that the model leaves half undefined: both match the
        # native bytes, but the two Lean sides differ.
        sem = self.agreeing()
        sem[3] = ('{"ok":null,"bufs":["0102"]}', 'value')
        _, disagreements, _ = self.run_compare(sem)
        self.assertEqual([(d['interpreter_vs_model'], d['interpreter_vs_native']) for d in disagreements],
                         [('differs', 'value_match')])

    def test_a_panic_against_a_value_and_a_value_against_a_panic(self):
        sem = self.agreeing()
        sem[0] = ('{"fail":"Zig.Error.overflow"}', 'model_panic')
        sem[1] = ('{"ok":3}', 'value')
        _, disagreements, _ = self.run_compare(sem)
        self.assertEqual([d['input_line'] for d in disagreements], [1, 2])

    def test_a_stuck_run_is_never_an_agreement(self):
        sem = self.agreeing()
        sem[2] = ('{"stuck":true}', 'stuck')
        agreed, disagreements, stuck = self.run_compare(sem)
        self.assertEqual((disagreements, dict(stuck)), ([], {('ex', 'f'): 1}))
        self.assertEqual(sum(agreed.values()), len(CASES) - 1)

    def test_illegal_agrees_only_on_a_pinned_input(self):
        case = ('[7]', '{"ok":1}', 'value', '{"fail":"Zig.Error.illegal"}', 'illegal')
        sem = [('{"fail":"Zig.Error.illegal"}', 'illegal')]
        _, disagreements, _ = self.run_compare(sem, cases=[case])
        self.assertEqual(len(disagreements), 1)
        sha = hashlib.sha256(b'[7]\n').hexdigest()
        agreed, disagreements, _ = self.run_compare(sem, cases=[case], pins=f'f {sha} 1 a pinned illegal input\n')
        self.assertEqual((dict(agreed), disagreements), ({'illegal_exclusion': 1}, []))
        # On the pinned input the interpreter must be illegal too: the native value is no match.
        _, disagreements, _ = self.run_compare([('{"ok":1}', 'value')], cases=[case],
                                               pins=f'f {sha} 1 a pinned illegal input\n')
        self.assertEqual(len(disagreements), 1)

    def test_another_differential_run_is_refused(self):
        with self.assertRaises(SystemExit):
            self.run_compare(self.agreeing(), version='0.16.0')

    def test_reason_table_counts_shared_instructions_once(self):
        reason = lambda where, text, n: {'where': where, 'reason': text, 'insts': n}
        records = {
            ('ex', 'f'): {'status': 'skip', 'reasons': [reason('ex.h', 'shift: integer shifts (not staged)', 2)]},
            ('ex', 'g'): {'status': 'skip', 'reasons': [reason('ex.h', 'shift: integer shifts (not staged)', 2),
                                                         reason('ex.g', 'load: struct values (stage 4)', 1)]},
            ('ex', 'k'): {'status': 'run', 'outcomes': []},
        }
        table = conformance.reason_table(records)
        self.assertEqual(table['shift: integer shifts (not staged)'], [2, 1, 2])
        self.assertEqual(table['load: struct values (stage 4)'], [1, 0, 1])
        self.assertEqual(conformance.stage_of('load: struct values (stage 4)'), 'stage 4')
        self.assertEqual(conformance.stage_of('call: a function outside the program (an external, stage 6)'),
                         'stage 6')
        self.assertEqual(conformance.stage_of('harness: an input field other than bufs and args'), 'harness')


class Targets(unittest.TestCase):
    """The replay of the native observations of other targets (`--targets`)."""
    PROGRAMS = [{'name': 'x/s390x-linux', 'cases': [{'fn': 'm.f', 'args': [1]}, {'fn': 'm.f', 'args': [2]},
                                                     {'fn': 'm.g', 'args': []}], 'native': ['10', '20', '7']}]

    def compare(self, *rows):
        return conformance.compare_targets(self.PROGRAMS, rows, io.StringIO())

    def test_every_row_as_natively(self):
        self.assertEqual(self.compare({'row': '10'}, {'row': '20'}, {'row': '7'}),
                         (['x/s390x-linux:m.f', 'x/s390x-linux:m.g'], []))

    def test_another_value_or_a_failed_run_disagrees(self):
        for changed in ({'row': '21'}, {'error': 'stuck'}):
            agree, differ = self.compare({'row': '10'}, changed, {'row': '7'})
            self.assertEqual(len(differ), 1)
            self.assertIn('m.f [2]', differ[0])
            # A function with a case that disagrees is not one that agrees.
            self.assertEqual(agree, ['x/s390x-linux:m.g'])

    def test_a_function_outside_the_coverage_does_not_agree(self):
        outside = {'error': 'outside the coverage: a reason'}
        self.assertEqual(self.compare({'row': '10'}, {'row': '20'}, outside), (['x/s390x-linux:m.f'], []))

    def test_a_missing_or_extra_row_is_refused(self):
        for rows in ([{'row': '10'}, {'row': '20'}], [{'row': '10'}, {'row': '20'}, {'row': '7'}, {'row': '7'}]):
            with self.assertRaises(SystemExit):
                self.compare(*rows)

    def test_native_calls_are_read_at_the_targets_width(self):
        source = ('    p("a: {d}\\n", .{m.f(3, max)});\n'
                  '    p("b: {d}\\n", .{@intFromBool(m.g(1.5))});\n')
        self.assertEqual(conformance.named_cases(source, 32),
                         {'a': ('f', [3, 2 ** 32 - 1]), 'b': ('g', [0x3FC00000])})
        self.assertEqual(conformance.named_cases(source, 64)['a'], ('f', [3, 2 ** 64 - 1]))

    def test_a_native_call_that_is_not_understood_is_refused(self):
        with self.assertRaises(SystemExit):
            conformance.named_cases('    p("a: {s}\\n", .{m.f(3)});\n', 32)

    def test_the_guards_of_generated_code_are_read(self):
        source = ('  def run (k : BitVec 32) := ((M.sort_case k).run)\n'
                  '#guard ok (M.a_case 0#32 (-3 : BitVec 8)) 11#32\n'
                  '#guard illegal (M.a_case 2#32)\n'
                  '#guard [1, 2].all fun off => illegal (M.b_case off)\n'
                  '#guard run 4 matches some (.ok 9)\n'
                  '#guard run 5 matches some (.error .illegal)\n'
                  '#guard row (c_case · 7) [3, -1]\n'
                  '#guard row c_case [5]\n')
        self.assertEqual(conformance.guard_cases(source), [
            ('a_case', [0, -3], '11'), ('a_case', [2], 'illegal'), ('b_case', [1], 'illegal'),
            ('b_case', [2], 'illegal'), ('sort_case', [4], '9'), ('sort_case', [5], 'illegal'),
            ('c_case', [0, 7], '3'), ('c_case', [1, 7], '-1'), ('c_case', [0], '5')])

    def test_a_guard_that_is_not_understood_is_refused(self):
        for line in ('#guard ok (M.a_case 0) = 3', '#guard f 0 == 1', '#guard panics (M.a_case 0)'):
            with self.assertRaises(SystemExit):
                conformance.guard_cases(line)

    def test_the_rows_of_the_assembly_fixtures_are_read(self):
        self.assertEqual(conformance.asm_rows('fill &1 2 7 | 0a14 |  | null | 0a07\nticks | | 9 14 | 9 |\n'), [
            ('fill', {'args': ['&1', '2', '7'], 'mem': '0a14', 'words': []}, 'null | 0a07'),
            ('ticks', {'args': [], 'mem': '', 'words': [9, 14]}, '9 | ')])

    def test_every_assembly_export_that_the_exporter_decodes_has_a_program(self):
        programs = {p['name']: {c['fn'] for c in p['cases']} for p in conformance.asm_programs()}
        exports = {str(p.parent.relative_to(conformance.ROOT / 'tests/roadmap')) for fixture in conformance.ASM
                   for p in (conformance.ROOT / 'tests/roadmap' / fixture).glob('air*/**/*.json')}
        self.assertEqual(exports - set(programs), {'asm-a64/air/linux/0.14.1', 'asm-a64/air/macos/0.14.1'})
        self.assertIn('asm_env.copy', programs['asm-effects/air-env/0.15.2'])


class Pin(unittest.TestCase):
    """The functions of an example that this host does not run stay pinned."""

    def check(self, current, excluded, update=False):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(conformance, 'HERE', Path(tmp)), \
                mock.patch.object(conformance, 'ROOT', Path(tmp)):
            pin = Path(tmp) / 'conformance/v.txt'
            pin.parent.mkdir()
            pin.write_text('asm.f\nbasic.g\n')
            return conformance.check_pin('v', current, update, io.StringIO(), excluded), pin.read_text().split()

    def test_a_host_without_the_example(self):
        self.assertTrue(self.check(['basic.g'], {'asm': 'why'})[0])
        self.assertFalse(self.check(['basic.g'], {})[0])
        self.assertTrue(self.check(['asm.f', 'basic.g'], {})[0])
        self.assertEqual(self.check(['basic.h'], {'asm': 'why'}, update=True), (True, ['asm.f', 'basic.h']))


if __name__ == '__main__':
    unittest.main()
