#!/usr/bin/env python3
"""W3 model-inclusion checker regressions on synthetic work directories. No Zig, Lean or Lake."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('inclusion', HERE / 'inclusion.py')
inclusion = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(inclusion)

KNOWN = {'divergence': 'D-X', 'reason': 'fixture', 'link': 'docs/std-models.md#caller-supplied-allocator-and-io'}


def write(path: Path, rows) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(''.join(r + '\n' for r in rows))


class Inclusion(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def test_policy_inputs_cover_each_line_once_per_policy(self):
        src, dst = self.work / 'src', self.work / 'dst'
        for name in inclusion.LISTS:
            write(src / f'{name}.jsonl', ['{"bufs":[],"args":[3,7]}', '{"bufs":[[1]],"args":[null,8]}'])
        inclusion.policy_inputs(src, dst)
        out = [json.loads(line) for line in inclusion.lines(dst / 'evens.jsonl')]
        width = len(inclusion.policies())
        self.assertEqual(len(out), 2 * width)
        self.assertEqual([o['args'][0] for o in out[:width]], inclusion.policies())
        self.assertEqual([o['args'][1:] for o in out[width:]], [[8]] * width)
        self.assertEqual(out[0]['args'][0], None)

    def lists_fixture(self, native_line):
        width = len(inclusion.policies())
        model = ['{"ok":5,"bufs":["01"],"live":0}'] + ['{"ok":{"err":"OutOfMemory"},"bufs":["01"],"live":0}'] * (width - 1)
        for name in inclusion.LISTS:
            write(self.work / f'model-lists/tests/diff/out/lean/lists/{name}.jsonl', model)
            for kind in inclusion.ALLOCATORS:
                write(self.work / f'native-{kind}/tests/diff/out/zig/lists/{name}.jsonl', [native_line])

    def test_lists_inclusion_ignores_live_count(self):
        self.lists_fixture('{"ok":5,"bufs":["01"]}')
        rows = inclusion.lists_rows(self.work)
        self.assertEqual({r['status'] for r in rows}, {'pass'})
        self.lists_fixture('{"ok":{"err":"OutOfMemory"},"bufs":["01"]}')
        self.assertEqual({r['status'] for r in inclusion.lists_rows(self.work)}, {'pass'})

    def test_lists_value_outside_model_fails(self):
        self.lists_fixture('{"ok":6,"bufs":["01"]}')
        rows = inclusion.lists_rows(self.work)
        self.assertEqual({r['status'] for r in rows}, {'fail'})
        self.assertEqual(rows[0]['outside_model'], ['{"bufs":["01"],"ok":6}'])
        # A changed input buffer is an observation too.
        self.lists_fixture('{"ok":5,"bufs":["02"]}')
        self.assertEqual({r['status'] for r in inclusion.lists_rows(self.work)}, {'fail'})

    def test_value_of_an_input_out_of_memory_in_the_model_fails(self):
        width = len(inclusion.policies())
        oom = '{"ok":{"err":"OutOfMemory"},"bufs":[],"live":0}'
        for name in inclusion.LISTS:
            write(self.work / f'model-lists/tests/diff/out/lean/lists/{name}.jsonl', [oom] * width)
            for kind in inclusion.ALLOCATORS:
                write(self.work / f'native-{kind}/tests/diff/out/zig/lists/{name}.jsonl', ['{"ok":"7","bufs":[]}'])
        rows = inclusion.lists_rows(self.work)
        self.assertEqual({(r['status'], r['included']) for r in rows}, {('fail', 0)})

    def test_native_panic_maps_to_model_constructor(self):
        ctors = inclusion.panic_ctors()
        self.assertEqual(inclusion.canonical('{"fail":"integerOverflow"}', ctors),
                         inclusion.canonical('{"fail":"Zig.Error.overflow"}', ctors))
        self.assertNotEqual(inclusion.canonical('{"fail":"unknown"}', ctors),
                            inclusion.canonical('{"fail":"Zig.Error.panic"}', ctors))

    def io_fixture(self, native, model, available=None):
        """MODEL: the model's lines in both environments, or in the `fallible` one if AVAILABLE
        gives the other's."""
        for kind in inclusion.IOS:
            base = self.work / f'io-{kind}'
            raw = {f'{ex}.{n}': native for ex, names in inclusion.IO_FUNCTIONS.items() for n in names}
            raw.update({f'io_probe.{n}': native for n in inclusion.IO_PROBES})
            base.mkdir(parents=True, exist_ok=True)
            (base / 'native.json').write_text(json.dumps(raw))
            for ex, names in inclusion.IO_FUNCTIONS.items():
                for name in names:
                    write(base / f'lean-fallible/{ex}/{name}.jsonl', model)
                    write(base / f'lean-available/{ex}/{name}.jsonl', available or model)

    def test_io_hang_needs_a_model_deadlock(self):
        self.io_fixture([inclusion.HANG], [inclusion.DEADLOCK])
        self.assertEqual({r['status'] for r in inclusion.io_rows(self.work)}, {'pass'})
        self.io_fixture([inclusion.HANG], ['{"ok":5}'])
        self.assertEqual({r['status'] for r in inclusion.io_rows(self.work)}, {'fail'})
        # A data race admits any value, but not a hang; a capped search is no evidence.
        self.io_fixture(['{"ok":5}'], [inclusion.ILLEGAL])
        self.assertEqual({r['status'] for r in inclusion.io_rows(self.work)}, {'pass'})
        self.io_fixture([inclusion.HANG], [inclusion.ILLEGAL])
        self.assertEqual({r['status'] for r in inclusion.io_rows(self.work)}, {'fail'})
        self.io_fixture(['{"ok":5}'], [inclusion.CAPPED])
        rows = inclusion.io_rows(self.work)
        self.assertEqual({r['status'] for r in rows}, {'fail'})
        self.assertEqual(rows[0]['note'], 'capped schedule search')

    def test_io_row_is_judged_in_the_environment_of_its_implementation(self):
        error = '{"ok":{"err":"ConcurrencyUnavailable"}}'
        self.io_fixture([error], [error], available=['{"ok":2}'])
        rows = {r['id']: r for r in inclusion.io_rows(self.work)}
        single = rows['iogroup/single_threaded/groupConcurrent']
        self.assertEqual((single['status'], single['spawn'], single['needs_fallible']), ('pass', 'fallible', True))
        # `Io.Threaded` stays in the `available` environment, where the same result fails.
        threaded = rows['iogroup/threaded/groupConcurrent']
        self.assertEqual((threaded['status'], threaded['spawn'], threaded['needs_fallible']), ('fail', 'available', False))

    def test_rows_that_need_a_fallible_environment_are_exactly_the_listed_ones(self):
        rows = [{'id': 'a/needs', 'needs_fallible': True}, {'id': 'a/ok', 'needs_fallible': False}, {'id': 'lists'}]
        self.assertEqual(inclusion.judge_environment(rows, {'a/needs': KNOWN}), [])
        self.assertEqual(len(inclusion.judge_environment(rows, {})), 1)
        self.assertEqual(len(inclusion.judge_environment(rows, {'a/needs': KNOWN, 'a/ok': KNOWN})), 1)

    def test_probe_outcomes_collect_every_schedule(self):
        write(self.work / 'probe-model.txt', ['cancelProbe=1', 'cancelProbe=error:Zig.Error.deadlock',
                                              'handoffProbe=5'])
        found = inclusion.probe_outcomes(self.work / 'probe-model.txt')
        self.assertEqual(found['cancelProbe'], {'1', 'error:Zig.Error.deadlock'})
        self.assertEqual(found['handoffProbe'], {'5'})

    def test_judge(self):
        rows = [inclusion.row('a/new', ['1'], [False]), inclusion.row('a/known', ['2'], [False]),
                inclusion.row('a/fixed', ['3'], [True]), inclusion.row('a/ok', ['4'], [True])]
        problems = inclusion.judge(rows, {'a/known': KNOWN, 'a/fixed': KNOWN, 'a/gone': KNOWN})
        self.assertEqual(len(problems), 3, problems)
        self.assertTrue(any(p.startswith('a/new: NEW divergence') for p in problems))
        self.assertTrue(any(p.startswith('a/fixed: known divergence D-X no longer diverges') for p in problems))
        self.assertTrue(any(p.startswith('a/gone: known divergence names no checked row') for p in problems))
        self.assertEqual(rows[1]['status'], 'xfail')
        self.assertEqual(rows[1]['link'], KNOWN['link'])
        self.assertEqual(rows[3]['status'], 'pass')

    def test_expected_entries_need_reason_and_existing_link(self):
        path = self.work / 'expected.json'
        for entry in [dict(KNOWN, reason=''), {'divergence': 'D-X', 'link': KNOWN['link']},
                      dict(KNOWN, link='docs/missing.md#x')]:
            for section in ('known_divergences', 'needs_fallible'):
                path.write_text(json.dumps({'schema': 'air2lean-model-inclusion-expected/2',
                                            'known_divergences': {}, 'needs_fallible': {}, section: {'r': entry}}))
                with self.subTest(entry=entry, section=section), self.assertRaises(ValueError):
                    inclusion.load_expected(path)

    def test_committed_expectations_and_evidence(self):
        self.assertEqual(inclusion.validate(), 0)

    def test_evidence_without_a_function_of_the_tree_is_stale(self):
        with mock.patch.dict(inclusion.IO_FUNCTIONS, sync=(*inclusion.IO_FUNCTIONS['sync'], 'added')):
            self.assertEqual(inclusion.validate(), 1)
        with mock.patch.dict(inclusion.IO_FUNCTIONS, sync=inclusion.IO_FUNCTIONS['sync'][1:]):
            self.assertEqual(inclusion.validate(), 1)


if __name__ == '__main__':
    unittest.main()
