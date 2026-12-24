#!/usr/bin/env python3
"""T05: the native/wasm32 relation checker passes on the committed records and fails closed on
unclassified exports, changed observations, stale records, out-of-tolerance floats, wrong
profile models and relabeled theorems. Runs no compiler."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('wasm_correspondence', ROOT / 'scripts/wasm-correspondence.py')
wc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wc)


class Relation(unittest.TestCase):
    def setUp(self):
        self.relation = wc.load_relation()
        self.tmp = Path(tempfile.mkdtemp(prefix='air2lean-t05-test-'))
        self.records = self.tmp / 'records'
        shutil.copytree(wc.RECORDS, self.records)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def check(self, relation=None):
        return wc.check(relation or self.relation, ROOT, self.records)[0]

    def edit(self, version, target, change):
        path = self.records / version / f'{target}.json'
        data = json.loads(path.read_text())
        change(data)
        path.write_text(json.dumps(data))

    def test_committed_records_hold(self):
        errors, summary = wc.check(self.relation, ROOT, self.records)
        self.assertEqual(errors, [])
        self.assertTrue(all(counts['exact'] and counts['tolerated'] and counts['target-specific']
                            for counts in summary.values()))
        self.assertIn('0.17.1 x86_64-linux/wasm32-freestanding', summary)
        # Every native record is related to each wasm32 record of its version.
        self.assertEqual(len(summary), sum(len([t for t in targets if not wc.is_wasm(t)]) *
                                           len([t for t in targets if wc.is_wasm(t)])
                                           for targets in self.relation['matrix'].values()))
        self.assertIn('0.14.1 x86_64-linux/wasm32-wasi', summary)

    def test_wasi_observation_is_checked(self):
        self.edit('0.16.0', 'wasm32-wasi', lambda d: d['results']['des_time_add32'].__setitem__(0, 'trap'))
        errors = self.check()
        self.assertTrue(errors)
        self.assertTrue(all(e.startswith('0.16.0 ') and '/wasm32-wasi des_time_add32' in e for e in errors), errors)

    def test_wasi_needs_its_pinned_runtime(self):
        relation = copy.deepcopy(self.relation)
        del relation['targets']['wasm32-wasi']['runtime']
        self.assertTrue(any('needs a pinned runtime' in e for e in self.check(relation)))
        relation['targets']['wasm32-wasi']['runtime'] = {'node': 'latest'}
        self.assertTrue(any('runtime pins one Node release' in e for e in self.check(relation)))
        # `record` observes the target under the pinned release only (no compiler runs here).
        with mock.patch.object(wc, 'zig_version', lambda zig: '0.17.1'), \
                mock.patch.object(wc, 'node_version', lambda: '0.0.1'), \
                self.assertRaisesRegex(ValueError, 'the pinned runtime'):
            wc.record('zig', 'wasm32-wasi', self.relation)

    def test_native_target_is_recorded_on_its_own_host_only(self):
        # A host library observed on aarch64-macos is not a record of x86_64-linux.
        with mock.patch.object(wc, 'zig_version', lambda zig: '0.17.1'), \
                mock.patch.object(wc, 'native_target', lambda: 'aarch64-macos'), \
                self.assertRaisesRegex(ValueError, 'on its own host only'):
            wc.record('zig', 'x86_64-linux', self.relation)

    def test_exported_and_observed_module_graphs_agree(self):
        """The AIR exports (exports.json) and the observed builds (relation.json) compile the
        same source with the same named modules."""
        exports = json.loads((wc.CASE_DIR / 'exports.json').read_text())['exports']
        observed = (ROOT / self.relation['source'],
                    {name: (ROOT / path).resolve() for name, path in self.relation['modules'].items()})
        for entry in exports:
            self.assertEqual(((wc.CASE_DIR / entry['source']), {name: (wc.CASE_DIR / path).resolve()
                                                               for name, path in entry['modules'].items()}),
                             observed)

    def test_wasm32_theorem_is_not_a_wasi_claim(self):
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('des_time_add64_wasi'))
        claim['theorem'] = claim['theorem'].replace('_wasi', '_wasm32')
        errors = self.check(relation)
        self.assertTrue(any('never relabeled' in e and 'wasm32-freestanding' in e for e in errors), errors)

    def test_every_kernel_is_claimed_on_every_target(self):
        claimed = {(c['kernel'], c['target']) for c in self.relation['claims']}
        self.assertEqual(claimed, {(k, t) for k in self.relation['kernels'] for t in self.relation['targets']})

    def test_no_claim_is_relabeled_to_another_target(self):
        """Every claim's theorem is refused as a claim about each of the other three targets."""
        relation = copy.deepcopy(self.relation)
        for claim in self.relation['claims']:
            for target in set(relation['targets']) - {claim['target']}:
                relation['claims'] = [{**claim, 'target': target}]
                errors = wc.check_claims(relation)
                self.assertTrue(errors and 'never relabeled' in errors[0], (claim, target, errors))

    def test_fma_records_are_the_words_of_the_targets_rule(self):
        """The declared `f32_fma` cases return what `FmaRule.eval_witnesses` proves of the rule
        that `FloatProofs.profile` gives the target: the fused instruction on aarch64, this version's
        `fmaf` elsewhere."""
        cases = [[int(v, 0) for v in row] for row in self.relation['kernels']['f32_fma']['cases']]
        self.assertEqual(cases, [[0x3f800001, 0x3f7fffff, 0x28000001], [0x1a000001, 0x19fffffe, 0x00400001]])
        fused, routine, routine017 = [0x3f800001, 0x400001], [0x3f800000, 0x400002], [0x3f800001, 0x400002]
        for version, targets in self.relation['matrix'].items():
            for target in targets:
                words = json.loads((self.records / version / f'{target}.json').read_text())['results']['f32_fma'][:2]
                rule = fused if target == 'aarch64-macos' else routine017 if version == '0.17.1' else routine
                self.assertEqual(words, rule, (version, target))

    def test_ulp_bound_is_per_native_target(self):
        """aarch64's fused result may be a neighbour of wasm32's; x86_64 runs the same routine."""
        self.assertEqual(self.check(), [])
        self.edit('0.17.1', 'x86_64-linux', lambda d: d['results']['f32_fma'].__setitem__(1, 0x400001))
        errors = self.check()
        self.assertTrue(errors and all('x86_64-linux/' in e and '1 ulp > 0' in e for e in errors), errors)
        relation = copy.deepcopy(self.relation)
        del relation['kernels']['f32_fma']['ulp']['x86_64-linux']
        self.assertTrue(any('needs a float format and an ulp bound' in e for e in self.check(relation)))

    def test_declared_case_has_one_word_per_parameter(self):
        relation = copy.deepcopy(self.relation)
        relation['kernels']['f32_fma']['cases'][0].pop()
        self.assertTrue(any('one word per parameter' in e for e in self.check(relation)))

    def test_unclassified_export_fails(self):
        relation = copy.deepcopy(self.relation)
        del relation['kernels']['int_mix']
        self.assertTrue(any('int_mix has no relation entry' in e for e in self.check(relation)))

    def test_unknown_class_fails(self):
        relation = copy.deepcopy(self.relation)
        relation['kernels']['int_mix']['class'] = 'close-enough'
        self.assertTrue(any('unknown class' in e for e in self.check(relation)))

    def test_changed_exact_observation_fails(self):
        self.edit('0.17.1', 'wasm32-freestanding',
                  lambda d: d['results']['des_time_add64'].__setitem__(0, 12345))
        self.assertTrue(any('des_time_add64' in e and 'exact' in e for e in self.check()))

    def test_trap_against_value_fails(self):
        self.edit('0.17.1', 'x86_64-linux', lambda d: d['results']['int_mix'].__setitem__(3, 'trap'))
        self.assertTrue(any('int_mix' in e for e in self.check()))

    def test_stale_record_fails(self):
        self.edit('0.16.0', 'aarch64-macos',
                  lambda d: d['sources_sha256'].__setitem__(self.relation['source'], '0' * 64))
        self.assertTrue(any('stale record' in e for e in self.check()))

    def test_missing_record_fails(self):
        (self.records / '0.17.1/x86_64-linux.json').unlink()
        self.assertTrue(any('missing record' in e for e in self.check()))

    def test_target_specific_model_is_per_profile(self):
        # The wasm32 observation of the native width is refused: each side meets its own model.
        native = json.loads((self.records / '0.17.1/x86_64-linux.json').read_text())
        self.edit('0.17.1', 'wasm32-freestanding',
                  lambda d: d['results'].__setitem__('usize_bits', native['results']['usize_bits']))
        errors = self.check()
        self.assertTrue(errors)
        self.assertTrue(all(e.startswith('0.17.1 ') and 'usize_bits' in e and 'bits 32' in e for e in errors), errors)

    def unrelated(self, reason, text):
        """The pair is refused (a failure, not an error, when it is related), for `text`."""
        self.assertIn(text, reason or '')

    def test_float_tolerance(self):
        f64 = {'class': 'tolerated', 'format': 'f64', 'ulp': 1}
        one = 0x3FF0000000000000
        self.assertIsNone(wc.relate(f64, [], 0x7FF8000000000000, 0xFFF8000000000001, {}))  # NaN class
        self.assertIsNone(wc.relate(f64, [], one, one + 1, {}))
        self.unrelated(wc.relate(f64, [], one, one + 2, {}), '2 ulp')
        self.unrelated(wc.relate(f64, [], 0x7FF8000000000000, one, {}), 'only one side is NaN')
        self.unrelated(wc.relate(f64, [], 'trap', one, {}), 'a trap pairs with')
        self.assertIsNone(wc.relate(f64, [], 0, 1 << 63, {}))  # +0 and -0 are one ulp apart
        self.assertIsNotNone(wc.relate({**f64, 'ulp': 0}, [], 0, 1 << 63, {}))

    def test_f32_high_bits_are_observed(self):
        f32 = {'class': 'tolerated', 'format': 'f32', 'ulp': 0}
        self.assertIsNone(wc.relate(f32, [], 0x3F800000, 0x3F800000, {}))
        self.unrelated(wc.relate(f32, [], 0x3F800000, 0xDEADBEEF3F800000, {}), 'above bit 31')

    def test_expect_sees_the_record_version(self):
        entry = {'class': 'target-specific', 'expect': 'TRAP if zig < 15 else a'}
        bits = {'native': 64, 'wasm32': 32}
        self.assertIsNone(wc.relate(entry, [5], 'trap', 'trap', bits, 14))
        self.assertIsNotNone(wc.relate(entry, [5], 'trap', 'trap', bits, 17))

    def test_mislabelled_record_is_not_compared(self):
        self.edit('0.16.0', 'x86_64-linux', lambda d: d.__setitem__('zig_version', '0.17.1'))
        errors, summary = wc.check(self.relation, ROOT, self.records)
        self.assertTrue(any('records Zig 0.17.1' in e for e in errors))
        self.assertNotIn('0.16.0 x86_64-linux/wasm32-freestanding', summary)

    def test_reobservation_admits_another_nan_only(self):
        """wasm32 leaves a NaN's sign to the engine's host: a re-observation on another host
        reproduces a record when only tolerated NaNs differ."""
        record = json.loads((self.records / '0.16.0/wasm32-freestanding.json').read_text())
        fresh = copy.deepcopy(record)
        sqrt = fresh['results']['f64_sqrt']
        nan = next(i for i, r in enumerate(sqrt) if r != 'trap' and wc.is_nan(r, 'f64'))
        sqrt[nan] ^= 1 << 63
        fresh['compiler_sha256'] = '0' * 64
        self.assertEqual(wc.reobservation_errors(self.relation, record, fresh), [])
        fresh['results']['int_mix'][0] ^= 1
        self.assertTrue(any('int_mix' in e for e in wc.reobservation_errors(self.relation, record, fresh)))
        fresh['results']['int_mix'][0] ^= 1
        fresh['zig_version'] = '0.17.1'
        self.assertTrue(wc.reobservation_errors(self.relation, record, fresh))

    def test_illegal_cases_are_not_compared(self):
        entry = self.relation['kernels']['f64_to_i64']
        self.assertTrue(wc.illegal(entry, [0x7FF8000000000000], 17))
        self.assertFalse(wc.illegal(entry, [0x43E0000000000000], 17))  # 2^63: checked from 0.15.2
        self.assertTrue(wc.illegal(entry, [0x43E0000000000000], 14))
        self.assertFalse(wc.illegal(entry, [0xC3E0000000000000], 14))  # minInt(i64) fits

    def test_expect_language_is_closed(self):
        with self.assertRaises(ValueError):
            wc.evaluate("__import__('os').getpid()", wc.expect_env([], 32))
        self.assertEqual(wc.evaluate('NONE if a >= 2 ** bits else a', wc.expect_env([2 ** 32], 32)), wc.MASK64)

    def test_relabeled_native_theorem_fails(self):
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('pw_byte_count_wasm32'))
        claim['theorem'] = claim['theorem'].replace('_wasm32', '_x64')
        errors = self.check(relation)
        self.assertTrue(any('never relabeled' in e and 'x86_64-linux' in e for e in errors), errors)

    def test_relabeled_t02_theorem_fails(self):
        """A theorem about another fixture's native translation of the same function is refused."""
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('pw_byte_count_wasm32'))
        claim.update(theorem='PointerWidth.Proofs.byteCount_x64',
                     file='tests/roadmap/pointer-width/PointerWidth/Proofs.lean')
        errors = self.check(relation)
        self.assertTrue(any('never relabeled' in e and 'x86_64-linux' in e for e in errors), errors)

    def test_theorem_about_another_kernel_fails(self):
        """A theorem about the same target's module but another kernel is refused."""
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('pw_succ_wasm32'))
        claim['theorem'] = claim['theorem'].replace('pw_succ_wasm32', 'usize_bits_wasm32')
        errors = self.check(relation)
        self.assertTrue(any('does not state the generated pw_succ' in e for e in errors), errors)

    def test_theorem_of_another_namespace_fails(self):
        """The cited name's namespace is the one its file declares (no lookup by short name)."""
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('pw_succ_wasm32'))
        claim['theorem'] = claim['theorem'].replace('V0_17_1', 'V0_16_0')
        errors = self.check(relation)
        self.assertTrue(any('is not declared in' in e for e in errors), errors)

    def test_claim_about_x86_case_study_is_not_a_wasm_claim(self):
        relation = copy.deepcopy(self.relation)
        relation['claims'].append({'kernel': 'des_time_add32', 'target': 'wasm32-freestanding',
                                   'theorem': 'FlowTime.timestamp32_exact',
                                   'file': 'case-studies/flow-time/FlowTime/Proofs.lean'})
        self.assertTrue(any('des_time_add32' in e for e in self.check(relation)))

    def test_mixed_target_theorem_fails(self):
        relation = copy.deepcopy(self.relation)
        claim = next(c for c in relation['claims'] if c['theorem'].endswith('pw_byte_count_wasm32'))
        claim.update(theorem='PointerWidth.Proofs.byteCount_boundary',
                     file='tests/roadmap/pointer-width/PointerWidth/Proofs.lean')
        self.assertTrue(any('never relabeled' in e for e in self.check(relation)))


if __name__ == '__main__':
    unittest.main()
