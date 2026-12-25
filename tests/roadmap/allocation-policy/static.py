#!/usr/bin/env python3
"""Offline tests of mutation anchors and comparison accounting; never invokes compilers."""
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f'{name}.py')
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

MUTATIONS = module('mutations')
GEN = module('gen_cases')
# Every oracle and budget case: a side that drops them all would still agree on the rest.
REQUIRED = ('oracle-even-attempts', 'oracle-by-size', 'oracle-attempt-and-size', 'oracle-two-rules',
            'oracle-all', 'oracle-with-list-and-cap', 'budget-held', 'budget-released', 'budget-zero',
            'budget-and-oracle')

class PolicyChecks(unittest.TestCase):
    def test_mutants_change_exactly_one_real_boundary(self):
        original = (MUTATIONS.HARNESS / MUTATIONS.ALLOCATOR).read_text()
        for name in MUTATIONS.MUTANTS:
            mutant = MUTATIONS.mutated(original, name)
            self.assertNotEqual(original, mutant)
            before, after = MUTATIONS.MUTANTS[name]
            self.assertEqual(original.replace(before, after, 1), mutant)

    def test_missing_mutation_anchor_is_error(self):
        for name in MUTATIONS.MUTANTS:
            with self.assertRaises(ValueError):
                MUTATIONS.mutated('', name)

    def test_every_side_runs_every_oracle_and_budget_case(self):
        """The model (`AllocPolicy/Os.lean`), the native run (`native.zig`) and the harness
        self-test (`fixture.zig`) each run every case; the expected lines (which both runs must
        print exactly) hold twenty distinct cases."""
        for fixture in ('AllocPolicy/Os.lean', 'native.zig', 'fixture.zig'):
            source = (HERE / fixture).read_text()
            for case in REQUIRED:
                self.assertIn(f'"{case}"', source, fixture)
        names = [line.split()[1] for line in (HERE / 'expected-linux.txt').read_text().splitlines()
                 if line.startswith('policy ')]
        self.assertEqual(len(names), 20)
        self.assertEqual(len(set(names)), 20)
        self.assertLessEqual(set(REQUIRED), set(names))

    def test_lists_lines_cover_every_generated_case(self):
        names = [line.split()[1] for line in (HERE / 'expected-linux.txt').read_text().splitlines()
                 if line.startswith('lists ')]
        cases = len(GEN.FUNCTIONS) * GEN.PER_FUNCTION
        self.assertEqual(len(names), cases)
        self.assertEqual(len(set(names)), cases)

    def test_expected_lines_are_policy_or_lists(self):
        for line in (HERE / 'expected-linux.txt').read_text().splitlines():
            self.assertTrue(line.startswith(('policy ', 'lists ')), line)

    def test_oracle_and_budget_have_mutants(self):
        for name in ('ignore-failure-oracle', 'ignore-budget', 'budget-ignores-live-bytes',
                     'oracle-ignores-bytes-upper-bound'):
            self.assertIn(name, MUTATIONS.MUTANTS)

    def test_differential_inputs_carry_oracle_and_budget_policies(self):
        """The lists differential (scripts/diff.sh) runs each function under generated policy
        objects; the committed inputs hold them, with the fields the harness decodes."""
        fields = {'fail_at', 'failures', 'max_bytes', 'oracle', 'budget'}
        rule_fields = {'attempt_min', 'attempt_max', 'attempt_mod', 'attempt_rem', 'bytes_min', 'bytes_max'}
        for name in ('sumRange', 'dupe', 'dupeZLen', 'evens', 'listSum'):
            rows = [json.loads(line)['args'][0]
                    for line in (ROOT / f'tests/diff/lists/inputs/{name}.jsonl').read_text().splitlines()]
            policies = [row for row in rows if isinstance(row, dict)]
            self.assertGreaterEqual(len(policies), 40, name)
            self.assertTrue(any(p.get('oracle') for p in policies), name)
            self.assertTrue(any('budget' in p for p in policies), name)
            for policy in policies:
                self.assertLessEqual(set(policy), fields, name)
                for rule in policy.get('oracle', []):
                    self.assertLessEqual(set(rule), rule_fields, name)

    def test_differential_runs_large_requests_uncapped(self):
        """sumRange runs requests above the harness's 1 MiB cap under the model's default
        policy (`"max_bytes": null` on both sides), and one `4 * n` overflow (M03)."""
        rows = [json.loads(line)['args']
                for line in (ROOT / 'tests/diff/lists/inputs/sumRange.jsonl').read_text().splitlines()]
        large = [n for policy, n in rows if policy == {'max_bytes': None}]
        self.assertIn((1 << 18) + 1, large)
        self.assertIn(1 << 62, large)
        self.assertGreaterEqual(sum(1 << 18 < n <= 1 << 20 for n in large), 4)
        self.assertTrue(all(n <= 1 << 20 or 4 * n >= 1 << 64 for n in large))

    def test_gate_builds_imports_first(self):
        gate = (HERE / 'check.sh').read_text()
        build = gate.index('scripts/lean-deps.py --build tests/roadmap/allocation-policy')
        self.assertLess(build, gate.index('scripts/fixtures.py build AllocPolicy'))
        self.assertIn('AIR2LEAN_ALLOCATION_REPORT_DIR', gate)

    def test_gate_retranslates_the_differentials_allocator(self):
        """Both sides of the lists differential run `TestAllocator`: the model's side is its
        translation, compared byte for byte, and neither names the hand-written allocator."""
        gate = (HERE / 'check.sh').read_text()
        self.assertIn('cmp "$work/ListsEnvironment.lean" tests/diff/ListsEnvironment.lean', gate)
        for file in ('tests/diff/ListsEnvironment.lean', 'Proofs/Lists/Gen.lean'):
            self.assertFalse('Zig.Allocator' in (ROOT / file).read_text(), file)

    def test_fixtures_import_no_legacy_logic(self):
        for fixture in (HERE / 'AllocPolicy').glob('*.lean'):
            self.assertNotIn('ZigLean.Sep', fixture.read_text())

    def test_default_policy_has_no_cap(self):
        basic = (ROOT / 'ZigLean/Mem/Basic.lean').read_text()
        self.assertIn('maxBytes : Nat := unboundedAllocBytes', basic)

    def test_legacy_mutation_still_targets_fail_at(self):
        """`init` stores its `fail_at` argument where mutation (h) drops it."""
        source = (ROOT / 'tests/diff/ListsEnvironment.lean').read_text()
        init = source[source.index('\ndef init '):].split('\n\n')[0]
        self.assertEqual(init.count('Zig.store (α := Option (BitVec 64)) 8 i6 p1\n'), 1)
        self.assertIn('8 i6 none$', (ROOT / 'scripts/mutate.sh').read_text())

if __name__ == '__main__':
    unittest.main()
