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
        original = (ROOT / 'tests/diff/common.zig').read_text()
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
        self.assertLess(build, gate.index('lake env lean --run tests/roadmap/allocation-policy/Oracle.lean'))
        self.assertIn('AIR2LEAN_ALLOCATION_REPORT_DIR', gate)

    def test_fixtures_import_no_legacy_logic(self):
        for fixture in ('Oracle.lean', *(p.relative_to(HERE) for p in (HERE / 'AllocPolicy').glob('*.lean'))):
            self.assertNotIn('ZigLean.Sep', (HERE / fixture).read_text())

    def test_gate_runs_general_policy_checks(self):
        oracle = (HERE / 'Oracle.lean').read_text()
        for case in ('oracle-even-indices', 'list-as-oracle', 'budget', 'default-uncapped',
                     'harness-cap', 'large-dupe', 'append-loop-several-failures'):
            self.assertIn(case, oracle)

    def test_rawalloc_consults_general_oracle(self):
        source = (ROOT / 'ZigLean/Mem/Alloc.lean').read_text()
        self.assertIn('  if m.oracleDenies n then return none', source)
        basic = (ROOT / 'ZigLean/Mem/Basic.lean').read_text()
        self.assertIn('maxBytes : Nat := unboundedAllocBytes', basic)

    def test_legacy_mutation_still_targets_fail_at(self):
        source = (ROOT / 'scripts/mutate.sh').read_text()
        self.assertIn('if m.allocPolicy.maxBytes < n ∨ m.allocs ∈ m.allocPolicy.failures then return none', source)
        self.assertIn('if m.failAt = some m.allocs ∨ m.allocPolicy.maxBytes < n ∨ m.allocs ∈ m.allocPolicy.failures then return none', source)

if __name__ == '__main__':
    unittest.main()
