#!/usr/bin/env python3
"""scripts/negative-scope.py: which section variables a `fail_if_success` block can see."""
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('negative_scope', ROOT / 'scripts/negative-scope.py')
NS = importlib.util.module_from_spec(spec)
spec.loader.exec_module(NS)

HEAD = 'namespace A\nvariable {T : Type} (P : Proto T) (k : Nat)\n\n'
BODY = 'theorem t : True := by\n  fail_if_success\n    have : P.WP k := by fsym\n  trivial\n'


def found(source):
    return [missing for _, missing in NS.findings(source)]


class NegativeScope(unittest.TestCase):
    def test_variables_absent_from_the_statement(self):
        self.assertEqual(found(HEAD + BODY), [['P', 'k']])
        self.assertEqual(NS.findings(HEAD + BODY)[0][0], 4)

    def test_examples_and_definitions_have_every_variable_they_use(self):
        for head in ('example : True', 'def d : True'):
            self.assertEqual(found(HEAD + BODY.replace('theorem t : True', head)), [])
        self.assertEqual(found(HEAD + '@[simp] private ' + BODY), [['P', 'k']])

    def test_include(self):
        self.assertEqual(found(HEAD + 'include P k in\n/-- Doc. -/\n' + BODY), [])
        self.assertEqual(found(HEAD + 'include P k\n\n' + BODY), [])
        self.assertEqual(found(HEAD + 'include P k in\n' + BODY + BODY), [['P', 'k']])

    def test_an_included_hypothesis_brings_its_type(self):
        head = 'variable (G : Nat → Res) (m : Mem) (n : Nat)\n  (hi : (proto (C G) (upd (f (g m)) 0)).inv m)\ninclude hi\n\n'
        self.assertEqual(found(head + BODY.replace('P.WP k', 'P.WP G m')), [])
        self.assertEqual(found(head + BODY.replace('P.WP k', 'P.WP G m n')), [['n']])

    def test_the_statement_and_its_dependencies(self):
        self.assertEqual(found(HEAD + BODY.replace(': True', '(h : P.ok k) : True')), [])
        self.assertEqual(found(HEAD + 'theorem t (h : P.ok) : True := by\n  fail_if_success exact (x : T)\n'), [])

    def test_names_the_proof_binds(self):
        self.assertEqual(found(HEAD + 'theorem t : True := by\n  fail_if_success\n'
                                      '    have : ∀ (P : Nat) k, P = k := fun P k => rfl\n  trivial\n'), [])

    def test_ended_section_and_no_negative_test(self):
        self.assertEqual(found(HEAD + 'end A\n' + BODY), [])
        self.assertEqual(found(HEAD + '-- a `fail_if_success` in a comment\ntheorem t : True := by\n  exact P\n'), [])


if __name__ == '__main__':
    unittest.main()
