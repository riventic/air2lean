#!/usr/bin/env python3
"""scripts/case-transition.py on synthetic trees: a missing golden case theorem or Open case
fails, a wrong import or a reference to the public copy fails, and the pending list only
shrinks. The real tree is checked by `scripts/case-transition.py check` (scripts/preflight.sh)."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("case_transition", ROOT / "scripts/case-transition.py")
ct = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ct)

HEX = "6c696e7578"  # "linux"
CASE = f"V0_17_1.H_{HEX}"
PROFILE = ('-- air2lean-profile: {"profile":{"target_triple":"x86_64-linux-gnu","zig_version":"0.17.1"}}\n'
           "import ZigLean\n")
THEOREM = "theorem t_spec (x : Nat) : x + 0 = x := by simp\n"


def theorem(name, ns, statement="(x : Nat) : x + 0 = x"):
    return f"namespace {ns}\ntheorem {name} {statement} := by simp\nend {ns}\n"


class Tree(unittest.TestCase):
    """One enrolled family `lists` (Open stream, theorem module Linked, 0.17.1 only) and one
    golden family `ex` (Gen stream, theorem module M, 0.17.1 only)."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for sibling in ("gen-integrity.py", "theorem-inventory.py"):
            vars_ = ct.sibling(sibling)
            patcher = mock.patch.dict(vars_, {"ROOT": self.root})
            patcher.start()
            self.addCleanup(patcher.stop)
        self.write("compatibility.json", json.dumps({"zig": {"versions": [{"version": "0.17.1"}]}}))
        # Open stream.
        self.write("examples/lists/lists.zig", "")
        self.write("examples/lists/all-cases", "")
        self.write("Proofs/Lists/Open.lean", PROFILE)
        self.write(f"Proofs/Lists/Open/{CASE.replace('.', '/')}/Gen.lean", PROFILE)
        self.write("Proofs/Lists/Linked.lean", "import Proofs.Lists.Open\n"
                   + theorem("sum_spec", "Lists.Linked"))
        self.write("Proofs/Lists/LinkedCases.lean", self.open_case())
        # Gen stream.
        self.write("examples/ex/ex.zig", "")
        self.write("examples/ex/all-cases", "")
        self.write("tests/golden/0.17.1/ex/Gen.lean", PROFILE)
        self.write("Proofs/Ex/Gen.lean", PROFILE)
        self.write(f"Proofs/Ex/Gen/{CASE.replace('.', '/')}/Gen.lean", PROFILE)
        self.write("Proofs/Ex/M.lean", "import Proofs.Ex.Gen\n" + theorem("t_spec", "Ex"))
        self.write("Proofs/Ex/MCases.lean", self.gen_case())
        self.write("assurance/theorem-list.json", json.dumps({"schema": 1, "scopes": [], "theorems": [
            {"name": "Lists.Linked.sum_spec", "module": "Proofs.Lists.Linked", "example": "lists",
             "scope": "sequential", "domain": "d", "gen": "Proofs/Lists/Open.lean"},
            {"name": "Ex.t_spec", "module": "Proofs.Ex.M", "example": "ex",
             "scope": "sequential", "domain": "d"}]}))
        self.write("assurance/case-transition.json", json.dumps({
            "open": {"lists": {"contracts": "OpenContracts", "modules": {"0.17.1": ["Linked"]}}},
            "pending": []}))

    def write(self, path, text):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def open_case(self, imports=None, body=None, opens=None):
        imports = imports or [f"Proofs.Lists.Open.{CASE}.Gen"]
        opens = f"open Lists.Open.{CASE}\n" if opens is None else opens
        body = body or theorem("sum_spec", f"Lists.OpenContracts.{CASE}.Linked")
        return ("".join(f"import {m}\n" for m in imports)
                + f"namespace Lists.OpenContracts.{CASE}.Linked\n{opens}end Lists.OpenContracts.{CASE}.Linked\n"
                + body)

    def gen_case(self, imports=None, body=None):
        imports = imports or [f"Proofs.Ex.Gen.{CASE}.Gen"]
        body = body or theorem("t_spec", f"Ex.CaseContracts.{CASE}")
        return "".join(f"import {m}\n" for m in imports) + body

    def errors(self, pending=()):
        data = json.loads((self.root / ct.DATA).read_text())
        data["pending"] = sorted(pending)
        self.write(ct.DATA, json.dumps(data))
        with mock.patch.object(ct, "base_pending", return_value=None):
            return ct.check(self.root)

    def pending_now(self):
        return [k for k, (built, _) in ct.compare(self.root)["cells"].items() if not built]


class Check(Tree):
    def test_complete_tree_passes(self):
        self.assertEqual(self.errors(), [])

    def test_missing_open_case_module_fails_with_gen_cases_built(self):
        (self.root / "Proofs/Lists/LinkedCases.lean").unlink()
        errors = self.errors()
        self.assertEqual(len(errors), 1)
        self.assertIn("Open:lists:Linked:0.17.1:linux: missing", errors[0])

    def test_missing_open_case_theorem_fails(self):
        self.write("Proofs/Lists/LinkedCases.lean", self.open_case(body="-- no theorem\n"))
        self.assertTrue(any("no case theorem Lists.OpenContracts" in e for e in self.errors()))

    def test_open_case_with_weakened_statement_fails(self):
        self.write("Proofs/Lists/LinkedCases.lean",
                   self.open_case(body=theorem("sum_spec", f"Lists.OpenContracts.{CASE}.Linked", "(x : Nat) : True")))
        self.assertTrue(any("does not have the public statement" in e for e in self.errors()))

    def test_open_case_importing_wrong_translation_fails(self):
        self.write(f"Proofs/Lists/Open/V0_16_0/H_{HEX}/Gen.lean", PROFILE)
        self.write("Proofs/Lists/LinkedCases.lean",
                   self.open_case(imports=[f"Proofs.Lists.Open.V0_16_0.H_{HEX}.Gen"]))
        self.assertTrue(any("does not import Proofs.Lists.Open.V0_17_1" in e for e in self.errors()))

    def test_open_case_importing_public_copy_fails(self):
        self.write("Proofs/Lists/LinkedCases.lean",
                   self.open_case(imports=[f"Proofs.Lists.Open.{CASE}.Gen", "Proofs.Lists.Open"]))
        self.assertTrue(any("imports the public translation" in e for e in self.errors()))

    def test_open_case_referring_to_public_or_other_case_fails(self):
        for reference in ("open Lists.Open", f"open Lists.Open.{CASE}\nopen Lists.Open.V0_16_0.H_{HEX}"):
            with self.subTest(reference):
                self.write("Proofs/Lists/LinkedCases.lean", self.open_case(opens=reference + "\n"))
                self.assertTrue(any("not its own translation" in e for e in self.errors()))

    def test_open_case_not_opening_its_translation_fails(self):
        self.write("Proofs/Lists/LinkedCases.lean", self.open_case(opens=""))
        self.assertTrue(any("does not open its own translation" in e for e in self.errors()))

    def test_open_version_without_matrix_row_fails(self):
        self.write("compatibility.json",
                   json.dumps({"zig": {"versions": [{"version": "0.17.1"}, {"version": "0.14.1"}]}}))
        with self.assertRaisesRegex(ValueError, "0.14.1: Open translation without a declared matrix row"):
            self.errors()

    def test_deleted_golden_case_theorem_falls_back_to_swap_and_fails(self):
        (self.root / "Proofs/Ex/MCases.lean").unlink()
        errors = self.errors()
        self.assertEqual(len(errors), 1)
        self.assertIn("Gen:Proofs.Ex.M:0.17.1:linux: missing", errors[0])

    def test_golden_case_theorem_with_other_case_reference_fails(self):
        other = f"Ex.Gen.V0_14_1.H_{HEX}"
        self.write("Proofs/Ex/MCases.lean", self.gen_case(
            body=f"namespace Ex.CaseContracts.{CASE}\nopen {other}\nend Ex.CaseContracts.{CASE}\n"
                 + theorem("t_spec", f"Ex.CaseContracts.{CASE}")))
        self.assertTrue(any("not its own translation" in e for e in self.errors()))


class Pending(Tree):
    def test_pending_cell_not_yet_built_passes(self):
        (self.root / "Proofs/Lists/LinkedCases.lean").unlink()
        self.assertEqual(self.errors(["Open:lists:Linked:0.17.1:linux"]), [])

    def test_built_cell_must_leave_pending(self):
        errors = self.errors(["Open:lists:Linked:0.17.1:linux"])
        self.assertEqual(len(errors), 1)
        self.assertIn("built; remove it from pending", errors[0])

    def test_unknown_pending_cell_fails(self):
        self.assertTrue(any("not a cell" in e for e in self.errors(["Open:lists:Policy:0.17.1:linux"])))

    def test_pending_cannot_grow_past_the_base(self):
        (self.root / "Proofs/Lists/LinkedCases.lean").unlink()
        data = json.loads((self.root / ct.DATA).read_text())
        data["pending"] = ["Open:lists:Linked:0.17.1:linux"]
        self.write(ct.DATA, json.dumps(data))
        with mock.patch.object(ct, "base_pending", return_value=set()):
            errors = ct.check(self.root)
        self.assertEqual(len(errors), 1)
        self.assertIn("the list only shrinks", errors[0])
        with mock.patch.object(ct, "base_pending", return_value={"Open:lists:Linked:0.17.1:linux"}):
            self.assertEqual(ct.check(self.root), [])

    def test_report_names_missing_cells(self):
        (self.root / "Proofs/Lists/LinkedCases.lean").unlink()
        text = ct.render(ct.compare(self.root), show_all=False)
        self.assertIn("Open\tlists\t0.17.1\tlinux\tLinkedCases\tmissing", text)
        self.assertNotIn("\tbuilt\t", text)


class RealTree(unittest.TestCase):
    def test_repository_state_is_consistent(self):
        """The committed matrix and pending list agree with the tree (without the ratchet)."""
        with mock.patch.object(ct, "base_pending", return_value=None):
            self.assertEqual(ct.check(ROOT), [])


if __name__ == "__main__":
    unittest.main()
