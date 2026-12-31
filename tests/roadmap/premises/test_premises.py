#!/usr/bin/env python3
"""D03 premise reference regressions: the real index and synthetic fail-closed fixtures."""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest import mock

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("premises", ROOT / "scripts/premises.py")
premises = importlib.util.module_from_spec(SPEC)
sys.modules["premises"] = premises
SPEC.loader.exec_module(premises)
MARKERS_SPEC = importlib.util.spec_from_file_location("premise_markers", ROOT / "scripts/premise_markers.py")
markers = importlib.util.module_from_spec(MARKERS_SPEC)
MARKERS_SPEC.loader.exec_module(markers)

CATALOG = """\
# Fixture premises

{entries}

## Reports

| Report | Premises |
|---|---|
| Fixture audit | TRU-01 |
"""

ENTRY = """\
<a id="{lower}"></a>
### {pid} — {title}

- Kind: trusted.
- Statement: fixture premise {pid}.
- Derived from: fixture rules.
- Sources: [fixture](fixture.md).
"""

TITLES = {"PRF-01": "Legacy", "PRF-02": "Recorded", "PRF-03": "Gate", "ASM-01": "Opaque asm",
          "ASM-02": "Asm hypothesis", "THR-01": "Scheduler", "SEM-01": "Semantics",
          "EXT-02": "Axiom", "TRU-01": "Kernel", "TRU-02": "Translator",
          "ALC-08": "Caller allocator", "IOM-01": "Caller Io", "ORD-06": "Memory-model adequacy",
          "MTH-05": "No libc", "SCH-01": "Weak fairness"}

PROFILE = ('-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee",'
           '"profile":{"name":"abi64-le-v1","schema":12}}\n')


def fixture_config():
    return {
        "schema_version": 1, "catalog": "docs/premises.md", "index": "docs/premise-index.md",
        "universal": ["TRU-01"], "theorem_roots": ["Proofs"], "import_roots": [],
        "excluded": {"Proofs/Bad/": "negative fixture"},
        "generated_imports": {},
        "generated_premises": ["TRU-02"],
        "generated_markers": {"ALC-08": "allocator parameter", "IOM-01": "Io parameter"},
        "profiles": {"absent": "PRF-01", "legacy-abi64-le": "PRF-01", "abi64-le-v1": "PRF-02",
                     "gate-time": "PRF-03"},
        "float_semantics": {"ieee": []}, "admissions": {"no-libc": ["MTH-05"]},
        "source_axiom": ["EXT-02"],
        "runtime_modules": {"ZigLean.Basic": ["SEM-01"], "ZigLean.Sched": ["THR-01"]},
        "rules": [{"premise": "ASM-01", "scope": "closure", "pattern": "(?:^|\\.)airAsm_[0-9]+$"},
                  {"premise": "ASM-02", "scope": "statement", "pattern": "(?:^|\\.)airAsm_[0-9]+$"},
                  {"premise": "SCH-01", "scope": "closure", "pattern": "(?:^|\\.)WeakFair(?:\\.|$)"}],
        "fairness": {"head": "EventuallyReturnsUnder", "premises": ["SCH-01"]},
        "implies": {"ASM-02": ["ASM-01"], "TRU-02": ["SEM-01"], "THR-01": ["ORD-06"]},
        "target_qualified": ["memory_model"],
        "memory_model": {"premise": "ORD-06", "concurrency": ["THR-01"],
                         "unrecorded": "fixture: the qualified targets only",
                         "targets": {"x86_64-linux": {"hardware": "x86-TSO", "argument": "fixture",
                                                      "evidence": ["ZigLean/Sched.lean"]}},
                         "unqualified": {"wasm32-freestanding": "fixture"}},
    }


class Fixture:
    def __init__(self, directory: Path):
        self.root = directory
        self.config = fixture_config()
        self.titles = dict(TITLES)
        self.files = {
            "ZigLean/Basic.lean": """\
                namespace Zig
                def Result (α : Type) := Option α
                def add (a b : Nat) : Result Nat := some (a + b)
                end Zig
                """,
            "ZigLean/Sched.lean": """\
                import ZigLean.Basic
                namespace Zig.Sched
                def run (n : Nat) : Nat := n
                end Zig.Sched
                """,
            "Proofs/Asm/Gen.lean": """\
                import ZigLean.Basic
                namespace Asm
                opaque airAsm_17 (x : Nat) : Nat
                def wrap (x : Nat) : Zig.Result Nat := some (airAsm_17 x)
                def plain (x : Nat) : Zig.Result Nat := Zig.add x 1
                end Asm
                """,
            "Proofs/Asm/Proofs.lean": """\
                import Proofs.Asm.Gen
                open Asm
                -- wrap uses airAsm_17 and Sched.run, but comments are not dependencies.
                theorem wrap_spec (h : ∀ x, airAsm_17 x = x) (x : Nat) : wrap x = some x := by
                  simp [wrap, h]
                theorem plain_spec (x : Nat) : plain x = some (x + 1) := rfl
                theorem pure_fact (n : Nat) : n + 0 = n := rfl
                theorem via_helper (x : Nat) : True := by
                  have := plain_spec x
                  trivial
                example : 1 + 1 = 2 := rfl
                """,
            "Proofs/Conc/Proofs.lean": """\
                import ZigLean.Sched
                open Zig
                theorem run_id (n : Nat) : Sched.run n = n := rfl
                """,
            "Proofs/Bad/Proofs.lean": """\
                axiom bad : False
                theorem uses_bad : False := bad
                """,
        }

    def write(self):
        for rel, text in self.files.items():
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(textwrap.dedent(text))
        (self.root / "assurance").mkdir(exist_ok=True)
        (self.root / "assurance/premises.json").write_text(json.dumps(self.config, indent=2))
        entries = "\n".join(ENTRY.format(lower=p.lower(), pid=p, title=t) for p, t in self.titles.items())
        (self.root / "docs").mkdir(exist_ok=True)
        (self.root / "docs/premises.md").write_text(CATALOG.format(entries=entries))

    def check(self, write=False):
        self.write()
        return premises.check(self.root, write=write)


class FixtureTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.fixture = Fixture(Path(self.temp.name))

    def tearDown(self):
        self.temp.cleanup()

    def written(self):
        errors, entries = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        return {e["theorem"]: e for e in entries}

    def test_negative_control_states_no_theorem(self):
        """A file that Lean must reject is out of the index, and its entry names its theorems' errors."""
        control = "Proofs/Asm/Neg.lean"
        self.fixture.files[control] = "import Proofs.Asm.Proofs\ntheorem beyond (x : Nat) : wrap x = none := by\n  simp\n"
        self.assertIn("beyond", self.written())
        listed = {control: {"reason": "beyond the contract", "fails": {"beyond": ["⊢ False"]}}}

        def errors():
            self.fixture.write()
            (self.fixture.root / "assurance/lean-files.json").write_text(json.dumps({"reject": listed}))
            return premises.check(self.fixture.root, write=True)[0]
        self.assertEqual(errors(), [])
        self.assertNotIn("beyond", self.written())
        where = f"assurance/lean-files.json: {control}"
        entry = listed[control]
        for fails in ({}, {"beyond": []}, {"beyond": [" "]}, {"beyond": "⊢ False"}, ["beyond"]):
            listed[control] = {**entry, "fails": fails}
            self.assertIn(errors(), ([f"{where} needs a reason and, in fails, the error texts of each theorem"],
                                     [f"{where} gives the errors of , but the file states beyond"]))
        listed[control] = {**entry, "reason": ""}
        self.assertEqual(errors(), [f"{where} needs a reason and, in fails, the error texts of each theorem"])
        # A theorem more or less than listed: none passes unseen, none is listed that is gone.
        listed[control] = {**entry, "fails": {**entry["fails"], "gone": ["⊢ False"]}}
        self.assertEqual(errors(), [f"{where} gives the errors of beyond, gone, but the file states beyond"])
        listed[control] = entry
        self.fixture.files[control] += "example : True := trivial\n"
        self.assertEqual(errors(), [f"{where} gives the errors of beyond, but the file states beyond, example"])
        for stale in ("Proofs/Asm/Gone.lean", "Proofs/Bad/Proofs.lean"):  # no file; an excluded one
            listed.clear()
            listed[stale] = entry
            self.assertEqual(errors(), [f"assurance/lean-files.json: {stale} is no source of the theorem universe"])

    def test_mechanical_derivation(self):
        entries = self.written()
        wrap = entries["wrap_spec"]["premises"]
        self.assertEqual(wrap, ["PRF-01", "ASM-01", "ASM-02", "SEM-01", "TRU-01", "TRU-02"])
        # Transitively through a generated function, not through the statement.
        self.assertEqual(entries["plain_spec"]["premises"], ["PRF-01", "SEM-01", "TRU-01", "TRU-02"])
        self.assertEqual(entries["via_helper"]["premises"], ["PRF-01", "SEM-01", "TRU-01", "TRU-02"])
        self.assertEqual(entries["pure_fact"]["premises"], ["TRU-01"])
        self.assertEqual(entries["example@L11"]["premises"], ["TRU-01"])
        self.assertEqual(entries["run_id"]["premises"], ["THR-01", "ORD-06", "SEM-01", "TRU-01"])
        self.assertNotIn("uses_bad", entries, "excluded fixtures are not indexed")
        self.assertEqual(premises.check(self.fixture.root)[0], [])

    def test_statement_rule_ignores_proof_and_comments(self):
        self.fixture.files["Proofs/Asm/Proofs.lean"] = """\
            import Proofs.Asm.Gen
            open Asm
            /- airAsm_17 in a block comment -/
            theorem body_only (x : Nat) : True := by
              have := airAsm_17 x -- airAsm_17
              trivial
            """
        entries = self.written()
        self.assertIn("ASM-01", entries["body_only"]["premises"])
        self.assertNotIn("ASM-02", entries["body_only"]["premises"])
        self.assertEqual(entries["body_only"]["via"]["ASM-01"], ["closure token Asm.airAsm_17"])

    def test_tactic_applies_runtime_modules(self):
        """A tactic token reaches the runtime modules its lemmas live in (`tactic_modules`)."""
        self.fixture.files["Proofs/Tac/Proofs.lean"] = """\
            import ZigLean.Sched
            theorem by_tactic : True := by fsym
            theorem by_hand : True := trivial
            """
        self.fixture.config["tactic_modules"] = {"fsym": ["ZigLean.Sched"]}
        entries = self.written()
        self.assertEqual(entries["by_tactic"]["premises"], ["THR-01", "ORD-06", "SEM-01", "TRU-01"])
        self.assertEqual(entries["by_tactic"]["via"]["THR-01"], ["runtime module ZigLean.Sched"])
        self.assertEqual(entries["by_hand"]["premises"], ["TRU-01"])
        self.fixture.config["tactic_modules"] = {"fsym": ["ZigLean.Missing"]}
        self.assertIn("tactic_modules.fsym names ZigLean.Missing, which is not a mapped runtime module",
                      self.fixture.check()[0])

    def test_runtime_source_fallback_includes_hidden_declaration_tokens(self):
        self.fixture.files["ZigLean/Basic.lean"] = """\
            namespace Zig
            def Result (α : Type) := Option α
            def add (a b : Nat) : Result Nat := some (a + b)
            def exposes (x : Nat) : Nat := airAsm_5 x
            inductive Err where
              | airAsm_6
            end Zig
            """
        self.fixture.files["Proofs/Unf/Proofs.lean"] = """\
            import ZigLean.Basic
            theorem unfolds : True := by simp only [Zig.exposes]
            theorem only_calls (x : Nat) : Zig.add x 1 = Zig.add x 1 := rfl
            theorem names_type (e : Zig.Err) : e = e := rfl
            theorem cases_type (e : Zig.Err) : True := by cases e <;> trivial
            def wraps (x : Nat) : Nat := Zig.exposes x
            theorem applies_in_def : wraps 1 = wraps 1 := rfl
            theorem applies_in_statement : Zig.exposes 1 = Zig.exposes 1 := rfl
            """
        entries = self.written()
        for name in ("unfolds", "only_calls", "names_type", "cases_type",
                     "applies_in_def", "applies_in_statement"):
            self.assertEqual(entries[name]["via"]["ASM-01"],
                             ["closure token airAsm_5 (source runtime fallback ZigLean.Basic)"])
            self.assertNotIn("ASM-02", entries[name]["premises"], "runtime source is not the theorem statement")
        self.assertNotIn("ASM-01", entries["pure_fact"]["premises"], "an unused import is not a runtime dependency")

    def test_runtime_result_case_includes_unmentioned_constructor(self):
        self.fixture.files["ZigLean/Basic.lean"] = """\
            namespace Zig
            inductive Err where
              | safe
              | airAsm_6
            abbrev Checked (α : Type) := Except Err α
            end Zig
            """
        self.fixture.files["ZigLean/Unused.lean"] = "def airAsm_1 : Nat := 0\n"
        self.fixture.config["runtime_modules"]["ZigLean.Unused"] = []
        self.fixture.files["Proofs/Result/Proofs.lean"] = """\
            import ZigLean.Basic
            import ZigLean.Unused
            theorem result_case (r : Zig.Checked Nat) :
                (match r with | .error .safe => true | _ => false) = true → r = .error .safe := by
              intro h
              split at h
              · rfl
              · cases h
            theorem import_only : True := trivial
            """
        entries = self.written()
        self.assertEqual(entries["result_case"]["via"]["ASM-01"],
                         ["closure token airAsm_6 (source runtime fallback ZigLean.Basic)"])
        self.assertNotIn("ASM-02", entries["result_case"]["premises"])
        self.assertNotIn("ASM-01", entries["import_only"]["premises"])

    def test_extern_binding_premise(self):
        """A model binding's extern premise follows the use of one of its declarations."""
        binding = {"symbol": "extern:ext_visit", "trust": "assumed", "proof": None, "implementation": "Model.visit",
                   "contract": "Model.contract", "extern": {"library": None, "premise": "EXT-03"}}
        self.fixture.titles["EXT-03"] = "Extern"
        self.fixture.config["implies"]["EXT-03"] = ["SEM-01"]
        self.fixture.files["Proofs/Ext/Gen.lean"] = (
            PROFILE + "-- air2lean-models: " + json.dumps({"schema": 1, "assumptions": [], "bindings": [binding]})
            + "\nnamespace Ext\naxiom air2lean_model_0_evidence : True\ndef other : Nat := 1\nend Ext\n")
        self.fixture.files["Proofs/Ext/Proofs.lean"] = """\
            import Proofs.Ext.Gen
            theorem uses_evidence : True := Ext.air2lean_model_0_evidence
            theorem uses_other : Ext.other = 1 := rfl
            """
        entries = self.written()
        self.assertIn("EXT-03", entries["uses_evidence"]["premises"])
        self.assertNotIn("EXT-03", entries["uses_other"]["premises"])

    def test_implicit_dependencies(self):
        """Field notation on typed binders, unique `.ctor` names and instances resolve in source."""
        self.fixture.files["ZigLean/Basic.lean"] += """\
            namespace Zig
            class Enc (α : Type) where size : Nat
            def Tid := Nat
            end Zig
            """
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig.Sched
            def run (n : Nat) : Nat := n
            structure Box where n : Nat
            def Box.get (b : Box) : Nat := b.n
            inductive Mode where | strict | lax
            inductive Phase where | done
            instance : Zig.Enc Zig.Tid where size := 8
            end Zig.Sched
            """
        self.fixture.files["Proofs/Conc/Field.lean"] = """\
            import ZigLean.Sched
            inductive Local where | done
            theorem field_binder (b : Zig.Sched.Box) : b.get = b.get := rfl
            section
            variable (c : Zig.Sched.Box)
            theorem field_variable : c.get = c.get := rfl
            end
            theorem field_unbound : x.get = x.get := rfl
            structure Holder where n : Nat
            def Holder.run (h : Holder) : Nat := Zig.Sched.run h.n
            def holder0 : Holder := ⟨0⟩
            theorem field_constant : holder0.run = holder0.run := rfl
            theorem dot_unique : True := by have := (.lax, 1); trivial
            theorem dot_ambiguous : True := by have := (.done, 1); trivial
            open Zig in
            theorem instance_used : Enc.size Tid = 8 := rfl
            open Zig in
            theorem instance_unused : Enc.size Nat = 8 := rfl
            """
        entries = self.written()
        for name in ("field_binder", "field_variable", "field_constant", "dot_unique", "instance_used"):
            self.assertIn("THR-01", entries[name]["premises"], name)
        for name in ("field_unbound", "dot_ambiguous", "instance_unused"):
            self.assertNotIn("THR-01", entries[name]["premises"], name)
        self.assertIn("SEM-01", entries["instance_unused"]["premises"])

    def test_ambient_variable_type_arguments_reach_the_source_closure(self):
        self.fixture.files["Proofs/Ambient/Gen.lean"] = "namespace Ambient\ndef target : Nat := 1\nend Ambient\n"
        self.fixture.files["Proofs/Ambient/Proofs.lean"] = """\
            import Proofs.Ambient.Gen
            namespace Ambient
            structure Proto (n : Nat) where value : Nat
            section
            variable (P : Proto target)
            theorem ambient : P.value = P.value := rfl
            end
            theorem outside : True := trivial
            end Ambient
            """
        entries = self.written()
        self.assertIn("TRU-02", entries["Ambient.ambient"]["premises"])
        self.assertNotIn("TRU-02", entries["Ambient.outside"]["premises"])

    def test_nested_field_result_type_reaches_runtime_rule(self):
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig.Sched
            structure Word where value : Nat
            def Word.In (w : Word) : Prop := True
            end Zig.Sched
            """
        self.fixture.files["Proofs/Field/Proofs.lean"] = """\
            import ZigLean.Sched
            structure Layout where value : Nat
            def Layout.word (lo : Layout) : Zig.Sched.Word := ⟨lo.value⟩
            theorem nested (lo : Layout) : lo.word.In := trivial
            """
        entries = self.written()
        self.assertIn("THR-01", entries["nested"]["premises"])

    def test_root_qualified_reference_reaches_the_closure(self):
        # `_root_.run_id` inside a namespace names the root theorem; its premises are inherited
        # even though neither the statement nor the theorem's own name mentions it.
        self.fixture.files["Proofs/Pin/Proofs.lean"] = """\
            import Proofs.Conc.Proofs
            namespace Pin
            theorem pinned (n : Nat) : True := (fun _ => trivial) (_root_.run_id n)
            end Pin
            """
        entries = self.written()
        self.assertIn("THR-01", entries["Pin.pinned"]["premises"])

    def test_runtime_source_fallback_includes_transitive_imports(self):
        self.fixture.files["ZigLean/Low.lean"] = "def lowLevel := 0\n"
        self.fixture.files["ZigLean/Middle.lean"] = "import ZigLean.Low\ndef middle := lowLevel\n"
        self.fixture.files["ZigLean/Sched.lean"] = "import ZigLean.Middle\nnamespace Zig.Sched\ndef run (n : Nat) := n\nend Zig.Sched\n"
        self.fixture.config['runtime_modules'].update({'ZigLean.Low': ['ASM-02'], 'ZigLean.Middle': []})
        entries = self.written()
        self.assertIn('ASM-02', entries['run_id']['premises'])
        self.assertIn('THR-01', entries['run_id']['premises'])
        self.assertEqual(entries['pure_fact']['premises'], ['TRU-01'])

    # The rows of a registry whose translation is made at gate time (`gate_import`).
    REGISTRY = {"schema": 1, "models": [
        {"symbol": "extern:host_run", "import": "ZigLean.Sched", "implementation": "Zig.Sched.run",
         "contract": "Zig.Sched.contract", "proof": "Zig.Sched.evidence", "trust": "proved",
         "extern": {"premise": "EXT-03"}},
        {"symbol": "os.assumed", "import": "ZigLean.Sched", "implementation": "Zig.Sched.other",
         "contract": "Zig.Sched.contract", "trust": "assumed"}],
        "interfaces": [{"interface": "std.Io", "struct": "Io.VTable", "contract": "Zig.Impl", "premise": "EXT-05"}]}

    def gate_import(self):
        """`Fresh.Gen`, made at gate time from `fresh/registry.json`, and `Plain.Gen`, which binds nothing."""
        self.fixture.titles |= {"EXT-02": "Axiom", "EXT-03": "Extern", "EXT-05": "Interface"}
        self.fixture.config["implies"] |= {"EXT-03": ["SEM-01"], "EXT-05": ["SEM-01"]}
        self.fixture.config["generated_imports"] = {
            "Fresh.Gen": {"source": "fresh/check.sh", "registry": "fresh/registry.json"}, "Plain.Gen": "plain/check.sh"}
        self.fixture.files["fresh/registry.json"] = json.dumps(self.REGISTRY)
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig.Sched
            def run (n : Nat) : Nat := n
            def other (n : Nat) : Nat := n
            def contract : Prop := True
            theorem evidence : contract := trivial
            end Zig.Sched
            """
        self.fixture.files["Proofs/Fresh/Proofs.lean"] = """\
            import Fresh.Gen
            theorem fresh_spec : True := trivial
            """
        self.fixture.files["Proofs/Fresh/Client.lean"] = """\
            import Proofs.Fresh.Proofs
            theorem client_spec : True := trivial
            """
        self.fixture.files["Proofs/Plain/Proofs.lean"] = """\
            import Plain.Gen
            theorem unbound_spec : True := trivial
            """

    def test_gate_import_carries_its_registry(self):
        """The rows that a gate-time translation binds reach every theorem that sees the module."""
        self.gate_import()
        entries = self.written()
        for name in ("fresh_spec", "client_spec"):
            via = entries[name]["via"]
            self.assertEqual(via["EXT-03"], ["gate-time import Fresh.Gen (fresh/registry.json binds extern:host_run)"])
            self.assertEqual(via["EXT-05"], ["gate-time import Fresh.Gen (fresh/registry.json binds "
                                             "std.Io (Io.VTable, contract Zig.Impl))"])
            self.assertEqual(via["THR-01"], ["runtime module ZigLean.Sched"])
            self.assertIn("PRF-03", via)
            self.assertEqual(via["EXT-02"],
                             ["gate-time import Fresh.Gen (fresh/registry.json binds os.assumed, assumed)"])
        self.assertEqual(entries["unbound_spec"]["premises"], ["PRF-03", "SEM-01", "TRU-01", "TRU-02"])

    def test_gate_import_fails_closed(self):
        def errors(change):
            self.fixture = Fixture(Path(self.temp.name))
            self.gate_import()
            change(self.fixture)
            return self.fixture.check(write=True)[0]

        def registry(text):
            return lambda fixture: fixture.files.update({"fresh/registry.json": text})

        fresh = json.dumps(self.REGISTRY)
        self.assertEqual(errors(lambda fixture: None), [])
        self.assertIn("generated_imports names Gone.Gen, which no file imports as a gate-time module",
                      errors(lambda f: f.config["generated_imports"].update({"Gone.Gen": "gone/check.sh"})))
        self.assertIn("fresh/registry.json: import Model is unresolved from Proofs/Fresh/Proofs.lean",
                      errors(registry(fresh.replace("ZigLean.Sched", "Model"))))
        self.assertIn("fresh/registry.json: extern:host_run is bound to Zig.Sched.gone, which no file declares",
                      errors(registry(fresh.replace("Zig.Sched.run", "Zig.Sched.gone"))))
        self.assertIn("Proofs/Fresh/Proofs.lean: fresh_spec uses undefined premise EXT-04",
                      errors(registry(fresh.replace("EXT-03", "EXT-04"))))
        for changed, reason in (({"models": [], "interfaces": []}, "binds nothing"), ({"schema": 2}, "not a model registry"),
                                ({"models": {}}, "not a model registry")):
            with self.assertRaisesRegex(ValueError, f"fresh/registry.json: {reason}"):
                errors(registry(json.dumps({**self.REGISTRY, **changed})))
        for entry in ("", {"source": "x"}, {"source": "x", "registry": "y", "premises": ["EXT-03"]},
                      {"source": "x", "like": "y"}, {"source": "x", "like": []}, {"source": "x", "registry": ["y"]}):
            with self.assertRaisesRegex(ValueError, "generated_imports.Fresh.Gen needs its source"):
                errors(lambda f: f.config["generated_imports"].update({"Fresh.Gen": entry}))

    def test_gate_import_like_a_committed_translation(self):
        """`like` shows what the body of a gate-time translation brings; the profile stays PRF-03."""
        self.gate_import()
        config = self.fixture.config["generated_imports"]
        config["Plain.Gen"] = {"source": "plain/check.sh", "like": ["Proofs/Asm/Gen.lean"]}
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"correspondence"', '"admission":"no-libc","correspondence"') + textwrap.dedent(
            self.fixture.files["Proofs/Asm/Gen.lean"]).replace(
            "def plain", '-- air2lean-premises: {"IOM-01":[0]}\ndef plain')
        entries = self.written()
        self.assertEqual(entries["unbound_spec"]["premises"],
                         ["PRF-03", "IOM-01", "MTH-05", "ASM-01", "SEM-01", "TRU-01", "TRU-02"])
        self.assertEqual(entries["unbound_spec"]["via"]["MTH-05"], ["gate-time import like Proofs/Asm/Gen.lean"])
        self.assertNotIn("IOM-01", entries["fresh_spec"]["premises"])
        # A theorem that also sees the committed translation is about its profile too.
        self.fixture.files["Proofs/Plain/Proofs.lean"] = """\
            import Plain.Gen
            import Proofs.Asm.Gen
            theorem unbound_spec (x : Nat) : Asm.plain x = Asm.plain x := rfl
            """
        self.assertLessEqual({"PRF-02", "PRF-03"}, set(self.written()["unbound_spec"]["premises"]))
        config["Plain.Gen"]["like"] = ["Proofs/Gone/Gen.lean"]
        self.assertIn("generated_imports.Plain.Gen: Proofs/Gone/Gen.lean is no committed Lean file", self.fixture.check()[0])

    def test_gate_import_like_the_files_it_is_assembled_from(self):
        """A stand-in may be a source: it brings its declarations, the gate-time modules that it sees and
        the body of its translation, without that one's profile."""
        self.gate_import()
        config = self.fixture.config["generated_imports"]
        config["Plain.Gen"] = {"source": "plain/check.sh", "like": ["Proofs/Stand/Spec.lean"]}
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE + textwrap.dedent(
            self.fixture.files["Proofs/Asm/Gen.lean"]).replace(
            "def plain", '-- air2lean-premises: {"IOM-01":[0]}\ndef plain')
        self.fixture.files["Proofs/Stand/Spec.lean"] = """\
            import Fresh.Gen
            import Proofs.Asm.Gen
            def Stand.used := Asm.plain
            """
        entry = self.written()["unbound_spec"]
        self.assertLessEqual({"PRF-03", "IOM-01", "EXT-03", "EXT-05", "THR-01"}, set(entry["premises"]))
        self.assertNotIn("PRF-02", entry["premises"])

    def test_simp_set_brings_the_tagged_lemmas(self):
        """`simp [asm_sem]` names no lemma: the visible files' tagged ones count, for its users only."""
        self.fixture.files["Proofs/Asm/Sem.lean"] = """\
            import ZigLean.Sched
            register_simp_attr asm_sem
            namespace Asm
            theorem tagged : Zig.Sched.run = Zig.Sched.run := rfl
            @[asm_sem] theorem own : True := trivial
            attribute [asm_sem low] tagged
            end Asm
            """
        self.fixture.files["Proofs/Asm/Use.lean"] = """\
            import Proofs.Asm.Sem
            theorem uses : True := by simp only [asm_sem]
            theorem unused : True := trivial
            """
        entries = self.written()
        self.assertIn("THR-01", entries["uses"]["premises"])
        for name in ("unused", "Asm.own"):
            self.assertNotIn("THR-01", entries[name]["premises"])

    def test_structure_update_names_the_fields_that_it_copies(self):
        self.fixture.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Host\\.clock$"})
        self.fixture.files["Proofs/Asm/Host.lean"] = """\
            structure Host where
              clock : Nat
              /-- Two of them. -/
              call send : Nat
            def closed : Host where
              clock := 0
              call := 0
              send := 0
            def sending : Host := { closed with send := 1 }
            theorem constant : sending = sending := rfl
            theorem bound (h : Host) : { h with send := 1 } = { h with send := 1 } := rfl
            theorem other : closed = closed := rfl
            """
        entries = self.written()
        for name, expected in (("constant", True), ("bound", True), ("other", False)):
            self.assertEqual("THR-01" in entries[name]["premises"], expected, name)

    def test_field_of_an_application_in_parentheses(self):
        """`(Host.make n).send` is `Wire.send` for the type `Wire` that `Host.make` returns."""
        self.fixture.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Wire\\.send$"})
        self.fixture.files["Proofs/Asm/Host.lean"] = """\
            structure Host where
              h : Nat
            structure Wire where
              w : Nat
            def Wire.send (w : Wire) (n : Nat) : Host := sorry
            def Wire.first (w : Wire) (n : Nat) : Host := sorry
            def Host.make (n : Nat) : Wire := sorry
            def Host.wire (h : Host) : Wire := sorry
            def Host.send (h : Host) : Nat := 0
            theorem direct : (Host.make 1).send 2 = x := rfl
            theorem chained : ((Host.make 1).first 2).wire.send 3 = x := rfl
            theorem other : (Host.make 1).first 2 = x := rfl
            theorem host : ((Host.make 1).first 2).send = x := rfl
            """
        entries = self.written()
        for name, expected in (("direct", True), ("chained", True), ("other", False), ("host", False)):
            self.assertEqual("THR-01" in entries[name]["premises"], expected, name)

    def test_field_of_a_bound_function(self):
        """`(G 0).lent` for `G : ThreadId → Ghost` is `Ghost.lent`."""
        self.fixture.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Ghost\\.lent$"})
        self.fixture.files["Proofs/Asm/Ghosts.lean"] = """\
            structure Ghost where
              g : Nat
            def Ghost.lent (g : Ghost) : Nat := 0
            theorem bound (G H : Nat → Ghost) : (G 0).lent = 0 := rfl
            theorem other (G : Ghost → Nat) (n : Nat) : (G n).lent = 0 := rfl
            """
        entries = self.written()
        for name, expected in (("bound", True), ("other", False)):
            self.assertEqual("THR-01" in entries[name]["premises"], expected, name)

    def test_field_of_a_structure_field(self):
        """`h.ok.lent` is `Ghost.Ok.lent` for the field `ok : g.Ok` on the parameter `g : Ghost`."""
        self.fixture.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Ghost\\.(?:Ok\\.)?lent$"})
        self.fixture.files["Proofs/Asm/Ghosts.lean"] = """\
            structure Ghost where
              g : Nat
            def Ghost.Ok (g : Ghost) : Prop := True
            theorem Ghost.Ok.lent {g : Ghost} (h : g.Ok) : True := h
            theorem Ghost.lent (g : Ghost) : True := trivial
            structure Taken (g : Ghost) : Prop where
              ok : g.Ok
              n : 0 = 0
            structure Box where
              ghost : Ghost
            theorem param (g : Ghost) (h : Taken g) : True := h.ok.lent
            theorem plain (b : Box) : True := b.ghost.lent
            theorem other (g : Ghost) (h : Taken g) : True := h.n.lent
            """
        entries = self.written()
        for name, expected in (("param", True), ("plain", True), ("other", False)):
            self.assertEqual("THR-01" in entries[name]["premises"], expected, name)

    def test_witness_command_declares_a_theorem(self):
        """`nonvacuity_witness T := proof` is the theorem `T.nonvacuous`, no part of the one above it."""
        self.fixture.files["Proofs/Asm/Wit.lean"] = """\
            import ZigLean.Sched
            namespace Asm
            theorem claim : True := trivial
            theorem «until» : True := trivial
            end Asm
            namespace Other
            open Asm
            theorem above : True := trivial
            nonvacuity_witness claim := Zig.Sched.run
            liveness_witness _root_.Asm.until := trivial
            end Other
            """
        entries = self.written()
        self.assertIn("THR-01", entries["Asm.claim.nonvacuous"]["premises"])
        for name in ("Other.above", "Asm.until", "Asm.until.returns"):
            self.assertNotIn("THR-01", entries[name]["premises"], name)
        self.fixture.files["Proofs/Asm/Wit.lean"] = "reachability_witness gone := trivial\n"
        self.assertIn("Proofs/Asm/Wit.lean:1: a witness command names gone, which no file declares",
                      self.fixture.check()[0])

    def test_an_open_sees_what_the_ones_before_it_opened(self):
        """`open Zig Sched` opens `Zig.Sched`, also over two lines."""
        self.fixture.files["Proofs/Asm/Opens.lean"] = """\
            import ZigLean.Sched
            namespace One
            open Zig
              Sched
            theorem both : run 0 = 0 := rfl
            end One
            namespace Two
            open Sched
            theorem alone : run 0 = 0 := rfl
            end Two
            """
        entries = self.written()
        self.assertIn("THR-01", entries["One.both"]["premises"])
        self.assertNotIn("THR-01", entries["Two.alone"]["premises"])

    def test_notation_stands_for_its_body(self):
        self.fixture.files["Proofs/Asm/Notation.lean"] = """\
            import ZigLean.Sched
            local notation "Run" => Zig.Sched.run
            local notation "sum[" m "; " n "]" => Zig.Sched.run m + n
            theorem name : Run 0 = 0 := rfl
            theorem bracket : sum[0; 0] = 0 := rfl
            theorem neither : 0 = 0 := rfl
            """
        entries = self.written()
        for name, expected in (("name", True), ("bracket", True), ("neither", False)):
            self.assertEqual("THR-01" in entries[name]["premises"], expected, name)

    def test_dot_name_of_a_type_that_the_source_names(self):
        """`.lent` with the expected type `Ghost` is `Ghost.lent`, a constructor or not."""
        self.fixture.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Ghost\\.lent$"})
        self.fixture.files["Proofs/Asm/Ghosts.lean"] = """\
            structure Ghost where
              g : Nat
            def Ghost.lent : Ghost := ⟨0⟩
            theorem typed : ∃ g : Ghost, g = .lent := ⟨_, rfl⟩
            theorem other : ∃ n : Nat, n = .lent := sorry
            """
        entries = self.written()
        self.assertIn("THR-01", entries["typed"]["premises"])
        self.assertNotIn("THR-01", entries["other"]["premises"])

    def test_field_of_a_variable_without_a_type(self):
        """`fun l => l.over` may be `T.over` of a type `T` that a named declaration mentions. That is a
        guess, so only an upper bound: the target binding does not see it."""
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig
            def Loc.over (l : Loc) : Bool := true
            end Zig
            """
        self.fixture.files["ZigLean/Basic.lean"] = """\
            namespace Zig
            structure Loc where
              n : Nat
            structure Mem where
              locs : List Loc
            def size : Nat := 0
            end Zig
            """
        self.fixture.files["Proofs/Asm/Lambda.lean"] = """\
            import ZigLean.Sched
            open Zig
            theorem mem (m : Mem) : m.locs.all fun l => l.over := sorry
            theorem other (n : Nat) : [size].all fun l => l.over := sorry
            """
        for name in ("Asm/Gen", "Asm/Proofs", "Conc/Proofs"):
            del self.fixture.files[f"Proofs/{name}.lean"]
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, premises.load_config(self.fixture.root / premises.CONFIG))
        for name, expected in (("mem", True), ("other", False)):
            binding = {}
            via = premises.derive(repo, repo.table[name][0], binding)
            self.assertEqual("THR-01" in via, expected, name)
            self.assertNotIn("THR-01", binding["premises"], name)

    def test_instance_argument_of_a_runtime_declaration(self):
        """`Zig.load T` needs `[Enc T]`, so the instance for `T`, but not the one for its namesake."""
        self.fixture.files["ZigLean/Basic.lean"] = """\
            namespace Zig
            class Enc (α : Type) where
              n : Nat
            def load (α : Type) [Enc α] : Nat := 0
            structure Id where
              n : Nat
            end Zig
            """
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig
            instance : Enc Id := ⟨0⟩
            end Zig
            """
        self.fixture.files["Proofs/Asm/Load.lean"] = """\
            import ZigLean.Sched
            axiom away : Nat
            structure A.F where
              n : Nat
            structure B.F where
              n : Nat
            instance : Zig.Enc B.F := ⟨away⟩
            theorem id : Zig.load Zig.Id = 0 := rfl
            theorem nat : Zig.load Nat = 0 := rfl
            theorem a : Zig.load A.F = 0 := rfl
            theorem b : Zig.load B.F = 0 := rfl
            """
        for name in ("Asm/Gen", "Asm/Proofs", "Conc/Proofs"):
            del self.fixture.files[f"Proofs/{name}.lean"]
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, premises.load_config(self.fixture.root / premises.CONFIG))
        found = {name: set(premises.derive(repo, repo.table[name][0])) for name in ("id", "nat", "a", "b")}
        self.assertEqual({n for n in found if "THR-01" in found[n]}, {"id"})
        self.assertEqual({n for n in found if "EXT-02" in found[n]}, {"b"})

    def test_simp_set_of_the_library(self):
        """`simp only [norm]` may use a lemma that the library tagged with `norm`, if the lemma is about
        what the theorem reaches."""
        self.fixture.files["ZigLean/Basic.lean"] = """\
            register_simp_attr norm
            namespace Zig
            def add (a b : Nat) : Nat := a + b
            def far : Nat := 0
            end Zig
            """
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            namespace Zig
            @[norm] theorem add_eq (a b : Nat) : add a b = a + b := rfl
            end Zig
            """
        self.fixture.files["Proofs/Asm/Simp.lean"] = """\
            import ZigLean.Sched
            theorem by_set : Zig.add 0 0 = 0 := by simp only [norm]
            theorem by_hand : Zig.add 0 0 = 0 := rfl
            theorem unrelated : 0 = 0 := by simp only [norm]
            """
        for name in ("Asm/Gen", "Asm/Proofs", "Conc/Proofs"):
            del self.fixture.files[f"Proofs/{name}.lean"]
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, premises.load_config(self.fixture.root / premises.CONFIG))
        found = {n for n in ("by_set", "by_hand", "unrelated")
                 if "THR-01" in premises.derive(repo, repo.table[n][0])}
        self.assertEqual(found, {"by_set"})

    def test_every_tactic_of_the_library_is_mapped(self):
        self.fixture.files["ZigLean/Sched.lean"] = """\
            namespace Zig.Sched
            def run (n : Nat) : String := "two
              lines"
            syntax (name := stepTac) "step" (" [" term,* "]")? : tactic
            elab "term" x:term : term => sorry
            end Zig.Sched
            """
        self.assertIn("runtime module ZigLean.Sched declares the tactic step, which tactic_modules does not list",
                      self.fixture.check()[0])
        self.fixture.config["tactic_modules"] = {"step": ["ZigLean.Sched"]}
        self.assertFalse([e for e in self.fixture.check()[0] if "tactic" in e])

    def test_a_runtime_module_of_instances_needs_a_mapping(self):
        self.fixture.files["ZigLean/Inst.lean"] = "instance : Inhabited Nat := ⟨0⟩\n"
        self.assertIn("runtime module ZigLean.Inst has declarations but no premise mapping", self.fixture.check()[0])

    def test_gate_declaration_needs_an_indexed_theorem(self):
        self.gate_import()
        for name in ("Proofs", "Client"):
            self.fixture.files[f"Proofs/Fresh/{name}.lean"] = self.fixture.files[
                f"Proofs/Fresh/{name}.lean"].replace("theorem", "def")
        self.assertIn("generated_imports.Fresh.Gen declares registry, but no indexed theorem sees the module, so no "
                      "gate compares it", self.fixture.check()[0])
        self.fixture.config["generated_imports"]["Fresh.Gen"] = "fresh/check.sh"  # a text declares nothing
        self.written()

    def test_gate_compares_the_translation_with_its_registry(self):
        """`gate_binding_errors`: an undeclared binding and a stale declaration both fail."""
        self.gate_import()
        self.fixture.write()
        config = premises.load_config(self.fixture.root / premises.CONFIG)
        gate = self.fixture.root / "gate"

        def errors(models=self.REGISTRY["models"], interfaces=self.REGISTRY["interfaces"], module="Fresh.Gen",
                   imports=("ZigLean", "ZigLean.Sched"), **others):
            records = (("models", {"schema": 1, "bindings": models}), ("interfaces", {"interfaces": interfaces}))
            text = PROFILE + "".join(f"-- air2lean-{k}: {json.dumps(r)}\n" for k, r in records if list(r.values())[-1])
            for name, source in {"Gen": text + "".join(f"import {m}\n" for m in imports), **others}.items():
                path = gate / module.split(".")[0] / f"{name}.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            return premises.gate_binding_errors(self.fixture.root, config, module, gate)

        host, assumed = self.REGISTRY["models"]
        where = "generated_imports.Fresh.Gen (fresh/registry.json)"
        self.assertEqual(errors(), [])
        added = {**host, "symbol": "extern:host_log", "extern": {"premise": "ENV-04"}}
        self.assertEqual(errors([host, assumed, added]), [
            f"{where} lacks a binding of the translation: extern:host_log to Zig.Sched.run, Zig.Sched.contract, "
            "Zig.Sched.evidence under ENV-04"])
        self.assertEqual(errors([host]), [
            f"{where} declares a binding that the translation does not have: assumed os.assumed to Zig.Sched.other, "
            "Zig.Sched.contract"])
        self.assertEqual(errors(interfaces=[]), [
            f"{where} declares a binding that the translation does not have: std.Io (Io.VTable, contract Zig.Impl) "
            "under EXT-05"])
        # Another premise of the same row, or other evidence, is both: the row that is and the one declared.
        for changed in ({"extern": {"premise": "ENV-04"}}, {"proof": None}, {"trust": "assumed"},
                        {"implementation": "Zig.Sched.other"}):
            self.assertEqual(len(errors([{**host, **changed}, assumed])), 2, changed)
        self.assertEqual(errors(imports=["ZigLean"]), [
            f"{where} names the model module ZigLean.Sched, which the translation does not import"])
        # A module without a declared registry binds nothing.
        self.assertEqual(len(errors([host], [], module="Plain.Gen")), 1)
        self.assertEqual(errors([], [], module="Plain.Gen"), [])
        # The translation may be behind a module that the gate makes over it.
        config["generated_imports"]["Fresh.Base"] = {**config["generated_imports"]["Fresh.Gen"],
                                                     "no_record": "the script assembles it over Fresh.Gen"}
        errors(Base="import Fresh.Gen\n")
        self.assertEqual(premises.gate_binding_errors(self.fixture.root, config, "Fresh.Base", gate), [])
        errors([added], Base="import Fresh.Gen\n")
        self.assertEqual(len(premises.gate_binding_errors(self.fixture.root, config, "Fresh.Base", gate)), 3)
        # So may a committed one, which the client does not import.
        (self.fixture.root / "Proofs/Asm/Open.lean").write_text((gate / "Fresh/Gen.lean").read_text())
        errors([], [], module="Plain.Gen", imports=["Proofs.Asm.Open"])
        self.assertEqual(len(premises.gate_binding_errors(self.fixture.root, config, "Plain.Gen", gate)), 2)
        # A module without the translator's record says nothing about its bindings, unless the entry says why;
        # a `Gen` always has one.
        unrecorded = ["Fresh.Base: Fresh.Base has no air2lean-profile record, so what it binds is unknown"]
        errors(Base="import Fresh.Gen\n")
        plain = config["generated_imports"]["Fresh.Base"]
        config["generated_imports"]["Fresh.Base"] = {k: plain[k] for k in ("source", "registry")}
        self.assertEqual(premises.gate_binding_errors(self.fixture.root, config, "Fresh.Base", gate), unrecorded)
        config["generated_imports"]["Fresh.Base"] = plain
        config["generated_imports"]["Fresh.Gen"] = plain
        self.assertEqual(errors(), ["generated_imports.Fresh.Gen: every module that the script makes has a profile "
                                    "record; drop no_record"])
        (gate / "Fresh/Gen.lean").write_text("import ZigLean\n")
        self.assertIn("Fresh.Gen: Fresh.Gen has no air2lean-profile record, so what it binds is unknown",
                      premises.gate_binding_errors(self.fixture.root, config, "Fresh.Gen", gate))
        # What cannot be read is not taken for a translation without bindings.
        (gate / "Fresh/Gen.lean").unlink()
        self.assertIn(f"Fresh.Base: no source of Fresh.Gen in {gate}, so what it binds is unknown",
                      premises.gate_binding_errors(self.fixture.root, config, "Fresh.Base", gate))

    def test_profile_header_and_gate_import(self):
        self.fixture.config["generated_imports"] = {"Fresh.Gen": "gate-time"}
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE + textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        self.fixture.files["Proofs/Fresh/Proofs.lean"] = """\
            import Fresh.Gen
            theorem fresh_spec : True := trivial
            """
        entries = self.written()
        self.assertIn("PRF-02", entries["plain_spec"]["premises"])
        self.assertNotIn("PRF-01", entries["plain_spec"]["premises"])
        self.assertIn("PRF-03", entries["fresh_spec"]["premises"])
        self.assertIn("TRU-02", entries["fresh_spec"]["premises"])

    def renamed_translation(self):
        """The translation as `Proofs/Asm/Open.lean`: a profile record, not the name `Gen.lean`."""
        self.fixture.files["Proofs/Asm/Open.lean"] = PROFILE + textwrap.dedent(
            self.fixture.files.pop("Proofs/Asm/Gen.lean"))
        proofs = self.fixture.files["Proofs/Asm/Proofs.lean"]
        self.fixture.files["Proofs/Asm/Proofs.lean"] = proofs.replace("Proofs.Asm.Gen", "Proofs.Asm.Open")

    def test_translation_under_any_name(self):
        """docs/architecture-audit/premise-translation-names.md: a translation is known by its
        profile record; its premises and markers do not depend on the file being `Gen.lean`."""
        self.renamed_translation()
        open_ = self.fixture.files["Proofs/Asm/Open.lean"]
        self.fixture.files["Proofs/Asm/Open.lean"] = open_.replace(
            "def wrap", '-- air2lean-premises: {"ALC-08":[0]}\ndef wrap', 1)
        entries = self.written()
        self.assertEqual(entries["plain_spec"]["premises"], ["PRF-02", "SEM-01", "TRU-01", "TRU-02"])
        self.assertEqual(entries["plain_spec"]["via"]["TRU-02"],
                         ["generated Proofs/Asm/Open.lean (profile abi64-le-v1, float ieee)"])
        self.assertLessEqual({"PRF-02", "TRU-02", "ALC-08"}, set(entries["wrap_spec"]["premises"]))
        self.assertEqual(entries["pure_fact"]["premises"], ["TRU-01"])
        # The index reads a record with or without the space after the colon (`profile_header`),
        # and so does the recognition.
        self.assertTrue(markers.is_translation("Open.lean", PROFILE.replace("profile: ", "profile:", 1)))
        self.assertFalse(markers.is_translation("Open.lean", "-- a hand-written module\n"))

    def test_marker_outside_a_translation_fails(self):
        self.fixture.files["Proofs/Asm/Hand.lean"] = """\
            -- air2lean-premises: {"ALC-08":[0]}
            def hand (x : Nat) : Nat := x
            """
        errors, _ = self.fixture.check(write=True)
        self.assertEqual([e for e in errors if "Hand.lean" in e],
                         ["Proofs/Asm/Hand.lean: air2lean-premises marker outside a generated module "
                          "(Gen.lean or an air2lean-profile record on the first line)"])

    def test_runtime_module_imports_only_runtime_modules(self):
        """A theorem over a runtime module lists that module's mapping only, so a translation
        below a runtime module would be a premise nobody lists."""
        self.fixture.config["generated_imports"] = {"Fresh.Gen": "gate-time"}
        self.fixture.files["ZigLean/Sched.lean"] = """\
            import ZigLean.Basic
            import Proofs.Asm.Gen
            import Fresh.Gen
            namespace Zig.Sched
            def run (n : Nat) : Nat := n
            end Zig.Sched
            """
        errors, _ = self.fixture.check(write=True)
        self.assertEqual([e for e in errors if "imports" in e],
                         ["runtime module ZigLean.Sched imports Proofs.Asm.Gen, which is not a runtime module",
                          "runtime module ZigLean.Sched imports a gate-time generated module"])

    def marked(self, marker='{"ALC-08":[0]}', before="def wrap"):
        gen = textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        self.fixture.files["Proofs/Asm/Gen.lean"] = gen.replace(
            before, f"-- air2lean-premises: {marker}\n{before}", 1)

    def test_interface_marker_reaches_theorems(self):
        """W1: a generated def's Allocator/Io parameter is a premise of every theorem reaching it."""
        self.marked('{"ALC-08":[0],"IOM-01":[1]}')
        entries = self.written()
        self.assertIn("ALC-08", entries["wrap_spec"]["premises"])
        self.assertIn("IOM-01", entries["wrap_spec"]["premises"])
        self.assertEqual(entries["wrap_spec"]["via"]["ALC-08"], ["marker on Asm.wrap (parameters 0)"])
        # A sibling definition without a marker, and theorems not reaching `wrap`, stay clean.
        for name in ("plain_spec", "via_helper", "pure_fact"):
            self.assertNotIn("ALC-08", entries[name]["premises"], name)

    def test_interface_marker_fails_closed(self):
        for marker, before, message in [
                ('{"ALC-08":[]}', "def wrap", "malformed air2lean-premises marker"),
                ('{"ALC-08":[true]}', "def wrap", "malformed air2lean-premises marker"),
                ('ALC-08', "def wrap", "malformed air2lean-premises marker"),
                ('{"ASM-01":[0]}', "def wrap", "marker names ASM-01, not a generated_markers premise"),
                ('{"ALC-08":[0]}', "opaque airAsm_17", "air2lean-premises marker does not precede a def"),
                ('{"ALC-08":[0]}', "end Asm", "air2lean-premises marker does not precede a def")]:
            with self.subTest(marker=marker, before=before):
                temp = tempfile.TemporaryDirectory()
                self.addCleanup(temp.cleanup)
                self.fixture = Fixture(Path(temp.name))
                self.marked(marker, before)
                errors, _ = self.fixture.check(write=True)
                self.assertTrue(any(message in e for e in errors), errors)
                config = premises.load_config(self.fixture.root / premises.CONFIG)
                inventory = premises.source_inventory(self.fixture.root, config)
                self.assertTrue(any(message in e for e in inventory.errors), inventory.errors)

    def test_register_cites_only_defined_or_marked_premises(self):
        """A register clause naming an undefined premise ID fails unless it marks the ID."""
        register = self.fixture.root / "assurance/register"
        register.mkdir(parents=True, exist_ok=True)
        (register / "X01.md").write_text(
            "row: a defined one, premise SEM-01; a planned rule, proposed SEM-08; "
            "premises MTH-09/MTH-10 to be assigned; premise ALC-07 deleted; "
            "the row ASM-08, which is not in the premise catalogue yet; requirement OSM-02 and V01-03.\n")
        self.assertEqual(self.fixture.check(write=True)[0], [])
        (register / "X01.md").write_text("row: lazy poison, premise SEM-08; done.\n")
        errors = self.fixture.check()[0]
        self.assertEqual([e for e in errors if "register" in e],
                         ["assurance/register/X01.md:1: cites undefined premise SEM-08 "
                          "(say proposed, to be assigned, deleted or not in the catalogue)"])

    def test_admission_is_a_premise(self):
        """An `--assume-no-libc` translation: every theorem over it lists MTH-05."""
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"float_semantics":"ieee"', '"admission":"no-libc","float_semantics":"ieee"') + \
            textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        entries = self.written()
        self.assertIn("MTH-05", entries["plain_spec"]["premises"])
        self.assertIn("PRF-02", entries["plain_spec"]["premises"])
        self.assertNotIn("MTH-05", entries["pure_fact"]["premises"])

    def test_admitted_cpu_features_are_named(self):
        """`--assume-asm-cpu-features lzcnt,popcnt` (ASM-09 in the repository's mapping): the
        admission's premise is listed, and its reason names the admitted features."""
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"float_semantics":"ieee"',
            '"admission":"no-libc","asm_cpu_features":["lzcnt","popcnt"],"float_semantics":"ieee"') + \
            textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        entries = self.written()
        self.assertIn("MTH-05", entries["plain_spec"]["premises"])
        self.assertTrue(any("(CPU features lzcnt,popcnt)" in reason
                            for reason in entries["plain_spec"]["via"]["MTH-05"]), entries["plain_spec"]["via"])
        mapping = json.loads((ROOT / "assurance/premises.json").read_text())["admissions"]
        self.assertEqual(mapping["asm-cpu-features"], ["ASM-09"])

    def test_generated_scope(self):
        """A `generated` rule (MTH-09 in the repository) reads the reached generated definitions only: a
        theorem over another definition of the same translation, or about the runtime alone, has no use."""
        rule = {"premise": "MTH-09", "scope": "generated",
                "pattern": r"(?:^|\.)(?:FExpr|Float\.fast[A-Z][A-Za-z]*)(?:\.|$)"}
        self.assertIn(rule, json.loads((ROOT / "assurance/premises.json").read_text())["rules"])
        self.fixture.titles["MTH-09"] = "Fast-math regions"
        self.fixture.config["rules"].append(rule)
        self.fixture.files["ZigLean/Basic.lean"] = self.fixture.files["ZigLean/Basic.lean"].replace(
            "end Zig\n", "def Float.fastAdd (a b : Nat) : Result Nat := some (a + b)\n                end Zig\n")
        self.fixture.files["Proofs/Asm/Gen.lean"] = self.fixture.files["Proofs/Asm/Gen.lean"].replace(
            "end Asm\n", "def flagged (x : Nat) : Zig.Result Nat := Zig.Float.fastAdd x 1\n                end Asm\n")
        self.fixture.files["Proofs/Asm/Proofs.lean"] += """\
theorem flagged_spec (x : Nat) : flagged x = some (x + 1) := rfl
                theorem flagged_again (x : Nat) : True := by have := flagged_spec x; trivial
                theorem model_only (x : Nat) : Zig.Float.fastAdd x 1 = some (x + 1) := rfl
                """
        entries = self.written()
        self.assertEqual({name for name, entry in entries.items() if "MTH-09" in entry["premises"]},
                         {"flagged_spec", "flagged_again"})

    def test_admission_only_premise(self):
        """A premise of `admission_only` (MTH-08 in the repository) is accepted only over a
        translation that records its opt-in, and its reason names the platform's libm."""
        self.fixture.titles["MTH-08"] = "Platform libm"
        self.fixture.config["admissions"]["platform-libm"] = ["MTH-08"]
        self.fixture.config["admission_only"] = {"MTH-08": "platform-libm"}
        self.fixture.config["rules"].append(
            {"premise": "MTH-08", "scope": "closure", "pattern": "(?:^|\\.)PlatformLibm(?:\\.|$)"})
        self.fixture.files["ZigLean/Basic.lean"] = self.fixture.files["ZigLean/Basic.lean"].replace(
            "end Zig\n", "def PlatformLibm : Prop := True\n                end Zig\n")
        self.fixture.files["Proofs/Asm/Proofs.lean"] = """\
            import Proofs.Asm.Gen
            open Asm
            theorem assumes (h : Zig.PlatformLibm) (x : Nat) : plain x = some (x + 1) := rfl
            """
        gen = textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        refused = "assumes assumes MTH-08 without a translation that records the admission platform-libm"
        for header in ("", PROFILE):
            self.fixture.files["Proofs/Asm/Gen.lean"] = header + gen
            errors, _ = self.fixture.check(write=True)
            self.assertTrue(any(refused in e for e in errors), errors)
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"float_semantics":"ieee"',
            '"admission":"platform-libm","float_semantics":"ieee","platform_libm":"musl"') + gen
        entry = self.written()["assumes"]
        self.assertIn("MTH-08", entry["premises"])
        self.assertTrue(any("(libm musl)" in reason for reason in entry["via"]["MTH-08"]), entry["via"])
        # No translation at all: the premise has no profile.
        self.fixture.files["Proofs/Asm/Proofs.lean"] = """\
            import ZigLean.Basic
            theorem assumes (h : Zig.PlatformLibm) : True := trivial
            """
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any(refused in e for e in errors), errors)
        config = json.loads((ROOT / "assurance/premises.json").read_text())
        self.assertEqual((config["admissions"]["platform-libm"], config["admission_only"]),
                         (["MTH-08"], {"MTH-08": "platform-libm"}))

    def test_example_translate_args_admission(self):
        """A committed (headerless) example translation takes the opt-ins of its translate.args."""
        self.fixture.files["examples/asm/translate.args"] = "--float-semantics compiler-rt --assume-no-libc\n"
        entries = self.written()
        self.assertIn("MTH-05", entries["plain_spec"]["premises"])
        self.assertIn("PRF-01", entries["plain_spec"]["premises"])

    def test_linux_override_clears_default_admission(self):
        self.fixture.files["examples/asm/translate.args"] = "--assume-no-libc\n"
        self.fixture.files["examples/asm/translate-linux.args"] = ""
        self.assertNotIn("MTH-05", self.written()["plain_spec"]["premises"])

    def test_unmapped_admission_fails(self):
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"float_semantics":"ieee"', '"admission":"no-libc,new-opt-in","float_semantics":"ieee"') + \
            textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("admission 'new-opt-in' has no premise mapping" in e for e in errors), errors)

    def test_unknown_profile_fails(self):
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace("abi64-le-v1", "wasm32") + \
            textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"])
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("profile 'wasm32' has no premise mapping" in e for e in errors), errors)

    def test_source_axiom(self):
        self.fixture.config["excluded"] = {}
        entries = self.written()
        self.assertIn("EXT-02", entries["uses_bad"]["premises"])

    def test_unmapped_runtime_module_fails(self):
        self.fixture.files["ZigLean/Timer.lean"] = "namespace Zig\ndef now : Nat := 0\nend Zig\n"
        errors, _ = self.fixture.check(write=True)
        self.assertIn("runtime module ZigLean.Timer has declarations but no premise mapping", errors)

    def test_missing_runtime_module_fails(self):
        self.fixture.config["runtime_modules"]["ZigLean.Gone"] = ["SEM-01"]
        errors, _ = self.fixture.check(write=True)
        self.assertIn("runtime_modules names missing module ZigLean.Gone", errors)

    def test_concurrency_theorem_without_adequacy_premise_fails(self):
        """C12: a concurrency claim never omits the memory-model adequacy premise."""
        del self.fixture.config["implies"]["THR-01"]
        errors, _ = self.fixture.check(write=True)
        self.assertIn("Proofs/Conc/Proofs.lean: run_id makes a concurrency claim without the "
                      "memory-model adequacy premise ORD-06", errors)

    def test_return_under_a_schedule_premise_needs_a_fairness_premise(self):
        """C13, fail closed: `EventuallyReturnsUnder Fair` with a `Fair` that is neither a bound
        variable nor a constant predicate needs a fairness premise (SCH-01)."""
        self.fixture.files["ZigLean/Total.lean"] = """\
            namespace Zig
            def EventuallyReturnsUnder (Fair : (Nat → Nat) → Prop) (n : Nat) : Prop := ∀ o, Fair o → n = n
            def Coop (o : Nat → Nat) : Prop := ∃ N, ∀ j, N ≤ j → o j = 0
            end Zig
            """
        # In a module of its own: a whole-module source fallback must not discharge the check.
        self.fixture.files["ZigLean/Fair.lean"] = """\
            namespace Zig
            def WeakFair (n : Nat) (o : Nat → Nat) : Prop := o n = o n
            end Zig
            """
        self.fixture.config["runtime_modules"]["ZigLean.Total"] = ["THR-01"]
        self.fixture.config["runtime_modules"]["ZigLean.Fair"] = ["THR-01"]
        self.fixture.files["Proofs/Fair/Proofs.lean"] = """\
            import ZigLean.Total
            import ZigLean.Fair
            open Zig
            theorem generic (Fair : (Nat → Nat) → Prop) : EventuallyReturnsUnder Fair 1 := fun _ _ => rfl
            theorem vacuous : EventuallyReturnsUnder (fun _ => False) 1 := fun _ _ => rfl
            theorem fair : Zig.EventuallyReturnsUnder (WeakFair 1) 1 := fun _ _ => rfl
            theorem coop : EventuallyReturnsUnder Coop 1 := fun _ _ => rfl
            theorem inline : EventuallyReturnsUnder (fun o => o 0 = 0) 1 := fun _ _ => rfl
            theorem named : EventuallyReturnsUnder (Fair := Coop) 1 := fun _ _ => rfl
            theorem pinned (Fair : (Nat → Nat) → Prop) (h : Fair = fun o => o 0 = 0) :
                EventuallyReturnsUnder Fair 1 := fun _ _ => rfl
            theorem elsewhere (h : WeakFair 0 id) : EventuallyReturnsUnder Coop 1 := fun _ _ => rfl
            """
        errors, _ = self.fixture.check(write=True)
        fairness = sorted(e for e in errors if "without a fairness premise" in e)
        self.assertEqual(fairness, [
            "Proofs/Fair/Proofs.lean:10: pinned states EventuallyReturnsUnder under Fair without a "
            "fairness premise (SCH-01)",
            "Proofs/Fair/Proofs.lean:12: elsewhere states EventuallyReturnsUnder under Coop without a "
            "fairness premise (SCH-01)",
            "Proofs/Fair/Proofs.lean:7: coop states EventuallyReturnsUnder under Coop without a "
            "fairness premise (SCH-01)",
            "Proofs/Fair/Proofs.lean:8: inline states EventuallyReturnsUnder under fun o => o 0 = 0 "
            "without a fairness premise (SCH-01)",
            "Proofs/Fair/Proofs.lean:9: named states EventuallyReturnsUnder under an unparsed premise "
            "without a fairness premise (SCH-01)"])

    def test_run_that_ends_under_a_condition_on_the_schedule_needs_a_fairness_premise(self):
        """C13, fail closed: a run for large fuels with a condition on its oracle `o` that names no
        fairness premise is rejected, however the bound on the fuel and the condition are written."""
        self.fixture.files["ZigLean/Fair.lean"] = """\
            namespace Zig
            def run (env dispatch fuel : Nat) (o : Nat → Nat) (main : Nat) : Option Nat := some main
            def WeakFair (n : Nat) (o : Nat → Nat) : Prop := o n = o n
            def Coop (o : Nat → Nat) : Prop := ∃ N, ∀ j, N ≤ j → o j = 0
            def zeros : Nat → Nat := fun _ => 0
            end Zig
            """
        self.fixture.config["runtime_modules"]["ZigLean.Fair"] = ["THR-01"]
        end = "∃ bound, ∀ fuel, bound ≤ fuel → ∃ r, run 0 0 fuel o 1 = some r"
        self.fixture.files["Proofs/Fair/Proofs.lean"] = f"""\
            import ZigLean.Fair
            open Zig
            theorem uniform : ∀ o, {end} := sorry
            theorem typed (n : Nat) (o : Nat → Nat) : {end} := sorry
            theorem fair : ∀ o, Zig.WeakFair 1 o → {end} := sorry
            theorem fairHyp (o : Nat → Nat) (h : WeakFair 1 o) : {end} := sorry
            theorem one : ∃ bound, ∀ fuel, bound ≤ fuel → run 0 0 fuel (fun _ => 0) 1 = some 1 := sorry
            theorem safe (o : Nat → Nat) (h : Coop o) (fuel : Nat) : run 0 0 fuel o 1 ≠ none := sorry
            theorem coop : ∀ o, Coop o → {end} := sorry
            theorem coopHyp (o : Nat → Nat) (h : Coop o) : {end} := sorry
            theorem inline (o : Nat → Nat) (h : ∀ i, o i = 0) : {end} := sorry
            theorem both (o : Nat → Nat) (h : WeakFair 1 o) (h' : Coop o) : {end} := sorry
            theorem flipped (o : Nat → Nat) (h : Coop o) :
                ∃ (N : Nat), ∀ (F : Nat), F ≥ N → (Zig.run 0 (0 + 0) F o 1).isSome := sorry
            theorem binder (o : Nat → Nat) (h : Coop o) :
                ∃ N, ∀ F ≥ N, (run 0 0 F o 1).isSome := sorry
            theorem eta (o : Nat → Nat) (h : Coop o) :
                ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => o i) 1).isSome := sorry
            theorem etaUniform (o : Nat → Nat) :
                ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => o i) 1).isSome := sorry
            theorem free : {end} := sorry
            theorem greater (o : Nat → Nat) (h : Coop o) : ∃ N, ∀ F, F > N → (run 0 0 F o 1).isSome := sorry
            theorem more (o : Nat → Nat) (h : Coop o) : ∃ N, ∀ F r, N ≤ F → run 0 0 F o r ≠ none := sorry
            theorem positive (o : Nat → Nat) (h : Coop o) :
                ∃ N, 0 < N ∧ ∀ F, N ≤ F → (run 0 0 F o 1).isSome := sorry
            theorem sum (o : Nat → Nat) (h : Coop o) : ∃ N, ∀ k, (run 0 0 (N + k) o 1).isSome := sorry
            theorem some (o : Nat → Nat) (h : Coop o) : ∃ F, (run 0 0 F o 1).isSome := sorry
            theorem unknown : ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => p i) 1).isSome := sorry
            theorem constant : ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => zeros i) 1).isSome := sorry
            theorem assumed (o : Nat → Nat) (h : Coop o) (F : Nat) (h' : run 0 0 (F + 1) o 1 = none) :
                F = F := sorry
            theorem number (o : Nat → Nat) (h : Coop o) : (run 0 0 9 o 1).isSome := sorry
            theorem transfer (F : Nat) (o : Nat → Nat) (h : run 1 0 F o 1 = none) : run 0 0 F o 1 = none := sorry
            theorem earlier (o : Nat → Nat) (h : run 0 0 9 o 1 ≠ none) : {end} := sorry
            section
            variable (o : Nat → Nat) {{F : Nat}}
            theorem sectionUniform : ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => o i) 1).isSome := sorry
            theorem sectionSafe : run 0 0 F o 1 ≠ none := sorry
            variable (h : Coop o)
            theorem sectionHyp : ∃ N, ∀ F, N ≤ F → (run 0 0 F (fun i => o i) 1).isSome := sorry
            end
            theorem afterSection (o : Nat → Nat) : {end} := sorry
            """
        errors, _ = self.fixture.check(write=True)
        fairness = sorted(e.split(": ", 1)[1] for e in errors if "without a fairness premise" in e)
        self.assertEqual(fairness, [f"{name} states that a run ends under `{part}` without a fairness "
                                    "premise (SCH-01)" for name, part in [
            ("binder", "Coop o)"), ("both", "Coop o)"), ("coop", "Coop o"), ("coopHyp", "Coop o)"),
            ("earlier", "run 0 0 9 o 1 ≠ none)"), ("eta", "Coop o)"), ("flipped", "Coop o)"),
            ("free", "o"), ("greater", "Coop o)"), ("inline", "o i = 0)"), ("more", "Coop o)"),
            ("number", "Coop o)"), ("positive", "Coop o)"), ("sectionHyp", "Coop o)"), ("some", "Coop o)"),
            ("sum", "Coop o)"), ("unknown", "p")]])

    def test_concurrency_report_without_adequacy_premise_fails(self):
        self.fixture.titles["THR-01"] = "Scheduler"
        self.fixture.write()
        catalog = self.fixture.root / "docs/premises.md"
        catalog.write_text(catalog.read_text() + "| Fixture schedule search | THR-01 |\n")
        errors, _ = premises.check(self.fixture.root, write=True)
        self.assertIn("report 'Fixture schedule search' rests on a concurrency premise but does not list ORD-06",
                      errors)

    def test_adequacy_evidence_must_exist(self):
        self.fixture.config["memory_model"]["targets"]["x86_64-linux"]["evidence"] = ["tests/gone.zig"]
        errors, _ = self.fixture.check(write=True)
        self.assertIn("memory_model.targets.x86_64-linux: evidence tests/gone.zig does not exist", errors)

    def concurrent_translation(self, triple, features=None):
        """A generated module of a concurrent function, its header recording `triple` (None: no
        target) and the CPU `features` (None: none recorded), and a theorem about it."""
        header = PROFILE if triple is None else PROFILE.replace('"schema":12', f'"schema":12,"target_triple":"{triple}"')
        if features is not None:
            header = header.replace('"schema":12', f'"features":{json.dumps(features)},"schema":12')
        self.fixture.files["Proofs/Spin/Gen.lean"] = header + textwrap.dedent("""\
            import ZigLean.Sched
            namespace Spin
            def spin (n : Nat) : Nat := Zig.Sched.run n
            end Spin
            """)
        self.fixture.files["Proofs/Spin/Proofs.lean"] = """\
            import Proofs.Spin.Gen
            theorem spin_id (n : Nat) : Spin.spin n = n := rfl
            """

    def test_target_qualified_premise_needs_a_qualified_target(self):
        """C12 target binding: a concurrency theorem about a translation for a target without a
        memory-model qualification entry fails, whatever the translator accepts."""
        self.concurrent_translation("x86_64-linux.5.10...7.2-musl")
        entries = self.written()
        self.assertIn("ORD-06", entries["spin_id"]["premises"])
        self.assertEqual(entries["spin_id"]["binding"]["targets"], {premises.RecordedTarget("x86_64-linux", None)})
        for triple, target in (("s390x-linux.5.10...7.2-musl", "s390x-linux"),
                               ("wasm32-freestanding-none", "wasm32-freestanding")):
            self.concurrent_translation(triple)
            errors, _ = self.fixture.check(write=True)
            self.assertEqual([e.split(" (unqualified")[0] for e in errors],
                             [f"Proofs/Spin/Proofs.lean: spin_id carries ORD-06 for target {target}, which has no "
                              "qualification entry in memory_model.targets"])
        self.assertIn("(unqualified: fixture)", errors[0])

    def test_target_entry_condition_is_checked(self):
        """A qualification entry with a `condition` covers only the translations whose recorded
        CPU features meet it (wasm32: no `atomics`, so no shared memory and no threads); one with
        an excluded feature, or recording no features, fails (fail closed)."""
        self.fixture.config["memory_model"]["targets"]["wasm32-wasi"] = {
            "hardware": "none", "argument": "fixture", "evidence": ["ZigLean/Sched.lean"],
            "condition": {"absent_cpu_features": ["atomics"], "reason": "shared memory"}}
        self.concurrent_translation("wasm32-wasi.0.1...0.3-musl", ["bulk_memory", "sign_ext"])
        entries = self.written()
        self.assertEqual(entries["spin_id"]["binding"]["targets"],
                         {premises.RecordedTarget("wasm32-wasi", frozenset({"bulk_memory", "sign_ext"}))})
        for features, problem in ((["atomics", "bulk_memory"], "the translation's CPU has atomics (shared memory)"),
                                  (None, "the translation records no CPU features")):
            self.concurrent_translation("wasm32-wasi.0.1...0.3-musl", features)
            errors, _ = self.fixture.check(write=True)
            self.assertEqual(errors, ["Proofs/Spin/Proofs.lean: spin_id carries ORD-06 for target wasm32-wasi in "
                                      "memory_model.targets, whose qualification holds only without the CPU "
                                      f"features atomics, and {problem}"])
        for bad in ({"absent_cpu_features": []}, {"absent_cpu_features": ["atomics"]},
                    {"absent_cpu_features": ["atomics"], "reason": "r", "present_cpu_features": ["simd128"]}, "atomics",
                    None):
            self.fixture.config["memory_model"]["targets"]["wasm32-wasi"]["condition"] = bad
            self.fixture.write()
            with self.assertRaisesRegex(ValueError, "memory_model.targets.wasm32-wasi.condition needs"):
                premises.load_config(self.fixture.root / "assurance/premises.json")

    def test_target_qualified_premise_over_an_unrecorded_target(self):
        """A module that records no target is bound only through the record's `unrecorded`."""
        self.concurrent_translation(None)
        self.written()
        del self.fixture.config["memory_model"]["unrecorded"]
        errors, _ = self.fixture.check(write=True)
        self.assertEqual(errors, ["Proofs/Spin/Proofs.lean: spin_id carries ORD-06 over a translation that "
                                  "records no target, and memory_model admits none"])

    def test_target_binding_covers_every_target_qualified_record(self):
        """The binding is not about ORD-06: any record listed in `target_qualified` binds its
        premise, and a sequential theorem is bound by none."""
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"schema":12', '"schema":12,"target_triple":"aarch64-macos.13.0...15.6-none"') + textwrap.dedent(
            self.fixture.files["Proofs/Asm/Gen.lean"])
        self.written()
        self.fixture.config["target_qualified"].append("asm_model")
        self.fixture.config["asm_model"] = {"premise": "ASM-01", "unqualified": {},
                                            "targets": {"x86_64-linux": {"evidence": ["ZigLean/Basic.lean"]}}}
        errors, _ = self.fixture.check(write=True)
        self.assertEqual(errors, ["Proofs/Asm/Proofs.lean: wrap_spec carries ASM-01 for target aarch64-macos, "
                                  "which has no qualification entry in asm_model.targets"])
        self.fixture.config["asm_model"]["targets"]["x86_64-linux"]["evidence"] = ["tests/gone.zig"]
        errors, _ = self.fixture.check(write=True)
        self.assertIn("asm_model.targets.x86_64-linux: evidence tests/gone.zig does not exist", errors)

    def per_architecture(self):
        """A premise stated per architecture (as ASM-07): two runtime models over a shared core, and
        a theorem over a translation of each target that has one."""
        config = self.fixture.config
        self.fixture.titles["ASM-07"] = "Instruction model"
        config["runtime_modules"].update({"ZigLean.Core": ["ASM-07"], "ZigLean.X86": ["ASM-07/x86_64"],
                                          "ZigLean.A64": ["ASM-07/aarch64"]})
        config["target_qualified"] += ["model_x86_64", "model_aarch64"]
        self.fixture.files["ZigLean/Core.lean"] = "namespace Zig.Core\ndef run (n : Nat) : Nat := n\nend Zig.Core\n"
        for module, arch, target in (("X86", "x86_64", "x86_64-linux"), ("A64", "aarch64", "aarch64-linux")):
            config[f"model_{arch}"] = {"premise": f"ASM-07/{arch}", "unqualified": {},
                                       "targets": {target: {"evidence": [f"ZigLean/{module}.lean"]}}}
            self.fixture.files[f"ZigLean/{module}.lean"] = (
                f"import ZigLean.Core\nnamespace Zig.{module}\n"
                f"def step (n : Nat) : Nat := Zig.Core.run n\nend Zig.{module}\n")
            self.translate(module, target)
            self.fixture.files[f"Proofs/{module}/Proofs.lean"] = (
                f"import Proofs.{module}.Gen\ntheorem {arch}_block (n : Nat) : Block{module}.block n = n := rfl\n")

    def translate(self, module, target):
        """The generated module over the runtime model `module`, for `target` (None: no target)."""
        header = PROFILE if target is None else PROFILE.replace(
            '"schema":12', f'"schema":12,"target_triple":"{target}.5.10...7.2-musl"')
        self.fixture.files[f"Proofs/{module}/Gen.lean"] = header + (
            f"import ZigLean.{module}\nnamespace Block{module}\n"
            f"def block (n : Nat) : Nat := Zig.{module}.step n\nend Block{module}\n")

    def test_premise_stated_per_architecture(self):
        """A theorem lists the half that it relies on, and neither the other half nor the plain ID
        of what the two share."""
        self.per_architecture()
        entries = self.written()
        for arch in ("x86_64", "aarch64"):
            listed = [p for p in entries[f"{arch}_block"]["premises"] if p.startswith("ASM-07")]
            self.assertEqual(listed, [f"ASM-07/{arch}"])
        self.fixture.files["Proofs/Shared.lean"] = (
            "import ZigLean.Core\ntheorem shared (n : Nat) : Zig.Core.run n = n := rfl\n")
        errors, _ = self.fixture.check(write=True)
        self.assertEqual(errors, ["Proofs/Shared.lean: shared lists ASM-07 without the architecture that it "
                                  "relies on"])

    def test_shared_model_over_the_syntax_of_one_architecture(self):
        """What the architectures share, used at the registers of one, is about that one."""
        self.per_architecture()
        config = self.fixture.config
        for arch, module in (("x86_64", "X86Syntax"), ("aarch64", "A64Syntax")):
            config["runtime_modules"][f"ZigLean.{module}"] = []
            config[f"model_{arch}"]["syntax"] = [f"ZigLean.{module}"]
            self.fixture.files[f"ZigLean/{module}.lean"] = (
                f"namespace Zig.{module}\ndef reg : Nat := 0\nend Zig.{module}\n")
            self.fixture.files[f"Proofs/{module}.lean"] = (
                f"import ZigLean.Core\nimport ZigLean.{module}\n"
                f"theorem {arch}_state : Zig.Core.run Zig.{module}.reg = 0 := rfl\n")
        entries = self.written()
        for arch in ("x86_64", "aarch64"):
            listed = [p for p in entries[f"{arch}_state"]["premises"] if p.startswith("ASM-07")]
            self.assertEqual(listed, [f"ASM-07/{arch}"])
        # Only the record's own modules say so, and they are modules without a premise.
        del config["model_x86_64"]["syntax"]
        errors, _ = self.fixture.check(write=True)
        self.assertEqual(errors, ["Proofs/X86Syntax.lean: x86_64_state lists ASM-07 without the architecture that "
                                  "it relies on"])
        config["model_x86_64"]["syntax"] = ["ZigLean.Core"]
        with self.assertRaisesRegex(ValueError, "model_x86_64.syntax must list runtime modules that map to no premise"):
            self.fixture.check(write=True)

    def test_block_without_an_instruction_has_its_targets_architecture(self):
        """The definition of an empty template reaches no model: the recorded target of its
        translation says which half it relies on; without one, only a half that admits it."""
        self.per_architecture()
        self.fixture.config["rules"].append(
            {"premise": "ASM-07", "scope": "closure", "pattern": "(?:^|\\.)airIsa_[0-9]+$"})
        def barrier(target):
            self.translate("X86", target)
            self.fixture.files["Proofs/X86/Gen.lean"] += "def airIsa_1 : Unit := ()\n"
            self.fixture.files["Proofs/X86/Proofs.lean"] = (
                "import Proofs.X86.Gen\ntheorem barrier : airIsa_1 = () := rfl\n")
        for target, arch in (("x86_64-linux", "x86_64"), ("aarch64-linux", "aarch64")):
            barrier(target)
            listed = [p for p in self.written()["barrier"]["premises"] if p.startswith("ASM-07")]
            self.assertEqual(listed, [f"ASM-07/{arch}"])
        barrier(None)
        errors, _ = self.fixture.check(write=True)
        self.assertEqual(errors, ["Proofs/X86/Proofs.lean: barrier lists ASM-07 without the architecture that it "
                                  "relies on"])
        self.fixture.config["model_x86_64"]["unrecorded"] = "fixture: the reference target"
        self.assertIn("ASM-07/x86_64", self.written()["barrier"]["premises"])

    def test_neither_architecture_stands_for_the_other(self):
        """A theorem over one architecture's model and the other's translation fails, both ways, and
        a module without a recorded target qualifies neither half unless its record says so."""
        for module, arch, target in (("X86", "x86_64", "aarch64-linux"), ("A64", "aarch64", "x86_64-linux")):
            with self.subTest(arch=arch):
                self.per_architecture()
                self.translate(module, target)
                errors, _ = self.fixture.check(write=True)
                self.assertEqual(errors, [f"Proofs/{module}/Proofs.lean: {arch}_block carries ASM-07/{arch} for "
                                          f"target {target}, which has no qualification entry in "
                                          f"model_{arch}.targets"])
                self.translate(module, None)
                errors, _ = self.fixture.check(write=True)
                self.assertEqual(errors, [f"Proofs/{module}/Proofs.lean: {arch}_block carries ASM-07/{arch} over "
                                          f"a translation that records no target, and model_{arch} admits none"])
                self.fixture.config["target_qualified"] = ["memory_model"]

    def test_source_fallback_premise_is_not_bound(self):
        """A premise the source index lists only as the upper bound of a runtime module's imports
        is listed, but it is no claim about the translation: `compiled` binds the kernel's."""
        self.fixture.files["ZigLean/Basic.lean"] = "import ZigLean.Sched\n" + textwrap.dedent(
            self.fixture.files["ZigLean/Basic.lean"])
        self.fixture.files["ZigLean/Sched.lean"] = self.fixture.files["ZigLean/Sched.lean"].replace(
            "import ZigLean.Basic\n", "")
        self.fixture.files["Proofs/Asm/Gen.lean"] = PROFILE.replace(
            '"schema":12', '"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl"') + textwrap.dedent(
            self.fixture.files["Proofs/Asm/Gen.lean"])
        plain = self.written()["plain_spec"]
        self.assertIn("ORD-06", plain["premises"])
        self.assertNotIn("ORD-06", plain["binding"]["premises"])
        self.assertEqual(plain["binding"]["targets"], {premises.RecordedTarget("s390x-linux", None)})

    def test_target_qualified_configuration_is_required(self):
        self.fixture.config["target_qualified"] = []
        self.fixture.write()
        with self.assertRaisesRegex(ValueError, "target_qualified must list"):
            premises.load_config(self.fixture.root / "assurance/premises.json")
        self.fixture.config["target_qualified"] = ["memory_model", "gone"]
        self.fixture.write()
        with self.assertRaisesRegex(ValueError, "target-qualified record gone"):
            premises.load_config(self.fixture.root / "assurance/premises.json")

    def test_profile_target(self):
        header = PROFILE.replace('"schema":12', '"schema":12,"target_triple":"{}"').strip()
        for triple, target in (("s390x-linux.5.10...7.2-musl", "s390x-linux"),
                               ("mips64-linux.5.10...7.2-muslabi64", "mips64-linux"),
                               ("aarch64-macos.13.0...15.6-none", "aarch64-macos"),
                               ("wasm32-wasi.0.1...0.3-musl", "wasm32-wasi"),
                               ("wasm32-freestanding-none", "wasm32-freestanding"),
                               ("unverified", None)):
            self.assertEqual(premises.profile_target(header.replace("{}", triple)), target)
        self.assertIsNone(premises.profile_target(PROFILE.strip()))
        self.assertIsNone(premises.profile_target(""))

    def test_undefined_premise_fails(self):
        self.fixture.config["rules"].append({"premise": "ZZZ-99", "scope": "closure", "pattern": "x"})
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("undefined premise ZZZ-99" in e for e in errors), errors)

    def test_undefined_catalog_mention_fails(self):
        self.fixture.titles["TRU-02"] = "Translator, see QQQ-01"
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("undefined premise ID QQQ-01" in e for e in errors), errors)

    def test_orphan_premise_fails(self):
        self.fixture.titles["TMR-01"] = "Unused"
        errors, _ = self.fixture.check(write=True)
        self.assertIn("premise TMR-01 is referenced by no rule, runtime module or report", errors)

    def test_catalog_requires_fields_and_anchor(self):
        self.fixture.write()
        path = self.fixture.root / "docs/premises.md"
        text = path.read_text().replace("- Sources: [fixture](fixture.md).\n", "", 1)
        path.write_text(text.replace('<a id="tru-01"></a>\n', ""))
        _, _, errors = premises.load_catalog(path)
        self.assertTrue(any("lacks '- Sources:'" in e for e in errors), errors)
        self.assertTrue(any("TRU-01 lacks anchor" in e for e in errors), errors)

    def test_stale_index_fails(self):
        self.written()
        self.fixture.files["Proofs/Asm/Proofs.lean"] += "theorem added : True := trivial\n"
        errors, _ = self.fixture.check()
        self.assertIn("docs/premise-index.md is stale; run python3 scripts/premises.py write", errors)

    def test_unresolved_import_fails(self):
        self.fixture.files["Proofs/Conc/Proofs.lean"] = "import Missing.Module\n" + \
            textwrap.dedent(self.fixture.files["Proofs/Conc/Proofs.lean"])
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("import Missing.Module is unresolved" in e for e in errors), errors)

    def test_duplicate_theorem_fails(self):
        self.fixture.files["Proofs/Conc/Proofs.lean"] += "theorem run_id : True := trivial\n"
        errors, _ = self.fixture.check(write=True)
        self.assertTrue(any("duplicate theorem run_id" in e for e in errors), errors)

    def test_cli_exit_codes(self):
        self.written()
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(premises.main(["--root", str(self.fixture.root), "check"]), 0)
            (self.fixture.root / "docs/premise-index.md").write_text("stale\n")
            self.assertEqual(premises.main(["--root", str(self.fixture.root), "check"]), 1)
            (self.fixture.root / "assurance/premises.json").write_text("{}")
            self.assertEqual(premises.main(["--root", str(self.fixture.root), "check"]), 2)

    def test_explain(self):
        self.written()
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(premises.main(["--root", str(self.fixture.root), "explain", "wrap_spec"]), 0)
        self.assertIn("ASM-02: statement token airAsm_17", out.getvalue())


class DocumentListTests(unittest.TestCase):
    """The marked tables in docs/ say what the source says (`document_errors`)."""

    RULES = """\
        import ZigLean.Basic
        namespace Zig
        structure Lock (T : Type) where
          run : Nat → Nat
          cost : Nat := 0
          /-- A rule. -/
          run_wp : ∀ {a b : Nat}, a = b → ∀ (t : T), (∀ x, x < a → x = 0) →
            run a = b
        end Zig
        """
    DOC = """\
        <!-- premises: wrap_spec -->
        | Premises | Meaning |
        |---|---|
        | PRF-01, ASM-01, ASM-02 | a |
        | SEM-01, TRU-01, TRU-02 | b |
        <!-- /premises -->

        <!-- hypotheses: wrap_spec -->
        | Hypothesis | Where |
        |---|---|
        | `h : ∀ x, airAsm_17 x = x`, `x : Nat` | `Asm.wrap`, `Proofs/Asm/Gen.lean` |
        <!-- /hypotheses -->

        <!-- hypotheses: Zig.Lock.run_wp -->
        | Hypothesis | Where |
        |---|---|
        | `a b : Nat`, `a = b`, `t : T` | `Lock.run_wp` |
        | `∀ x, x < a → x = 0` | `Zig.add` |
        <!-- /hypotheses -->

        <!-- hypotheses: Zig.Lock -->
        | Field | Where |
        |---|---|
        | `run`, `cost`, `run_wp` | `Zig.Lock` |
        <!-- /hypotheses -->

        <!-- places -->
        | Kind | Where |
        |---|---|
        | clock | `plain_spec` |
        <!-- /places -->
        """

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.fixture = Fixture(Path(self.temp.name))
        self.fixture.files["ZigLean/Lock.lean"] = self.RULES
        self.fixture.config["runtime_modules"]["ZigLean.Lock"] = ["SEM-01"]
        self.fixture.files["docs/lock.md"] = self.DOC

    def errors(self, old="", new=""):
        self.assertIn(old, self.DOC)
        self.fixture.files["docs/lock.md"] = self.DOC.replace(old, new, 1) if old else self.DOC
        return self.fixture.check(write=True)[0]

    def test_a_list_in_step_with_the_source_passes(self):
        self.assertEqual(self.errors(), [])

    def test_a_missing_or_extra_premise_fails(self):
        self.assertEqual(self.errors("ASM-01, ", ""),
                         ["docs/lock.md:1: premises: wrap_spec has ASM-01, which the list lacks"])
        self.assertEqual(self.errors("TRU-02 |", "TRU-02, THR-01 |"),
                         ["docs/lock.md:1: premises: lists THR-01, which wrap_spec does not have"])
        self.assertEqual(self.errors("TRU-02 |", "TRU-02, SEM-01 |"),
                         ["docs/lock.md:1: premises: lists SEM-01 twice"])

    def test_a_missing_or_changed_hypothesis_fails(self):
        self.assertEqual(self.errors(", `x : Nat`", ""),
                         ["docs/lock.md:8: hypotheses: wrap_spec has x : Nat, which the list lacks"])
        self.assertEqual(self.errors("`a = b`, ", "`a < b`, "),
                         ["docs/lock.md:14: hypotheses: Zig.Lock.run_wp has a = b, which the list lacks",
                          "docs/lock.md:14: hypotheses: lists a < b, which Zig.Lock.run_wp does not have"])
        self.assertEqual(self.errors("`cost`, ", ""),
                         ["docs/lock.md:21: hypotheses: Zig.Lock has cost, which the list lacks"])

    def test_a_new_hypothesis_of_the_source_fails(self):
        self.fixture.files["Proofs/Asm/Proofs.lean"] = self.fixture.files["Proofs/Asm/Proofs.lean"].replace(
            "(x : Nat) : wrap x", "(x : Nat) (hx : x < 9) : wrap x")
        self.assertEqual(self.errors(),
                         ["docs/lock.md:8: hypotheses: wrap_spec has hx : x < 9, which the list lacks"])

    def test_a_name_that_is_gone_fails(self):
        self.assertEqual(self.errors("`plain_spec`", "`Proofs/Asm/Gone.lean`"),
                         ["docs/lock.md:27: places: Proofs/Asm/Gone.lean names no declaration or file of this tree"])
        self.assertEqual(self.errors("`Lock.run_wp`", "`Lock.gone_wp`"),
                         ["docs/lock.md:14: hypotheses: Lock.gone_wp names no declaration or file of this tree"])
        self.assertEqual(self.errors("`plain_spec`", "the proof"),
                         ["docs/lock.md:27: places: the row of clock names no place in its last cell"])
        self.assertIn("docs/lock.md:1: premises: gone_spec names no single indexed theorem",
                      self.errors("premises: wrap_spec", "premises: gone_spec"))
        self.assertIn("docs/lock.md:14: hypotheses: Zig.Lock.gone names no theorem, structure or field of a structure",
                      self.errors("Zig.Lock.run_wp -->", "Zig.Lock.gone -->"))

    def test_an_unpaired_marker_or_an_empty_table_fails(self):
        self.assertEqual(self.errors("<!-- /places -->\n", ""),
                         ["docs/lock.md: a premises, hypotheses or places marker without its pair"])
        self.assertIn("docs/lock.md:27: places: no table with a first and a last cell in each row",
                      self.errors("        | clock | `plain_spec` |\n", ""))
        self.assertIn("docs/lock.md:1: premises: names no declaration", self.errors("premises: wrap_spec", "premises"))

    def test_section_variables_are_refused(self):
        self.fixture.files["Proofs/Asm/Proofs.lean"] = self.fixture.files["Proofs/Asm/Proofs.lean"].replace(
            "theorem wrap_spec", "variable [Inhabited Nat]\n                theorem wrap_spec")
        self.assertTrue(any("wrap_spec is under a `variable`" in e for e in self.errors()))


class CompiledTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.fixture = Fixture(Path(self.temp.name))
        self.fixture.check(write=True)
        self.config = premises.load_config(self.fixture.root / "assurance/premises.json")

    def tearDown(self):
        self.temp.cleanup()

    @staticmethod
    def node(name, module, kind="definition", deps=()):
        return {"name": name, "module": module, "kind": kind, "dependencies": list(deps)}

    def report(self, extra_dep=None, axioms=()):
        deps = ["Asm.wrap"] + ([extra_dep] if extra_dep else [])
        nodes = [self.node("wrap_spec", "Proofs.Asm.Proofs", "theorem", deps),
                 self.node("Asm.wrap", "Proofs.Asm.Gen", deps=["Asm.airAsm_17", "Zig.Result"]),
                 self.node("Asm.airAsm_17", "Proofs.Asm.Gen", "opaque"),
                 self.node("Zig.Result", "ZigLean.Basic", deps=["Zig.Inner"]),
                 self.node("Zig.Inner", "ZigLean.Sched"),
                 self.node("Zig.now", "ZigLean.Timer"),
                 self.node("Nat.add", "Init.Prelude"),
                 self.node("Zig.lemma", "ZigLean.Basic", "theorem")]
        return {"schema_version": 1, "status": "pass", "nodes": nodes,
                "theorems": [{"name": "wrap_spec", "module": "Proofs.Asm.Proofs", "axioms": list(axioms)},
                             {"name": "Zig.lemma", "module": "ZigLean.Basic", "axioms": []}]}

    def gate_report(self, body="def wrap (x : Nat) : Zig.Result Nat := some x\n", **entry):
        """`compare_gate` of `Proofs/Fresh/Proofs.lean` over a `Fresh.Gen` that the gate made with `body`."""
        self.fixture.config["generated_imports"] = {"Fresh.Gen": {"source": "fresh/check.sh", **entry} if entry
                                                    else "fresh/check.sh"}
        self.fixture.files["Proofs/Fresh/Proofs.lean"] = """\
            import Fresh.Gen
            theorem fresh_spec : True := trivial
            """
        self.fixture.write()
        gate = self.fixture.root / "gate"
        (gate / "Fresh").mkdir(parents=True, exist_ok=True)
        (gate / "Fresh/Gen.lean").write_text(f"{PROFILE}import ZigLean\nnamespace Fresh\n{body}end Fresh\n")
        report = {"schema_version": 1, "status": "pass", "nodes": [
            self.node("fresh_spec", "Proofs", "theorem", ["Fresh.wrap"]),
            self.node("fresh_spec._simp_1", "Proofs", "theorem", ["Fresh.wrap"]),
            self.node("Fresh.wrap", "Fresh.Gen", deps=["Zig.Result"]), self.node("Zig.Result", "ZigLean.Basic")],
            "theorems": [{"name": n, "module": "Proofs", "axioms": []} for n in ("fresh_spec", "fresh_spec._simp_1")]}
        config = premises.load_config(self.fixture.root / premises.CONFIG)
        repo = premises.load_repository(self.fixture.root, config)
        return lambda report=report: premises.compare_gate(repo, report, "Proofs", "Proofs/Fresh/Proofs.lean", gate), gate

    def test_gate_index_lacks_no_compiled_premise(self):
        """What only the body of a gate-time translation brings: missing in the index, it fails the gate."""
        run, _ = self.gate_report()
        result = run()
        self.assertEqual((result["status"], result["errors"], result["wider"]), ("pass", [], {}))
        self.assertEqual(result["theorems"][0]["premises"], ["PRF-03", "SEM-01", "TRU-01", "TRU-02"])
        marked = '-- air2lean-premises: {"IOM-01":[0]}\ndef wrap (x : Nat) : Zig.Result Nat := some x\n'
        run, gate = self.gate_report(marked)
        result = run()
        self.assertEqual(result["status"], "fail")
        self.assertEqual(result["errors"], [
            f"Proofs/Fresh/Proofs.lean: the premise index lacks premises of {name}: IOM-01 (marker on Fresh.wrap "
            "(parameters 0))" for name in ("fresh_spec", "fresh_spec._simp_1")])
        # A committed translation of the same source shows it; what that one has beyond is only counted.
        self.fixture.files["Proofs/Asm/Gen.lean"] = textwrap.dedent(self.fixture.files["Proofs/Asm/Gen.lean"]).replace(
            "def wrap", '-- air2lean-premises: {"IOM-01":[0]}\ndef wrap')
        run, gate = self.gate_report(marked, like=["Proofs/Asm/Gen.lean"])
        result = run()
        self.assertEqual((result["status"], result["errors"]), ("pass", []))
        self.assertEqual(result["wider"], {"fresh_spec": ["ASM-01"]})
        # What Lean makes for a definition of the translation counts as a theorem that sees the module.
        run, gate = self.gate_report(marked)
        report = run.__defaults__[0]
        report["nodes"].append(self.node("Fresh.wrap.match_1.eq_1", "Proofs", "theorem", ["Fresh.wrap"]))
        report["theorems"] = [{"name": "Fresh.wrap.match_1.eq_1", "module": "Proofs", "axioms": []}]
        self.assertEqual(run()["errors"], ["Proofs/Fresh/Proofs.lean: the premise index lacks premises of "
                                           "Fresh.wrap.match_1.eq_1: IOM-01 (marker on Fresh.wrap (parameters 0))"])
        run, gate = self.gate_report(marked, like=["Proofs/Asm/Gen.lean"])
        (gate / "Fresh/Gen.lean").unlink()
        self.assertIn("no source of Fresh.Gen, so what it brings is unknown", run()["errors"])

    def test_audit_index_lacks_no_compiled_premise(self):
        """`compare_audit` of committed files: a premise that only elaboration brings fails it."""
        report, units = self.owned_generated_report()
        self.fixture.write()
        self.config["runtime_modules"]["ZigLean.Timer"] = ["TMR-01"]
        repo = premises.load_repository(self.fixture.root, self.config)
        files = {unit.module: unit.file for unit in units}
        result = premises.compare_audit(repo, report, files)
        self.assertEqual((result["status"], result["errors"]), ("pass", []))
        report["nodes"][0]["dependencies"].append("Zig.now")  # what a tactic brings: no source names it
        result = premises.compare_audit(repo, report, files)
        self.assertEqual(result["status"], "fail")
        self.assertEqual(result["errors"], ["Proofs/Asm/Proofs.lean: the premise index lacks premises of wrap_spec: "
                                            "TMR-01 (runtime module ZigLean.Timer)"])
        # A theorem that the source does not state and Lean does not make for a declaration has no bound.
        report["nodes"][0]["dependencies"].remove("Zig.now")
        report["nodes"].append(self.node("stray", "Asm.Proofs", "theorem", ["Asm.wrap"]))
        report["theorems"].append({"name": "stray", "module": "Asm.Proofs", "axioms": []})
        [error] = premises.compare_audit(repo, report, files)["errors"]
        self.assertTrue(error.startswith("stray: source comparison unavailable"), error)
        del report["theorems"][-1], files["Asm.Gen"]
        self.assertIn("no source of Asm.Gen, so what it brings is unknown",
                      premises.compare_audit(repo, report, files)["errors"])

    def owned_generated_report(self):
        import theorem_universe
        report = self.report()
        for row in [*report['nodes'], *report['theorems']]:
            if row['module'] in {'Proofs.Asm.Gen', 'Proofs.Asm.Proofs'}:
                row['module'] = row['module'].removeprefix('Proofs.')
        report['freshness'] = {'compiled_units': {'synthetic': 'owner calls are mocked'}}
        self.fixture.files['Proofs/Asm/Proofs.lean'] = self.fixture.files['Proofs/Asm/Proofs.lean'].replace(
            'import Proofs.Asm.Gen', 'import Asm.Gen')
        units = [theorem_universe.Unit(f'Proofs/Asm/{name}.lean', 'Proofs', f'Asm.{name}', (), (), None, ())
                 for name in ('Gen', 'Proofs')]
        return report, units

    def test_compiled_closure_stops_at_runtime(self):
        result = premises.compiled(self.report(), self.fixture.root, self.config, None)
        self.assertEqual(result["status"], "pass")
        self.assertEqual(result["runtime_theorems_skipped"], 1)
        theorem = result["theorems"][0]
        # Zig.Result's body reaches ZigLean.Sched, but runtime bodies are not followed.
        self.assertEqual(theorem["premises"], ["PRF-01", "ASM-01", "SEM-01", "TRU-01", "TRU-02"])

    def test_compiled_equation_lemma_belongs_to_its_definition(self):
        """Lean realizes `d.eq_1` in the module that unfolds `d`; it keeps `d`'s module."""
        report = self.report()
        report["nodes"] += [self.node("Zig.add", "ZigLean.Basic"),
                            self.node("Zig.add.eq_1", "ZigLean.Sched"),
                            self.node("Proofs.Asm.Proofs.eq_1", "Proofs.Asm.Proofs")]
        report["nodes"][0]["dependencies"].append("Zig.add.eq_1")
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertNotIn("THR-01", result["theorems"][0]["premises"])
        # So a runtime definition's lemma that a client module made is no theorem of the client's, also
        # under the client's private prefix, unless it is not about that definition.
        skipped = result["runtime_theorems_skipped"]
        private = {**self.node("_private.Proofs.Asm.Proofs.0.Zig.add.match_1.eq_1", "Proofs.Asm.Proofs", "theorem",
                               ["Zig.add.match_1"]), "user_name": "Zig.add.match_1.eq_1"}
        report["nodes"][-2]["module"] = "Proofs.Asm.Proofs"  # Zig.add.eq_1
        report["nodes"] += [self.node("Zig.add.match_1", "ZigLean.Basic"), private]
        report["nodes"].append(self.node("Zig.add.congr_simp", "Proofs.Asm.Proofs", "theorem", ["Zig.add"]))
        made = ["Zig.add.eq_1", "Zig.add.congr_simp", private["name"]]
        report["theorems"] += [{"name": n, "module": "Proofs.Asm.Proofs", "axioms": []} for n in made]
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertEqual(result["runtime_theorems_skipped"], skipped + 3)
        self.assertFalse({t["name"] for t in result["theorems"]} & set(made))
        private["dependencies"] = []
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertIn(private["name"], [t["name"] for t in result["theorems"]])

    def test_compiled_helper_has_the_architecture_of_its_declaration(self):
        """The matcher of a `match` on a type that the architectures share reaches neither model; its
        lemmas are of the architecture of the declaration that it was made for."""
        self.config["runtime_modules"].update({"ZigLean.Core": ["ASM-07"], "ZigLean.X86": ["ASM-07/x86_64"]})
        self.config["target_qualified"].append("model_x86_64")
        self.config["model_x86_64"] = {"premise": "ASM-07/x86_64", "unqualified": {}, "targets": {},
                                       "unrecorded": "fixture: the reference target"}
        report = self.report()
        helper = "Proofs.f.match_1.eq_1"
        report["nodes"] += [self.node("Zig.Loc", "ZigLean.Core"),
                            self.node("Proofs.f.match_1", "Proofs.Asm.Proofs", deps=["Zig.Loc"]),
                            self.node(helper, "Proofs.Asm.Proofs", "theorem", ["Proofs.f.match_1"])]
        report["theorems"] = [{"name": helper, "module": "Proofs.Asm.Proofs", "axioms": []}]
        for source, listed, errors in (
                ({helper: {"TRU-01", "ASM-07/x86_64"}}, ["ASM-07/x86_64"], []),
                # Neither a declaration without an architecture nor another theorem's gives it one, and
                # what else the source shows of the declaration is not taken from it.
                ({helper: {"TRU-01", "ASM-07", "THR-01"}, "other": {"ASM-07/x86_64"}}, ["ASM-07"],
                 [f"{helper} lists ASM-07 without the architecture that it relies on"]),
                (None, ["ASM-07"], [f"{helper} lists ASM-07 without the architecture that it relies on"])):
            with self.subTest(source=source):
                graph, _, _ = premises.compiled_graph(report, self.fixture.root, self.config, origins=source)
                self.assertEqual([p for p in graph["theorems"][0]["premises"] if p != "TRU-01"], listed)
                self.assertEqual(graph["errors"], errors)
        report["nodes"][-2]["dependencies"] = []  # a helper without the model gets no premise of it
        graph, _, _ = premises.compiled_graph(report, self.fixture.root, self.config,
                                              origins={helper: {"ASM-07/x86_64"}})
        self.assertEqual(graph["theorems"][0]["premises"], ["TRU-01"])

    def test_compiled_concurrency_needs_adequacy_premise(self):
        report = self.report()
        report["theorems"].append({"name": "run_spec", "module": "Proofs.Conc.Proofs", "axioms": []})
        report["nodes"] += [self.node("run_spec", "Proofs.Conc.Proofs", "theorem", ["Zig.Inner"])]
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertIn("ORD-06", next(t for t in result["theorems"] if t["name"] == "run_spec")["premises"])
        del self.config["implies"]["THR-01"]
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertIn("run_spec makes a concurrency claim without the memory-model adequacy premise ORD-06",
                      result["errors"])

    def test_compiled_concurrency_needs_a_qualified_target(self):
        """C12 target binding over the kernel graph: the generated module's recorded target."""
        report = self.report()
        report["nodes"][1]["dependencies"].append("Zig.Inner")  # Asm.wrap reaches the scheduler
        gen = self.fixture.root / "Proofs/Asm/Gen.lean"
        body = gen.read_text()
        for triple, problem in (("x86_64-linux.5.10...7.2-musl", None),
                                ("mips64-linux.5.10...7.2-muslabi64",
                                 "wrap_spec carries ORD-06 for target mips64-linux, which has no qualification "
                                 "entry in memory_model.targets")):
            gen.write_text(PROFILE.replace('"schema":12', f'"schema":12,"target_triple":"{triple}"') + body)
            result = premises.compiled(report, self.fixture.root, self.config, None)
            self.assertIn("ORD-06", result["theorems"][0]["premises"])
            self.assertEqual(result["errors"], [problem] if problem else [])

    def test_compiled_model_needs_a_block(self):
        """A theorem over a translation reaches an instruction model only through a block of it:
        the instructions' syntax carries no premise, and a certificate without inline asm that
        reaches the model all the same is an error."""
        self.config["runtime_modules"].update({"ZigLean.Syntax": [], "ZigLean.X86": ["ASM-07/x86_64"]})
        self.config["target_qualified"].append("model_x86_64")
        self.config["model_x86_64"] = {"premise": "ASM-07/x86_64", "unqualified": {}, "targets": {},
                                       "unrecorded": "fixture: the reference target"}
        self.config["rules"].append({"premise": "ASM-07", "scope": "closure",
                                     "regex": re.compile(r"(?:^|\.)airIsa_[0-9]+$")})
        for reached, carries, problems in (
                ("Zig.Instr", False, []),
                ("Zig.step", True, ["wrap_spec reaches the model of ASM-07 (runtime module ZigLean.X86) over a "
                                    "translation without a block of it"]),
                ("Asm.airIsa_1", True, [])):
            with self.subTest(reached=reached):
                report = self.report(reached)
                report["nodes"] += [self.node("Zig.Instr", "ZigLean.Syntax"),
                                    self.node("Zig.step", "ZigLean.X86", deps=["Zig.Instr"]),
                                    self.node("Asm.airIsa_1", "Proofs.Asm.Gen", deps=["Zig.step"])]
                result = premises.compiled(report, self.fixture.root, self.config, None)
                self.assertEqual("ASM-07/x86_64" in result["theorems"][0]["premises"], carries)
                self.assertEqual(result["errors"], problems)

    def test_compiled_generated_scope(self):
        """A `generated` rule reads the edges of the generated definitions, not the theorem's own."""
        self.config["rules"].append({"premise": "ASM-05", "scope": "generated",
                                     "regex": re.compile(r"(?:^|\.)fastAdd$")})
        for user, carries in ((0, False), (1, True)):
            report = self.report()
            report["nodes"].append(self.node("Zig.fastAdd", "ZigLean.Basic"))
            report["nodes"][user]["dependencies"].append("Zig.fastAdd")
            result = premises.compiled(report, self.fixture.root, self.config, None)
            self.assertEqual("ASM-05" in result["theorems"][0]["premises"], carries)

    def test_compiled_unmapped_module_and_axiom(self):
        result = premises.compiled(self.report("Zig.now", ["Fixture.extra"]), self.fixture.root, self.config, None)
        self.assertEqual(result["status"], "fail")
        self.assertIn("wrap_spec: runtime module ZigLean.Timer has no premise mapping", result["errors"])
        self.assertIn("EXT-02", result["theorems"][0]["premises"])

    def test_compiled_source_gaps(self):
        source = [{"file": "Proofs/Asm/Proofs.lean", "theorem": "wrap_spec", "premises": ["TRU-01"]},
                  {"file": "tests/roadmap/x/Other.lean", "theorem": "wrap_spec", "premises": ["ASM-01"]}]
        result = premises.compiled(self.report(), self.fixture.root, self.config, source)
        self.assertEqual(result["source_gap_count"], 1)
        # A same-named theorem in another module does not mask the gap.
        self.assertIn("ASM-01", result["theorems"][0]["source_gaps"])
        self.assertEqual(result["theorems"][0]["gap_via"]["ASM-01"], ["closure token Asm.airAsm_17"])

    def test_compiled_cli_joins_owned_logical_module_to_indexed_source(self):
        import theorem_universe
        report = self.report()
        report['nodes'][0]['module'] = report['theorems'][0]['module'] = 'Asm.Proofs'
        context = {'synthetic': 'owner-validated by mocks, never compiler evidence'}
        report['freshness'] = {'compiled_units': context}
        unit = theorem_universe.Unit('Proofs/Asm/Proofs.lean', 'Proofs', 'Asm.Proofs', (), (), None, ())
        audit_path, output = self.fixture.root / 'audit.json', self.fixture.root / 'compiled.json'
        audit_path.write_text(premises.assurance_report.dumps(report))
        order = []
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report',
                               side_effect=lambda _: order.append('owner')), \
                mock.patch.object(theorem_universe, 'compilation_plan',
                                  side_effect=lambda _: order.append('plan') or [unit]) as plan, \
                contextlib.redirect_stderr(io.StringIO()):
            status = premises.main(['--root', str(self.fixture.root), 'compiled', '--assurance',
                                    str(audit_path), '--output', str(output), '--strict'])
        self.assertEqual(status, 0)
        self.assertEqual(order, ['owner', 'plan'])
        plan.assert_called_once_with(context)
        result = json.loads(output.read_text())
        self.assertEqual(result['theorems'][0]['module'], 'Asm.Proofs')
        self.assertEqual(result['theorems'][0]['source_gaps'], [])
        self.assertIn('ASM-01', result['theorems'][0]['premises'])

    def test_logical_module_without_owned_context_stays_unavailable(self):
        import theorem_universe
        _, source = premises.check(self.fixture.root)
        report = self.report()
        report['nodes'][0]['module'] = report['theorems'][0]['module'] = 'Asm.Proofs'
        with mock.patch.object(theorem_universe, 'verify_compiled_report') as owner:
            result = premises.compiled(report, self.fixture.root, self.config, source)
        owner.assert_not_called()
        self.assertEqual(result['status'], 'fail')
        self.assertTrue(any(error.startswith('wrap_spec: source comparison unavailable:')
                            for error in result['errors']))

    def test_owned_source_join_rejects_another_index_root(self):
        import theorem_universe
        report = self.report()
        report['nodes'][0]['module'] = report['theorems'][0]['module'] = 'Asm.Proofs'
        report['freshness'] = {'compiled_units': {'synthetic': 'owned by the first root'}}
        unit = theorem_universe.Unit('Proofs/Asm/Proofs.lean', 'Proofs', 'Asm.Proofs', (), (), None, ())
        with tempfile.TemporaryDirectory() as directory:
            other = Fixture(Path(directory))
            other.files['Proofs/Asm/Proofs.lean'] = textwrap.dedent(
                other.files['Proofs/Asm/Proofs.lean']) + '\ndef foreignExtra : Nat := 11\n'
            errors, source = other.check(write=True)
            self.assertEqual(errors, [])
            config = premises.load_config(other.root / 'assurance/premises.json')
            self.assertNotEqual((self.fixture.root / unit.file).read_bytes(),
                                (other.root / unit.file).read_bytes())
            audit_path, output = other.root / 'audit.json', other.root / 'compiled.json'
            audit_path.write_text(premises.assurance_report.dumps(report))
            with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                    mock.patch.object(theorem_universe, 'verify_compiled_report') as owner, \
                    mock.patch.object(theorem_universe, 'compilation_plan', return_value=[unit]), \
                    contextlib.redirect_stderr(io.StringIO()):
                result = premises.compiled(report, other.root, config, source)
                status = premises.main(['--root', str(other.root), 'compiled', '--assurance',
                                        str(audit_path), '--output', str(output), '--strict'])
            self.assertEqual(status, 1)
            for compared in (result, json.loads(output.read_text())):
                self.assertEqual(compared['status'], 'fail')
                self.assertEqual([row['name'] for row in compared['theorems']], ['wrap_spec'])
                self.assertIn('ASM-01', compared['theorems'][0]['premises'])
                self.assertTrue(any('root differs from compiler owner root' in error
                                    for error in compared['errors']), compared['errors'])
            owner.assert_not_called()

    def test_failed_owned_correspondence_retains_graph_and_source_errors(self):
        import theorem_universe
        report = self.report()
        report['freshness'] = {'compiled_units': {'synthetic': True}}
        audit_path, output = self.fixture.root / 'audit.json', self.fixture.root / 'compiled.json'
        audit_path.write_text(premises.assurance_report.dumps(report))
        (self.fixture.root / 'docs/premise-index.md').write_text('stale\n')
        for error_type in (ValueError, TypeError, RuntimeError):
            with self.subTest(error=error_type.__name__), \
                    mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                    mock.patch.object(theorem_universe, 'verify_compiled_report',
                                      side_effect=error_type('owned source changed')), \
                    mock.patch.object(theorem_universe, 'compilation_plan') as plan, \
                    contextlib.redirect_stderr(io.StringIO()):
                status = premises.main(['--root', str(self.fixture.root), 'compiled', '--assurance',
                                        str(audit_path), '--output', str(output), '--strict'])
            plan.assert_not_called()
            self.assertEqual(status, 1)
            result = json.loads(output.read_text())
            self.assertEqual([row['name'] for row in result['theorems']], ['wrap_spec'])
            self.assertIn('ASM-01', result['theorems'][0]['premises'])
            self.assertTrue(any('docs/premise-index.md is stale' in error for error in result['errors']))
            self.assertIn('source comparison unavailable: owned source changed', result['errors'])
        _, source = premises.check(self.fixture.root)
        for error_type in (ValueError, TypeError, RuntimeError):
            with self.subTest(api_error=error_type.__name__), \
                    mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                    mock.patch.object(theorem_universe, 'verify_compiled_report',
                                      side_effect=error_type('owned output changed')):
                result = premises.compiled(report, self.fixture.root, self.config, source)
            self.assertEqual(result['status'], 'fail')
            self.assertIn('source comparison unavailable: owned output changed', result['errors'])

    def test_owned_source_join_keeps_foreign_parent_and_theorem_unavailable(self):
        import theorem_universe
        repo = premises.load_repository(self.fixture.root, self.config)
        _, source = premises.check(self.fixture.root, repo=repo)
        report = self.report()
        report['freshness'] = {'compiled_units': {'synthetic': True}}
        unit = theorem_universe.Unit('Proofs/Asm/Gen.lean', 'Proofs', 'Asm.Gen', (), (), None, ())
        report['nodes'][1]['module'] = 'Asm.Gen'
        report['nodes'].append(self.node('Asm.wrap.eq_1', 'Other.Proofs', 'theorem'))
        report['theorems'] = [{'name': 'Asm.wrap.eq_1', 'module': 'Other.Proofs'}]
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report'), \
                mock.patch.object(theorem_universe, 'compilation_plan', return_value=[unit]):
            files = premises.compiled_source_files(report, self.fixture.root)
        nodes = {node['name']: node for node in report['nodes']}
        bounds = premises.helper_source_bounds(repo, nodes, report['theorems'], source_files=files)
        self.assertIn('Asm.wrap.eq_1', bounds)
        nodes['Asm.wrap']['module'] = 'Other.Gen'
        self.assertEqual(premises.helper_source_bounds(
            repo, nodes, report['theorems'], source_files=files), {})
        report = self.report()
        report['nodes'][0]['module'] = report['theorems'][0]['module'] = 'Other.Proofs'
        graph, reasons, edges = premises.compiled_graph(report, self.fixture.root, self.config)
        premises.compare_compiled_source(graph, {node['name']: node for node in report['nodes']},
                                         reasons, edges, source, source_files=files)
        self.assertEqual(graph['status'], 'fail')
        self.assertTrue(any(error.startswith('wrap_spec: source comparison unavailable:')
                            for error in graph['errors']))

    def test_owned_generated_profile_uses_compiler_source(self):
        import theorem_universe
        report, units = self.owned_generated_report()
        self.fixture.files['Proofs/Asm/Gen.lean'] = PROFILE + textwrap.dedent(
            self.fixture.files['Proofs/Asm/Gen.lean'])
        errors, source = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report') as owner, \
                mock.patch.object(theorem_universe, 'compilation_plan', return_value=units) as plan:
            result = premises.compiled(report, self.fixture.root, self.config, source)
        owner.assert_called_once_with(report)
        plan.assert_called_once_with(report['freshness']['compiled_units'])
        self.assertEqual(result['status'], 'pass')
        self.assertEqual(result['source_gap_count'], 0)
        self.assertIn('PRF-02', result['theorems'][0]['premises'])
        self.assertNotIn('PRF-03', result['theorems'][0]['premises'])

    def test_owned_generated_profile_ignores_a_same_named_unowned_path(self):
        import theorem_universe
        report, units = self.owned_generated_report()
        body = textwrap.dedent(self.fixture.files['Proofs/Asm/Gen.lean'])
        self.fixture.files['Proofs/Asm/Gen.lean'] = PROFILE + body
        self.fixture.files['Asm/Gen.lean'] = PROFILE.replace('abi64-le-v1', 'legacy-abi64-le') + body
        errors, source = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report'), \
                mock.patch.object(theorem_universe, 'compilation_plan', return_value=units):
            result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertEqual(result['status'], 'pass')
        self.assertIn('PRF-02', result['theorems'][0]['premises'])
        self.assertNotIn('PRF-01', result['theorems'][0]['premises'])
        self.assertNotIn('PRF-03', result['theorems'][0]['premises'])

    def test_owned_generated_markers_use_the_same_compiler_source(self):
        import theorem_universe
        report, units = self.owned_generated_report()
        self.fixture.files['Proofs/Asm/Gen.lean'] = PROFILE + textwrap.dedent(
            self.fixture.files['Proofs/Asm/Gen.lean']).replace(
                'def wrap', '-- air2lean-premises: {"ALC-08":[0],"IOM-01":[0]}\ndef wrap')
        errors, source = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report'), \
                mock.patch.object(theorem_universe, 'compilation_plan', return_value=units):
            result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertEqual(result['status'], 'pass')
        self.assertEqual(result['source_gap_count'], 0)
        self.assertLessEqual({'ALC-08', 'IOM-01'}, set(result['theorems'][0]['premises']))

    def test_owned_headerless_example_retains_translate_args_admission(self):
        import theorem_universe
        report, units = self.owned_generated_report()
        self.fixture.files['examples/asm/translate.args'] = '--assume-no-libc\n'
        errors, source = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        self.assertIn('MTH-05', next(row for row in source if row['theorem'] == 'wrap_spec')['premises'])
        with mock.patch.object(theorem_universe, 'ROOT', self.fixture.root), \
                mock.patch.object(theorem_universe, 'verify_compiled_report'), \
                mock.patch.object(theorem_universe, 'compilation_plan', return_value=units):
            result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertEqual(result['status'], 'pass')
        self.assertEqual(result['source_gap_count'], 0)
        self.assertIn('MTH-05', result['theorems'][0]['premises'])

    def test_internal_helper_requires_directed_coverage_by_a_passing_indexed_root(self):
        _, source = premises.check(self.fixture.root)
        report = self.report()
        helper = self.node('internal_helper', 'Proofs.Asm.Proofs', 'theorem', ['Asm.wrap'])
        report['nodes'].append(helper)
        report['theorems'].append({'name': helper['name'], 'module': helper['module'], 'axioms': []})
        report['nodes'][0]['dependencies'].append(helper['name'])
        self.assertEqual(premises.compiled(report, self.fixture.root, self.config, source)['status'], 'pass')
        # H -> T does not let T's successful comparison cover H.
        report['nodes'][0]['dependencies'].remove(helper['name'])
        helper['dependencies'] = ['wrap_spec']
        result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertTrue(any(e.startswith('internal_helper: source comparison unavailable:')
                            for e in result['errors']))
        # T -> H is also insufficient when T's complete premise comparison fails.
        report['nodes'][0]['dependencies'].append(helper['name'])
        helper['dependencies'] = ['Fixture.extra']
        report['nodes'].append(self.node('Fixture.extra', 'Proofs.Bad.Proofs', 'axiom'))
        result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertIn('EXT-02', result['theorems'][0]['source_gaps'])
        self.assertTrue(any(e.startswith('internal_helper: source comparison unavailable:')
                            for e in result['errors']))

    def test_covering_root_bound_must_cover_the_helpers_own_statement_premises(self):
        self.fixture.files['Proofs/Asm/Proofs.lean'] = ('import Proofs.Asm.Gen\nopen Asm\n'
            'theorem wrap_spec (x : Nat) : wrap x = wrap x := rfl\n')
        errors, source = self.fixture.check(write=True)
        self.assertEqual(errors, [])
        self.assertNotIn('ASM-02', next(row for row in source if row['theorem'] == 'wrap_spec')['premises'])
        report = self.report()
        helper = self.node('internal_helper', 'Proofs.Asm.Proofs', 'theorem', ['Asm.airAsm_17'])
        report['nodes'].append(helper)
        report['nodes'][0]['dependencies'].append(helper['name'])
        report['theorems'][0]['statement_dependencies'] = ['Asm.wrap']
        report['theorems'].append({'name': helper['name'], 'module': helper['module'], 'axioms': [],
                                   'statement_dependencies': ['Asm.airAsm_17']})
        result = premises.compiled(report, self.fixture.root, self.config, source)
        root, derived = result['theorems']
        self.assertEqual(root['source_gaps'], [])
        self.assertEqual(derived['source_gaps'], ['ASM-02'])
        self.assertEqual(result['source_gap_count'], 1)
        self.assertEqual(derived['gap_via']['ASM-02'], ['statement token Asm.airAsm_17'])

    def test_covering_bounds_are_independent_and_never_unioned(self):
        nodes = {name: self.node(name, 'Proofs.Bounds', 'theorem') for name in ('left', 'right', 'helper')}
        edges = {'left': ['helper'], 'right': ['helper']}
        source = [{'file': 'Proofs/Bounds.lean', 'theorem': 'left', 'premises': ['ASM-02']},
                  {'file': 'Proofs/Bounds.lean', 'theorem': 'right', 'premises': ['EXT-02']}]
        reasons = {'left': {'ASM-02': ['left']}, 'right': {'EXT-02': ['right']},
                   'helper': {'ASM-02': ['helper statement'], 'EXT-02': ['helper statement']}}

        def comparison():
            return {'status': 'pass', 'errors': [], 'theorems': [
                {'name': name, 'module': 'Proofs.Bounds', 'premises': list(reasons[name])}
                for name in ('left', 'right', 'helper')]}

        result = comparison()
        premises.compare_compiled_source(result, nodes, reasons, edges, source)
        self.assertEqual(result['source_gap_count'], 1)
        self.assertEqual(len(result['theorems'][-1]['source_gaps']), 1)
        # One actual covering source bound that contains both facts is sufficient.
        source[0]['premises'].append('EXT-02')
        result = comparison()
        premises.compare_compiled_source(result, nodes, reasons, edges, source)
        self.assertEqual(result['source_gap_count'], 0)
        self.assertEqual(result['theorems'][-1]['source_gaps'], [])

    def test_equation_parent_bound_compares_the_helpers_complete_closure(self):
        repo = premises.load_repository(self.fixture.root, self.config)
        _, source = premises.check(self.fixture.root, repo=repo)
        report = self.report()
        helper = self.node('Asm.wrap.eq_1', 'Proofs.Asm.Proofs', 'theorem', ['Asm.wrap'])
        report['nodes'].append(helper)
        report['theorems'].append({'name': helper['name'], 'module': helper['module'], 'axioms': []})
        nodes = {n['name']: n for n in report['nodes']}
        bounds = premises.helper_source_bounds(repo, nodes, report['theorems'])
        self.assertIn('Asm.wrap.eq_1', bounds)
        result = premises.compiled(report, self.fixture.root, self.config, source, bounds)
        self.assertEqual(result['errors'], [])
        self.assertEqual(result['source_gap_count'], 0)
        # A lookalike equation name does not exempt an extra actual dependency.
        helper['dependencies'].append('Fixture.extra')
        report['nodes'].append(self.node('Fixture.extra', 'Proofs.Bad.Proofs', 'axiom'))
        result = premises.compiled(report, self.fixture.root, self.config, source, bounds)
        equation = next(t for t in result['theorems'] if t['name'] == helper['name'])
        self.assertIn('EXT-02', equation['source_gaps'])
        self.assertEqual(result['source_gap_count'], 1)
        # A suffix alone, or an actual parent without a source declaration, supplies no bound.
        for origins in ({}, {'Asm.wrap': bounds['Asm.wrap.eq_1']}):
            result = premises.compiled(report, self.fixture.root, self.config, source, origins)
            self.assertTrue(any(e.startswith('Asm.wrap.eq_1: source comparison unavailable:')
                                for e in result['errors']))
        unindexed = self.node('NotIndexed', 'Proofs.Asm.Proofs')
        auxiliary = self.node('NotIndexed.eq_1', 'Proofs.Asm.Proofs', 'theorem', ['NotIndexed'])
        report['nodes'] += [unindexed, auxiliary]
        report['theorems'].append({'name': auxiliary['name'], 'module': auxiliary['module'], 'axioms': []})
        bounds = premises.helper_source_bounds(repo, {n['name']: n for n in report['nodes']}, report['theorems'])
        self.assertNotIn('NotIndexed.eq_1', bounds)
        result = premises.compiled(report, self.fixture.root, self.config, source, bounds)
        self.assertTrue(any(e.startswith('NotIndexed.eq_1: source comparison unavailable:')
                            for e in result['errors']))

    def test_helper_bound_is_of_what_it_is_named_after(self):
        """`_proof_1`, `match_1.eq_1`: Lean's lemmas for a definition, whose graph need not name it."""
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, self.config)
        errors, source = premises.check(self.fixture.root, write=True, repo=repo)
        self.assertEqual(errors, [])
        for name, module, reached in (('Asm.wrap._proof_1', 'Proofs.Asm.Gen', 'Zig.Result'),
                                      ('Asm.wrap.match_1.eq_1', 'Proofs.Asm.Proofs', 'Asm.wrap.match_1'),
                                      ('Option.forM.eq_1', 'Proofs.Asm.Proofs', 'Option.forM')):
            for extra, gaps in (([], 0), (['Fixture.extra'], 1)):
                report = {'schema_version': 1, 'status': 'pass', 'nodes': [
                    self.node('Zig.Result', 'ZigLean.Basic'), self.node('Asm.wrap.match_1', 'Proofs.Asm.Gen'),
                    self.node('Option.forM', 'Init.Data.Option.Basic'), self.node('Fixture.extra', 'Proofs.Bad.Proofs', 'axiom'),
                    self.node(name, module, 'theorem', [reached, *extra])],
                    'theorems': [{'name': name, 'module': module, 'axioms': extra}]}
                bounds = premises.helper_source_bounds(repo, {n['name']: n for n in report['nodes']}, report['theorems'])
                result = premises.compiled(report, self.fixture.root, self.config, source, bounds)
                self.assertEqual((result['errors'], result['source_gap_count']), ([], gaps), name)
        # A theorem that the source parser misses is no helper of the declaration that it is named after.
        report['nodes'].append(self.node('Asm.wrap.missed', 'Proofs.Asm.Proofs', 'theorem', ['Zig.Result']))
        self.assertEqual(premises.helper_source_bounds(repo, {n['name']: n for n in report['nodes']}, [
            {'name': 'Asm.wrap.missed', 'module': 'Proofs.Asm.Proofs'}]), {})

    def test_helper_bound_of_what_lean_makes_for_a_type(self):
        self.fixture.files["Proofs/Asm/Types.lean"] = """\
            import Proofs.Asm.Gen
            namespace Asm
            structure page_layout where
              x : Asm.Word
              deriving Repr, DecidableEq
            inductive Phase where
              | a | b
            deriving DecidableEq
            deriving instance BEq for Phase
            deriving instance DecidableEq for Except
            structure Fed (n : Nat) : Prop where
              sum : n = n
            instance {n : Nat} : (Fed n).Stable := trivial
            section
            variable {Tgt : Type} (wOf : Tgt → Nat)
            instance : (proto wOf).ErrnoStable := trivial
            end
            section
            variable (other : Nat)
            instance : (chan wOf).ErrnoStable := trivial
            end
            instance : Enc File := ⟨rfl⟩
            instance : Enc File_Writer := ⟨rfl⟩
            instance : One.Same := trivial
            instance : Two.Same := trivial
            theorem uses : True := trivial
            end Asm
            """
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, self.config)
        module = 'Proofs.Asm.Types'

        def bounds(*names):
            nodes = {n: self.node(n, module, 'theorem') for n in names}
            nodes['Asm.Phase'] = self.node('Asm.Phase', module)
            return premises.helper_source_bounds(repo, nodes, [{'name': n, 'module': module} for n in names])

        derived = ('Asm.instReprPage_layout.repr.match_1.eq_1', 'Asm.instDecidableEqPage_layout.decEq._proof_1',
                   'Asm.instDecidableEqPhase._proof_1', 'Asm.instBEqPhase.beq.match_1.eq_1', 'Asm.Phase.ofNat_ctorIdx',
                   'Asm.instDecidableEqExcept_proofs.decEq._proof_1', 'Asm.Fed.sum',
                   'Asm.instErrnoStableGhProto', 'Asm.instStableFed', 'Asm.instStableFed._proof_1', 'Asm.instEncFile_Writer._proof_1',
                   'Asm.Phase.brecOn', 'Asm.Phase.brecOn.eq')
        self.assertEqual(set(bounds(*derived)), set(derived))
        # An instance that no clause makes, and a theorem of a derived one that Lean does not make.
        self.assertEqual(bounds('Asm.instHashablePhase._proof_1', 'Asm.instReprPage_layout.missed',
                                'Asm.instDecidableEqExcept_other._proof_1', 'Asm.Fed.le', 'Asm.instSameOne',
                                'Asm.instErrnoStableGhChan', 'instStableFed'), {})

    def test_helper_bound_of_a_definition_that_the_graph_lacks(self):
        """`T.inv._proof_1` is of `T.inv` in its own module, also if the graph has only `T`, of another one; and
        what it states is a part of `T.inv`, so the statement rules read the whole of it."""
        self.fixture.files['Proofs/Asm/Inv.lean'] = """\
            import Proofs.Asm.Gen
            import ZigLean.Sched
            abbrev Asm.plain.inv : Nat := Zig.Sched.run (Asm.airAsm_17 0)
            """
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, self.config)
        helper, module = 'Asm.plain.inv._proof_1', 'Proofs.Asm.Inv'
        nodes = {helper: self.node(helper, module, 'theorem'), 'Asm.plain': self.node('Asm.plain', 'Proofs.Asm.Gen')}
        bounds = premises.helper_source_bounds(repo, nodes, [{'name': helper, 'module': module}])
        self.assertLessEqual({'THR-01', 'ASM-01', 'ASM-02'}, bounds[helper])

    def test_equation_parent_bounds_include_own_runtime_generated_profile_and_markers(self):
        self.fixture.files['Proofs/Asm/Gen.lean'] = PROFILE + textwrap.dedent(
            self.fixture.files['Proofs/Asm/Gen.lean']).replace(
                'def plain', '-- air2lean-premises: {"ALC-08":[0],"IOM-01":[0]}\ndef plain')
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, self.config)
        errors, source = premises.check(self.fixture.root, write=True, repo=repo)
        self.assertEqual(errors, [])
        # (The lemma of a runtime definition is a runtime theorem, which has a bound and no comparison.)
        parents = [('Zig.Sched.run', 'ZigLean.Sched', {'THR-01', 'ORD-06'}, 1),
                   ('Asm.plain', 'Proofs.Asm.Gen', {'TRU-02', 'PRF-02', 'ALC-08', 'IOM-01'}, 0)]
        for name, module, expected, skipped in parents:
            with self.subTest(parent=name):
                helper = name + '.eq_1'
                report = {'schema_version': 1, 'status': 'pass', 'nodes': [
                    self.node(name, module), self.node(helper, 'Proofs.Other', 'theorem', [name])],
                    'theorems': [{'name': helper, 'module': 'Proofs.Other', 'axioms': []}]}
                bounds = premises.helper_source_bounds(repo, {n['name']: n for n in report['nodes']}, report['theorems'])
                self.assertLessEqual(expected, bounds[helper])
                result = premises.compiled(report, self.fixture.root, self.config, source, bounds)
                self.assertEqual(result['errors'], [])
                self.assertEqual(result['source_gap_count'], 0)
                self.assertEqual(result['runtime_theorems_skipped'], skipped)
                if not skipped:
                    self.assertLessEqual(expected, set(result['theorems'][0]['premises']))

    def test_equation_parent_lookup_filters_constructor_aliases_and_foreign_modules(self):
        repo = premises.load_repository(self.fixture.root, self.config)
        parent = repo.table['Asm.wrap'][0]
        alias = copy.copy(parent)
        alias.name = 'DifferentActualName'
        foreign = copy.copy(parent)
        foreign.file = copy.copy(parent.file)
        foreign.file.module = 'Other.Module'
        other = copy.copy(parent)
        repo.table['Asm.wrap'] = [alias, foreign, parent, other]
        report = self.report()
        report['nodes'].append(self.node('Asm.wrap.eq_1', 'Proofs.Other', 'theorem'))
        report['theorems'] = [{'name': 'Asm.wrap.eq_1', 'module': 'Proofs.Other'}]
        with mock.patch.object(premises, 'derive', return_value={'TRU-01': []}) as derive:
            bounds = premises.helper_source_bounds(repo, {n['name']: n for n in report['nodes']}, report['theorems'])
        self.assertEqual([id(call.args[1]) for call in derive.call_args_list], [id(parent), id(other)])
        # (and what a statement rule finds in `wrap`, a part of which the equation states)
        self.assertEqual(bounds, {'Asm.wrap.eq_1': {'TRU-01', 'ASM-01', 'ASM-02'}})
        repo.table['Asm.wrap'] = [alias, foreign]
        with mock.patch.object(premises, 'derive') as derive:
            self.assertEqual(premises.helper_source_bounds(
                repo, {n['name']: n for n in report['nodes']}, report['theorems']), {})
        derive.assert_not_called()

    def test_missing_source_row_retains_every_selected_compiled_root(self):
        report = self.report()
        helper = self.node('unindexed_root', 'Proofs.Other', 'theorem', ['Asm.wrap'])
        report['nodes'].append(helper)
        report['theorems'].append({'name': helper['name'], 'module': helper['module'], 'axioms': []})
        _, source = premises.check(self.fixture.root)
        result = premises.compiled(report, self.fixture.root, self.config, source)
        self.assertEqual([t['name'] for t in result['theorems']], ['wrap_spec', 'unindexed_root'])
        self.assertEqual(result['status'], 'fail')
        self.assertTrue(any(e.startswith('unindexed_root: source comparison unavailable:')
                            for e in result['errors']))

    def test_graph_only_callers_do_not_require_source_comparison(self):
        import theorem_universe
        report = self.report()
        report['freshness'] = {'compiled_units': {'synthetic': True}}
        with mock.patch.object(theorem_universe, 'verify_compiled_report') as owner:
            result = premises.compiled(report, self.fixture.root, self.config, None)
        owner.assert_not_called()
        graph, _, _ = premises.compiled_graph(report, self.fixture.root, self.config)
        self.assertEqual(result, graph)
        self.assertEqual(result['status'], 'pass')
        self.assertTrue(all('source_gaps' not in t for t in result['theorems']))

    def test_runtime_equation_parent_preserves_transitive_source_fallback(self):
        self.fixture.files['ZigLean/Sched.lean'] = textwrap.dedent(
            self.fixture.files['ZigLean/Sched.lean']).replace(
                'def run', 'def hidden := airAsm_51\ndef run')
        self.fixture.write()
        repo = premises.load_repository(self.fixture.root, self.config)
        parent = repo.table['Zig.Sched.run'][0]
        bound = premises.derive(repo, parent)
        self.assertLessEqual({'ASM-01', 'SEM-01', 'THR-01', 'ORD-06'}, set(bound))
        self.assertTrue(any('source runtime fallback ZigLean.Sched' in reason
                            for reason in bound['ASM-01']))
        self.assertTrue(any('source import fallback for ZigLean.Sched' in reason
                            for reason in bound['SEM-01']))

    def test_compiled_cli_retains_graph_when_source_index_cannot_be_derived(self):
        audit_path, output = self.fixture.root / 'audit.json', self.fixture.root / 'compiled.json'
        audit_path.write_text(premises.assurance_report.dumps(self.report()))
        for failure in (ValueError('limited source index'), IndexError('unsupported source command')):
            with self.subTest(failure=str(failure)):
                output.write_text('{"old_report": true}\n')
                with mock.patch.object(premises, 'load_repository', side_effect=failure), \
                        contextlib.redirect_stderr(io.StringIO()):
                    status = premises.main(['--root', str(self.fixture.root), 'compiled', '--assurance',
                                            str(audit_path), '--output', str(output), '--strict'])
                self.assertEqual(status, 1)
                result = json.loads(output.read_text())
                self.assertEqual([t['name'] for t in result['theorems']], ['wrap_spec'])
                self.assertIn('ASM-01', result['theorems'][0]['premises'])
                self.assertEqual(result['status'], 'fail')
                self.assertTrue(any('source comparison unavailable: ' + str(failure) in e
                                    for e in result['errors']))

    def test_compiled_cli_retains_source_index_errors_with_derived_graph(self):
        (self.fixture.root / 'docs/premise-index.md').write_text('stale\n')
        audit_path, output = self.fixture.root / 'audit.json', self.fixture.root / 'compiled.json'
        audit_path.write_text(premises.assurance_report.dumps(self.report()))
        with contextlib.redirect_stderr(io.StringIO()):
            status = premises.main(['--root', str(self.fixture.root), 'compiled', '--assurance',
                                    str(audit_path), '--output', str(output), '--strict'])
        self.assertEqual(status, 1)
        result = json.loads(output.read_text())
        self.assertEqual([t['name'] for t in result['theorems']], ['wrap_spec'])
        self.assertTrue(any('docs/premise-index.md is stale' in e for e in result['errors']))
        self.assertEqual(result['status'], 'fail')

    def test_indexed_roots_skip_coverage_walk_but_missing_helpers_still_use_it(self):
        report = self.report()
        helper = self.node('internal_helper', 'Proofs.Asm.Proofs', 'theorem', ['Asm.wrap'])
        report['nodes'].append(helper)
        report['theorems'].append({'name': helper['name'], 'module': helper['module'], 'axioms': []})
        report['nodes'][0]['dependencies'].append(helper['name'])
        graph, reasons, edges = premises.compiled_graph(report, self.fixture.root, self.config)
        nodes = {node['name']: node for node in report['nodes']}
        _, source = premises.check(self.fixture.root)
        root_bound = next(row['premises'] for row in source if row['theorem'] == 'wrap_spec')
        helper_row = {'file': 'Proofs/Asm/Proofs.lean', 'theorem': helper['name'], 'premises': root_bound}
        for indexed in (True, False):
            with self.subTest(helper_indexed=indexed):
                result = copy.deepcopy(graph)
                tracked_edges = mock.Mock(wraps=edges)
                premises.compare_compiled_source(
                    result, nodes, reasons, tracked_edges, source + ([helper_row] if indexed else []))
                self.assertEqual(result['status'], 'pass')
                self.assertEqual(result['errors'], [])
                self.assertEqual(result['source_gap_count'], 0)
                self.assertEqual([row['name'] for row in result['theorems']], ['wrap_spec', helper['name']])
                self.assertTrue(all(row['source_gaps'] == [] for row in result['theorems']))
                if indexed:
                    self.assertEqual(tracked_edges.get.call_count, 0)
                else:
                    self.assertGreater(tracked_edges.get.call_count, 0)
                    self.assertLessEqual(tracked_edges.get.call_count, len(nodes))

    def test_compiled_cli_retains_source_errors_when_parent_bounds_also_fail(self):
        (self.fixture.root / 'docs/premise-index.md').write_text('stale\n')
        audit_path, output = self.fixture.root / 'audit.json', self.fixture.root / 'compiled.json'
        audit_path.write_text(premises.assurance_report.dumps(self.report()))
        diagnostics = io.StringIO()
        with mock.patch.object(premises, 'helper_source_bounds',
                               side_effect=ValueError('equation parent source unavailable')), \
                contextlib.redirect_stderr(diagnostics):
            status = premises.main(['--root', str(self.fixture.root), 'compiled', '--assurance',
                                    str(audit_path), '--output', str(output), '--strict'])
        self.assertEqual(status, 1)
        result = json.loads(output.read_text())
        self.assertEqual([row['name'] for row in result['theorems']], ['wrap_spec'])
        self.assertEqual(result['status'], 'fail')
        self.assertIn('ASM-01', result['theorems'][0]['premises'])
        for message in ('docs/premise-index.md is stale',
                        'source comparison unavailable: equation parent source unavailable'):
            self.assertTrue(any(message in error for error in result['errors']), result['errors'])
            self.assertIn(message, diagnostics.getvalue())

    def test_compiled_private_names_use_user_name(self):
        self.config["rules"].append({"premise": "THR-01", "scope": "closure", "pattern": "Futex",
                                     "regex": premises.re.compile("Futex")})
        report = self.report("_private.Proofs.Futex.Proofs.0.helper")
        report["nodes"].append(dict(self.node("_private.Proofs.Futex.Proofs.0.helper", "Proofs.Futex.Proofs"),
                                    user_name="helper"))
        result = premises.compiled(report, self.fixture.root, self.config, None)
        # The module path inside the private prefix must not trigger a token rule.
        self.assertNotIn("THR-01", result["theorems"][0]["premises"])

    def test_compiled_unresolved_dependency_fails(self):
        report = self.report("Gone.decl")
        report["nodes"].append(self.node("Gone.decl", "", "unresolved"))
        result = premises.compiled(report, self.fixture.root, self.config, None)
        self.assertEqual(result["status"], "fail")
        self.assertIn("wrap_spec: dependency Gone.decl is unresolved in the checked environment", result["errors"])

    def test_compiled_interface_marker(self):
        gen = self.fixture.root / "Proofs/Asm/Gen.lean"
        gen.write_text(gen.read_text().replace("def wrap", '-- air2lean-premises: {"IOM-01":[0]}\ndef wrap'))
        result = premises.compiled(self.report(), self.fixture.root, self.config, None)
        self.assertEqual(result["status"], "pass")
        self.assertIn("IOM-01", result["theorems"][0]["premises"])

    def test_compiled_translation_under_any_name(self):
        """The compiled derivation knows a translation by its profile record too."""
        root = self.fixture.root
        gen = root / "Proofs/Asm/Gen.lean"
        (root / "Proofs/Asm/Open.lean").write_text(
            PROFILE + gen.read_text().replace("def wrap", '-- air2lean-premises: {"IOM-01":[0]}\ndef wrap'))
        gen.unlink()
        report = self.report()
        for node in report["nodes"]:
            if node["module"] == "Proofs.Asm.Gen":
                node["module"] = "Proofs.Asm.Open"
        result = premises.compiled(report, root, self.config, None)
        self.assertLessEqual({"PRF-02", "TRU-02", "IOM-01"}, set(result["theorems"][0]["premises"]))
        self.assertEqual(markers.caller_obligations(report, root), {"wrap_spec": ["IOM-01"]})

        # A fixture import root can differ from the repository root. Only a
        # verified compiler plan may relocate the translation for receipts.
        import theorem_universe
        report["freshness"] = {"compiled_units": {"synthetic": True}}
        unit = theorem_universe.Unit("Proofs/Asm/Open.lean", "Proofs", "Asm.Open", (), (), None, ())
        for node in report["nodes"]:
            if node["module"] == "Proofs.Asm.Open":
                node["module"] = "Asm.Open"
        with mock.patch.object(theorem_universe, "ROOT", root), \
                mock.patch.object(theorem_universe, "verify_compiled_report") as verify, \
                mock.patch.object(theorem_universe, "compilation_plan", return_value=[unit]):
            self.assertEqual(markers.caller_obligations(report, root), {"wrap_spec": ["IOM-01"]})
            verify.side_effect = ValueError("unverified source")
            with self.assertRaisesRegex(ValueError, "unverified source"):
                markers.caller_obligations(report, root)

    def test_compiled_misplaced_marker_fails(self):
        gen = self.fixture.root / "Proofs/Asm/Gen.lean"
        gen.write_text(gen.read_text().replace("opaque airAsm_17", '-- air2lean-premises: {"ALC-08":[0]}\nopaque airAsm_17'))
        result = premises.compiled(self.report(), self.fixture.root, self.config, None)
        self.assertEqual(result["status"], "fail")
        self.assertTrue(any("marker does not precede a def" in e for e in result["errors"]), result["errors"])

    def test_caller_obligations_reach_users_transitively(self):
        gen = self.fixture.root / "Proofs/Asm/Gen.lean"
        gen.write_text(gen.read_text().replace("def wrap", '-- air2lean-premises: {"ALC-08":[0],"IOM-01":[0]}\ndef wrap'))
        report = self.report()
        report["theorems"].append({"name": "other", "module": "Proofs.Asm.Proofs", "axioms": []})
        report["nodes"].append(self.node("other", "Proofs.Asm.Proofs", "theorem", ["Asm.airAsm_17"]))
        found = markers.caller_obligations(report, self.fixture.root)
        self.assertEqual(found, {"wrap_spec": ["ALC-08", "IOM-01"]})
        named, _ = markers.definitions('namespace Ns\n-- air2lean-premises: {"ALC-08":[0]}\ndef «at» (p0 : X) := 0\n', "Gen.lean")
        self.assertEqual(named, {"Ns.at": {"ALC-08": [0]}})
        gen.write_text(gen.read_text().replace('{"ALC-08":[0],"IOM-01":[0]}', '{"ALC-08":[]}'))
        with self.assertRaisesRegex(ValueError, "malformed air2lean-premises marker"):
            markers.caller_obligations(report, self.fixture.root)
        gen.write_text(gen.read_text().replace('{"ALC-08":[]}\ndef wrap', '{"ALC-08":[0]}\n\ndef wrap'))
        with self.assertRaisesRegex(ValueError, "marker does not precede a def"):
            markers.caller_obligations(report, self.fixture.root)

    def test_compiled_rejects_error_report(self):
        with self.assertRaises(ValueError):
            premises.compiled({"schema_version": 1, "status": "error"}, self.fixture.root, self.config, None)
        report = self.report()
        report["nodes"][1]["dependencies"].append("Missing.decl")
        with self.assertRaises(ValueError):
            premises.compiled(report, self.fixture.root, self.config, None)


class RepositoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = premises.load_repository(ROOT, premises.load_config(ROOT / premises.CONFIG))
        cls.errors, entries = premises.check(ROOT, repo=cls.repo)
        cls.entries = {(e["file"], e["theorem"]): e for e in entries}
        cls.catalog, cls.reports, _ = premises.load_catalog(ROOT / "docs/premises.md")

    def premises_of(self, file, theorem):
        return self.entries[(file, theorem)]["premises"]

    def test_committed_index_is_current(self):
        self.assertEqual(self.errors, [])

    def test_required_categories(self):
        prefixes = {pid.split("-")[0] for pid in self.catalog}
        self.assertLessEqual({"PRF", "ALC", "THR", "ORD", "TMR", "MTH", "ASM", "TRU"}, prefixes)

    def test_every_shipped_proof_module_is_indexed(self):
        # Every module with a theorem.
        files = {f for f, _ in self.entries}
        repo = premises.load_repository(ROOT, premises.load_config(ROOT / premises.CONFIG))
        for rel, lean in sorted(repo.files.items()):
            if rel.startswith("Proofs/") and any(d.kind in premises.THEOREM_KINDS for d in lean.decls):
                self.assertIn(rel, files)

    def test_known_premises(self):
        # A02: the asm blocks of examples/asm are defined over the instruction model, so the
        # theorem rests on the x86_64 half of ASM-07 and on no opaque or instruction hypothesis.
        involutive = self.premises_of("Proofs/Asm/Proofs.lean", "bswap32_involutive")
        # The assembler (ASM-08) comes with it.
        self.assertLessEqual({"ASM-07/x86_64", "ASM-08"}, set(involutive))
        self.assertFalse({"ASM-01", "ASM-02", "TRU-04"} & set(involutive), involutive)
        # A02 phase 5: a memory-region block is a defined string block (ZigLean/Isa/X86String.lean):
        # its region contract (ASM-03, ASM-06) and the instruction model (ASM-07), no opaque.
        fill = self.premises_of("tests/roadmap/asm-effects/AsmEnv/Proofs.lean", "fill_frame")
        self.assertLessEqual({"ASM-03", "ASM-06", "ASM-07/x86_64"}, set(fill))
        # ASM-07 is stated per architecture, and no theorem relies on both halves.
        limbs = self.premises_of("tests/roadmap/asm-a64/Limbs/Proofs.lean", "Limbs.add256_spec")
        self.assertIn("ASM-07/aarch64", limbs)
        # Of the CRC client only the accelerated side runs asm blocks; std's table code runs none.
        crc = "tests/roadmap/asm-crc32/Crc32/Proofs.lean"
        self.assertIn("ASM-07/aarch64", self.premises_of(crc, "Crc32.crc32cHard_spec"))
        self.assertNotIn("ASM-07/aarch64", self.premises_of(crc, "Crc32.crc32cSoft_spec"))
        for entry in self.entries.values():
            self.assertLessEqual(len([p for p in entry["premises"] if p.startswith("ASM-07")]), 1, entry)
        self.assertFalse({"ASM-01", "ASM-02"} & set(fill), fill)
        self.assertIn("MTH-02", self.premises_of("Proofs/Floatops/Proofs.lean", "op64_spec"))
        self.assertEqual(self.premises_of("Proofs/Floatops/Ops.lean", "Floatops.sel_ne"), ["TRU-01"])
        counter = self.premises_of("Proofs/Threads/Counter.lean", "Threads.Counter.parallelCounter_spec")
        self.assertLessEqual({"THR-01", "THR-02", "THR-08", "ORD-01", "ORD-02", "ORD-06", "TRU-02", "PRF-01"},
                             set(counter))
        # `Deadline.init` is translated with `std.time.Timer` over `clock_gettime` (OSK-01).
        self.assertIn("OSK-01", self.premises_of("Proofs/Threadsync/DeadlineInit.lean", "Threadsync.dinit_eq"))
        # The public translation is Linux FutexImpl (the macOS DarwinImpl is a case instance in
        # MutexCases). The Darwin attribution comes only from the conservative fallbacks (the source
        # of a runtime module, and the OS modules that the futex library imports).
        def direct(reason):
            return "source runtime fallback" not in reason and "source import fallback" not in reason

        lock = self.entries[("Proofs/Threadsync/ThreadMutex.lean", "Threadsync.ThreadMutex.lock_wp")]
        self.assertIn("THR-05", lock["premises"])
        self.assertIn("OSL-01", lock["premises"])
        self.assertTrue(lock["via"]["OSL-01"])
        self.assertFalse(any(map(direct, lock["via"]["OSL-01"])))
        # The macOS case's client rests on OSL-01 directly (its DarwinImpl code).
        darwin = self.entries[("Proofs/Threadsync/MutexCases.lean",
                               "Threadsync.CaseContracts.V0_15_2.H_64617277696e.MutexCounter.mutexCounter_spec")]
        self.assertTrue(any(map(direct, darwin["via"]["OSL-01"])))
        self.assertIn("PRF-02", self.premises_of("Proofs/Sync/RwLockFixture.lean", "Sync.RwLockRead.rwLockRead_spec"))
        self.assertIn("EXT-01", self.premises_of("tests/roadmap/models/Model.lean", "RegistryExample.evidence"))
        self.assertIn("TMR-02", {p for (f, _), e in self.entries.items()
                                 if f == "tests/roadmap/deadline-futex/Kernel.lean" for p in e["premises"]})

    def test_gate_time_bindings_are_indexed(self):
        """E03: no theorem over a gate-time translation omits the premise of a binding."""
        host = "tests/roadmap/host-imports/HostProofs.lean"
        for name in ("logRecord_spec", "fail_spec", "logShort_spec", "logShort_long"):
            via = self.entries[(host, f"HostImports.Proofs.{name}")]["via"]
            self.assertIn("runtime module ZigLean.Env.HostLog", via["ENV-04"], name)
        self.assertIn("EXT-03", self.premises_of("tests/roadmap/registry-width/WidthProofs.lean",
                                                 "RegistryWidth.Proofs.fillSlice_region"))
        registries = {m: r for f in self.repo.files.values() for m, r in f.gate_imports.items()}
        self.assertEqual(set(registries), set(self.repo.config["generated_imports"]))
        for (file, theorem), entry in self.entries.items():
            for rel in self.repo.visible(self.repo.files[file]):
                for registry in self.repo.files[rel].gate_imports.values():
                    self.assertLessEqual({b.premise for b in registry.bindings if b.premise},
                                         set(entry["premises"]), (file, theorem))

    def test_certificates_see_an_instruction_model_only_through_their_translation(self):
        """ASM-07 is the premise of a theorem about an asm block. The AIR semantics and the memory
        analysis ask only whether an op is one, which is the instructions' syntax."""
        def model(rels):
            modules = {self.repo.files[r].module for rel in rels for r in self.repo.visible(self.repo.files[rel])}
            return {m for m in modules for p in self.repo.config["runtime_modules"].get(m, ())
                    if premises.base_id(p) == "ASM-07"}
        certificates = [f for rel, f in self.repo.files.items() if rel.endswith("/AirCert.lean")]
        self.assertTrue(certificates)
        semantics = {d.rel for f in certificates for d in f.resolved_imports if not d.generated}
        self.assertIn("Air2Lean/SemView.lean", semantics)
        self.assertEqual(model(semantics), set())
        # Positive control: the checked block is over the models of both architectures.
        self.assertLessEqual({"ZigLean.Isa.Core", "ZigLean.Isa.X86", "ZigLean.Isa.X86String", "ZigLean.Isa.A64"},
                             model({"Air2Lean/AsmIsaBlock.lean"}))

    def test_kernel_reviewed_gaps_are_indexed(self):
        """Premises that the compiled graph showed and the source index once missed."""
        # Field notation on `hC : L.Fits (C.prim L) P U ok` (`hC.lph`, `L.ph_set`) reaches the lock
        # contract and the translation. (`Sync.gR_lph`, where the gap was found, and its
        # `Thread.Condition` twin `gRD_lph` are now library lemmas, which the index does not cover;
        # `w1_body` uses `hC.lph` in its walk and names no translation since `ThreadCondCode`, so it
        # reaches neither a TRU premise nor a generated module's profile premise PRF-01.)
        self.assertLessEqual({"SEM-03", "ORD-01"},
                             set(self.premises_of("Proofs/Threadsync/CondCode.lean",
                                                  "Zig.ThreadCondCode.w1_body")))
        # A theorem at an instance of a code structure reaches its translation (TRU-02) and that
        # translation's profile: the public module's PRF-01, a golden case's PRF-02.
        self.assertLessEqual({"PRF-01", "TRU-02"},
                             set(self.premises_of("Proofs/Threadsync/Handoff.lean",
                                                  "Threadsync.HO.handoff_spec")))
        self.assertLessEqual({"PRF-02", "TRU-02"},
                             set(self.premises_of("Proofs/Threadsync/HandoffCases.lean",
                                                  "Threadsync.CaseContracts.V0_14_1.H_6c696e7578.HO.handoff_spec")))
        # `Sync.gR_lph` itself is now the library's `IoCondCode.gR_lph`, stated once over the code
        # structure `IoCondCode` (ZigLean/Sep/Std/IoCond.lean). A runtime module has no row: it
        # stands for its premise mapping, which holds the lock and memory premises and no
        # translation. The translation enters with the instance (`Sync.ioCond`, Proofs/Sync/Cond.lean),
        # so every client of the instance lists it.
        (moved,) = [d for d in self.repo.table["Zig.IoCondCode.gR_lph"] if d.kind == "theorem"]
        library = set(premises.derive(self.repo, moved))
        self.assertLessEqual({"SEM-03", "ORD-01", "THR-05"}, library)
        config = self.repo.config
        self.assertFalse(library & {*config["profiles"].values(), *config["generated_premises"]}, library)
        self.assertLessEqual({"PRF-02", "SEM-03", "ORD-01", "TRU-02"},
                             set(self.premises_of("Proofs/Sync/Handoff.lean", "Sync.Handoff.handoff_spec")))
        # `Enc ThreadId` is an instance of ZigLean.Mem.Thread.
        self.assertIn("ORD-01", self.premises_of("Proofs/Threads/CounterForms.lean", "Threads.Counter.decode_tid"))
        # `.relaxed` is the unique AtomicOrder constructor; `throw .unspecified` is a Zig.Error.
        self.assertIn("ORD-01", self.premises_of("Proofs/Atomics/StackInv.lean", "Atomics.Stack.growsAt_loadM"))
        self.assertIn("SEM-01", self.premises_of("Proofs/Floatconv/Conv.lean", "Zig.Float.toInt_of_isNaN"))
        # The record update does not allocate: no allocation premise.
        step = self.entries[("Proofs/Threads/CounterForms.lean", "Threads.Counter.PreA.ticked")]
        self.assertNotIn("ALC-02", step["premises"])

    def test_assurance_fixtures_are_excluded(self):
        self.assertFalse(any(f.startswith("tests/roadmap/assurance/") for f, _ in self.entries))


def strip_comments_reference(text: str) -> str:
    """`premises.strip_comments` one character at a time (its definition before the run skipping)."""
    out, owed = [], 0
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" * (owed + 1) if c == "\n" else " ")
                owed = 0 if c == "\n" else owed
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            out.append("  ")
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(" " * (end - i))
            i = end
            continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            owed += text.count("\n", i, j)
            i = j + 1
            continue
        if c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            match = re.match(r"'(?:\\.|[^\\'\n])'", text[i:i + 8])
            if match:
                out.append(" " * len(match.group(0)))
                i += len(match.group(0))
                continue
        out.append("\n" * (owed + 1) if c == "\n" else c)
        owed = 0 if c == "\n" else owed
        i += 1
    return "".join(out)


class ModifierTests(unittest.TestCase):
    def test_a_declaration_is_read_behind_every_modifier_lean_accepts(self):
        # Unread, its hypotheses name no premise. Lean 4.34 takes `public` and `meta` in a file
        # without `module` too.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "A.lean"
            for modifiers in ("private", "protected", "public", "meta", "public meta", "public nonrec", "nonrec"):
                path.write_text(f"theorem first : True := trivial\n{modifiers} theorem second : True := trivial\n")
                self.assertEqual([(d.kind, d.name) for d in premises.parse_file(path, Path(directory)).decls],
                                 [("theorem", "first"), ("theorem", "second")], modifiers)
            for form in ("import", "public import", "meta import", "public meta import", "import all"):
                path.write_text(f"module\n{form} ZigLean.Mem.Basic\n")
                self.assertEqual(premises.parse_file(path, Path(directory)).imports, ["ZigLean.Mem.Basic"], form)


class StripCommentsTests(unittest.TestCase):
    """The fast `strip_comments` equals the character-at-a-time definition on every tracked Lean
    file and on edge cases (nested and unclosed comments, delimiters at the ends, strings with
    escapes, character literals, `-/-` and `/-/` overlaps, non-ASCII text)."""

    CASES = ["", "-", "/", "'", '"', "--", "/-", "-/", "/-/", "-/-", "/--/", "/- /- -/ x -/ y",
             "a /- b\nc -/ d", "unclosed /- comment\nlines", "x -- c\ny", "x--", 'a "s\\"t" b',
             'a "unterminated', "f 'a' g' 'b' h'' '\\n' '", "λ x ⟨y⟩ -- ∀\n/- ∃ -/ z", "a-b/c'd\"e\"",
             "/-! doc -/\ndef x := 1 -/-/ /-/-/", "''' '-' '/'", "a\\\"b"]

    def test_equals_reference(self):
        for text in self.CASES:
            with self.subTest(text=text):
                self.assertEqual(premises.strip_comments(text), strip_comments_reference(text))
        files = subprocess.run(["git", "ls-files", "*.lean"], cwd=ROOT, text=True, capture_output=True,
                               check=True).stdout.split()
        self.assertTrue(files)
        for name in files:
            text = (ROOT / name).read_text(encoding="utf-8", errors="replace")
            with self.subTest(file=name):
                self.assertEqual(premises.strip_comments(text), strip_comments_reference(text))


class ClosureRuleTests(unittest.TestCase):
    """The committed closure rules over sample closure tokens (no repository scan)."""

    @classmethod
    def setUpClass(cls):
        cls.config = premises.load_config(ROOT / "assurance/premises.json")

    def premises_of(self, token):
        via = {}
        premises.apply_rules(self.config, via, [token], "closure")
        return set(via)

    def test_thr05_skips_the_futex_key_layer(self):
        # The key layer (`Mem.Basic`: the key type and its address) is not the futex model: the
        # modules that fall back to `Mem.Basic`'s tokens must not derive THR-05.
        for token in ["Zig.FutexKey", "Zig.instDecidableEqFutexKey", "Zig.futexAddr",
                      "Zig.futexKeyOf", "Zig.futexKeyOf.match_1", "Zig.futexKeyOf_run",
                      "Zig.futexKeyOf'", "Zig.FutexKey.ne_of_shared"]:
            with self.subTest(token=token):
                self.assertNotIn("THR-05", self.premises_of(token))

    def test_thr05_keeps_the_futex_model(self):
        # Only an occurrence that is a key-layer word is skipped: a name that merely starts
        # with one, or a futex-model name that also mentions one, keeps THR-05.
        for token in ["Zig.Thread.futexWait", "Zig.Thread.futexWakePtr", "Zig.futexWaitC",
                      "Zig.Conc.futexAddressWake", "Zig.Conc.FutexKeyedWait", "Zig.futexAddrα",
                      "Zig.Thread.futexWait_futexAddr_eq", "Zig.Conc.futexWake.FutexKey.ne",
                      "Zig.Conc.Proto.WP.futexKey"]:
            with self.subTest(token=token):
                self.assertIn("THR-05", self.premises_of(token))

    def test_os_futex_rows_are_osf(self):
        found = self.premises_of("Zig.Os.futexWake")
        self.assertIn("OSF-02", found)
        self.assertNotIn("THR-05", found)


if __name__ == "__main__":
    unittest.main()
