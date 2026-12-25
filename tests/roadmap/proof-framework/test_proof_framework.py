"""scripts/proof-framework.py: new judgments, tactics, registries and legacy users fail; the file only
shrinks."""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location("proof_framework", ROOT / "scripts/proof-framework.py")
pf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pf)


def git(repo, *args):
    subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)


class Scan(unittest.TestCase):
    def test_judgments(self):
        js, _, _ = pf.scan_file("A.lean", "def FooTriple (P : Assn) : Prop := True\n"
                                          "structure BarTemplate where\n  x : Nat\n"
                                          "def applyTemplate : Nat := 0\n-- def NotTriple := 0\n")
        self.assertEqual(js, {"FooTriple", "BarTemplate"})

    def test_every_modifier_lean_accepts_before_a_declaration(self):
        # Lean 4.34 takes `public`, `meta` and `nonrec` in a file without `module` too.
        for modifiers in ("private", "protected", "public", "meta", "public meta", "public protected", "nonrec",
                          "public noncomputable", "public nonrec", "public partial", "unsafe", "@[expose] public"):
            self.assertEqual(pf.scan_file("A.lean", f"{modifiers} def FooTriple (P : Assn) : Prop := True\n")[0],
                             {"FooTriple"}, modifiers)
            self.assertEqual(pf.scan_file("A.lean", f"{modifiers} def Holds (c : MemM Nat) (P : Assn) : Prop :=\n"
                                                    "  True\n")[0], {"Holds"}, modifiers)

    def test_structural_judgments(self):
        js, _, _ = pf.scan_file("A.lean", (
            # suffix-less judgments: a program with a postcondition, a contract, a step relation
            "def Holds {α : Type} (x : ConcM Tgt α) (Q : α → Mem → Prop) : Prop :=\n  True\n"
            "def Post (c : MemM α) (P : FAssn) (Q : α → FAssn) : Prop := True\n"
            "structure LockImpl (Tgt : Type) where\n  lock : Ptr → ConcM Tgt Unit\n"
            "  lock_ok : ∀ P : Nat → Prop, True\n"
            "structure Ledger2 (I : Nat) where\n  B : Nat → FAssn\n"
            "structure Moves (m m' : Mem) : Prop where\n  same : m'.current = m.current\n"
            # plain lemmas and data: not judgments
            "theorem t (c : MemM α) (Q : α → Prop) : True := trivial\n"
            "def size (c : MemM α) : Nat := 0\n"
            "def Pure (n : Nat) (Q : Nat → Prop) : Prop := Q n\n"
            "def Same (m m' : Mem) : Prop := m = m'\n"
            "structure Config where\n  n : Nat\n  run : Nat → MemM Nat\n"))
        self.assertEqual(js, {"Holds", "Post", "LockImpl", "Ledger2", "Moves"})

    def test_a_head_ends_at_the_first_alternative(self):
        text = ("inductive NoRet (J : Mem → Prop) :\n    {n : Nat} → CoN Tgt β n → Prop\n"
                "  | out {n : Nat} : NoRet J (.leaf (n := n) none)\n\n"
                "def Safe (Q : β → Mem → Prop) : {n : Nat} → CoN Tgt β n → Prop\n"
                "  | _, .leaf none => True\n\n"
                "def count (ok : Bool → Prop) : CoN Tgt β n → Nat\n  | .leaf _ => 0\n")
        self.assertEqual(pf.scan_file("A.lean", text)[0], {"NoRet", "Safe"})

    def test_contract_with_a_named_postcondition(self):
        # PR #971 (53dbda393..dfb8c06ef, Proofs/Atomics/StackCode.lean): a code structure whose
        # field states a judgment with a fixed named postcondition has no `Assn`, `Res` or `→ Prop`.
        js, _, _ = pf.scan_file("A.lean", (
            "structure StackCode (Tgt : Type) where\n  tail : Ptr → BitVec 32 → CM Tgt σ E\n"
            "  tail_wp : ∀ {s : σ} {m : Mem} {d : Nat} {v : BitVec 32},\n"
            "    (proto pushOf).WP 0 ((tail sPtr v).run s) (StackCode.tailPost pushOf ret) G m d\n"
            "  main : ConcM Tgt (Except ErrName (BitVec 32))\n"
            "structure Wrapped where\n  run : MemM Unit\n  ok : FTriple emp run tailPost\n"
            "structure Total where\n  run : MemM Unit\n  ok : FTotalTriple emp run tailPost\n"
            "structure Conc where\n  run : ConcM Tgt Unit\n  ok : CTriple I run tailPost\n"
            # a judgment in a list is not a binder of its name
            "structure Listed where\n  run : MemM Unit\n  ok : ∀ t ∈ [FTriple emp run tailPost, True], t\n"
            # a variable or a type field whose name ends like a judgment is not one
            "structure Code (Tgt : Type) where\n  main : ConcM Tgt Unit\n"
            "  tail_eq : ∃ (Stk : Type) (_ : Enc Stk), StackDec Stk nextOf\n"
            "  Spec : Type\n  spec_of : Spec → Nat\n"
            # a judgment without a program field is not a contract
            "structure NoProgram where\n  ok : FTriple emp c tailPost\n"))
        self.assertEqual(js, {"StackCode", "Wrapped", "Total", "Conc", "Listed"})

    def test_contract_through_a_judgment_alias(self):
        # PR #1259 (Proofs/Lists/AppendCode.lean): a field whose type is a Prop-valued alias of the
        # same file that states a judgment (`ArrayListCode.pos : AppendPos …`) states that judgment.
        js, _, _ = pf.scan_file("A.lean", (
            "abbrev AppendPos (f : Nat → ConcM Tgt Unit) : Prop :=\n  ∀ n, CTriple emp (f n) tailPost\n"
            "abbrev Small (n : Nat) : Prop :=\n  n < 3\n"
            "structure Code (Tgt : Type) where\n  run : Nat → ConcM Tgt Unit\n  pos : AppendPos run\n"
            # an alias that states no judgment, or a structure without a program field, is not one
            "structure Bounded (Tgt : Type) where\n  run : Nat → ConcM Tgt Unit\n  ok : Small 2\n"
            "structure NoProgram where\n  pos : AppendPos f\n"))
        self.assertEqual(js, {"Code"})

    def test_tactics(self):
        _, ts, _ = pf.scan_file("A.lean", 'syntax (name := s) "my_step"\n  term : tactic\n'
                                          'macro "my_norm" : tactic => `(tactic| simp)\n'
                                          'macro_rules\n  | `(tactic| fsym_fact) => `(tactic| omega)\n'
                                          'macro_rules\n  | `(tactic| my_step $t) => `(tactic| exact $t)\n'
                                          'syntax foo := "x"\n')
        self.assertEqual(ts, {("syntax", "my_step"), ("syntax", "my_norm"), ("rules", "fsym_fact")})

    def test_rules_on_the_line_of_their_command(self):
        for head in ("macro_rules", "local macro_rules", "scoped macro_rules", "macro_rules (kind := k)",
                     "elab_rules : tactic", "local elab_rules : tactic", "@[inline] local macro_rules"):
            self.assertEqual(pf.scan_file("A.lean", head + " | `(tactic| fsym) => `(tactic| skip)\n")[1],
                             {("rules", "fsym")}, head)

    def test_commands(self):
        _, ts, _ = pf.scan_file("A.lean", 'elab "if_decl " id:ident " in " cmds:command* " end_if" : command => do\n'
                                          '  if found then cmds.forM elabCommand\n'
                                          'macro "gen_specs" : command => `(tactic| simp)\n'
                                          'macro_rules\n  | `(command| gated_block $i $c*) => `(command| skip)\n'
                                          'elab_rules : command\n  | `(if_decl $i in $c* end_if) => pure ()\n'
                                          'macro_rules\n  | `(my_term $t) => `($t)\n')
        self.assertEqual(ts, {("command", "if_decl"), ("command", "gen_specs"),
                              ("command-rules", "gated_block")})

    def test_simp_like_tactic(self):
        _, ts, _ = pf.scan_file("A.lean", 'declare_simp_like_tactic (all := true) simpAllX "simp_all_x " (autoUnfold := true)\n'
                                          '/-- doc -/\ndeclare_simp_like_tactic simpX "simp_x " (autoUnfold := true)\n'
                                          'def kw := "declare_simp_like_tactic"\n')
        self.assertEqual(ts, {("syntax", "simp_all_x"), ("syntax", "simp_x")})

    def test_registries(self):
        found = pf.scan_registries(
            "register_simp_attr my_set\n"
            "/-- doc -/\nregister_label_attr my_label\n"
            "register_grind_attr my_grind\n"
            "initialize registerBuiltinAttribute {\n  name := `my_rule\n  descr := \"d\"\n"
            "  add := fun decl _ kind => ext.add decl kind\n}\n"
            "initialize tagExt : TagAttribute ← registerTagAttribute `my_tag \"d\"\n"
            "builtin_initialize Lean.registerParametricAttribute { name := `my_param, descr := \"d\" }\n"
            "initialize registerEnumAttributes\n  [(`a_one, \"d\", 1), (`a_two, \"d\", 2)]\n"
            "initialize registerSimpAttr `my_simp \"d\"\n"
            "initialize ext ← Lean.KeyedDeclsAttribute.init { builtinName := `b, name := `my_keyed }\n"
            "initialize registerBuiltinAttribute <| mkImpl\n"
            "declare_aesop_rule_sets [RuleA, RuleB]\n")
        self.assertEqual(found, {
            ("simp-set", "my_set"), ("attribute", "my_label"), ("attribute", "my_grind"),
            ("attribute", "my_rule"), ("attribute", "my_tag"), ("attribute", "my_param"),
            ("attribute", "a_one"), ("attribute", "a_two"), ("simp-set", "my_simp"),
            ("attribute", "my_keyed"), ("attribute", "mkImpl"),
            ("rule-set", "RuleA"), ("rule-set", "RuleB")})
        # An attribute that the file cannot name is recorded by its argument, for the reviewer.
        self.assertEqual(pf.scan_registries("initialize registerBuiltinAttribute { name := n, descr := d }\n"),
                         {("attribute", "n")})
        self.assertEqual(pf.scan_registries("initialize registerBuiltinAttribute impl\n"),
                         {("attribute", "impl")})
        self.assertEqual(pf.scan_registries("initialize registerSimpleTagAttr `t\ninitialize registerSimprocAttr `s\n"),
                         {("attribute", "t"), ("simp-set", "s")})
        # A block comment is whitespace to Lean: one glued between the command and its name hides
        # neither.
        self.assertEqual(pf.scan_registries("register_simp_attr/- c -/hidden\n"), {("simp-set", "hidden")})

    def test_registry_applications_are_not_declarations(self):
        self.assertEqual(pf.scan_registries(
            "@[fsym] theorem a : True := trivial\n@[fsym_norm, simp] theorem b : True := trivial\n"
            "attribute [fsym_atom] Junk\nattribute [local simp] foo\n"
            "example : True := by simp [fsym_norm]\n"
            "simproc [fsym_norm] reduceFoo (foo _) := fun e => pure .continue\n"
            "dsimproc [fsym_norm, fsym_arith] reduceBar (_) := fun e => pure .continue\n"
            # comments and strings are not code; a definition of a registration function registers nothing
            "-- register_simp_attr in_comment\n/- initialize registerBuiltinAttribute { name := `in_block } -/\n"
            'def kws := ["register_simp_attr", "builtin_initialize", "declare_simp_like_tactic"]\n'
            "def registerFooAttr (n : Name) : IO Unit := pure ()\n"
            # extensions, trace classes and options add no attribute
            "initialize fooExt : SimpleScopedEnvExtension Name (Array Name) ←\n"
            "  registerSimpleScopedEnvExtension { addEntry := fun s n => s.push n, initial := #[] }\n"
            "initialize registerTraceClass `fsym\n"), set())

    def test_registry_status(self):
        self.assertEqual(pf.default_status({"registry": "fsym_run", "kind": "attribute", "module": "A"}), "target")
        self.assertEqual(pf.default_status({"registry": "my_set", "kind": "simp-set", "module": "A"}),
                         "legacy-to-retire")

    def test_legacy(self):
        self.assertEqual(pf.scan_file("A.lean", "theorem t : TTriple P c Q := h\n")[2], "names TTriple")
        # An import line is not a use of the name `Triple`; a Conc-cluster import is a legacy use.
        self.assertIsNone(pf.scan_file("A.lean", "import ZigLean.Sep.Core.Triple\ndef x := 1\n")[2])
        # `ZigLean/Sep` is the one logic's directory: a module there is not legacy by its name.
        for module in ("Triple", "Loop", "Block", "Try", "Cost", "Witness", "Mmap", "AllocSpec"):
            self.assertIsNone(pf.scan_file("A.lean", f"import ZigLean.Sep.{module}\ndef x := 1\n")[2])
        self.assertEqual(pf.scan_file("A.lean", "import ZigLean.Conc.Csl\n")[2], "imports ZigLean.Conc.Csl")
        self.assertEqual(pf.scan_file("A.lean", "import ZigLean.Conc.TlsLemmas\n")[2],
                         "imports ZigLean.Conc.TlsLemmas")
        for form in ("public import", "meta import", "public meta import", "import all", " import"):
            self.assertEqual(pf.scan_file("A.lean", f"module\n{form} ZigLean.Conc.Csl\n")[2],
                             "imports ZigLean.Conc.Csl", form)
        self.assertIsNone(pf.scan_file("A.lean", "import ZigLean.Conc.Logic\n")[2])
        self.assertIsNone(pf.scan_file("A.lean", "import ZigLean.Sep.Core.Logic\n"
                                                  "theorem t : FTriple P c Q := FTriple.ofTriple h\n"
                                                  "-- Triple\ndef s := \"Triple\"\n")[2])


class Ratchet(unittest.TestCase):
    def setUp(self):
        # The scratch repository has no `origin`: without --base, CI would fetch its base branch.
        env = mock.patch.dict(os.environ)
        env.start()
        self.addCleanup(env.stop)
        os.environ.pop("GITHUB_ACTIONS", None)
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        git(self.repo, "init", "-q")
        git(self.repo, "config", "user.email", "t@example.com")
        git(self.repo, "config", "user.name", "t")
        (self.repo / "assurance").mkdir()
        (self.repo / "Old.lean").write_text("theorem a : Triple P c Q := h\ndef OldTriple : Prop := True\n")
        (self.repo / "New.lean").write_text("theorem b : FTriple P c Q := h\n")
        (self.repo / "Attr.lean").write_text("register_simp_attr base_set\n"
                                             "initialize registerBuiltinAttribute {\n  name := `base_attr\n"
                                             "  add := fun decl _ kind => baseExt.add decl kind\n}\n")
        git(self.repo, "add", ".")
        self.assertEqual(pf.main(["--root", str(self.repo), "--write"]), 0)
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "base")

    def tearDown(self):
        self.tmp.cleanup()

    def check(self, base="HEAD"):
        return pf.main(["--root", str(self.repo), f"--base={base}"])

    def diagnostics(self, base="HEAD"):
        """(exit code, stderr) of the check."""
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            return self.check(base), err.getvalue()

    def test_clean(self):
        self.assertEqual(self.check(), 0)

    def test_unreadable_base_fails(self):
        missing = "0" * 40
        code, err = self.diagnostics(missing)
        self.assertEqual(code, 1)
        self.assertIn(f"cannot read comparison base {missing!r}", err)
        # A valid commit without the inventory is not a successful comparison either.
        path = self.repo / pf.FILE
        original = path.read_text()
        git(self.repo, "rm", "--", pf.FILE)
        git(self.repo, "commit", "-qm", "comparison commit lacks inventory")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(original)
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("cannot read comparison base 'HEAD'", err)

    def test_invalid_base_does_not_approve_a_current_addition(self):
        (self.repo / "New.lean").write_text("def NewReturns : Prop := True\n")
        self.assertEqual(pf.main(["--root", str(self.repo), "--write"]), 0)
        self.assertEqual(self.check(), 1)
        code, err = self.diagnostics("0" * 40)
        self.assertEqual(code, 1)
        self.assertIn("cannot read comparison base", err)

    def test_empty_explicit_base_is_rejected(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as raised:
            self.check("")
        self.assertEqual(raised.exception.code, 2)
        self.assertIn("--base must name a comparison revision", err.getvalue())

    def test_commit_revisions_pass(self):
        git(self.repo, "branch", "baseline")
        git(self.repo, "tag", "-a", "baseline-tag", "-m", "base tag")
        for base in ("HEAD", "refs/heads/baseline", "baseline-tag", "HEAD~0", "baseline-tag^{}"):
            with self.subTest(base=base):
                self.assertEqual(self.diagnostics(base), (0, ""))

    def test_index_is_not_a_comparison_commit(self):
        (self.repo / "New.lean").write_text("def NewReturns : Prop := True\n")
        self.assertEqual(pf.main(["--root", str(self.repo), "--write"]), 0)
        git(self.repo, "add", pf.FILE)
        self.assertEqual(self.check(), 1)
        code, err = self.diagnostics(":0")
        self.assertEqual(code, 1)
        self.assertIn("must resolve to a commit", err)

    def test_non_commit_objects_and_option_like_bases_fail(self):
        for base in ("HEAD^{tree}", f"HEAD:{pf.FILE}", "--help"):
            with self.subTest(base=base):
                code, err = self.diagnostics(base)
                self.assertEqual(code, 1)
                self.assertIn("must resolve to a commit", err)

    def test_path_cannot_absorb_commit_suffix(self):
        (self.repo / "New.lean").write_text("def NewReturns : Prop := True\n")
        self.assertEqual(pf.main(["--root", str(self.repo), "--write"]), 0)
        shadow = self.repo / "payload^{commit}" / pf.FILE
        shadow.parent.mkdir(parents=True)
        shadow.write_text((self.repo / pf.FILE).read_text())
        git(self.repo, "add", "payload^{commit}")
        git(self.repo, "commit", "-qm", "literal suffix path with matching inventory")
        self.assertEqual(self.check(), 1)
        code, err = self.diagnostics("HEAD:payload")
        self.assertEqual(code, 1)
        self.assertIn("must resolve to a commit", err)

    def test_empty_comparison_inventory_fails(self):
        path = self.repo / pf.FILE
        original = path.read_text()
        path.write_text("")
        git(self.repo, "add", pf.FILE)
        git(self.repo, "commit", "-qm", "empty comparison inventory")
        path.write_text(original)
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("inventory is not valid JSON", err)

    def test_new_judgment_fails(self):
        (self.repo / "New.lean").write_text("def NewReturns : Prop := True\n")
        self.assertEqual(self.check(), 1)

    def test_new_suffixless_judgment_fails(self):
        (self.repo / "New.lean").write_text("def Holds (x : ConcM Tgt α) (Q : α → Prop) : Prop := True\n")
        self.assertEqual(self.check(), 1)

    def test_new_contract_with_a_named_postcondition_fails(self):
        (self.repo / "New.lean").write_text(
            "structure Code where\n  tail : ConcM Tgt Unit\n  tail_wp : (proto f).WP 0 tail tailPost G m d\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("New: new program judgment `Code`", err)

    def test_new_lemma_passes(self):
        (self.repo / "New.lean").write_text("theorem l (x : MemM α) (Q : α → Prop) : True := trivial\n"
                                            "def helper (x : MemM α) : Nat := 0\n")
        self.assertEqual(self.check(), 0)

    def test_new_tactic_fails(self):
        (self.repo / "New.lean").write_text('macro "my_tac" : tactic => `(tactic| rfl)\n')
        self.assertEqual(self.check(), 1)

    def test_new_command_fails(self):
        (self.repo / "New.lean").write_text('elab "skip_unless " id:ident cmds:command* : command => pure ()\n')
        self.assertEqual(self.check(), 1)

    def test_new_simp_set_fails(self):
        (self.repo / "New.lean").write_text("register_simp_attr my_set\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("New: new simp-set declaration `my_set`", err)

    def test_new_attribute_initializer_fails(self):
        (self.repo / "New.lean").write_text('initialize tagExt : TagAttribute ← registerTagAttribute `my_tag "d"\n')
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("New: new attribute declaration `my_tag`", err)

    def test_new_registry_in_an_existing_module_fails(self):
        (self.repo / "Attr.lean").write_text((self.repo / "Attr.lean").read_text() + "register_label_attr my_label\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("Attr: new attribute declaration `my_label`", err)

    def test_applying_a_registry_passes(self):
        (self.repo / "New.lean").write_text("@[base_attr] theorem t : True := trivial\n"
                                            "attribute [base_attr] foo\nattribute [local base_set] bar\n"
                                            "example : True := by simp [base_set]\n"
                                            "simproc [base_set] reduceFoo (foo _) := fun e => pure .continue\n")
        self.assertEqual(pf.scan_registries((self.repo / "New.lean").read_text()), set())
        self.assertEqual(self.diagnostics(), (0, ""))

    def test_removed_registry_must_be_deleted_from_the_file(self):
        (self.repo / "Attr.lean").write_text("register_simp_attr base_set\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("attribute declaration `base_attr` (Attr) is gone; delete its entry", err)
        pf.main(["--root", str(self.repo), "--write"])  # the entry is deleted
        self.assertEqual(self.check(), 0)

    def test_registry_only_shrinks_unless_approved(self):
        (self.repo / "New.lean").write_text("register_simp_attr fsym_new\n")
        pf.main(["--root", str(self.repo), "--write"])
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("is not in HEAD's file", err)
        git(self.repo, "checkout", "--", pf.FILE)
        pf.main(["--root", str(self.repo), "--write", "--approve", "coordinator, 2026-10-16, test"])
        entry = next(e for e in json.loads((self.repo / pf.FILE).read_text())["registries"]
                     if e["registry"] == "fsym_new")
        self.assertEqual(entry, {"registry": "fsym_new", "kind": "simp-set", "module": "New", "status": "target",
                                 "approved": "coordinator, 2026-10-16, test"})
        self.assertEqual(self.check(), 0)

    def test_retiring_entry_stays_retiring_when_moved(self):
        (self.repo / "Old.lean").write_text("theorem a : Triple P c Q := h\n")
        (self.repo / "Moved.lean").write_text("def OldTriple : Prop := True\n")
        git(self.repo, "add", "Moved.lean")
        pf.main(["--root", str(self.repo), "--write", "--approve", "coordinator, test (relocation)"])
        self.assertEqual(self.check(), 0)
        data = json.loads((self.repo / pf.FILE).read_text())
        entry = next(e for e in data["judgments"] if e["name"] == "OldTriple")
        self.assertEqual(entry["status"], "legacy-to-retire")
        entry["status"] = "target"
        (self.repo / pf.FILE).write_text(json.dumps(data, indent=2) + "\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("stays so", err)
        entry["status_approved"] = "maintainer, test"
        (self.repo / pf.FILE).write_text(json.dumps(data, indent=2) + "\n")
        self.assertEqual(self.check(), 0)

    def test_relocated_entry_is_not_new(self):
        # scripts/regen.py --relocate: a module that a relocation file moves keeps its entries, also
        # one without an approval of its own (a seeded `target` entry such as `FTriple`'s).
        (self.repo / "Dir").mkdir()
        (self.repo / "Dir/A.lean").write_text("def DirTriple : Prop := True\n")
        git(self.repo, "add", ".")
        pf.main(["--root", str(self.repo), "--write"])
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "seeded")
        (self.repo / "Dir2").mkdir()
        git(self.repo, "mv", "Dir/A.lean", "Dir2/A.lean")
        pf.main(["--root", str(self.repo), "--write"])
        entry = next(e for e in json.loads((self.repo / pf.FILE).read_text())["judgments"] if e["name"] == "DirTriple")
        self.assertEqual((entry["module"], "approved" in entry), ("Dir2.A", False))
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("is not in HEAD's file", err)
        (self.repo / pf.RELOCATIONS).mkdir(parents=True)
        group = {"from": "Dir", "to": "Dir2", "modules": ["A"]}
        (self.repo / pf.RELOCATIONS / "t.json").write_text(json.dumps({"groups": [group]}))
        self.assertEqual(self.check(), 0)
        # only the recorded move: another target is new
        group["to"] = "Dir3"
        (self.repo / pf.RELOCATIONS / "t.json").write_text(json.dumps({"groups": [group]}))
        self.assertEqual(self.check(), 1)

    def test_new_legacy_user_fails(self):
        (self.repo / "New.lean").write_text("import ZigLean.Conc.Csl\n")
        self.assertEqual(self.check(), 1)

    def declare_retiring_tactic(self):
        """Commit a base in which `Old.lean` declares the tactic to retire `rt_old` and uses it once."""
        (self.repo / "Old.lean").write_text(
            'syntax "rt_old" : tactic\nmacro_rules | `(tactic| rt_old) => `(tactic| skip)\n'
            "theorem a : True := by rt_old\n")
        pf.main(["--root", str(self.repo), "--write"])
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "uses")
        self.assertEqual(self.check(), 0)

    def test_tactic_uses_are_recorded_per_file(self):
        self.declare_retiring_tactic()
        uses = json.loads((self.repo / pf.FILE).read_text())["tactic_uses"]
        self.assertEqual([(u["path"], u["tactic"], u["count"]) for u in uses], [("Old.lean", "rt_old", 2)])

    def test_new_use_in_an_allowed_file_fails(self):
        self.declare_retiring_tactic()
        with (self.repo / "Old.lean").open("a") as f:
            f.write("theorem a2 : True := by rt_old\n")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("Old.lean: 1 new use(s) of the tactic to retire `rt_old`", err)

    def test_use_in_a_new_file_fails(self):
        self.declare_retiring_tactic()
        (self.repo / "Fresh.lean").write_text("theorem b : True := by rt_old\n")
        git(self.repo, "add", ".")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("Fresh.lean: 1 new use(s)", err)

    def test_removed_use_shrinks_the_list(self):
        self.declare_retiring_tactic()
        (self.repo / "Old.lean").write_text('syntax "rt_old" : tactic\ntheorem a : True := trivial\n')
        self.assertEqual(self.check(), 1)  # the entry is stale until it is lowered
        pf.main(["--root", str(self.repo), "--write"])
        self.assertEqual(json.loads((self.repo / pf.FILE).read_text())["tactic_uses"], [])
        self.assertEqual(self.check(), 0)

    def test_use_in_a_comment_or_string_is_ignored(self):
        self.declare_retiring_tactic()
        (self.repo / "Fresh.lean").write_text(
            "-- by rt_old\n/- rt_old\n /- rt_old -/ rt_old -/\ndef s := \"rt_old\"\n"
            "theorem c : True := by rt_older\n")
        git(self.repo, "add", ".")
        self.assertEqual(self.check(), 0)

    def test_name_in_an_attribute_command_is_ignored(self):
        self.declare_retiring_tactic()
        (self.repo / "Fresh.lean").write_text("attribute [simp] rt_old Foo.rt_old\n"
                                              "attribute [simp] a in\ntheorem d : True := by rt_old\n")
        git(self.repo, "add", ".")
        code, err = self.diagnostics()
        self.assertEqual(code, 1)  # only the tactic after `attribute … in` counts
        self.assertIn("Fresh.lean: 1 new use(s)", err)

    def test_raised_count_needs_approval_against_base(self):
        self.declare_retiring_tactic()
        with (self.repo / "Old.lean").open("a") as f:
            f.write("theorem a2 : True := by rt_old\n")
        pf.main(["--root", str(self.repo), "--write"])
        code, err = self.diagnostics()
        self.assertEqual(code, 1)
        self.assertIn("rises from 2 to 3", err)

    def test_stale_entry_fails(self):
        (self.repo / "Old.lean").write_text("theorem a : FTriple P c Q := h\n")
        self.assertEqual(self.check(), 1)

    def test_only_shrinks_unless_approved(self):
        (self.repo / "New.lean").write_text("def NewReturns : Prop := True\n")
        pf.main(["--root", str(self.repo), "--write"])
        self.assertEqual(self.check(), 1)
        path = self.repo / pf.FILE
        data = json.loads(path.read_text())
        for e in data["judgments"]:
            if e["name"] == "NewReturns":
                e["approved"] = "coordinator, 2026-10-12, test"
        path.write_text(json.dumps(data))
        self.assertEqual(self.check(), 0)


if __name__ == "__main__":
    unittest.main()
