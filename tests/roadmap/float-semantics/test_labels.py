#!/usr/bin/env python3
"""F01 float-semantics label regressions, with negative controls. No Lean build.

The checked-environment controls (a compiled unlabeled theorem) are in
tests/roadmap/assurance/check.sh; these tests drive the same code on synthetic graphs.
"""
import copy
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


fs = load('float_semantics', 'scripts/float-semantics.py')
audit = load('assumptions', 'scripts/assumptions.py')
ALL = ['0.14.1', '0.15.2', '0.16.0']
ALL_TARGETS = ['aarch64-linux', 'aarch64-macos', 'x86_64-linux']
IEEE = {'semantics': 'ieee', 'targets': ALL_TARGETS, 'correspondence': 'model'}
ABSTRACT = {'semantics': 'abstract-spec', 'targets': ALL_TARGETS, 'correspondence': 'model'}
RT = {'semantics': 'compiler-rt', 'zig_versions': ALL, 'targets': ALL_TARGETS, 'correspondence': 'model'}
# Every supported version (zig-patch/versions.toml), the only version list a combined label takes.
EVERY = sorted(fs.supported_versions(), key=lambda v: tuple(map(int, v.split('.'))))
BOTH = {'semantics': 'ieee+compiler-rt', 'zig_versions': EVERY, 'targets': ALL_TARGETS, 'correspondence': 'model'}
BOTH_FAST = dict(BOTH, semantics='ieee+compiler-rt+fast-envelope')


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


class GeneratedNameTests(unittest.TestCase):
    def test_registry_module_spelling_keeps_declaration_grammar(self):
        for module in ("Proofs.Dep'", 'Proofs.Check!', 'Fixture.Witness?'):
            self.assertEqual(fs.split_key(module + '::value_spec'), (module, 'value_spec'))
        for module in ('A..B', 'A/B', '../A', 'A B', '«A»', ''):
            with self.subTest(module=module), self.assertRaisesRegex(ValueError, 'invalid registry key'):
                fs.split_key(module + '::value_spec')
        with self.assertRaisesRegex(ValueError, 'invalid registry key'):
            fs.split_key('Proofs.Valid::bad/name')

    def test_private_theorems_are_not_compiler_generated(self):
        self.assertFalse(fs.is_auxiliary('_private.ZigLean.Float.Ops.0.add_comm'))
        self.assertFalse(fs.is_auxiliary('Foo._bar'))
        self.assertTrue(fs.is_auxiliary('_private.ZigLean.Float.Ops.0.add_comm._proof_1'))
        for name in ('A._proof_1_2', 'A.b._simp_1', 'A._sparseCasesOn_1', 'A.eq_1', 'A.injEq',
                     'A.brecOn', 'A.brecOn.eq', 'A.match_1.congr_eq_2'):
            self.assertTrue(fs.is_auxiliary(name), name)
        for name in ('brecOn_spec', 'A.brecOn_eq', 'A.eq', 'A.congr_eq', 'A.brecOn.other'):
            self.assertFalse(fs.is_auxiliary(name), name)


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.registry = json.loads((ROOT / 'assurance/float-semantics.json').read_text())
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        write(self.root / 'zig-patch/versions.toml', (ROOT / 'zig-patch/versions.toml').read_text())

    def tearDown(self):
        self.temporary.cleanup()

    def load(self, registry):
        write(self.root / 'assurance/float-semantics.json', json.dumps(registry))
        return fs.load_registry(root=self.root)

    def test_shipped_registry_is_valid_and_complete(self):
        registry = fs.load_registry()
        self.assertEqual(fs.check_sources(ROOT, registry), [])
        semantics = {entry['semantics'] for entry in [*registry['theorems'].values(), *registry['module_defaults'].values()]}
        # `ieee+compiler-rt` has no entry: a family default gives it to what reaches no flagged operation.
        self.assertEqual(semantics, set(fs.SEMANTICS) - {fs.COMBINED})
        # The interpreter families hold for every dialect: both modes and the flagged operations, every version.
        for family in ('Air2Lean.Canon', 'Air2Lean.Renumber', 'Air2Lean.Sem'):
            self.assertEqual({k: v for k, v in registry['module_defaults'][family].items() if k != 'reason'}, BOTH_FAST)
        # The certificate rules reach the values and encodings of floats only.
        self.assertEqual({k: v for k, v in registry['module_defaults']['Air2Lean.Cert'].items() if k != 'reason'}, IEEE)
        # A NaN pattern by the bits of its encoding: no operation of either mode.
        self.assertEqual(registry['theorems']['Air2Lean.Memory::Air2Lean.floatBitsNaN_f80'], ABSTRACT)
        self.assertTrue(all(e['correspondence'] == 'model' for e in registry['theorems'].values()))
        # The compiler-rt example's helper-dependent theorems are labeled with their versions.
        self.assertEqual(registry['theorems']['Proofs.Floatops.Proofs::op16_spec'], RT)
        self.assertEqual(registry['theorems']['Proofs.Floats.Proofs::clamp_spec'], IEEE)
        self.assertEqual(registry['theorems']['ZigLean.Float.RoundTrip::Zig.roundRat_finiteToRat'], ABSTRACT)

    def test_binary_correspondence_claims_are_rejected(self):
        for claim in ('binary', 'native', 'bit-exact', None):
            with self.subTest(claim=claim):
                bad = copy.deepcopy(self.registry)
                bad['theorems']['Proofs.Floats.Proofs::clamp_spec']['correspondence'] = claim
                with self.assertRaisesRegex(ValueError, 'unsupported binary-correspondence claim'):
                    self.load(bad)
        bad = copy.deepcopy(self.registry)
        bad['checks']['tests/review/Floats.lean']['correspondence'] = 'native'
        with self.assertRaisesRegex(ValueError, 'unsupported binary-correspondence claim'):
            self.load(bad)

    def test_malformed_labels_are_rejected(self):
        key = 'Proofs.Floatops.Proofs::op16_spec'
        cases = [
            ({'semantics': 'x87', 'targets': ALL_TARGETS, 'correspondence': 'model'}, 'unknown float semantics'),
            ({'semantics': 'compiler-rt', 'targets': ALL_TARGETS, 'correspondence': 'model'}, 'invalid label fields'),
            ({'semantics': 'ieee', 'correspondence': 'model'}, 'sorted unique targets'),
            (dict(IEEE, targets=[]), 'sorted unique targets'),
            (dict(IEEE, targets=['x86_64-linux', 'aarch64-macos']), 'sorted unique targets'),
            (dict(IEEE, targets=['wasm32']), 'sorted unique targets'),
            (dict(RT, zig_versions=[]), 'sorted unique Zig versions'),
            (dict(RT, zig_versions=['0.16.0', '0.15.2']), 'sorted unique Zig versions'),
            (dict(RT, zig_versions=['0.13.0']), 'unsupported Zig version'),
            (dict(IEEE, zig_versions=ALL), 'invalid label fields'),
            (dict(IEEE, note='x'), 'invalid label fields'),
            # The combined label is stated for every dialect: every supported version, no subset.
            ({k: v for k, v in BOTH.items() if k != 'zig_versions'}, 'invalid label fields'),
            (dict(BOTH, zig_versions=EVERY[:-1]), 'must list every supported Zig version'),
            (dict(BOTH, zig_versions=EVERY[1:]), 'must list every supported Zig version'),
            (dict(BOTH, zig_versions=list(reversed(EVERY))), 'sorted unique Zig versions'),
            (dict(IEEE, semantics='libm-contract'), 'invalid label fields'),
            (dict(IEEE, semantics='libm-contract', implementation='mingw'), 'needs an implementation of'),
        ]
        for entry, message in cases:
            with self.subTest(entry=entry):
                bad = copy.deepcopy(self.registry)
                bad['theorems'][key] = entry
                with self.assertRaisesRegex(ValueError, message):
                    self.load(bad)
        # A check's theorem over the certificate of one program names that program's version.
        one = copy.deepcopy(self.registry)
        one['theorems']['WholeProgram::WholeProgram.both_whole'] = dict(BOTH, zig_versions=EVERY[-1:])
        self.load(one)
        bad = copy.deepcopy(self.registry)
        bad['non_numerical'][key] = 'both'
        with self.assertRaisesRegex(ValueError, 'both labeled and exempt'):
            self.load(bad)
        bad = copy.deepcopy(self.registry)
        bad['theorems']['no-separator'] = IEEE
        with self.assertRaisesRegex(ValueError, 'invalid registry key'):
            self.load(bad)
        bad = copy.deepcopy(self.registry)
        bad['checks']['tests/review/Floats.lean']['labels'] = ['compiler-rt']
        with self.assertRaises(ValueError):
            self.load(bad)
        write(self.root / 'assurance/float-semantics.json', '{"schema_version": 1, "schema_version": 1}')
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            fs.load_registry(root=self.root)

    def test_malformed_module_defaults_are_rejected(self):
        cases = [
            ({'Proofs.Floats': dict(IEEE, reason='r')}, 'must name Air2Lean modules'),
            ({'ZigLean.Float': dict(IEEE, reason='r')}, 'must name Air2Lean modules'),
            ({'Air2Lean.': dict(IEEE, reason='r')}, 'must name Air2Lean modules'),
            ({'Air2Lean.Sem': dict(IEEE, reason='r'), 'Air2Lean.SemSink': dict(IEEE, reason='r')}, 'overlapping'),
            ({'Air2Lean.Sem': IEEE}, 'needs a reason'),
            ({'Air2Lean.Sem': dict(IEEE, reason=' ')}, 'needs a reason'),
            ({'Air2Lean.Sem': dict(IEEE, reason='r', correspondence='binary')}, 'binary-correspondence'),
            ({'Air2Lean.Sem': dict(RT, zig_versions=['0.13.0'], reason='r')}, 'unsupported Zig version'),
            ({'Air2Lean.Sem': dict(IEEE, reason='r', note='x')}, 'invalid label fields'),
        ]
        for defaults, message in cases:
            with self.subTest(defaults=defaults):
                bad = copy.deepcopy(self.registry)
                bad['module_defaults'] = defaults
                with self.assertRaisesRegex(ValueError, message):
                    self.load(bad)
        bad = copy.deepcopy(self.registry)
        del bad['module_defaults']
        with self.assertRaisesRegex(ValueError, 'unsupported float-semantics registry schema'):
            self.load(bad)

    def test_witness_commands_declare_companions(self):
        text = 'namespace A\nnonvacuity_witness t := ⟨Float.zero⟩\nliveness_witness t :=\n  rfl\nend A\n'
        self.assertEqual([(k, n) for k, n, _ in fs.declarations(text)],
                         [('theorem', 'A.t.nonvacuous'), ('theorem', 'A.t.returns')])

    def test_field_of_a_prop_structure_is_a_labelable_declaration(self):
        text = ('namespace Zig\n\nstructure Good (f : F32) : Prop where\n  /-- doc: x -/\n  low : ∀ q, q ≤ f\n'
                '  high (q : Rat) : f ≤ q\n\nstructure Data where\n  x : F32\n\nend Zig\n')
        self.assertEqual([(kind, name) for kind, name, _ in fs.declarations(text)],
                         [('field', 'Zig.Good.low'), ('field', 'Zig.Good.high')])
        # A header over several lines (`Floatops.Code`); its binders are not fields.
        text = ('structure Wide (f : F32)\n    (op : F32 → F32)\n  (g : F32) : Prop where\n  eq : op f = g\n'
                'structure Data (f : F32)\n    (g : F32) where\n  x : F32 → Prop\n')
        self.assertEqual([(kind, name) for kind, name, _ in fs.declarations(text)], [('field', 'Wide.eq')])

    def test_named_instance_is_a_labelable_declaration(self):
        # A proof-valued instance can reach the float model (the compiled audit labels it); the
        # source scan knows only named ones: an anonymous one's generated name is not in the text.
        text = 'namespace A\ninstance law {f : F} : C f where\n  p := rfl\ninstance : C g := ⟨rfl⟩\nend A\n'
        self.assertEqual([(k, n) for k, n, _ in fs.declarations(text)],
                         [('instance', 'A.law'), ('instance', None)])
        registry = fs.load_registry()
        self.assertNotIn('ZigLean.PackedLayout::Zig.lawfulPackedFloat: registry names no declared theorem',
                         fs.check_sources(ROOT, registry))
        registry['theorems']['ZigLean.PackedLayout::Zig.renamed_away'] = IEEE
        self.assertIn('ZigLean.PackedLayout::Zig.renamed_away: registry names no declared theorem',
                      fs.check_sources(ROOT, registry))

    def test_removed_label_is_reported_by_source_check(self):
        registry = fs.load_registry()
        del registry['theorems']['Proofs.Floatops.Proofs::op16_spec']
        self.assertIn('Proofs.Floatops.Proofs::op16_spec: numerical theorem lacks a float-semantics label',
                      fs.check_sources(ROOT, registry))
        registry = fs.load_registry()
        registry['theorems']['Proofs.Floats.Proofs::renamed_away'] = IEEE
        self.assertIn('Proofs.Floats.Proofs::renamed_away: registry names no declared theorem',
                      fs.check_sources(ROOT, registry))


class SourceTests(unittest.TestCase):
    """A small synthetic repository: each control changes one fact."""
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        write(self.root / 'zig-patch/versions.toml', (ROOT / 'zig-patch/versions.toml').read_text())
        write(self.root / 'ZigLean/Float/Fixture.lean',
              'namespace Zig\n\ntheorem fmt_fact (fmt : FloatFmt) : fmt = fmt := rfl\n\nend Zig\n')
        write(self.root / 'Proofs/Ex/Proofs.lean',
              'open Ex\n\ntheorem op_spec (x : Zig.F64) : f x = g x := by\n  rfl\n\n'
              'theorem nat_only (n : Nat) : n = n := rfl\n')
        write(self.root / 'tests/review/Check.lean', 'example : (Zig.Float.zero false : Zig.F32).isNaN = false := rfl\n')
        self.registry = {'schema_version': 1, 'non_numerical': {}, 'module_defaults': {},
                         'theorems': {'ZigLean.Float.Fixture::Zig.fmt_fact': ABSTRACT, 'Proofs.Ex.Proofs::op_spec': IEEE},
                         'checks': {'tests/review/Check.lean': {'labels': ['ieee'], 'correspondence': 'model'}}}

    def tearDown(self):
        self.temporary.cleanup()

    def problems(self, registry=None):
        write(self.root / 'assurance/float-semantics.json', json.dumps(registry or self.registry))
        return fs.check_sources(self.root)

    def test_positive_control(self):
        self.assertEqual(self.problems(), [])

    def test_unlabeled_theorems_fail(self):
        registry = copy.deepcopy(self.registry)
        del registry['theorems']['ZigLean.Float.Fixture::Zig.fmt_fact']
        self.assertEqual(self.problems(registry),
                         ['ZigLean.Float.Fixture::Zig.fmt_fact: numerical theorem lacks a float-semantics label'])
        write(self.root / 'Proofs/Ex/More.lean', 'theorem added (x : Zig.F32) : x = x := rfl\n')
        self.assertEqual(self.problems(), ['Proofs.Ex.More::added: numerical theorem lacks a float-semantics label'])

    def test_a_generated_certificate_needs_no_entry(self):
        # Its label is its module's, read from the dialect it records.
        theorem = 'theorem f_rt (x : Zig.F32) : x = x := rfl\n'
        for name, version, want in (
                ('Cert', 'v0_15_2', []),
                ('Unread', 'next', ['Proofs.Unread.AirCert::f_rt: numerical theorem lacks a float-semantics label'])):
            with self.subTest(name=name):
                path = self.root / f'Proofs/{name}/AirCert.lean'
                write(path, f'(@_root_.Air2Lean.Dialect.mk\n@_root_.Air2Lean.ZigVersion.{version}\n"x86_64"\n"linux"\n' + theorem)
                self.assertEqual(self.problems(), want)
                path.unlink()

    def test_mutual_end_keeps_namespace(self):
        write(self.root / 'Proofs/Ex/Mutual.lean', 'namespace Ex\n\nmutual\ndef a : Nat := 0\nend\n\n'
              'theorem after (x : Zig.F32) : x = x := rfl\n\nend Ex\n')
        self.assertEqual(self.problems(), ['Proofs.Ex.Mutual::Ex.after: numerical theorem lacks a float-semantics label'])

    def test_unlisted_or_inconsistent_checks_fail(self):
        write(self.root / 'tests/other/Rt.lean', 'example : Zig.Float.mulRt (1 : Zig.F128) 1 = 1 := by native_decide\n')
        self.assertEqual(len(self.problems()), 1)
        registry = copy.deepcopy(self.registry)
        registry['checks']['tests/other/Rt.lean'] = {'labels': ['ieee'], 'correspondence': 'model'}
        self.assertEqual(self.problems(registry),
                         ['tests/other/Rt.lean: compiler-rt helper used but no compiler-rt label listed'])
        registry['checks']['tests/other/Rt.lean']['labels'] = ['compiler-rt@0.16.0']
        self.assertEqual(self.problems(registry), [])
        registry['checks']['tests/missing/None.lean'] = {'labels': ['ieee'], 'correspondence': 'model'}
        self.assertEqual(self.problems(registry), ['tests/missing/None.lean: listed check has no float example or theorem'])

    def test_aarch64_rule_needs_aarch64_target(self):
        write(self.root / 'Proofs/Ex/A64.lean', 'theorem div_a64 (x : Zig.F80) : Zig.Float.divXf3 x x = Zig.Float.divXf3 x x := rfl\n')
        registry = copy.deepcopy(self.registry)
        registry['theorems']['Proofs.Ex.A64::div_a64'] = dict(IEEE, targets=['x86_64-linux'])
        self.assertEqual(self.problems(registry),
                         ['Proofs.Ex.A64::div_a64: uses an aarch64-only float rule but its label lists no aarch64 target'])
        registry['theorems']['Proofs.Ex.A64::div_a64'] = dict(IEEE, targets=['aarch64-macos'])
        self.assertEqual(self.problems(registry), [])

    def test_linux_mode_replaces_default_for_headerless_body(self):
        write(self.root / 'examples/ex/translate.args', '--float-semantics ieee\n')
        write(self.root / 'examples/ex/translate-linux.args', '--float-semantics compiler-rt\n')
        registry = copy.deepcopy(self.registry)
        registry['theorems']['Proofs.Ex.Proofs::op_spec'] = RT
        self.assertEqual(self.problems(registry), [])

    def test_compiler_rt_label_needs_compiler_rt_translation(self):
        registry = copy.deepcopy(self.registry)
        registry['theorems']['Proofs.Ex.Proofs::op_spec'] = RT
        self.assertEqual(self.problems(registry),
                         ['Proofs.Ex.Proofs::op_spec: compiler-rt label but the translation selects ieee'])
        write(self.root / 'examples/ex/translate.args', '--float-semantics compiler-rt\n')
        self.assertEqual(self.problems(registry), [])
        header = {'correspondence': 'model', 'float_semantics': 'ieee', 'profile': {}}
        write(self.root / 'Proofs/Ex/Gen.lean', '-- air2lean-profile: ' + json.dumps(header) + '\n')
        self.assertEqual(self.problems(registry),
                         ['Proofs.Ex.Proofs::op_spec: compiler-rt label but the translation selects ieee'])
        header['correspondence'] = 'binary'
        write(self.root / 'Proofs/Ex/Gen.lean', '-- air2lean-profile: ' + json.dumps(header) + '\n')
        with self.assertRaisesRegex(ValueError, 'generated code claims unsupported correspondence'):
            self.problems(registry)

    def test_combined_label_needs_every_dialect(self):
        # A translation selects one mode, so an example's theorem is never stated for both.
        registry = copy.deepcopy(self.registry)
        registry['theorems']['Proofs.Ex.Proofs::op_spec'] = BOTH
        self.assertEqual(self.problems(registry),
                         ['Proofs.Ex.Proofs::op_spec: ieee+compiler-rt label but the translation selects ieee only'])
        write(self.root / 'examples/ex/translate.args', '--float-semantics compiler-rt\n')
        self.assertEqual(self.problems(registry),
                         ['Proofs.Ex.Proofs::op_spec: ieee+compiler-rt label but the translation selects compiler-rt only'])

    def test_module_default_must_name_a_module(self):
        registry = copy.deepcopy(self.registry)
        registry['module_defaults']['Air2Lean.Sem'] = dict(IEEE, reason='interpreter')
        self.assertEqual(self.problems(registry), ['module_defaults::Air2Lean.Sem: module default names no module'])
        write(self.root / 'Air2Lean/SemFixture.lean', 'theorem t : True := trivial\n')
        self.assertEqual(self.problems(registry), [])

    def test_cli_exit_codes(self):
        write(self.root / 'assurance/float-semantics.json', json.dumps(self.registry))
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(fs.main(['check', '--root', str(self.root)]), 0)
            write(self.root / 'Proofs/Ex/More.lean', 'theorem added (x : Zig.F32) : x = x := rfl\n')
            self.assertEqual(fs.main(['check', '--root', str(self.root)]), 1)
            write(self.root / 'assurance/float-semantics.json', '{}')
            self.assertEqual(fs.main(['check', '--root', str(self.root)]), 2)


class GraphTests(unittest.TestCase):
    """The audit applies labels to the checked declaration graph."""
    def setUp(self):
        self.policy = audit.load_policy(ROOT / 'assurance/policy.json')
        self.registry = fs.load_registry()

    def node(self, name, module, dependencies=(), kind='definition', user_name=None):
        return {'name': name, 'user_name': user_name or name, 'module': module, 'kind': kind,
                'dependencies': list(dependencies), 'unsafe': False}

    def raw(self, theorems, extra=()):
        nodes = [self.node('Zig.Float.add', 'ZigLean.Float.Ops', ['Zig.Float.roundRat']),
                 self.node('Zig.Float.roundRat', 'ZigLean.Float.Round'),
                 self.node('Zig.Float.mulRt', 'ZigLean.Float.CompilerRt', ['Zig.Float.add']),
                 self.node('Zig.Float.divXf3', 'ZigLean.Float.CompilerRt', ['Zig.Float.add']),
                 self.node('Nat.add', 'Init.Prelude'), *extra]
        rows = []
        for name, dependencies in theorems:
            nodes.append(self.node(name, 'Proofs.Fixture', dependencies, kind='theorem'))
            rows.append({'name': name, 'module': 'Proofs.Fixture', 'axioms': []})
        return {'schema_version': 1, 'modules': ['Proofs.Fixture'], 'project_declarations': [],
                'theorems': rows, 'nodes': nodes}

    def labels(self, **entries):
        registry = copy.deepcopy(self.registry)
        registry['theorems'].update({'Proofs.Fixture::' + k: v for k, v in entries.items()})
        return registry

    def report(self, raw, registry):
        # Every project module of the fixture graph passed kernel replay.
        modules = sorted({*raw['modules'], *(n['module'] for n in raw['nodes'] if audit.needs_replay(n['module']))})
        replay = {'schema_version': 1, 'tool': 'leanchecker', 'tool_sha256': '0' * 64, 'lean_sha256': '1' * 64,
                  'toolchain': 'leanprover/lean4:test', 'modules': modules,
                  'modules_sha256': audit.modules_digest(modules), 'reused': [], 'rejected': [], 'status': 'pass'}
        return audit.apply_policy(dict(raw, kernel_replay=replay), self.policy, registry)

    def classes(self, report):
        return sorted((v['name'], v['trust_class']) for v in report['violations'])

    def test_unlabeled_numerical_theorem_fails_and_plain_theorem_passes(self):
        raw = self.raw([('add_spec', ['Zig.Float.add']), ('nat_spec', ['Nat.add'])])
        report = self.report(raw, self.registry)
        self.assertEqual(report['status'], 'fail')
        self.assertEqual(self.classes(report), [('add_spec', 'unlabeled-numerical-theorem')])
        theorems = {t['name']: t for t in report['theorems']}
        self.assertFalse(theorems['add_spec']['allowed'])
        self.assertTrue(theorems['nat_spec']['allowed'])
        self.assertNotIn('float_semantics', theorems['nat_spec'])

    def test_labels_are_recorded_without_binary_claims(self):
        raw = self.raw([('add_spec', ['Zig.Float.add']), ('round_spec', ['Zig.Float.roundRat']),
                        ('mul_spec', ['Zig.Float.mulRt'])])
        report = self.report(raw, self.labels(add_spec=IEEE, round_spec=ABSTRACT, mul_spec=RT))
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t['float_semantics'] for t in report['theorems']}
        self.assertEqual(records['mul_spec'], {'scope': 'stated', 'label': 'compiler-rt@0.14.1,0.15.2,0.16.0',
                                               'semantics': 'compiler-rt', 'zig_versions': ALL, 'targets': ALL_TARGETS,
                                               'correspondence': 'model', 'binary_correspondence': 'not_claimed'})
        self.assertEqual(records['add_spec']['label'], 'ieee')
        self.assertEqual(records['round_spec']['label'], 'abstract-spec')
        summary = report['float_semantics']
        self.assertEqual(summary['labels'], {'abstract-spec': 1, 'compiler-rt@0.14.1,0.15.2,0.16.0': 1, 'ieee': 1})
        self.assertEqual((summary['numerical_theorems'], summary['binary_correspondence']), (3, 'not_claimed'))
        self.assertEqual(summary['registry_sha256'], self.registry['sha256'])
        self.assertEqual(fs.report_problems(report, self.labels(add_spec=IEEE, round_spec=ABSTRACT, mul_spec=RT)), [])

    def test_labels_must_match_the_dependency_graph(self):
        cases = [
            ('add_spec', ['Zig.Float.add'], ABSTRACT, 'float-semantics-mismatch'),
            ('add_spec', ['Zig.Float.add'], RT, 'float-semantics-mismatch'),
            ('mul_spec', ['Zig.Float.mulRt'], IEEE, 'float-semantics-mismatch'),
            ('mul_spec', ['Zig.Float.mulRt'], ABSTRACT, 'float-semantics-mismatch'),
            ('nat_spec', ['Nat.add'], IEEE, 'stale-float-semantics-label'),
        ]
        for name, dependencies, entry, trust in cases:
            with self.subTest(name=name, entry=entry):
                report = self.report(self.raw([(name, dependencies)]), self.labels(**{name: entry}))
                self.assertEqual(self.classes(report), [(name, trust)])

    def test_combined_label_needs_both_dependencies(self):
        both = 'ieee+compiler-rt@' + ','.join(EVERY)
        report = self.report(self.raw([('exec_spec', ['Zig.Float.mulRt'])]), self.labels(exec_spec=BOTH))
        self.assertEqual(report['status'], 'pass', report['violations'])
        record = next(t for t in report['theorems'] if t['name'] == 'exec_spec')['float_semantics']
        self.assertEqual(record, dict(BOTH, scope='stated', label=both, binary_correspondence='not_claimed'))
        self.assertEqual(report['float_semantics']['labels'], {both: 1})
        # A helper port without an IEEE operation behind it.
        extra = [self.node('Zig.Float.rtOnly', 'ZigLean.Float.CompilerRt')]
        cases = [
            # No compiler-rt dependency: the combined label is rejected (IEEE only, or values only).
            ('add_spec', ['Zig.Float.add'], BOTH),
            ('round_spec', ['Zig.Float.roundRat'], BOTH),
            # A compiler-rt dependency without an IEEE operation one.
            ('rt_spec', ['Zig.Float.rtOnly'], BOTH),
            # A theorem that reaches the helper ports is still rejected with a plain `ieee` label.
            ('exec_spec', ['Zig.Float.mulRt'], IEEE),
        ]
        for name, dependencies, entry in cases:
            with self.subTest(name=name, entry=entry):
                report = self.report(self.raw([(name, dependencies)], extra), self.labels(**{name: entry}))
                self.assertEqual(self.classes(report), [(name, 'float-semantics-mismatch')])

    def test_fast_label_is_for_flagged_operations(self):
        """`fast-envelope` exactly for what reaches the model of the flagged operations (F03, MTH-09)."""
        fast = dict(IEEE, semantics='fast-envelope')
        extra = [self.node('Zig.Float.fastObserve', 'ZigLean.Float.FastOps', ['Zig.Float.add']),
                 self.node('Zig.FExpr.Permitted', 'ZigLean.Float.Fast', ['Zig.Float.roundRat'])]
        report = self.report(self.raw([('spec', ['Zig.Float.fastObserve'])], extra), self.labels(spec=fast))
        self.assertEqual(report['status'], 'pass', report['violations'])
        self.assertEqual(report['float_semantics']['labels'], {'fast-envelope': 1})
        for dependency, entry in [('Zig.Float.fastObserve', IEEE), ('Zig.Float.add', fast),
                                  ('Zig.FExpr.Permitted', fast)]:
            with self.subTest(dependency=dependency, entry=entry):
                report = self.report(self.raw([('spec', [dependency])], extra), self.labels(spec=entry))
                self.assertEqual(self.classes(report), [('spec', 'float-semantics-mismatch')])

    def test_a_theorem_for_every_dialect_that_reaches_a_flagged_operation(self):
        """`ieee+compiler-rt+fast-envelope` exactly for what reaches the helper ports and the flagged operations."""
        fast = dict(IEEE, semantics='fast-envelope')
        extra = [self.node('Zig.Float.fastObserve', 'ZigLean.Float.FastOps', ['Zig.Float.add'])]
        every = ['Zig.Float.mulRt', 'Zig.Float.fastObserve']
        for dependencies, right in [(every, BOTH_FAST), (every[:1], BOTH), (every[1:], fast), (['Zig.Float.add'], IEEE)]:
            for entry in (BOTH_FAST, BOTH, fast, IEEE):
                with self.subTest(dependencies=dependencies, entry=entry['semantics']):
                    report = self.report(self.raw([('spec', dependencies)], extra), self.labels(spec=entry))
                    self.assertEqual(self.classes(report),
                                     [] if entry == right else [('spec', 'float-semantics-mismatch')])
            # The default of a family for every dialect gives each theorem its part.
            raw = self.raw([], extra)
            for name, needs in (('all_spec', every), ('spec', dependencies)):
                raw['nodes'].append(self.node(name, 'Air2Lean.SemFixture', needs, kind='theorem'))
                raw['theorems'].append({'name': name, 'module': 'Air2Lean.SemFixture', 'axioms': []})
            raw['modules'] = ['Air2Lean.SemFixture']
            registry = copy.deepcopy(self.registry)
            registry['module_defaults'] = {'Air2Lean.Sem': dict(BOTH_FAST, reason='test family')}
            report = self.report(raw, registry)
            self.assertEqual(report['status'], 'pass', report['violations'])
            records = {t['name']: t['float_semantics']['semantics'] for t in report['theorems']}
            self.assertEqual(records, {'all_spec': BOTH_FAST['semantics'], 'spec': right['semantics']})

    def test_contract_label_names_the_assumed_implementation(self):
        """`libm-contract@open` for a contract that is a hypothesis, `@<platform>` exactly with
        the platform premise (MTH-08)."""
        open_, musl = ({'semantics': 'libm-contract', 'implementation': i, 'targets': ['x86_64-linux'],
                         'correspondence': 'model'} for i in ('open', 'musl'))
        extra = [self.node('Zig.LibmContract', 'ZigLean.Float.LibmContract', ['Zig.Float.add']),
                 self.node('Zig.PlatformLibm', 'ZigLean.Float.PlatformLibm', ['Zig.LibmContract']),
                 self.node('Zig.LibmMono', 'ZigLean.Float.LibmMono', ['Zig.Float.add'])]
        for dependency, entry, label in [
                ('Zig.LibmContract', open_, 'libm-contract@open'), ('Zig.LibmMono', open_, 'libm-contract@open'),
                ('Zig.PlatformLibm', musl, 'libm-contract@musl')]:
            report = self.report(self.raw([('spec', [dependency])], extra), self.labels(spec=entry))
            self.assertEqual(report['status'], 'pass', report['violations'])
            self.assertEqual(report['float_semantics']['labels'], {label: 1})
            record = next(t for t in report['theorems'] if t['name'] == 'spec')['float_semantics']
            self.assertEqual(record, dict(entry, scope='stated', label=label, binary_correspondence='not_claimed'))
        for dependency, entry in [('Zig.LibmContract', IEEE), ('Zig.LibmMono', IEEE), ('Zig.PlatformLibm', IEEE),
                                  ('Zig.Float.add', open_),
                                  ('Zig.LibmContract', musl), ('Zig.PlatformLibm', open_)]:
            with self.subTest(dependency=dependency, entry=entry):
                report = self.report(self.raw([('spec', [dependency])], extra), self.labels(spec=entry))
                self.assertEqual(self.classes(report), [('spec', 'float-semantics-mismatch')])

    def test_labels_record_targets(self):
        for targets in (['aarch64-macos'], ['x86_64-linux'], ALL_TARGETS, ['wasm32-freestanding', 'wasm32-wasi']):
            with self.subTest(targets=targets):
                report = self.report(self.raw([('div_spec', ['Zig.Float.divXf3'])]),
                                     self.labels(div_spec=dict(RT, targets=targets)))
                self.assertEqual(report['status'], 'pass', report['violations'])
                record = next(t for t in report['theorems'] if t['name'] == 'div_spec')['float_semantics']
                self.assertEqual(record['targets'], targets)

    def test_stale_and_wrong_exemptions_fail(self):
        registry = self.labels(gone=IEEE)
        report = self.report(self.raw([('nat_spec', ['Nat.add'])]), registry)
        self.assertEqual(self.classes(report), [('Proofs.Fixture::gone', 'stale-float-semantics-label')])
        registry = copy.deepcopy(self.registry)
        registry['non_numerical']['Proofs.Fixture::add_spec'] = 'claimed not numerical'
        report = self.report(self.raw([('add_spec', ['Zig.Float.add'])]), registry)
        self.assertEqual(self.classes(report), [('add_spec', 'float-semantics-mismatch')])
        # Labels of modules outside an explicit audit scope are not stale.
        report = self.report(self.raw([('nat_spec', ['Nat.add'])]), self.registry)
        self.assertEqual(report['status'], 'pass')

    def test_cycles_private_names_and_generated_companions(self):
        extra = [self.node('Fix.a', 'Proofs.Fixture', ['Fix.b']), self.node('Fix.b', 'Proofs.Fixture', ['Fix.a', 'Zig.Float.mulRt'])]
        raw = self.raw([('cyclic', ['Fix.a']), ('cyclic.eq_1', ['Fix.a']), ('Fix._proof_1', ['Zig.Float.add'])], extra)
        theorem = next(n for n in raw['nodes'] if n['name'] == 'cyclic')
        theorem['name'] = raw['theorems'][0]['name'] = '_private.Proofs.Fixture.0.cyclic'
        report = self.report(raw, self.labels(cyclic=RT))
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t['float_semantics'] for t in report['theorems']}
        self.assertEqual(records['_private.Proofs.Fixture.0.cyclic']['label'], 'compiler-rt@0.14.1,0.15.2,0.16.0')
        self.assertEqual(records['cyclic.eq_1']['scope'], 'compiler-generated')
        self.assertEqual(records['Fix._proof_1']['scope'], 'compiler-generated')
        self.assertEqual(report['float_semantics']['compiler_generated'], 2)
        report = self.report(raw, self.labels(cyclic=IEEE))
        self.assertEqual(self.classes(report), [('_private.Proofs.Fixture.0.cyclic', 'float-semantics-mismatch')])

    def family(self, module, theorems, defaults, **entries):
        """A graph whose theorems live in `module`, audited with `defaults` and own `entries`."""
        raw = self.raw([])
        for name, dependencies in theorems:
            raw['nodes'].append(self.node(name, module, dependencies, kind='theorem'))
            raw['theorems'].append({'name': name, 'module': module, 'axioms': []})
        raw['modules'] = [module]
        registry = copy.deepcopy(self.registry)
        registry['module_defaults'] = {k: dict(v, reason='test family') for k, v in defaults.items()}
        registry['theorems'].update({module + '::' + k: v for k, v in entries.items()})
        return self.report(raw, registry), registry

    def test_module_default_labels_unlabeled_family_theorems(self):
        report, registry = self.family('Air2Lean.SemFixture', [('exec_spec', ['Zig.Float.add']),
                                                                ('nat_spec', ['Nat.add'])],
                                       {'Air2Lean.Sem': IEEE})
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t.get('float_semantics') for t in report['theorems']}
        self.assertEqual(records['exec_spec'], dict(IEEE, scope='stated', label='ieee', module_default='Air2Lean.Sem',
                                                    binary_correspondence='not_claimed'))
        self.assertIsNone(records['nat_spec'])
        self.assertEqual(report['float_semantics']['labels'], {'ieee': 1})
        self.assertEqual(fs.report_problems(report, registry), [])

    def test_own_label_wins_over_module_default(self):
        report, _ = self.family('Air2Lean.SemFixture', [('round_spec', ['Zig.Float.roundRat']),
                                                         ('exec_spec', ['Zig.Float.add'])],
                                {'Air2Lean.Sem': IEEE}, round_spec=ABSTRACT)
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t['float_semantics'] for t in report['theorems']}
        self.assertEqual(records['round_spec']['label'], 'abstract-spec')
        self.assertNotIn('module_default', records['round_spec'])
        self.assertEqual(records['exec_spec']['module_default'], 'Air2Lean.Sem')

    def test_module_default_is_checked_against_the_graph(self):
        cases = [(IEEE, ['Zig.Float.mulRt']), (ABSTRACT, ['Zig.Float.add']), (RT, ['Zig.Float.add'])]
        for entry, dependencies in cases:
            with self.subTest(entry=entry):
                report, _ = self.family('Air2Lean.SemFixture', [('exec_spec', dependencies)], {'Air2Lean.Sem': entry})
                self.assertEqual(self.classes(report), [('exec_spec', 'float-semantics-mismatch')])

    def test_shipped_default_of_the_certificate_rules(self):
        """A certificate rule about float values is labeled `ieee`; one that reaches a helper port is not covered."""
        default = {'Air2Lean.Cert': fs.load_registry()['module_defaults']['Air2Lean.Cert']}
        report, _ = self.family('Air2Lean.CertFixture', [('rule', ['Zig.Float.add'])], default)
        self.assertEqual(report['status'], 'pass', report['violations'])
        record = report['theorems'][0]['float_semantics']
        self.assertEqual((record['label'], record['module_default']), ('ieee', 'Air2Lean.Cert'))
        report, _ = self.family('Air2Lean.CertFixture', [('rule', ['Zig.Float.mulRt'])], default)
        self.assertEqual(self.classes(report), [('rule', 'float-semantics-mismatch')])

    def test_combined_module_default_follows_the_helper_dependency(self):
        # A family stated for every dialect: a theorem that reaches the helper ports gets the
        # combined label, one that reaches only what both modes share gets `ieee`.
        both = 'ieee+compiler-rt@' + ','.join(EVERY)
        report, registry = self.family('Air2Lean.SemFixture', [('exec_spec', ['Zig.Float.mulRt']),
                                                                ('add_spec', ['Zig.Float.add']),
                                                                ('value_spec', ['Zig.Float.roundRat'])],
                                       {'Air2Lean.Sem': BOTH})
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t['float_semantics'] for t in report['theorems']}
        self.assertEqual(records['exec_spec'], dict(BOTH, scope='stated', label=both, module_default='Air2Lean.Sem',
                                                    binary_correspondence='not_claimed'))
        for name in ('add_spec', 'value_spec'):
            self.assertEqual(records[name], dict(IEEE, scope='stated', label='ieee', module_default='Air2Lean.Sem',
                                                 binary_correspondence='not_claimed'))
        self.assertEqual(report['float_semantics']['labels'], {both: 1, 'ieee': 2})
        self.assertEqual(fs.report_problems(report, registry), [])
        # An own label still has to match: a combined one on a theorem without helper ports fails.
        report, _ = self.family('Air2Lean.SemFixture', [('add_spec', ['Zig.Float.add'])],
                                {'Air2Lean.Sem': BOTH}, add_spec=BOTH)
        self.assertIn(('add_spec', 'float-semantics-mismatch'), self.classes(report))
        # A combined default that gives no theorem its own label is dead: it claims too much.
        report, _ = self.family('Air2Lean.SemFixture', [('add_spec', ['Zig.Float.add'])], {'Air2Lean.Sem': BOTH})
        self.assertEqual(self.classes(report), [('module_defaults::Air2Lean.Sem', 'stale-float-semantics-label')])
        # A helper port without an IEEE operation: the derived combined label fails.
        extra = [self.node('Zig.Float.rtOnly', 'ZigLean.Float.CompilerRt')]
        raw = self.raw([], extra)
        raw['nodes'].append(self.node('rt_spec', 'Air2Lean.SemFixture', ['Zig.Float.rtOnly'], kind='theorem'))
        raw['theorems'].append({'name': 'rt_spec', 'module': 'Air2Lean.SemFixture', 'axioms': []})
        raw['modules'] = ['Air2Lean.SemFixture']
        registry = copy.deepcopy(self.registry)
        registry['module_defaults'] = {'Air2Lean.Sem': dict(BOTH, reason='test family')}
        self.assertEqual(self.classes(self.report(raw, registry)), [('rt_spec', 'float-semantics-mismatch')])

    def test_dead_module_default_fails(self):
        report, _ = self.family('Air2Lean.SemFixture', [('nat_spec', ['Nat.add'])], {'Air2Lean.Sem': IEEE})
        self.assertEqual(self.classes(report), [('module_defaults::Air2Lean.Sem', 'stale-float-semantics-label')])
        # Every numerical theorem states its own label: the default labels nothing.
        report, _ = self.family('Air2Lean.SemFixture', [('exec_spec', ['Zig.Float.add'])],
                                {'Air2Lean.Sem': IEEE}, exec_spec=IEEE)
        self.assertEqual(self.classes(report), [('module_defaults::Air2Lean.Sem', 'stale-float-semantics-label')])
        # A family outside the audited modules is not dead.
        report, _ = self.family('Air2Lean.SemFixture', [('exec_spec', ['Zig.Float.add'])],
                                {'Air2Lean.Sem': IEEE, 'Air2Lean.Canon': IEEE})
        self.assertEqual(report['status'], 'pass', report['violations'])

    def test_a_regression_takes_the_label_of_the_family_it_is_about(self):
        def report(module, defaults, dependencies=('Sem.run',)):
            raw = self.raw([], [self.node('Sem.run', 'Air2Lean.Sem', ['Zig.Float.mulRt']),
                                self.node('Canon.pass', 'Air2Lean.Canon', ['Zig.Float.add']),
                                self.node('T.before', module, ['Sem.run'])])
            raw['nodes'].append(self.node('T.after', module, dependencies, kind='theorem'))
            raw['theorems'].append({'name': 'T.after', 'module': module, 'axioms': []})
            raw['modules'] = [module]
            registry = copy.deepcopy(self.registry)
            registry['module_defaults'] = {k: dict(v, reason='test family') for k, v in defaults.items()}
            result = self.report(raw, registry)
            return result, registry
        for dependencies in (['Sem.run'], ['T.before']):  # directly, and through the test's program
            result, registry = report('SomeTest', {'Air2Lean.Sem': BOTH}, dependencies)
            self.assertEqual(result['status'], 'pass', result['violations'])
            self.assertEqual(result['theorems'][0]['float_semantics'],
                             dict(BOTH, scope='stated', label='ieee+compiler-rt@' + ','.join(EVERY),
                                  module_default='Air2Lean.Sem', binary_correspondence='not_claimed'))
            self.assertEqual(fs.report_problems(result, registry), [])
        unlabeled = [('T.after', 'unlabeled-numerical-theorem')]
        # A library or example theorem states its own label; a theorem about the float model alone, too.
        for module in ('Proofs.Other', 'ZigLean.Sep.Other'):
            self.assertEqual(self.classes(report(module, {'Air2Lean.Sem': BOTH})[0]), unlabeled)
        self.assertEqual(self.classes(report('SomeTest', {'Air2Lean.Sem': BOTH}, ['Zig.Float.add'])[0]), unlabeled)
        # Two families that disagree give no label; two that agree do.
        both = ['Sem.run', 'Canon.pass']
        self.assertEqual(self.classes(report('SomeTest', {'Air2Lean.Sem': BOTH, 'Air2Lean.Canon': IEEE}, both)[0]), unlabeled)
        self.assertEqual(report('SomeTest', {'Air2Lean.Sem': BOTH, 'Air2Lean.Canon': BOTH}, both)[0]['status'], 'pass')

    def test_module_default_outside_air2lean_does_not_apply(self):
        # A `Proofs` theorem is never labeled by a family (the registry cannot name one there).
        report, _ = self.family('Proofs.Fixture', [('add_spec', ['Zig.Float.add'])], {'Air2Lean.Sem': IEEE})
        self.assertEqual(self.classes(report), [('add_spec', 'unlabeled-numerical-theorem')])

    def test_a_generated_certificate_takes_its_label_from_its_dialect(self):
        # A certificate states a run of the interpreter, so both modes, on programs of one dialect.
        def dialect(version, target='"x86_64"\n"linux"'):
            return (f'(@_root_.Air2Lean.Func.mk\n(@_root_.Air2Lean.Dialect.mk\n'
                    f'@_root_.Air2Lean.ZigVersion.{version}\n{target}\n')
        with tempfile.TemporaryDirectory() as tmp:
            for path, text in (('Proofs/One/AirCert.lean', dialect('v0_15_2')),
                               ('Proofs/Two/AirCert.lean', dialect('v0_16_0') + dialect('v0_15_2', '"aarch64"\n"macos"')),
                               ('Proofs/Unread/AirCert.lean', 'theorem t : True := trivial\n'),
                               ('Proofs/Partly/AirCert.lean', dialect('v0_15_2') + dialect('next')),
                               ('Proofs/Foreign/AirCert.lean', dialect('v0_15_2', '"mips"\n"linux"'))):
                (Path(tmp) / path).parent.mkdir(parents=True)
                (Path(tmp) / path).write_text(text)
            (Path(tmp) / 'zig-patch').mkdir()
            (Path(tmp) / 'zig-patch/versions.toml').write_bytes((ROOT / 'zig-patch/versions.toml').read_bytes())
            labels = fs.certificate_defaults(Path(tmp))
        both = dict(BOTH_FAST, zig_versions=['0.15.2'], targets=['x86_64-linux'])
        self.assertEqual(labels, {'Proofs.One.AirCert': both,
                                  'Proofs.Two.AirCert': dict(BOTH_FAST, zig_versions=['0.15.2', '0.16.0'],
                                                             targets=['aarch64-macos', 'x86_64-linux'])})
        raw = self.raw([])
        for name, dependency in (('sum_loop7', 'Zig.Float.mulRt'), ('sum_view', 'Zig.Float.add')):
            raw['nodes'].append(self.node(name, 'Proofs.One.AirCert', [dependency], kind='theorem'))
            raw['theorems'].append({'name': name, 'module': 'Proofs.One.AirCert', 'axioms': []})
        raw['modules'] = ['Proofs.One.AirCert']
        report = self.report(raw, dict(copy.deepcopy(self.registry), certificates=labels))
        self.assertEqual(report['status'], 'pass', report['violations'])
        records = {t['name']: t['float_semantics']['label'] for t in report['theorems']}
        self.assertEqual(records, {'sum_loop7': 'ieee+compiler-rt@0.15.2', 'sum_view': 'ieee'})
        # Without a readable dialect the theorems have no label, and the audit fails.
        report = self.report(raw, copy.deepcopy(self.registry))
        self.assertEqual(self.classes(report), [(name, 'unlabeled-numerical-theorem') for name in ('sum_loop7', 'sum_view')])

    def test_report_and_receipt_claims_are_rejected(self):
        registry = self.labels(add_spec=IEEE)
        report = self.report(self.raw([('add_spec', ['Zig.Float.add'])]), registry)
        self.assertEqual(fs.report_problems(report, registry), [])
        tampered = copy.deepcopy(report)
        tampered['theorems'][0]['float_semantics']['binary_correspondence'] = 'claimed'
        problems = fs.report_problems(tampered, registry)
        self.assertTrue(any('unsupported binary/native correspondence claim' in p for p in problems), problems)
        tampered = copy.deepcopy(report)
        tampered['float_semantics']['binary_correspondence'] = 'claimed'
        self.assertTrue(fs.report_problems(tampered, registry))
        tampered = copy.deepcopy(report)
        del tampered['theorems'][0]['float_semantics']
        self.assertTrue(any('differs from the checked graph' in p for p in fs.report_problems(tampered, registry)))
        tampered = copy.deepcopy(report)
        tampered['theorems'][0]['float_semantics']['correspondence'] = 'native'
        self.assertTrue(fs.report_problems(tampered, registry))
        tampered = copy.deepcopy(report)
        del tampered['float_semantics']
        self.assertIn('$.float_semantics: missing float-semantics summary', fs.report_problems(tampered, registry))
        receipt = {'schema': 2, 'native_adequacy': 'not_attested', 'source_correspondence': 'not_attested',
                   'float_semantics': dict(report['float_semantics'], theorems={'add_spec': 'ieee'})}
        self.assertEqual(fs.report_problems(receipt, registry), [])
        for key in ('native_adequacy', 'source_correspondence'):
            with self.subTest(key=key):
                self.assertTrue(fs.report_problems(dict(receipt, **{key: 'attested'}), registry))
        self.assertTrue(fs.report_problems(dict(receipt, binary_correspondence='claimed'), registry))
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stderr(io.StringIO()):
            good, bad = Path(directory, 'good.json'), Path(directory, 'bad.json')
            good.write_text(json.dumps(receipt))
            bad.write_text(json.dumps(dict(receipt, native_adequacy='bit-exact')))
            self.assertEqual(fs.main(['check-report', str(good)]), 0)
            self.assertEqual(fs.main(['check-report', str(good), str(bad)]), 1)


if __name__ == '__main__':
    unittest.main()
