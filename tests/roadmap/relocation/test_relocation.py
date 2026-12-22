"""scripts/regen.py --relocate and --relocate-compare: module moves with every reference rewritten,
re-runnable on a branch made before the move.

The names here are synthetic (`ZigLean.Xa`, `Proofs.Xg`): a real relocation would rewrite them in
this file too."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('relocation_regen', ROOT / 'scripts/regen.py')
regen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(regen)

GROUPS = [
    {'from': 'ZigLean.Xa', 'to': 'ZigLean.Xb.Core', 'whole': True, 'modules': ['Auto', 'AutoAll', 'Res']},
    {'from': 'ZigLean.Xa', 'to': 'ZigLean.Xb.Sync', 'whole': True, 'modules': ['Lock']},
    {'from': 'ZigLean.Xc', 'to': 'ZigLean.Xb.Os', 'whole': False, 'modules': ['Rules']},
    {'from': 'Proofs.Xg', 'to': 'Proofs.Fam.Xg', 'whole': True, 'modules': ['Ops', 'Steps']},
]


def git(repo, *args):
    return subprocess.run(['git', '-C', str(repo), *args], check=True, capture_output=True, text=True).stdout


NAMESPACES = [{'from': 'Zq.Xf', 'to': 'Zq'}]


def mapping(directory, groups=GROUPS, frozen=('records/**',), namespaces=(), renames=()):
    path = Path(directory) / 'map.json'
    path.write_text(json.dumps({'schema': regen.RELOCATION_SCHEMA, 'frozen': list(frozen), 'groups': groups,
                                'namespaces': list(namespaces), 'renames': list(renames)}))
    return path


def declarations(path, relocation, rows, modules):
    """A declaration list (assumptions.py --declarations) under the relocation's renaming."""
    path.write_text(json.dumps({'schema_version': 1, 'modules': modules, 'renaming': relocation.renaming(),
                                'declarations': rows}))
    return path


def row(name, module, original=None, fingerprint='f' * 32, kind='theorem', type_fingerprint='e' * 32,
        reserved=False, logical=True):
    return {'name': name, 'module': module, 'kind': kind, 'fingerprint': fingerprint,
            'type_fingerprint': type_fingerprint, **({'original': original} if original else {}),
            **({'reserved': True} if reserved else {}), **({'logical': True} if logical else {})}


class Rewrite(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.relocation = regen.Relocation(mapping(self.tmp.name), emptied=['ZigLean.Xa', 'Proofs.Xg'])

    def rename(self, text):
        return self.relocation.rename(text)

    def test_module_names(self):
        self.assertEqual(self.rename('import ZigLean.Xa.Auto\nimport ZigLean.Xa.AutoAll\n'),
                         'import ZigLean.Xb.Core.Auto\nimport ZigLean.Xb.Core.AutoAll\n')
        self.assertEqual(self.rename("LIBRARY = ['ZigLean.Xa.Res']"), "LIBRARY = ['ZigLean.Xb.Core.Res']")
        # private and hygienic names carry their module
        self.assertEqual(self.rename('_private.ZigLean.Xa.Lock.0.f initFn._@.ZigLean.Xa.Lock._hyg.3'),
                         '_private.ZigLean.Xb.Sync.Lock.0.f initFn._@.ZigLean.Xb.Sync.Lock._hyg.3')
        self.assertEqual(self.rename('#[`ZigLean.Xc.Rules, `Proofs.Xg.Ops]'),
                         '#[`ZigLean.Xb.Os.Rules, `Proofs.Fam.Xg.Ops]')
        # another identifier, or another module with the same suffix, stays
        for text in ('ZigLean.Xa.Autos', 'MyZigLean.Xa.Auto', 'ZigLean.Xc.RulesX', 'ZigLean.Xc.Other'):
            self.assertEqual(self.rename(text), text)

    def test_paths(self):
        self.assertEqual(self.rename('ZigLean/Xa/Auto.lean ../ZigLean/Xa/Lock.lean .lake/build/lib/lean/ZigLean/Xa/Res.olean'),
                         'ZigLean/Xb/Core/Auto.lean ../ZigLean/Xb/Sync/Lock.lean .lake/build/lib/lean/ZigLean/Xb/Core/Res.olean')
        self.assertEqual(self.rename('"Proofs/Xg/Steps.lean": {'), '"Proofs/Fam/Xg/Steps.lean": {')
        self.assertEqual(self.rename('my-ZigLean/Xa/Auto.lean'), 'my-ZigLean/Xa/Auto.lean')

    def test_short_forms(self):
        # a leading directory of SHORT_ROOTS dropped, as prose writes them
        self.assertEqual(self.rename('(`Xa/Lock`, `Xa/Auto.lean`, `Xg/Ops`)'),
                         '(`Xb/Sync/Lock`, `Xb/Core/Auto.lean`, `Fam/Xg/Ops`)')
        # inside a longer path it is not a short form
        self.assertEqual(self.rename('tests/x/Xa/Lock.lean'), 'tests/x/Xa/Lock.lean')

    def test_emptied_directories(self):
        # the directory where it stands for itself: the deepest one holding all new places
        self.assertEqual(self.rename('in `ZigLean/Xa/` and `ZigLean.Xa.*`, see `Proofs/Xg`.'),
                         'in `ZigLean/Xb/` and `ZigLean.Xb.*`, see `Proofs/Fam/Xg`.')
        # before a name (a deleted module) or a list it stays, and is a residual
        for text in ('ZigLean/Xa/Gone.lean', 'ZigLean.Xa.Gone', 'Proofs/Xg/{Ops,Steps}'):
            self.assertEqual(self.rename(text), text)
            self.assertTrue(any(p.search(text) for p in regen.residual_patterns(['ZigLean.Xa', 'Proofs.Xg'])))
        # a directory that keeps modules (`whole: false`) is never renamed itself
        self.assertEqual(self.rename('ZigLean/Xc/'), 'ZigLean/Xc/')

    def test_idempotent(self):
        text = 'import ZigLean.Xa.Auto -- ZigLean/Xa/Lock.lean, `Xa/Res`, `ZigLean/Xa/`\n'
        once = self.rename(text)
        self.assertEqual(self.rename(once), once)

    def test_invalid_files(self):
        cases = [
            ([{'from': 'ZigLean.Xa', 'to': 'ZigLean.Xb', 'modules': ['M']},
              {'from': 'ZigLean.Xa', 'to': 'ZigLean.Xd', 'modules': ['M']}], 'two rows'),
            ([{'from': 'ZigLean.Xa', 'to': 'ZigLean.Xb', 'modules': ['M']},
              {'from': 'ZigLean.Xb', 'to': 'ZigLean.Xd', 'modules': ['M']}], "another row's"),
            ([{'from': 'ZigLean.Xa', 'to': 'ZigLean.Xa.M', 'modules': ['M']}], 'inside a new one'),
            ([{'from': 'ZigLean.Xa', 'to': 'ZigLean.Xb', 'modules': ['M-1']}], 'not a module name'),
        ]
        for groups, message in cases:
            with self.subTest(message), self.assertRaisesRegex(regen.Failed, message):
                regen.Relocation(mapping(self.tmp.name, groups))


class Namespaces(unittest.TestCase):
    """A namespace row (`Zq.Xf` -> `Zq`): qualified names everywhere, and in Lean the namespace
    commands, `open` lines and relative names (`Xf.a`)."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.relocation = regen.Relocation(mapping(self.tmp.name, namespaces=NAMESPACES), emptied=['ZigLean.Xa'])

    def lean(self, text):
        return self.relocation.rewrite(text, lean=True)[0]

    def test_nested_namespace_spanning_its_scope_goes(self):
        text = ('namespace Zq\nnamespace Xf\n\n/-- `Xf.a`, see namespace Xf -/\ndef a := 1\n'
                'theorem b : Xf.a = 1 := rfl\n\nend Xf\nend Zq\n')
        self.assertEqual(self.lean(text), 'namespace Zq\n\n/-- `Zq.a`, see namespace Xf -/\ndef a := 1\n'
                                          'theorem b : Zq.a = 1 := rfl\n\nend Zq\n')

    def test_nested_namespace_inside_its_scope_becomes_a_section(self):
        # its `open` and `variable` commands keep their scope
        text = 'namespace Zq\ndef z := 0\nnamespace Xf\nopen Nat\ndef a := 1\nend Xf\ndef y := 2\nend Zq\n'
        self.assertEqual(self.lean(text), 'namespace Zq\ndef z := 0\nsection\nopen Nat\ndef a := 1\nend\ndef y := 2\nend Zq\n')
        # without one (an `open … in` is the next command's) it goes
        text = 'namespace Zq\ndef z := 0\nnamespace Xf\nopen Nat in\ndef a := 1\nend Xf\nend Zq\n'
        self.assertEqual(self.lean(text), 'namespace Zq\ndef z := 0\nopen Nat in\ndef a := 1\nend Zq\n')

    def test_qualified_names_and_commands(self):
        self.assertEqual(self.lean('namespace Zq.Xf.Auto\nopen Lean Zq.Xf\nend Zq.Xf.Auto\n'),
                         'namespace Zq.Auto\nopen Lean Zq\nend Zq.Auto\n')
        self.assertEqual(self.lean('namespace Zq\nnamespace Xf.Auto\nend Xf.Auto\nend Zq\n'),
                         'namespace Zq\nnamespace Auto\nend Auto\nend Zq\n')
        self.assertEqual(self.lean('theorem _root_.Zq.Xf.T.x : True := trivial\n'),
                         'theorem _root_.Zq.T.x : True := trivial\n')
        # an inner namespace keeps its written name; sections and `mutual` blocks close as before
        text = 'namespace Zq.Xf\nsection S\nnamespace In\nmutual\nend\nend In\nend S\nend Zq.Xf\n'
        self.assertEqual(self.lean(text), text.replace('Zq.Xf', 'Zq'))

    def test_open_lines(self):
        self.assertEqual(self.lean('open Zq Zq.Xf Zq.Xf.FAssn Lists.Open\n'), 'open Zq Zq.FAssn Lists.Open\n')
        self.assertEqual(self.lean('open Conc Conc.Proto Xf Xf.FAssn\n'), 'open Conc Conc.Proto Zq Zq.FAssn\n')
        self.assertEqual(self.lean('open Xf FAssn in\ntheorem t := Xf.sep_lift.mp h\n'),
                         'open Zq FAssn in\ntheorem t := Zq.sep_lift.mp h\n')
        self.assertEqual(self.lean('  open Lean Meta Elab Tactic Zq.Xf.Auto in\n'), '  open Lean Meta Elab Tactic Zq.Auto in\n')

    def test_what_stays(self):
        for text in ('def XfOther.a := 1\n', 'theorem t := My.Xf.a\n', '-- see Xf.lean\n', 'def SepXf.x := 1\n',
                     'namespace Xf\nend Xf\n', 'namespace Other\nnamespace Xf\nend Xf\nend Other\n',
                     '-- namespace Xf\n/- end Xf -/\n', 'theorem t : "Zq.Xfx" = s := rfl\n'):
            with self.subTest(text):
                self.assertEqual(self.lean(text), text)

    def test_other_files_and_private_names(self):
        rename = self.relocation.rename
        self.assertEqual(rename('{"name": "Zq.Xf.FTriple", "module": "ZigLean.Xa.Res"}'),
                         '{"name": "Zq.FTriple", "module": "ZigLean.Xb.Core.Res"}')
        self.assertEqual(rename('_private.ZigLean.Xa.Res.0.Zq.Xf.h'), '_private.ZigLean.Xb.Core.Res.0.Zq.h')
        self.assertEqual(rename("names = ('Zq.Xf.a', h'Zq.Xf)"), "names = ('Zq.a', h'Zq.Xf)")
        # a relative name outside Lean is prose (it also writes modules so): a residual, not rewritten
        self.assertEqual(rename('the rule `Xf.a`'), 'the rule `Xf.a`')
        self.assertTrue(any(p.search('the rule `Xf.a`') for p in self.relocation.name_residuals(False)))
        # an irregular `end` leaves the command for a hand edit, reported
        text = 'namespace Zq\nnamespace Xf.In\nend In\nend Xf\nend Zq\n'
        self.assertTrue(any(p.search(self.lean(text)) for p in self.relocation.name_residuals(True)))

    def test_idempotent(self):
        text = 'namespace Zq\nnamespace Xf\nopen Zq.Xf Xf\ndef a := Xf.b\nend Xf\nend Zq\n-- Zq.Xf.c\n'
        once = self.lean(text)
        self.assertEqual(self.lean(once), once)

    def test_renaming_and_new_names(self):
        relocation = regen.Relocation(mapping(self.tmp.name, namespaces=NAMESPACES,
                                              renames=[{'from': 'Zq.a', 'to': 'Zq.Legacy.a'}]))
        self.assertEqual(relocation.renaming()['prefixes'], [['Zq.Xf', 'Zq'], ['Zq.a', 'Zq.Legacy.a']])
        self.assertIn(['ZigLean.Xa.Res', 'ZigLean.Xb.Core.Res'], relocation.renaming()['modules'])
        for old, new in (('Zq.Xf.a', 'Zq.a'), ('Zq.a', 'Zq.Legacy.a'), ('Zq.a.proof_1', 'Zq.Legacy.a.proof_1'),
                         ('Zq.ab', 'Zq.ab'), ('Zq.Xfa', 'Zq.Xfa')):
            self.assertEqual(relocation.new_name(old), new)
        # a rename row is not a text rewrite: its bare uses are not told from the other declaration's
        self.assertEqual(relocation.rename('Zq.a'), 'Zq.a')

    def test_invalid_rows(self):
        cases = [
            ([{'from': 'Zq.Xf', 'to': 'Zq.Xf.In'}], [], 'outside the old'),
            ([{'from': 'Zq.Xf', 'to': 'Zq'}, {'from': 'Zq.Y', 'to': 'Zq.Xf.Z'}], [], 'in a renamed one'),
            ([{'from': 'Zq.Xf', 'to': 'Zq'}], [{'from': 'Zq.Xf', 'to': 'Zq.B'}], 'two name rows'),
            ([{'from': 'Zq Xf', 'to': 'Zq'}], [], 'not two names'),
        ]
        for namespaces, renames, message in cases:
            with self.subTest(message), self.assertRaisesRegex(regen.Failed, message):
                regen.Relocation(mapping(self.tmp.name, namespaces=namespaces, renames=renames))


class Repo(unittest.TestCase):
    """A repository with modules to move."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name) / 'repo'
        self.repo.mkdir()
        git(self.repo, 'init', '-q', '-b', 'main')
        git(self.repo, 'config', 'user.email', 't@example.com')
        git(self.repo, 'config', 'user.name', 't')
        files = {
            'ZigLean/Xa/Auto.lean': 'import ZigLean.Xa.Res\n',
            'ZigLean/Xa/AutoAll.lean': 'import ZigLean.Xa.Auto\nimport ZigLean.Xa.Lock\n',
            # long enough that git pairs an edited copy with its original (rename detection)
            'ZigLean/Xa/Res.lean': ''.join(f'def r{i} := {i}\n' for i in range(20)),
            'ZigLean/Xa/Lock.lean': 'import ZigLean.Xa.Res\n/-! see `Xa/Res` -/\n',
            'ZigLean/Xc/Rules.lean': 'def x := 1\n',
            'ZigLean/Xc/Keep.lean': 'import ZigLean.Xc.Rules\n',
            'Proofs/Xg/Ops.lean': 'import ZigLean.Xa.AutoAll\n',
            'Proofs/Xg/Steps.lean': 'import Proofs.Xg.Ops\n',
            'docs/a.md': '[Lock](../ZigLean/Xa/Lock.lean), the logic is `ZigLean/Xa/`\n',
            'records/old.json': '{"ZigLean/Xa/Res.lean": "0123"}\n',
            'assurance/relocations/x.json': '{"from": "ZigLean.Xa", "modules": ["Res"]}\n',
            'lakefile.toml': 'roots = ["ZigLean.Xa.Auto"]\n',
        }
        for path, text in files.items():
            (self.repo / path).parent.mkdir(parents=True, exist_ok=True)
            (self.repo / path).write_text(text)
        # a link to a frozen file is not a way to rewrite it
        (self.repo / 'docs/old.json').symlink_to('../records/old.json')
        self.map = mapping(self.tmp.name)
        git(self.repo, 'add', '.')
        git(self.repo, 'commit', '-qm', 'base')

    def relocate(self, dry_run=False):
        with contextlib.redirect_stderr(io.StringIO()):
            return regen.relocate(self.map, dry_run, root=self.repo)

    def read(self, path):
        return (self.repo / path).read_text()


class Apply(Repo):
    def test_dry_run_changes_nothing(self):
        report = self.relocate(dry_run=True)
        self.assertIn('7 module(s) to move', report[0])
        self.assertIn('move ZigLean/Xa/Lock.lean -> ZigLean/Xb/Sync/Lock.lean', report)
        self.assertEqual(git(self.repo, 'status', '--porcelain'), '')

    def test_apply_and_rerun(self):
        report = self.relocate()
        self.assertIn('next: commit', report[-1])
        self.assertEqual(self.read('ZigLean/Xb/Core/AutoAll.lean'),
                         'import ZigLean.Xb.Core.Auto\nimport ZigLean.Xb.Sync.Lock\n')
        self.assertEqual(self.read('ZigLean/Xb/Sync/Lock.lean'), 'import ZigLean.Xb.Core.Res\n/-! see `Xb/Core/Res` -/\n')
        self.assertEqual(self.read('ZigLean/Xc/Keep.lean'), 'import ZigLean.Xb.Os.Rules\n')
        self.assertEqual(self.read('Proofs/Fam/Xg/Steps.lean'), 'import Proofs.Fam.Xg.Ops\n')
        self.assertEqual(self.read('docs/a.md'), '[Lock](../ZigLean/Xb/Sync/Lock.lean), the logic is `ZigLean/Xb/`\n')
        self.assertEqual(self.read('lakefile.toml'), 'roots = ["ZigLean.Xb.Core.Auto"]\n')
        self.assertEqual(self.read('records/old.json'), '{"ZigLean/Xa/Res.lean": "0123"}\n')  # frozen
        # a relocation file is the record of the old names
        self.assertEqual(self.read('assurance/relocations/x.json'), '{"from": "ZigLean.Xa", "modules": ["Res"]}\n')
        self.assertFalse((self.repo / 'ZigLean/Xa').exists())
        git(self.repo, 'commit', '-qam', 'relocate')
        report = self.relocate()
        self.assertIn('0 module(s) to move, 0 file(s) to rewrite', report[0])
        self.assertEqual(git(self.repo, 'status', '--porcelain'), '')

    def test_refusals(self):
        (self.repo / 'docs/a.md').write_text('edited\n')
        with self.assertRaisesRegex(regen.Failed, 'clean tracked tree'):
            self.relocate()
        git(self.repo, 'checkout', '--', 'docs/a.md')
        # a module added to an emptied directory without a row fails closed
        (self.repo / 'ZigLean/Xa/New.lean').write_text('def n := 1\n')
        git(self.repo, 'add', '.')
        with self.assertRaisesRegex(regen.Failed, 'ZigLean/Xa/New.lean: a module in the relocated directory'):
            self.relocate(dry_run=True)
        git(self.repo, 'rm', '-q', '--cached', 'ZigLean/Xa/New.lean')
        (self.repo / 'ZigLean/Xb/Core').mkdir(parents=True)
        (self.repo / 'ZigLean/Xb/Core/Res.lean').write_text('def other := 2\n')
        git(self.repo, 'add', 'ZigLean/Xb/Core/Res.lean')
        with self.assertRaisesRegex(regen.Failed, 'both exist'):
            self.relocate(dry_run=True)

    def test_open_branch_applies_the_same_file_then_merges(self):
        # A lane branch made before the move edits a moved module and adds a module that imports
        # one; main lands the relocation. The branch applies the same file to itself and merges
        # main without a conflict: both sides made the same moves and the same rewrites.
        git(self.repo, 'checkout', '-qb', 'lane')
        edited = self.read('ZigLean/Xa/Res.lean') + 'theorem lane : r1 = 1 := rfl\n'
        (self.repo / 'ZigLean/Xa/Res.lean').write_text(edited)
        (self.repo / 'Proofs/Xg/Lane.lean').write_text('import ZigLean.Xa.Lock\n')
        group = next(g for g in GROUPS if g['from'] == 'Proofs.Xg')
        git(self.repo, 'add', '.')
        git(self.repo, 'commit', '-qm', 'lane work')
        git(self.repo, 'checkout', '-q', 'main')
        self.relocate()
        git(self.repo, 'commit', '-qam', 'relocate')
        git(self.repo, 'checkout', '-q', 'lane')
        # the lane's new module in the emptied directory needs its row first
        with self.assertRaisesRegex(regen.Failed, 'Proofs/Xg/Lane.lean'):
            self.relocate()
        group['modules'].append('Lane')
        try:
            self.map = mapping(self.tmp.name)
            self.relocate()
        finally:
            group['modules'].remove('Lane')
        git(self.repo, 'add', '-A')
        git(self.repo, 'commit', '-qm', 'apply the relocation')
        git(self.repo, 'merge', '-q', '--no-edit', 'main')
        self.assertEqual(self.read('ZigLean/Xb/Core/Res.lean'), edited)
        self.assertEqual(self.read('Proofs/Fam/Xg/Lane.lean'), 'import ZigLean.Xb.Sync.Lock\n')
        self.assertEqual(git(self.repo, 'status', '--porcelain'), '')


RULES = 'namespace Zq\n\ndef a := 1\ntheorem b : "𝔸" = "𝔸" ∧ a = 1 := ⟨rfl, rfl⟩\n\nend Zq\n'


def site(line, text, name):
    """The LSP range [line, start, line, end] (UTF-16 columns) of `name` in `line` of `text`."""
    row_text = text.split('\n')[line]
    start = row_text.index(name)
    col = lambda index: len(row_text[:index].encode('utf-16-le')) // 2
    return [line, col(start), line, col(start + len(name))]


class Names(Repo):
    """The declaration list of a relocation that renames declarations: a new name two declarations
    would share blocks it, and a rename row resolves that: the tool renames the old declaration at
    the sites Lean's reference index records, and its qualified mentions."""

    def setUp(self):
        super().setUp()
        (self.repo / 'Proofs/Xg/Ops.lean').write_text('import ZigLean.Xa.AutoAll\nopen Zq.Xf\n')
        (self.repo / 'ZigLean/Xc/Rules.lean').write_text(RULES)
        (self.repo / 'docs/b.md').write_text('the rule `Xf.a` of `Zq.Xf`, and `Zq.a`\n')
        git(self.repo, 'add', 'docs/b.md')
        git(self.repo, 'commit', '-qam', 'open')
        self.modules = regen.shipped_modules(set(regen.tracked_files(self.repo)))
        self.list = Path(self.tmp.name) / 'declarations.json'
        self.full = row('Zq.a', 'ZigLean.Xb.Core.Res', original='Zq.Xf.a')
        self.legacy = row('Zq.Legacy.a', 'ZigLean.Xb.Os.Rules', original='Zq.a')
        self.renames = [{'from': 'Zq.a', 'to': 'Zq.Legacy.a'}]

    def index(self, references=None, module='ZigLean.Xc.Rules'):
        """The .ilean of `module` (the built tree's reference index): `references` maps a constant
        to its definition and usage ranges."""
        path = self.repo / '.lake/build/lib/lean' / regen.module_path(module).replace('.lean', '.ilean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps({'version': 5, 'module': module, 'references': {
            json.dumps({'c': {'m': module, 'n': name}}): {'definition': definition,
                                                          'usages': [u + ['Zq.b'] for u in usages]}
            for name, (definition, usages) in (references or {}).items()}}))

    def index_all(self):
        for module in self.modules:
            self.index(module=module)

    def relocate_with(self, rows, renames=(), dry_run=False):
        self.map = mapping(self.tmp.name, namespaces=NAMESPACES, renames=renames)
        declarations(self.list, regen.Relocation(self.map), rows, self.modules)
        with contextlib.redirect_stderr(io.StringIO()):
            return regen.relocate(self.map, dry_run, root=self.repo, declarations=self.list)

    def test_collision_blocks_until_a_rename_row_resolves_it(self):
        with self.assertRaisesRegex(regen.Failed, r'name collision Zq.a: Zq.Xf.a \(ZigLean.Xb.Core.Res\) and '
                                                  r'Zq.a \(ZigLean.Xb.Os.Rules\)'):
            self.relocate_with([self.full, row('Zq.a', 'ZigLean.Xb.Os.Rules')], dry_run=True)
        with self.assertRaisesRegex(regen.Failed, r'module\(s\) of the declaration list have no .ilean'):
            self.relocate_with([self.full, self.legacy], self.renames, dry_run=True)
        self.index_all()
        with self.assertRaisesRegex(regen.Failed, 'no .ilean defines it'):
            self.relocate_with([self.full, self.legacy], self.renames, dry_run=True)
        self.index({'Zq.a': (site(2, RULES, 'a'), [site(3, RULES, 'a = 1')[:2] + [3, site(3, RULES, 'a = 1')[1] + 1]])})
        report = self.relocate_with([self.full, self.legacy], self.renames)
        self.assertIn('rename Zq.a -> Zq.Legacy.a', report)
        # relative where it is written relative, after a character of two UTF-16 units
        self.assertEqual(self.read('ZigLean/Xb/Os/Rules.lean'), RULES.replace('def a', 'def Legacy.a')
                         .replace('∧ a = 1', '∧ Legacy.a = 1'))
        self.assertEqual(self.read('Proofs/Fam/Xg/Ops.lean'), 'import ZigLean.Xb.Core.AutoAll\nopen Zq\n')
        self.assertEqual(self.read('docs/b.md'), 'the rule `Xf.a` of `Zq`, and `Zq.Legacy.a`\n')
        self.assertIn('residual docs/b.md:1: Xf.a: the rule `Xf.a` of `Zq`, and `Zq.Legacy.a`', report)
        # nothing left to move: the names are not checked or renamed again
        git(self.repo, 'commit', '-qam', 'relocate')
        report = self.relocate_with([], self.renames)
        self.assertIn('0 module(s) to move, 0 file(s) to rewrite', report[0])

    def test_a_rename_row_takes_the_declarations_in_it(self):
        # `Zq.a.left` goes with `Zq.a`; a field (`h.left`) names it through the type, renamed too
        text = RULES.replace('\nend Zq', 'theorem a.left : a = 1 := rfl\ntheorem c (h : a = 1) : a = 1 := h.left\n\nend Zq')
        (self.repo / 'ZigLean/Xc/Rules.lean').write_text(text)
        git(self.repo, 'commit', '-qam', 'left')
        self.index_all()
        self.index({'Zq.a': (site(2, text, 'a'), []),
                    'Zq.a.left': (site(4, text, 'a.left'), [site(5, text, 'left')])})
        rows = [self.full, self.legacy, row('Zq.Legacy.a.left', 'ZigLean.Xb.Os.Rules', original='Zq.a.left')]
        report = self.relocate_with(rows, self.renames)
        self.assertIn('rename Zq.a.left -> Zq.Legacy.a.left', report)
        self.assertEqual(self.read('ZigLean/Xb/Os/Rules.lean'),
                         text.replace('def a', 'def Legacy.a').replace('theorem a.left', 'theorem Legacy.a.left'))

    def test_a_use_a_new_name_would_take_is_qualified(self):
        # `b` in `Zq.Zw` meant `Zq.Yv.b` (opened); the new name `Zq.b` of `Zq.Xf.b` would take it
        text = ('namespace Zq\nnamespace Xf\ndef b := 1\nend Xf\nnamespace Yv\ndef b := 2\nend Yv\n'
                'namespace Zw\nopen Yv\ntheorem t : b = 2 := rfl\ndef u := { s with b := 3 }\nend Zw\nend Zq\n')
        (self.repo / 'ZigLean/Xc/Rules.lean').write_text(text)
        git(self.repo, 'commit', '-qam', 'shadow')
        self.index_all()
        # a structure instance's field is named by its structure: it stays
        self.index({'Zq.Yv.b': (site(5, text, 'b'), [site(9, text, 'b'), site(10, text, 'b')])})
        rows = [row('Zq.b', 'ZigLean.Xb.Os.Rules', original='Zq.Xf.b'), row('Zq.Yv.b', 'ZigLean.Xb.Os.Rules'),
                row('Zq.Zw.t', 'ZigLean.Xb.Os.Rules')]
        report = self.relocate_with(rows)
        self.assertIn('qualify ZigLean/Xc/Rules.lean:10: b -> Yv.b (for Zq.Yv.b: Zq.b would take it)', report)
        self.assertEqual(self.read('ZigLean/Xb/Os/Rules.lean'), text.replace('namespace Xf\n', '').replace(
            'end Xf\n', '').replace('t : b', 't : Yv.b'))

    def test_a_stale_index_blocks(self):
        self.index_all()
        self.index({'Zq.a': (site(3, RULES, 'b'), [])})
        with self.assertRaisesRegex(regen.Failed, "'b' is not a use of Zq.a"):
            self.relocate_with([self.full, self.legacy], self.renames, dry_run=True)

    def test_the_list_must_fit(self):
        with self.assertRaisesRegex(regen.Failed, 'neither is a declaration'):
            self.relocate_with([], [{'from': 'Zq.gone', 'to': 'Zq.Legacy.gone'}], dry_run=True)
        self.modules = self.modules[1:]
        with self.assertRaisesRegex(regen.Failed, 'lacks 1 module'):
            self.relocate_with([], dry_run=True)
        declarations(self.list, regen.Relocation(mapping(self.tmp.name)), [], self.modules)
        self.map = mapping(self.tmp.name, namespaces=NAMESPACES)
        with self.assertRaisesRegex(regen.Failed, 'not a declaration list under the renaming'):
            regen.relocate(self.map, True, root=self.repo, declarations=self.list)


class Compare(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.map = mapping(self.tmp.name, namespaces=NAMESPACES)
        self.relocation = regen.Relocation(self.map)
        self.before = [row('Zq.t', 'ZigLean.Xb.Core.Res', original='Zq.Xf.t'), row('Nat.x', 'ZigLean.Xc.Keep')]
        self.after = [row('Zq.t', 'ZigLean.Xb.Core.Res'), row('Nat.x', 'ZigLean.Xc.Keep')]

    def compare(self, before, after, renamed=True, modules=('ZigLean.Xa.Res', 'ZigLean.Xc.Keep')):
        old = declarations(Path(self.tmp.name) / 'old.json', self.relocation, before, list(modules))
        if not renamed:
            old.write_text(json.dumps({**json.loads(old.read_text()), 'renaming': None}))
        new = Path(self.tmp.name) / 'new.json'
        new.write_text(json.dumps({'schema_version': 1, 'modules': ['ZigLean.Xb.Core.Res', 'ZigLean.Xc.Keep'],
                                   'renaming': None, 'declarations': after}))
        return regen.compare_declarations(self.map, old, new)

    def test_same_up_to_names(self):
        self.assertEqual(self.compare(self.before, self.after), ([], 2, []))

    def test_a_reserved_declaration_is_compared_by_its_statement(self):
        # an equation lemma Lean made in another module, with another proof, or in a module not listed
        eq = lambda name, module, **kw: row(name, module, reserved=True, **kw)
        before = self.before + [eq('Nat.x.eq_1', 'ZigLean.Xb.Core.Res'), eq('Nat.y.eq_1', 'ZigLean.Xb.Core.Res')]
        after = self.after + [eq('Nat.x.eq_1', 'ZigLean.Xc.Keep', fingerprint='b' * 32)]
        self.assertEqual(self.compare(before, after), ([], 3, [
            'realized Nat.x.eq_1: module and fingerprint differ',
            'realized Nat.y.eq_1: only before the relocation']))
        after[-1]['type_fingerprint'] = 'b' * 32
        self.assertEqual(self.compare(before, after)[0],
                         ['Nat.x.eq_1: type_fingerprint ' + 'e' * 32 + ' before, ' + 'b' * 32 + ' after'])

    def test_meta_code_and_hygienic_contexts(self):
        # tactic code no theorem uses: its value may differ, not its type; a hygienic context
        # number follows the command's text
        init = lambda uniq, **kw: row(f'_private.ZigLean.Xc.Keep.0.initFn._@.ZigLean.Xc.Keep.{uniq}._hygCtx._hyg.2',
                                      'ZigLean.Xc.Keep', kind='definition', logical=False, **kw)
        before, after = self.before + [init(1)], self.after + [init(2, fingerprint='b' * 32)]
        problems, count, notes = self.compare(before, after)
        self.assertEqual((problems, count), ([], 3))
        self.assertEqual([n.split()[0] for n in notes], ['context', 'meta'])
        after[-1]['logical'] = True
        self.assertIn('fingerprint', self.compare(before, after)[0][0])
        after[-1].pop('logical')
        after[-1]['type_fingerprint'] = 'b' * 32
        self.assertIn('type_fingerprint', self.compare(before, after)[0][0])

    def test_several_hygienic_contexts_of_one_name(self):
        # two `initialize`s of a module changed their context numbers: paired by what is compared
        init = lambda uniq, **kw: row(f'_private.ZigLean.Xc.Keep.0.initFn._@.ZigLean.Xc.Keep.{uniq}._hygCtx._hyg.2',
                                      'ZigLean.Xc.Keep', kind='definition', logical=False, **kw)
        other = {'type_fingerprint': 'b' * 32}
        before = self.before + [init(1), init(2, **other)]
        after = self.after + [init(3, **other), init(4)]
        problems, count, notes = self.compare(before, after)
        self.assertEqual((problems, count), ([], 4))
        self.assertEqual([[w.split('.')[-4] for w in n.split()[1::2]] for n in notes], [['1', '4'], ['2', '3']])
        # another type, another value of a declaration a theorem uses, or one more: not paired
        for changed in ([init(3, type_fingerprint='c' * 32), init(4)], after[2:] + [init(5)],
                        [init(3, **other), {**init(4, fingerprint='c' * 32), 'logical': True}]):
            with self.subTest(changed):
                logical = [{**r, 'logical': changed[-1].get('logical')} if r is before[2] else r for r in before]
                problems = self.compare(logical, self.after + changed)[0]
                self.assertEqual(len(problems), 2 + len(changed), problems)

    def test_changes_are_reported(self):
        changed = lambda **kw: [row(**{'name': 'Zq.t', 'module': 'ZigLean.Xb.Core.Res', **kw}), self.after[1]]
        cases = [
            (self.before, changed(fingerprint='b' * 32), {}, 'fingerprint ' + 'f' * 32 + ' before'),
            (self.before, changed(module='ZigLean.Xb.Sync.Res'), {}, 'module ZigLean.Xb.Core.Res before'),
            (self.before, changed(kind='definition'), {}, 'kind theorem before'),
            (self.before, changed(name='Zq.u'), {}, 'Zq.t (was Zq.Xf.t): only before the relocation'),
            (self.before + [row('Zq.t', 'ZigLean.Xc.Keep')], self.after, {}, 'the new name of Zq.Xf.t and None'),
            (self.before, self.after, {'renamed': False}, 'not under the renaming'),
            (self.before, self.after, {'modules': ('ZigLean.Xa.Res',)}, 'different modules'),
        ]
        for before, after, options, message in cases:
            with self.subTest(message):
                problems, _, _ = self.compare(before, after, **options)
                self.assertTrue(any(message in p for p in problems), problems)


class Mapping(unittest.TestCase):
    def test_committed_relocations_are_valid(self):
        # Completeness against the tree is checked when a relocation is applied (an open branch may
        # add or delete modules first); here only that each file is well formed.
        files = sorted((ROOT / 'assurance/relocations').glob('*.json'))
        self.assertTrue(files)
        for path in files:
            with self.subTest(path.name):
                relocation = regen.Relocation(path)
                self.assertTrue(relocation.moves)


if __name__ == '__main__':
    unittest.main()
