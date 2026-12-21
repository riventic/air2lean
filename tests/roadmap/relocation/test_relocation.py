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


def mapping(directory, groups=GROUPS, frozen=('records/**',)):
    path = Path(directory) / 'map.json'
    path.write_text(json.dumps({'schema': regen.RELOCATION_SCHEMA, 'frozen': list(frozen), 'groups': groups}))
    return path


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


class Apply(unittest.TestCase):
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


class Compare(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.map = mapping(self.tmp.name)

    def report(self, name, module, fingerprint='f' * 32, constants=('Nat',), statement=None):
        decl = {'name': name, 'module': module, 'kernel_fingerprint': fingerprint,
                'original_type_constants': list(constants), 'original_body_constants': []}
        theorem = {'name': name, 'module': module, 'statement': statement or {'head': 'Eq'},
                   'conclusion': {'head': 'Eq'}, 'statement_dependencies': list(constants)}
        return {'framework_candidates': {'declarations': [decl]}, 'theorems': [theorem]}

    def compare(self, before, after):
        paths = []
        for i, report in enumerate((before, after)):
            paths.append(Path(self.tmp.name) / f'{i}.json')
            paths[-1].write_text(json.dumps(report))
        return regen.compare_audits(self.map, *paths)

    def test_same_up_to_names(self):
        self.assertEqual(self.compare(self.report('t', 'ZigLean.Xa.Res'), self.report('t', 'ZigLean.Xb.Core.Res')), [])
        # a fingerprint that names a moved module's private declaration changes with it
        private = ('_private.ZigLean.Xa.Res.0.h', 'Nat')
        moved = ('_private.ZigLean.Xb.Core.Res.0.h', 'Nat')
        self.assertEqual(self.compare(self.report('t', 'ZigLean.Xa.Res', 'a' * 32, private),
                                      self.report('t', 'ZigLean.Xb.Core.Res', 'b' * 32, moved)), [])

    def test_changes_are_reported(self):
        before = self.report('t', 'ZigLean.Xa.Res')
        cases = [
            (self.report('t', 'ZigLean.Xb.Core.Res', 'b' * 32), 'kernel fingerprint changed'),
            (self.report('t', 'ZigLean.Xb.Sync.Res'), 'not in where ZigLean.Xa.Res moves'),
            (self.report('u', 'ZigLean.Xb.Core.Res'), 'only before the relocation'),
            (self.report('t', 'ZigLean.Xb.Core.Res', statement={'head': 'Ne'}), 'statement changed'),
        ]
        for after, message in cases:
            with self.subTest(message):
                self.assertTrue(any(message in p for p in self.compare(before, after)), self.compare(before, after))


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
