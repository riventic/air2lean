"""scripts/check-tree.py: an explicit `--replace` of a module wins over its `--host-goldens` file.

A stage2_x86_64 build-mode run (scripts/build-mode-native.sh) builds the backend's own translation
of an example in a check tree that otherwise holds this host's committed translations; if the
host golden won, the run would test the LLVM translation against the stage2 binary.
"""
import fcntl
import functools
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('check_tree', ROOT / 'scripts/check-tree.py')
check_tree = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_tree)

MODULE = 'Proofs/Ex/Gen.lean'


class ReplacePrecedence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.repo = self.tmp / 'repo'
        (self.repo / 'Proofs/Ex').mkdir(parents=True)
        (self.repo / MODULE).write_text('committed\n')
        subprocess.run(['git', 'init', '-q', str(self.repo)], check=True)
        subprocess.run(['git', '-C', str(self.repo), 'add', '-A'], check=True)
        for name in ('golden', 'own'):
            (self.tmp / name).write_text(f'{name}\n')

    def run_main(self, *argv):
        dest = self.tmp / 'tree'
        golden = [f'{MODULE}={self.tmp / "golden"}']
        with mock.patch.object(check_tree, 'host_goldens', return_value=golden) as goldens, \
                mock.patch.object(check_tree, 'create', functools.partial(check_tree.create, root=self.repo)):
            self.assertEqual(check_tree.main(['create', str(dest), *argv]), 0)
        return goldens, (dest / MODULE).read_text()

    def test_replay_snapshot_skips_busy_workspace_and_is_private(self):
        replay = Path('tests/roadmap/.lake/replay')
        trace = replay / '.lake/build/receipt.trace'
        (self.repo / trace).parent.mkdir(parents=True)
        (self.repo / trace).write_text('pass')
        dest = self.tmp / 'tree'
        with (self.repo / replay / 'build.lock').open('w') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.run_main()
            self.assertFalse((dest / trace).exists())
        self.run_main()
        self.assertEqual((dest / trace).read_text(), 'pass')
        self.assertFalse((dest / replay / 'build.lock').exists())
        (dest / trace).write_text('changed')
        self.assertEqual((self.repo / trace).read_text(), 'pass')

    def test_own_repository_is_as_clean_as_the_checkout(self):
        git = ['git', '-C', str(self.repo), '-c', 'user.name=t', '-c', 'user.email=t@example.invalid']
        subprocess.run([*git, 'commit', '-q', '-m', 'initial'], check=True)
        dest = self.tmp / 'tree'
        check_tree.create(dest, [], root=self.repo, repository=True)

        def read(where, *args):
            return subprocess.run(['git', '-C', str(where), *args], check=True, capture_output=True, text=True).stdout

        self.assertEqual(read(dest, 'status', '--porcelain'), '')
        self.assertEqual(read(dest, 'rev-parse', 'HEAD'), read(self.repo, 'rev-parse', 'HEAD'))

    def test_replace_wins_over_host_golden(self):
        goldens, text = self.run_main('--host-goldens', '0.17.1', '--replace', f'{MODULE}={self.tmp / "own"}')
        goldens.assert_called_once_with('0.17.1')
        self.assertEqual(text, 'own\n')

    def test_host_golden_without_replace(self):
        self.assertEqual(self.run_main('--host-goldens', '0.17.1')[1], 'golden\n')

    def test_checkout_without_either(self):
        goldens, text = self.run_main()
        goldens.assert_not_called()
        self.assertEqual(text, 'committed\n')


if __name__ == '__main__':
    unittest.main()
