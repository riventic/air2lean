"""`scripts/invgen.py --offline`: the generated invariants are checked with the network disabled
(P09, docs/invariant-synthesis.md "Determinism"). Needs no Lean build: the sandbox is tested with
the probe itself, which sends no packet (a UDP `connect` only picks a route)."""
import os
import subprocess
import sys
import threading
import unittest
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import invgen  # noqa: E402

PROBE = 'import sys; sys.path.insert(0, "scripts"); import invgen; sys.exit(0 if invgen.network_disabled() else 3)'


class OfflineTest(unittest.TestCase):
    def test_independent_generators_overlap_before_contract_imports(self):
        ready = threading.Barrier(2, timeout=10)
        published = []
        def generate(target):
            path = target[0]
            if path == 'contract':
                self.assertEqual(published, ['one', 'two'])
            else:
                ready.wait()
            return path, b'fresh'

        with mock.patch.object(invgen, 'CONTRACTS', {'contract': ()}), \
                mock.patch.object(invgen, 'generate_target', generate):
            for path, _ in invgen.generated([('one',), ('contract',), ('two',)], 2):
                published.append(path)
        self.assertEqual(published, ['one', 'two', 'contract'])

    def test_failed_phase_publishes_nothing(self):
        with mock.patch.object(invgen, 'generate_target', side_effect=[('one', b'ok'), SystemExit('bad')]):
            with self.assertRaisesRegex(SystemExit, 'bad'):
                next(invgen.generated([('one',), ('two',)], 1))

    def test_argv_per_platform(self):
        self.assertEqual(invgen.offline_argv(['x'], 'darwin')[:2], ['sandbox-exec', '-p'])
        self.assertIn('(deny network*)', invgen.offline_argv(['x'], 'darwin')[2])
        linux = invgen.offline_argv(['x'], 'linux', starts=lambda prefix: True)
        self.assertEqual(linux[-1], 'x')
        self.assertIn('--net', linux)
        # the first sandbox that starts
        last = invgen.linux_prefixes()[-1]
        self.assertEqual(invgen.offline_argv(['x'], 'linux', starts=lambda prefix: prefix == last), [*last, 'x'])
        # fail closed: no sandbox, no run
        self.assertIsNone(invgen.offline_argv(['x'], 'linux', starts=lambda prefix: False))
        self.assertIsNone(invgen.offline_argv(['x'], 'win32'))

    def test_sandbox_disables_the_network(self):
        argv = invgen.offline_argv([sys.executable, '-B', '-c', PROBE])
        if argv is None:
            self.skipTest(f'no network sandbox on {sys.platform}')
        try:
            run = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True)
        except FileNotFoundError as error:
            self.skipTest(str(error))
        if run.returncode not in (0, 3):
            # (a sandbox that cannot start here, e.g. no unprivileged user namespaces: `--offline`
            # then fails, which is what it should do)
            self.skipTest(f'the sandbox does not start here: {run.stderr.strip()[-300:]}')
        self.assertEqual(run.returncode, 0, 'the sandbox left a route out of the machine')

    def test_offline_fails_closed_without_sandbox(self):
        env = dict(os.environ)
        env.pop(invgen.OFFLINE_ENV, None)
        code = 'import sys; sys.path.insert(0, "scripts"); import invgen; invgen.sys.platform = "win32"; invgen.network_disabled = lambda: False; invgen.main(["check", "--offline"])'
        run = subprocess.run([sys.executable, '-B', '-c', code], cwd=ROOT, env=env, capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('no network sandbox', run.stderr)


if __name__ == '__main__':
    unittest.main()
