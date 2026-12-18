"""`scripts/invgen.py --offline`: the generated invariants are checked with the network disabled
(P09, docs/invariant-synthesis.md "Determinism"). Needs no Lean build: the sandbox is tested with
the probe itself, which sends no packet (a UDP `connect` only picks a route)."""
import os
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import invgen  # noqa: E402

PROBE = 'import sys; sys.path.insert(0, "scripts"); import invgen; sys.exit(0 if invgen.network_disabled() else 3)'


class OfflineTest(unittest.TestCase):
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


class GenerationTest(unittest.TestCase):
    def setUp(self):
        self.plain = ('Inv.lean', '.', 'Client.Gen', 'Client')
        self.contract = ('Other.lean', '.', 'Client.Gen', 'Other')
        self.variant = ('variant/Inv.lean', 'variant', 'Client.Gen', 'Client')
        self.overlay = mock.Mock()
        self.overlay.Overlay.side_effect = lambda roots, out: mock.Mock(
            dirty=lambda name: bool(roots), lean_path=lambda: [out])
        self.overlay.in_front.side_effect = self.invoke
        self.build = mock.Mock()
        self.sidecar = mock.Mock()
        for patch in (mock.patch.dict(sys.modules, lean_overlay=self.overlay),
                      mock.patch.object(subprocess, 'run', self.build),
                      mock.patch.object(invgen, 'CONTRACTS', {'Other.lean': ('Spec', ['lemma'])}),
                      mock.patch.object(invgen, 'sidecar', self.sidecar),
                      mock.patch.object(invgen, 'fingerprints', return_value={}),
                      mock.patch.object(invgen, 'pointees', return_value={})):
            patch.start()
            self.addCleanup(patch.stop)

    def invoke(self, layers, argv):
        out = Path(argv[-1])
        self.assertFalse(out.exists())
        out.write_bytes(argv[2].encode())
        return subprocess.CompletedProcess(argv, 0)

    def test_check_shares_inputs_only_within_one_translation(self):
        targets = [self.plain, self.variant, self.contract]
        self.assertEqual(list(invgen.generated(targets, 'check')),
                         [('Inv.lean', b'Client'), ('Other.lean', b'Other'), ('variant/Inv.lean', b'Client')])
        self.assertEqual(self.sidecar.call_count, 2)
        self.build.assert_called_once_with(['lake', 'build', '-q', 'Client.Gen', 'Spec'],
                                           cwd=invgen.ROOT, check=True)
        plain, contract, variant = (c.args for c in self.overlay.in_front.call_args_list)
        self.assertEqual(plain[0], contract[0])
        self.assertNotEqual(plain[0], variant[0])
        self.assertNotIn('--spec', plain[1])
        self.assertNotIn('--contract', variant[1])
        self.assertEqual(contract[1][5:10], ['--spec', 'Spec', 'Spec.lean', '--contract', 'lemma'])

    def test_write_rebuilds_after_each_target(self):
        results = invgen.generated([self.plain, self.variant, self.contract], 'write')
        self.assertEqual(next(results), ('Inv.lean', b'Client'))
        self.assertEqual(self.build.call_count, 1)
        self.assertEqual(list(results), [('variant/Inv.lean', b'Client'), ('Other.lean', b'Other')])
        self.assertEqual(self.sidecar.call_count, 3)
        self.assertEqual(self.build.call_count, 2)

    def test_second_target_cannot_reuse_first_output(self):
        results = invgen.generated([self.plain, self.contract], 'check')
        self.assertEqual(next(results), ('Inv.lean', b'Client'))
        self.overlay.in_front.side_effect = [subprocess.CompletedProcess([], 0)]
        # A generator returning success without producing its output must still fail.
        with self.assertRaises(FileNotFoundError):
            next(results)


if __name__ == '__main__':
    unittest.main()
