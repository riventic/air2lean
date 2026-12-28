"""`scripts/invgen.py`: the order of generation, the invariants that `write` must not lose, and
`--offline`: the generated invariants are checked with the network disabled
(P09, docs/invariant-synthesis.md "Determinism"). Needs no Lean build: the sandbox is tested with
the probe itself, which sends no packet (a UDP `connect` only picks a route)."""
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock
from pathlib import Path
from unittest import mock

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

    def test_sudo_sandbox_keeps_home(self):
        # a sudoers policy that ignores -E resets the environment: the toolchain's variables come
        # back by name, others stay out
        env = invgen.sandbox_env({'HOME': '/home/u', 'PATH': '/bin', 'ELAN_HOME': '/e',
                                  'AIR2LEAN_CAS_DIR': '/c', 'GH_TOKEN': 'secret',
                                  invgen.OFFLINE_ENV: '0'})
        self.assertEqual(env, ['AIR2LEAN_CAS_DIR=/c', 'ELAN_HOME=/e', 'HOME=/home/u', 'PATH=/bin',
                               f'{invgen.OFFLINE_ENV}=1'])
        if os.geteuid() != 0:
            self.assertEqual(invgen.linux_prefixes()[-1][-len(invgen.sandbox_env()):],
                             invgen.sandbox_env())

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
        self.overlay.deps.return_value.native_code.return_value = ['native']
        self.overlay.in_front.side_effect = self.invoke
        self.build = mock.Mock()
        self.sidecar = mock.Mock(return_value=({}, b'program'))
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
        # (the namespace, before the options)
        out.write_bytes(argv[argv.index('--source') - 1].encode())
        return subprocess.CompletedProcess(argv, 0)

    def test_translations_and_contracts_use_private_overlays(self):
        targets = [self.plain, self.contract, self.variant]
        self.assertEqual(list(invgen.generated(targets, 1)),
                         [('Inv.lean', b'Client'), ('variant/Inv.lean', b'Client'), ('Other.lean', b'Other')])
        self.assertEqual(self.sidecar.call_count, 3)
        self.assertEqual(self.build.call_count, 2)
        plain, variant, contract = (c.args for c in self.overlay.in_front.call_args_list)
        self.assertEqual(len({args[0][0] for args in (plain, variant, contract)}), 3)
        self.assertNotIn('--spec', plain[1])
        self.assertNotIn('--contract', variant[1])
        self.assertEqual(plain[1][1:4], ['native', '--run', 'Air2Lean/InvGenMain.lean'])
        spec = contract[1].index('--spec')
        self.assertEqual(contract[1][spec:spec + 5], ['--spec', 'Spec', 'Spec.lean', '--contract', 'lemma'])

    def test_second_target_cannot_reuse_first_output(self):
        results = invgen.generated([self.plain, self.contract], 1)
        self.assertEqual(next(results), ('Inv.lean', b'Client'))
        self.overlay.in_front.side_effect = [subprocess.CompletedProcess([], 0)]
        # A generator returning success without producing its output must still fail.
        with self.assertRaises(FileNotFoundError):
            next(results)

    def test_retranslation_writes_the_program_and_its_invariants(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory).resolve() / 'out'
            invgen.retranslate(self.variant, 'other-air', out)
            self.assertEqual((out / 'Client/Gen.lean').read_bytes(), b'program')
            self.assertEqual((out / 'Inv.lean').read_bytes(), b'Client')
            # generated from the other export's translation, which comes before the fixture's own
            self.assertEqual(self.sidecar.call_args.args[-1], 'other-air')
            self.assertEqual(self.overlay.Overlay.call_args.args[0], [out, 'variant'])
            argv = self.overlay.in_front.call_args.args[1]
            self.assertEqual(argv[argv.index('--source') + 1], str(out / 'Client/Gen.lean'))

    def test_a_specification_waits_for_the_generated_file_it_imports(self):
        # `Second.lean` is generated from a specification that imports `First.lean`, which is not written yet
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'One.lean').write_text('import Client.Gen\n')
            (root / 'Two.lean').write_text('import First\n')
            second, first = ('Second.lean', '.', 'Client.Gen', 'C'), ('First.lean', '.', 'Client.Gen', 'C')
            specs = {'Second.lean': ('Two', ['b']), 'First.lean': ('One', ['a'])}
            with mock.patch.object(invgen, 'ROOT', root), mock.patch.object(invgen, 'CONTRACTS', specs), \
                    mock.patch.object(invgen, 'TARGETS', [second, first]):
                self.assertEqual(list(invgen.waves([second, self.plain, first])), [[self.plain], [first], [second]])
                (root / 'One.lean').write_text('import Second\n')
                with self.assertRaisesRegex(SystemExit, 'import each other'):
                    list(invgen.waves([second, first]))


class LostInvariantTest(unittest.TestCase):
    """`write` keeps a file whose loop would lose its invariant (docs/invariant-synthesis.md, "Fail closed")."""
    LIMIT = 'a limit of the walk, no reason against the loop: (deterministic) timeout at `whnf`'

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.head = {}
        for patch in (mock.patch.object(invgen, 'ROOT', self.root),
                      mock.patch.object(invgen, 'TARGETS', [('A.lean', '.', 'A.Gen', 'A'), ('B.lean', '.', 'B.Gen', 'B')]),
                      mock.patch.object(invgen.subprocess, 'run', self.command)):
            patch.start()
            self.addCleanup(patch.stop)

    def command(self, argv, **_):
        text = self.head.get(argv[-1]) if argv[0] == 'git' else b''
        return subprocess.CompletedProcess(argv, 1 if text is None else 0, text or b'')

    @staticmethod
    def file(**loops):
        """A generated file: the family of each loop, or why it has none (`none: ...`)."""
        entries = [{'loop': f'f.{loop}', 'function': 'f', 'fingerprint': '0',
                    **({'none': text[6:]} if text.startswith('none: ') else {'family': text})}
                   for loop, text in loops.items()]
        return b'-- air2lean-invgen: ' + json.dumps({'loops': entries}).encode() + b'\ntext\n'

    def write(self, fresh, *options):
        with mock.patch.object(invgen, 'generated', return_value=list(fresh.items())):
            invgen.main(['write', *options])

    def test_a_lost_invariant_fails_and_keeps_its_file(self):
        old, other = self.file(loop1='retry', loop2='offer'), self.file(loop1='counted')
        (self.root / 'A.lean').write_bytes(old)
        fresh = {'A.lean': self.file(loop1=f'none: {self.LIMIT}\nmore', loop2='none: a call'), 'B.lean': other}
        with self.assertRaises(SystemExit) as error:
            self.write(fresh)
        self.assertIn(f'A.lean: f.loop1: {self.LIMIT}\n', str(error.exception))
        self.assertIn('A.lean: f.loop2: a call', str(error.exception))
        self.assertNotIn('more', str(error.exception))
        self.assertEqual((self.root / 'A.lean').read_bytes(), old)
        # the other files are written
        self.assertEqual((self.root / 'B.lean').read_bytes(), other)

    def test_an_intended_loss_is_named(self):
        (self.root / 'A.lean').write_bytes(self.file(loop1='retry', loop2='offer'))
        fresh = {'A.lean': self.file(loop1='none: a call', loop2='none: a call')}
        with self.assertRaisesRegex(SystemExit, 'f.loop2'):
            self.write(fresh, '--allow-lost', 'f.loop1')
        self.write(fresh, '--allow-lost', 'f.loop1', '--allow-lost', 'f.loop2')
        self.assertEqual((self.root / 'A.lean').read_bytes(), fresh['A.lean'])

    def test_what_is_no_loss(self):
        # a refusal that stays one, a new invariant, and a loop that the program no longer has
        (self.root / 'A.lean').write_bytes(self.file(loop1='none: a call', loop2='none: a call', loop3='offer'))
        fresh = {'A.lean': self.file(loop1='none: a match', loop2='retry')}
        self.write(fresh)
        self.assertEqual((self.root / 'A.lean').read_bytes(), fresh['A.lean'])

    def test_an_unreadable_record_is_compared_with_the_last_commit(self):
        (self.root / 'A.lean').write_bytes(b'<<<<<<< HEAD\n')
        self.head['HEAD:A.lean'] = self.file(loop1='retry')
        with self.assertRaisesRegex(SystemExit, 'f.loop1'):
            self.write({'A.lean': self.file(loop1='none: a call')})


class OverlayNativeTest(unittest.TestCase):
    def test_the_library_is_reached_through_the_fixture_s_modules(self):
        import lean_overlay
        fixture = ROOT / 'tests/roadmap/std-sha2'
        with tempfile.TemporaryDirectory() as out:
            overlay = lean_overlay.Overlay(['tests/roadmap/std-sha2'], out)
            deps = lean_overlay.deps()
            # Proofs.lean imports modules of the fixture only, and Rules.lean among them the engine.
            self.assertFalse([m for m in deps.imports(fixture / 'StdSha2/Proofs.lean') if m.startswith('ZigLean')])
            with mock.patch.object(deps, 'native_code', lambda modules: modules), \
                    mock.patch.object(lean_overlay, 'precompiled_modules', lambda: {'ZigLean.Sep.Fsym.Auto'}):
                self.assertEqual(overlay._native(fixture / 'StdSha2/Proofs.lean'), ['ZigLean.Sep.Fsym.Auto'])
                self.assertEqual(overlay._native(fixture / 'StdSha2/Gen.lean'), [])


if __name__ == '__main__':
    unittest.main()
