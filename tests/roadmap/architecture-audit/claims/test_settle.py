#!/usr/bin/env python3
"""A root module restored from the shared artifact cache is stale for Lake without the cache when
an import of it was compiled in this checkout, and one plain build settles both modes.

test_cache.py builds the fixtures with and without the cache over one root build. A root built
through the cache (scripts/full-build.sh with AIR2LEAN_CAS_DIR) can be up to date for Lake with the
cache and out of date without it: a module whose output differs from build to build (here a
compile-time stamp; in the repository a module compiled at a cache miss) makes the importers that
the cache restored stale for a plain Lake, which then rebuilds them under an audit. This test
reproduces that in a two-module package with a temporary cache, and checks the rule test_cache.py
follows (`settle_root`): a plain build rebuilds the stale importers once and leaves a tree that
Lake accepts with and without the cache. It also checks that the checkout's precondition
(`require_built_root`) asks Lake in the mode the fixture units use, with the cache when
AIR2LEAN_CAS_DIR is set. Needs `lake` on PATH; runs in seconds.
"""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'scripts'))
spec = importlib.util.spec_from_file_location('test_cache', HERE / 'test_cache.py')
test_cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(test_cache)

LAKEFILE = '''name = "mini"
defaultTargets = ["Mini"]
[[lean_lib]]
name = "Mini"
roots = ["Mini"]
globs = ["Mini", "MiniA", "MiniB"]
'''
STAMPED = '''import Lean
open Lean Elab Command
elab "stamp" : command => do
  elabCommand (← `(def stampA : Nat := $(quote (← IO.monoNanosNow))))
stamp
def a := 1
'''


def lake(root, *args, cache=None):
    env = test_cache.plain_env()
    if cache:
        env.update(LAKE_ARTIFACT_CACHE='true', LAKE_CACHE_DIR=str(cache), LAKE_RESTORE_ARTIFACTS='true')
    done = subprocess.run(['lake', *args], cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


class SettleRoot(unittest.TestCase):
    def setUp(self):
        self.dir = Path(tempfile.mkdtemp(prefix='air2lean-settle.'))
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        self.root, self.cache = self.dir / 'pkg', self.dir / 'cache'
        self.root.mkdir()
        (self.root / 'lakefile.toml').write_text(LAKEFILE)
        shutil.copy(ROOT / 'lean-toolchain', self.root / 'lean-toolchain')
        (self.root / 'MiniA.lean').write_text(STAMPED)
        (self.root / 'MiniB.lean').write_text('import MiniA\ndef b := a\n')
        (self.root / 'Mini.lean').write_text('import MiniA\nimport MiniB\n')

    def build(self, *args, cache=None):
        code, out = lake(self.root, 'build', *args, cache=cache)
        self.assertEqual(code, 0, out)

    def accepted(self, cache=None):
        return lake(self.root, 'build', '--no-build', cache=cache)[0] == 0

    def test_plain_build_settles_a_root_the_cache_restored(self):
        self.build(cache=self.cache)  # a build that fills the cache
        shutil.rmtree(self.root / '.lake')
        self.build(cache=self.cache)  # a tree restored from it
        self.assertTrue(self.accepted() and self.accepted(self.cache))
        for outputs in ('lib/lean', 'ir'):  # MiniA compiled here, as a cache miss does
            for path in (self.root / '.lake/build' / outputs).glob('MiniA*'):
                path.unlink()
        self.build('MiniA')
        self.build(cache=self.cache)
        # The cache calls the tree up to date, a plain Lake does not: the reproduced case.
        self.assertTrue(self.accepted(self.cache))
        self.assertFalse(self.accepted(), 'Lake without the cache accepts the tree: the case no longer reproduces')
        self.build()  # settle_root: one plain build
        self.assertTrue(self.accepted() and self.accepted(self.cache))


class RequireBuiltRoot(unittest.TestCase):
    def mode(self, environment):
        calls = []

        def fake(argv, **kwargs):
            calls.append(kwargs['env'])
            return subprocess.CompletedProcess(argv, 0, stdout='')
        with mock.patch.dict(os.environ, environment, clear=False), mock.patch.object(subprocess, 'run', fake):
            test_cache.require_built_root(['ZigLean'])
        return calls[0]

    def test_asks_in_the_mode_of_the_fixture_units(self):
        with tempfile.TemporaryDirectory(prefix='air2lean-settle-cas.') as store:
            env = self.mode({'AIR2LEAN_CAS_DIR': store})
            self.assertEqual(env['LAKE_ARTIFACT_CACHE'], 'true')
            self.assertEqual(Path(env['LAKE_CACHE_DIR']).resolve(), (Path(store) / 'lake').resolve())
        env = {k: v for k, v in os.environ.items() if k != 'AIR2LEAN_CAS_DIR' and not k.startswith('LAKE_')}
        with mock.patch.dict(os.environ, env, clear=True):
            self.assertNotIn('LAKE_ARTIFACT_CACHE', self.mode({}))


if __name__ == '__main__':
    unittest.main()
