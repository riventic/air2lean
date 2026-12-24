#!/usr/bin/env python3
"""T06: `mode_translations` in assurance/build-modes.json lists exactly the examples whose LLVM
translation the Debug mode changes.

The committed translations are those of ReleaseSafe. A Debug run is compared with them, except for
the listed examples, which need their own Debug translation (scripts/check-tree.py
check-models --mode, scripts/run-translations.py). A missing entry would compare a Debug build with
the wrong rule.

For each Zig version, native target and example, this takes the committed AIR that check.sh compares
on that host, where it is one complete export with that target's profile. It translates the AIR twice:
with the recorded profile (this must reproduce the committed translation) and with `build_mode` set
to Debug. The Debug translation must be another one exactly for the listed examples. The
declaration `libmImpl` (premise MTH-02) is not a difference: the mode in its key only names the opaque
functions, and `folds` (tests/roadmap/profiles/test_cli.py) only takes the compiler's results out of
those that the ReleaseSafe translation permits.
Every translation with its own host golden (`Gen-<host>.lean`) must be covered (but `OVERLAYS`). An
example without one has one translation for every target.

The self-hosted x86_64 backend has no entry: its runs use the ReleaseSafe export in every mode. The
same AIR under its profile must give the same result, translation or rejection, in both modes.

This checks the translator's rules, not the exports: the Debug AIR is not committed. Fresh Debug
exports of the examples are the ReleaseSafe ones, except `threadsync`, whose `std.Thread.Mutex`
(0.14.1, 0.15.2) has another implementation in Debug (docs/build-modes.md §Native runs). A run of a
listed example exports its Debug AIR.

Usage: mode_translations.py [AIR2LEAN_BINARY]  (default .lake/build/bin/air2lean)
"""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
BINARY = ROOT / '.lake/build/bin/air2lean'
spec = importlib.util.spec_from_file_location('run_translations', ROOT / 'scripts/run-translations.py')
rt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rt)
norm = rt.load_script('normalize-generated.py')

REGISTRY = json.loads((ROOT / 'assurance/build-modes.json').read_text(encoding='utf-8'))
VERSIONS = sorted(norm.VERSIONS)
# Host goldens whose committed host AIR replaces only some functions of the shared set (std code that
# the OS selects). Their check translates the merged set without a profile (scripts/gen-integrity.py
# `compose`), so no profile rule applies.
OVERLAYS = {('0.15.2', 'aarch64-macos', 'threadsync')}
LLVM, SELF_HOSTED = 'stage2_llvm', 'stage2_x86_64'


def host_air(version, ex, target):
    """The most specific committed AIR directory of the example on the target's host."""
    system, machine, _ = rt.TARGETS[target]
    golden = ROOT / 'tests/golden' / version / ex
    for name in (f'air-{system.lower()}-{machine}', f'air-{system.lower()}', 'air'):
        if (golden / name).is_dir():
            return golden / name
    return None


def target_docs(air, version, target):
    """The documents of `air` when they are exports of `version` with the profile of `target`."""
    docs = {p.name: json.loads(p.read_text(encoding='utf-8')) for p in sorted(air.glob('*.json'))}
    profiles = {json.dumps(d.get('profile'), sort_keys=True) for d in docs.values()}
    if len(profiles) != 1 or 'null' in profiles:
        return None
    profile = next(iter(docs.values()))['profile']
    arch, system, _ = profile['target_triple'].split('-')
    if (f'{arch}-{system.split(".")[0]}', profile['zig_version'], profile['build_mode']) != (
            target, version, 'ReleaseSafe'):
        return None
    return docs


def translate(docs, ex, target, mode, backend=LLVM):
    """The translated body of `docs` with build mode `mode` and `backend`, or None when it is
    rejected. The mode in `libmImpl` (its key, and `folds` of an LLVM build) is written as
    ReleaseSafe."""
    with tempfile.TemporaryDirectory(prefix='air2lean-mode-') as tmp:
        air, gen = Path(tmp) / 'air', Path(tmp) / 'Gen.lean'
        air.mkdir()
        for name, doc in docs.items():
            doc = dict(doc, profile=dict(doc['profile'], build_mode=mode, backend=backend))
            (air / name).write_text(json.dumps(doc), encoding='utf-8')
        extra = rt.example_args(ROOT, ex, host=rt.TARGETS[target][0].lower())
        done = subprocess.run([str(BINARY), str(air), '-o', str(gen), '--namespace', rt.namespace(ex),
                               '--prefix', f'{ex}.', '--allow-unqualified-build-mode', *extra],
                              capture_output=True, text=True, check=False)
        if done.returncode:
            return None
        body = norm.split_generated(gen.read_bytes(), required=True)[1]
        key = '\\"%s\\",\\"' + backend + '\\"'
        body = body.replace((key % mode).encode(), (key % 'ReleaseSafe').encode())
        return body.replace(b', folds := false }', b', folds := true }') if backend == LLVM else body


def derive():
    """({(version, target, example)} covered, the subset whose Debug translation is another one)."""
    covered, changed = set(), set()
    for version in VERSIONS:
        for golden in sorted((ROOT / 'tests/golden' / version).iterdir()):
            for target in rt.TARGETS:
                air = host_air(version, golden.name, target)
                docs = air and target_docs(air, version, target)
                if not docs:
                    continue
                key = (version, target, golden.name)
                committed = norm.split_generated(rt.committed_gen(golden.name, version, target).read_bytes())[1]
                if translate(docs, golden.name, target, 'ReleaseSafe') != committed:
                    continue  # An overlay of part of the functions, not one complete export.
                covered.add(key)
                if translate(docs, golden.name, target, 'Debug') != committed:
                    changed.add(key)
    return covered, changed


class ModeTranslations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.covered, cls.changed = derive()

    def test_registry_lists_exactly_the_changed_translations(self):
        listed = [(e['zig_version'], e['target'], e['example']) for e in REGISTRY['mode_translations']]
        self.assertEqual(len(listed), len(set(listed)))
        self.assertEqual(set(listed), self.changed)

    def test_every_host_golden_is_covered(self):
        for target, (system, machine, _) in rt.TARGETS.items():
            for version in VERSIONS:
                for gen in sorted((ROOT / 'tests/golden' / version).glob(f'*/Gen-{system.lower()}*.lean')):
                    if gen.stem in (f'Gen-{system.lower()}', f'Gen-{system.lower()}-{machine}'):
                        key = (version, target, gen.parent.name)
                        with self.subTest(gen=str(gen.relative_to(ROOT))):
                            self.assertNotEqual(key in self.covered, key in OVERLAYS)

    def test_floatops_is_covered_on_every_target(self):
        # The one example with an `f16` `@mulAdd` and with libm calls.
        for version in VERSIONS:
            for target in rt.TARGETS:
                with self.subTest(version=version, target=target):
                    self.assertIn((version, target, 'floatops'), self.covered)

    def test_no_self_hosted_translation_depends_on_the_mode(self):
        accepted = set()
        for version, target, ex in sorted(self.covered):
            if target == 'x86_64-linux':
                docs = target_docs(host_air(version, ex, target), version, target)
                safe, debug = (translate(docs, ex, target, mode, SELF_HOSTED) for mode in ('ReleaseSafe', 'Debug'))
                with self.subTest(version=version, example=ex):
                    self.assertEqual(safe, debug)
                if safe is not None:
                    accepted.add(version)
        self.assertEqual(accepted, set(VERSIONS))

    def test_the_listed_translation_has_the_debug_rule(self):
        docs = target_docs(host_air('0.17.1', 'floatops', 'aarch64-linux'), '0.17.1', 'aarch64-linux')
        rule = b'Zig.Float.fmaRoutes Zig.Float.fmaChk [(Zig.Float.viaF64 Zig.Float.fmaChk)]'
        self.assertIn(rule, translate(docs, 'floatops', 'aarch64-linux', 'Debug'))
        self.assertNotIn(rule, translate(docs, 'floatops', 'aarch64-linux', 'ReleaseSafe'))


if __name__ == '__main__':
    if len(sys.argv) > 1:
        BINARY = Path(sys.argv.pop(1)).resolve()
    unittest.main()
