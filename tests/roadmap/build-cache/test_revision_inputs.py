#!/usr/bin/env python3
"""The translator's source revision is keyed by its sources (docs/build-cache.md#source-revisions).

`translator_revision%` and `runtime_revision%` (Air2Lean/Revision.lean) read the sources of the
imported Air2Lean and ZigLean modules while they elaborate. Lake's trace of a module holds the
compiled outputs of its imports, not their sources, so an edit that leaves an import's .olean
unchanged (a comment) would leave the using module, its recorded revision and its shared-cache
entry as they were. `lakefile.toml` therefore makes every using module depend on both source trees
(`needs` of the library that owns it and of each executable rooted at it; Lake 4.34 drops the
trace of an input target named in `extraDepTargets`, so that key does not count). This checks
that rule against the real `lakefile.toml` and sources, and that it fails on the configurations
that reintroduce the stale revision. No Lake or Lean runs.
"""
import copy
from pathlib import Path
import re
import subprocess
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[3]
REVISION = 'Air2Lean/Revision.lean'


def elaborators(text):
    """{elaborator: the library root whose imported module sources it reads}, from Revision.lean."""
    # Within one elaborator's body: the match never runs into the next `elab`.
    found = dict(re.findall(r'^elab "(\w+%)" : term => do\n(?:(?!^elab ).)*?importedSources `(\w+)',
                            text, re.M | re.S))
    if set(found) != {'translator_revision%', 'runtime_revision%'}:
        raise ValueError(f'{REVISION}: unexpected source-revision elaborators {found}')
    return found


def users(root=ROOT):
    """{module: the library roots it reads}: every tracked Lean file that uses an elaborator."""
    reads = elaborators((root / REVISION).read_text())
    files = subprocess.run(['git', '-C', str(root), 'ls-files', '*.lean'], check=True,
                           capture_output=True, text=True).stdout.split()
    out = {}
    for path in files:
        if path == REVISION:
            continue
        text = (root / path).read_text(errors='replace')
        roots = {lib for name, lib in reads.items() if name in text}
        if roots:
            out[path.removesuffix('.lean').replace('/', '.')] = roots
    return out


def glob_matches(glob, module):
    """Lake's module globs: `X` itself, `X.*` X and below, `X.+` strictly below."""
    if glob.endswith('.*'):
        base = glob[:-2]
        return module == base or module.startswith(base + '.')
    if glob.endswith('.+'):
        return module.startswith(glob[:-2] + '.')
    return module == glob


def owner(config, module):
    """The library Lake builds `module` in: the last one that can build it (`findSomeRev?`)."""
    found = None
    for lib in config.get('lean_lib', []):
        roots = lib.get('roots', [lib['name']])
        globs = lib.get('globs', roots)
        if any(glob_matches(g, module) for g in globs) or any(
                (module == r or module.startswith(r + '.')) and any(glob_matches(g, r) for g in globs)
                for r in roots):
            found = lib
    return found


def source_targets(config, root):
    """The target names that trace every source of library root `root`: its root file and its
    directory's `.lean` files, as bytes (no line-ending normalization)."""
    files = {t['name'] for t in config.get('input_file', [])
             if t.get('path') == f'{root}.lean' and not t.get('text', False)}
    dirs = {t['name'] for t in config.get('input_dir', [])
            if t.get('path') == root and not t.get('text', False)
            and t.get('filter', {'extension': ['lean']}) == {'extension': ['lean']}}
    return files, dirs


def errors(config, used):
    out = []
    for module, roots in sorted(used.items()):
        lib = owner(config, module)
        if lib is None:
            out.append(f'{module}: no library builds it')
            continue
        deps = set(lib.get('needs', []))
        for root in sorted(roots):
            files, dirs = source_targets(config, root)
            if not deps & files or not deps & dirs:
                out.append(f'{module}: library {lib["name"]} does not depend on the sources of {root} '
                           f'(needs: an input_file {root}.lean and an input_dir {root})')
        for exe in config.get('lean_exe', []):
            if exe.get('root', exe['name']) == module and set(exe.get('needs', [])) != deps:
                out.append(f'{module}: executable {exe["name"]} names other needs than '
                           f'library {lib["name"]}, so its build of the module has another trace')
    return out


class RevisionInputs(unittest.TestCase):
    def setUp(self):
        self.config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
        self.used = users()

    def test_revision_users(self):
        self.assertEqual(self.used, {'Air2Lean.Main': {'Air2Lean'},
                                     'Air2Lean.RuntimeRevision': {'ZigLean'},
                                     'Air2Lean.InvGenMain': {'Air2Lean'}})

    def test_lakefile_keys_every_user_by_its_sources(self):
        self.assertEqual(errors(self.config, self.used), [])

    def test_each_stale_configuration_fails(self):
        def edited(change):
            config = copy.deepcopy(self.config)
            change(config)
            return errors(config, self.used)

        def drop_lib(config):  # Air2Lean (no source targets) owns Main again: the defect on main
            config['lean_lib'] = [lib for lib in config['lean_lib'] if 'Air2Lean.Main' not in lib.get('roots', [])]
        self.assertIn('library Air2Lean does not depend on the sources of Air2Lean', ' '.join(edited(drop_lib)))

        def drop_exe_deps(config):  # `lake build air2lean` and `lake build Air2Lean.Main` disagree
            next(e for e in config['lean_exe'] if e['name'] == 'air2lean').pop('needs')
        self.assertIn('executable air2lean names other needs', ' '.join(edited(drop_exe_deps)))

        def extra_dep_targets(config):  # the key whose input traces Lake 4.34 drops
            lib = next(lib for lib in config['lean_lib'] if lib['name'] == 'Air2LeanEntry')
            lib['extraDepTargets'] = lib.pop('needs')
        self.assertIn('library Air2LeanEntry does not depend on the sources', ' '.join(edited(extra_dep_targets)))

        def drop_runtime(config):  # runtime_revision% reads ZigLean
            config['input_dir'] = [t for t in config['input_dir'] if t['path'] != 'ZigLean']
        self.assertIn('Air2Lean.RuntimeRevision: library Air2LeanEntry does not depend on the sources of ZigLean',
                      ' '.join(edited(drop_runtime)))

        def normalize(config):  # line-ending normalization hides a byte change the revision sees
            for t in config['input_dir']:
                t['text'] = True
        self.assertTrue(edited(normalize))

    def test_owner_is_the_last_matching_library(self):
        config = {'lean_lib': [{'name': 'A'}, {'name': 'B', 'roots': ['A.Main']}, {'name': 'C', 'globs': ['A.+']}]}
        self.assertEqual(owner(config, 'A.Main')['name'], 'C')
        self.assertEqual(owner(config, 'A')['name'], 'A')
        self.assertIsNone(owner(config, 'Other'))


if __name__ == '__main__':
    unittest.main()
