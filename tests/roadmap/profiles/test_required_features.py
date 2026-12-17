#!/usr/bin/env python3
"""`REQUIRED_FEATURES` (scripts/normalize-generated.py) mirrors `Target.requiredFeatures`.

The normalizer re-checks profile metadata without the translator, so it keeps a Python copy of the
CPU features that each qualified target needs (`Target.qualified`, Air2Lean/Air/Dialect.lean). A
copy that drifts mis-normalizes generated files silently: this test reads the Lean rows and fails
when the two differ, per architecture. It needs no build and no compiler.
"""
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[3]
NORM = runpy.run_path(str(ROOT / 'scripts/normalize-generated.py'))


def target_rows():
    text = (ROOT / 'Air2Lean/Air/Dialect.lean').read_text()
    start = text.index('def Target.qualified')
    body = text[start:text.index('\n\n', start)]
    # Each row is `{ arch := "...", ... }`; no row contains a nested brace.
    for row in re.findall(r'\{[^{}]*\}', body):
        arch = re.search(r'arch := "([^"]+)"', row)
        if arch is None:
            continue
        yield arch.group(1), row


def lean_rows():
    """{arch: set of feature tuples} from the `Target.qualified` rows of Dialect.lean."""
    rows = {}
    for arch, row in target_rows():
        feats = re.search(r'requiredFeatures := \[([^\]]*)\]', row)
        features = tuple(re.findall(r'"([^"]+)"', feats.group(1))) if feats else ()
        rows.setdefault(arch, set()).add(features)
    return rows


class RequiredFeatures(unittest.TestCase):
    def test_feature_sweep_matches_each_target(self):
        for arch, row in target_rows():
            self.assertEqual(arch in NORM['SWEPT_ARCHES'], 'featureSweep := true' in row, row)

    def test_rows_found(self):
        rows = lean_rows()
        self.assertIn('x86_64', rows)
        self.assertIn('aarch64', rows)

    def test_every_row_of_an_arch_agrees(self):
        for arch, variants in lean_rows().items():
            self.assertEqual(len(variants), 1, f'{arch}: rows differ in requiredFeatures: {variants}')

    def test_python_mirror_equals_lean(self):
        expected = {arch: next(iter(v)) for arch, v in lean_rows().items() if next(iter(v))}
        self.assertEqual({a: tuple(f) for a, f in NORM['REQUIRED_FEATURES'].items()}, expected)


if __name__ == '__main__':
    unittest.main()
