#!/usr/bin/env python3
"""`REQUIRED_FEATURES` and `UNMODELLED_FEATURES` (scripts/normalize-generated.py) mirror
`Target.requiredFeatures` and `Target.unmodelledFeatures`.

The normalizer re-checks profile metadata without the translator, so it keeps a Python copy of the
CPU features that each qualified target needs and of those it must not have (`Target.qualified`,
Air2Lean/Air/Dialect.lean). A copy that drifts mis-normalizes generated files silently: this test
reads the Lean rows and fails when the two differ, per architecture. It needs no build and no
compiler.
"""
from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[3]
NORM = runpy.run_path(str(ROOT / 'scripts/normalize-generated.py'))
FIELDS = {'requiredFeatures': 'REQUIRED_FEATURES', 'unmodelledFeatures': 'UNMODELLED_FEATURES'}


def lean_rows(field):
    """{arch: set of feature tuples} of `field` in the `Target.qualified` rows of Dialect.lean. A
    value is a list literal or a `Target.<name>` list definition of the same file."""
    text = (ROOT / 'Air2Lean/Air/Dialect.lean').read_text()
    start = text.index('def Target.qualified')
    body = text[start:text.index('\n\n', start)]
    rows = {}
    # Each row is `{ arch := "...", ... }`; no row contains a nested brace.
    for row in re.findall(r'\{[^{}]*\}', body):
        arch = re.search(r'arch := "([^"]+)"', row)
        if arch is None:
            continue
        value = re.search(rf'{field} := (\[[^\]]*\]|Target\.\w+)', row)
        features = ()
        if value:
            literal = value.group(1)
            if not literal.startswith('['):
                found = re.search(rf'def {re.escape(literal)} : List String :=\s*(\[[^\]]*\])', text)
                assert found, literal
                literal = found.group(1)
            features = tuple(re.findall(r'"([^"]+)"', literal))
        rows.setdefault(arch.group(1), set()).add(features)
    return rows


class RequiredFeatures(unittest.TestCase):
    def test_rows_found(self):
        rows = lean_rows('requiredFeatures')
        self.assertIn('x86_64', rows)
        self.assertIn('aarch64', rows)
        # The list itself is the feature records' (test_cpu_features.py); here: one per aarch64 row.
        (unmodelled,) = lean_rows('unmodelledFeatures')['aarch64']
        self.assertIn('lse128', unmodelled)

    def test_every_row_of_an_arch_agrees(self):
        for field in FIELDS:
            for arch, variants in lean_rows(field).items():
                self.assertEqual(len(variants), 1, f'{arch}: rows differ in {field}: {variants}')

    def test_python_mirror_equals_lean(self):
        for field, mirror in FIELDS.items():
            expected = {arch: next(iter(v)) for arch, v in lean_rows(field).items() if next(iter(v))}
            self.assertEqual({a: tuple(f) for a, f in NORM[mirror].items()}, expected, field)


if __name__ == '__main__':
    unittest.main()
