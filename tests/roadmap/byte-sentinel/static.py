#!/usr/bin/env python3
"""Offline gate checks; invokes no compiler."""
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent


class Static(unittest.TestCase):
    def test_source_gate_requires_exported_metadata(self):
        source = (HERE / 'check.sh').read_text()
        self.assertIn("p.get('sentinel_byte') == (sentinel if exported else None)", source)
        self.assertIn('lake env lean --run "$here/Pipeline.lean"', source)
        self.assertIn('lake build air2lean ZigLean', source)

    def test_observations_run_over_the_translated_allocator(self):
        # The lines of every Zig version's open translation, and the native ones, equal expected.txt.
        gate = (HERE / 'check.sh').read_text()
        self.assertIn('test_allocator_lines', gate)
        self.assertIn('diff -u "$here/expected.txt" <(cat "$work/native.txt" "$work/overflow.txt")', gate)
        lines = (HERE / 'expected.txt').read_text().splitlines()
        self.assertEqual((len(lines), lines[-1]), (14, 'overflow-before-allocation'))

    def test_no_file_uses_the_hand_written_allocator(self):
        for name in ('Pipeline.lean', 'ByteSentinel/Gen.lean', 'ByteSentinel/Observations.lean'):
            self.assertNotIn('Zig.Allocator', (HERE / name).read_text())
        self.assertNotIn('--allocator-model std', (HERE / 'check.sh').read_text())

    def test_optional_work_retention_matches_existing_gate(self):
        source = (HERE / "check.sh").read_text()
        self.assertIn('case "${AIR2LEAN_SENTINEL_KEEP_WORK:-0}" in', source)
        self.assertIn("0) trap 'rm -rf \"$work\"' EXIT", source)
        self.assertIn('retained fresh byte sentinel artifacts: $work', source)
        self.assertIn('AIR2LEAN_SENTINEL_KEEP_WORK must be 0 or 1', source)


if __name__ == '__main__':
    unittest.main()
