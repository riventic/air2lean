#!/usr/bin/env python3
"""Certificates of tagged unions from a call, a payload or a slice (`Air2Lean/SemDefined.lean`, V02).

    python3 -B tests/roadmap/air-semantics/union_certificates.py BINARY [--jobs N]

fixtures/union_results (union_results/union_results.zig): at every exported Zig version and target each function but
those of `EXCLUDED` has a certificate, and Lean checks them all. Each mutant of the generated module of `MUTATED` must
fail the certificate at the theorems it names, and nowhere else. The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

UNIONS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/union_results'
EXPORTS = 12  # 4 Zig versions, 3 targets
# The functions without a certificate, and a word of the reason.
EXCLUDED = {
    'useFound': 'calls `union_results.found` for a tagged union, which has a loop',
    'useDown': 'calls `union_results.down` for a tagged union, which calls itself for one',
    'down': 'calls `union_results.down` for a tagged union, which calls itself for one',
}

test_lean.SELF = 'tests/roadmap/air-semantics/union_certificates.py'
