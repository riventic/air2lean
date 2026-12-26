#!/usr/bin/env python3
"""F03: the flagged float regions that the translator finds in the programs of regions.zig.

  test_regions.py [AIR2LEAN]     (default .lake/build/bin/air2lean)

For each program, version and function the diagnostics must name exactly the expected regions: closed (only
the translation is missing) or crossed, by the expected source. No program is accepted: translation
fails on the first flagged operation. An edited export checks that the operands are needed.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VERSIONS = ('0.14.1', '0.15.2', '0.16.0', '0.17.1')
CLOSED = 'no computed float enters it from outside'
PREMISE = 'under the premise MTH-09 about the compiler is not implemented'
STRICT = 'is computed by the strict float operation inst'
# Program: function: a fragment of each rejection.
EXPECT = {
    'dot': {'run': [CLOSED]},
    # One function for each tag. `@divExact` with safety compares a strict quotient's floor and truncation.
    'ops': {'arith': [CLOSED] * 2, 'compares': [CLOSED] * 6, 'lanes': [CLOSED] * 3, 'unchecked': [CLOSED],
            'exact': [CLOSED, STRICT], 'toInt': [CLOSED],
            **{name: [CLOSED] * 2 for name in ('rounded', 'floored', 'remainder', 'modulus')}},
    'axpy': {'run': ['is loaded from memory, and regions.axpy.run inst'] * 2},
    'elsewhere': {'read': ['is loaded from memory, and regions.elsewhere.write inst']},
    'result': {'total': [CLOSED], 'run': ['returns a computed float at regions.result.total inst']},
    'argument': {'run': [CLOSED], 'scale': ['is a parameter, and regions.argument.run inst']},
    'indirect': {'scale': ['is a parameter, and regions.indirect.run inst']},
    'strict': {name: [STRICT] for name in ('product', 'root', 'local', 'branch')},
    'changed': {'run': ['a region\'s expression has no node for', CLOSED]},
}
# Zig 0.14.1 checks the range of `@intFromFloat` in Sema: the operand less the integer, converted back strictly.
EXCEPTIONS = {('ops', '0.14.1'): {'toInt': [CLOSED, STRICT]}}
# Every flagged tag that the source language reaches in these versions, but `div_ceil_optimized`.
TAGS = {f'{t}_optimized' for t in (
    'add', 'sub', 'mul', 'neg', 'div_float', 'div_trunc', 'div_floor', 'div_exact', 'rem', 'mod', 'reduce',
    'cmp_vector', 'cmp_lt', 'cmp_lte', 'cmp_eq', 'cmp_gte', 'cmp_gt', 'cmp_neq', 'int_from_float')}

command = [ROOT / '.lake/build/bin/air2lean']


def instructions(value):
    if isinstance(value, dict):
        if 'tag' in value:
            yield value
        value = list(value.values())
    if isinstance(value, list):
        for item in value:
            yield from instructions(item)


def diagnostics(directory):
    out = subprocess.run([*command, '--diagnostics-json', directory], capture_output=True, text=True)
    report = json.loads(out.stdout)
    assert out.returncode == 1 and report['status'] == 'rejected', report['status']
    return report['diagnostics']


def regions(items):
    """The program-phase rejections of regions, by function."""
    found = {}
    for d in items:
        if d['code'] == 'OPTIMIZED_UNSUPPORTED' and d['phase'] == 'program':
            found.setdefault(d['function'].split('.')[-1], []).append(d['message'])
    return found


def differences(version, programs=EXPECT):
    """The functions, as `program.function`, whose regions are not the expected ones, with what was found."""
    wrong = {}
    for name in programs:
        functions = {**EXPECT[name], **EXCEPTIONS.get((name, version), {})}
        found = regions(diagnostics(HERE / 'air' / name / version))
        for function in {*functions, *found}:
            messages, fragments = found.get(function, []), functions.get(function, [])
            if len(messages) != len(fragments) or \
                    any(sum(f in m for m in messages) != fragments.count(f) for f in fragments):
                wrong[f'{name}.{function}'] = messages
    return wrong


class Regions(unittest.TestCase):
    def test_expected_rejections(self):
        for version in VERSIONS:
            with self.subTest(version=version):
                self.assertEqual(differences(version), {})

    def test_every_operation_has_operands(self):
        for version in VERSIONS:
            air = HERE / 'air/ops' / version
            seen = [i for p in air.glob('*.json') for i in instructions(json.loads(p.read_text()))
                    if '_optimized' in i['tag']]
            self.assertFalse([i for i in seen if 'args' not in i or 'unsupported' in i])
            tags = {i['tag'].replace('_optimized_safe', '_optimized') for i in seen}
            self.assertEqual(tags, TAGS)

    def test_translation_is_rejected(self):
        for version in VERSIONS:
            for name in EXPECT:
                with self.subTest(program=name, version=version), tempfile.TemporaryDirectory() as tmp:
                    out = Path(tmp) / 'Gen.lean'
                    run = subprocess.run([*command, HERE / 'air' / name / version, '-o', out, '--namespace', 'Regions'],
                                         capture_output=True, text=True)
                    self.assertEqual(run.returncode, 1, run.stderr)
                    self.assertIn(PREMISE, run.stdout + run.stderr)
                    self.assertFalse(out.exists())

    def edited(self, name, version, edit):
        with tempfile.TemporaryDirectory() as tmp:
            for path in (HERE / 'air' / name / version).iterdir():
                text = path.read_text()
                if path.suffix == '.json':
                    document = json.loads(text)
                    for instruction in list(instructions(document)):
                        edit(instruction)
                    text = json.dumps(document)
                (Path(tmp) / path.name).write_text(text)
            return diagnostics(tmp)

    def test_an_export_without_operands_has_no_regions(self):
        def drop(instruction):
            if instruction['tag'] == 'mul_optimized':
                del instruction['args']
                instruction['unsupported'] = True
        for version in VERSIONS:
            items = self.edited('dot', version, drop)
            self.assertEqual(regions(items), {})
            self.assertTrue(any("has no operands of 'mul_optimized'" in d['message'] for d in items))


if __name__ == '__main__':
    if len(sys.argv) > 1 and not sys.argv[1].startswith('-'):
        command = [Path(sys.argv.pop(1)).resolve()]
    unittest.main()
