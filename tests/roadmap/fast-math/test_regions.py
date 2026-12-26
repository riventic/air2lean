#!/usr/bin/env python3
"""F03: which programs with flagged float operations the translator accepts (regions.zig, ceil.zig).

  test_regions.py [AIR2LEAN]     (default .lake/build/bin/air2lean)

A program is translated exactly if every region is closed and premise MTH-09 covers its operations. For the
others the diagnostics must name exactly the expected operations, each with its reason. Edited exports check
the target, the backend, the format and the operands.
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
ACCEPTED = {'dot': VERSIONS, 'ops': VERSIONS, 'convert': VERSIONS[1:], 'ceil': VERSIONS[3:]}
STRICT = 'is computed by the strict float operation inst'
SHARED = 'has more than one use'
# Rejected program: function: a fragment of the reason of each rejected operation.
REJECTED = {
    'axpy': {'run': ['is loaded from memory, and regions.axpy.run inst'] * 2},
    'elsewhere': {'read': ['is loaded from memory, and regions.elsewhere.write inst']},
    'result': {'run': ['returns a computed float at regions.result.total inst']},
    'argument': {'scale': ['is a parameter, and regions.argument.run inst']},
    'indirect': {'scale': ['is a parameter, and regions.indirect.run inst']},
    # `@divExact` with safety compares a strict quotient's floor and truncation.
    'strict': {name: [STRICT] for name in ('product', 'root', 'local', 'branch', 'exact')},
    'changed': {'run': ['a region\'s expression has no node for']},
    'shared': {'square': [SHARED], 'scale': [SHARED]},
    'wide': {'product': ['a flagged operation on f128 on x86_64-linux']},
}
# Zig 0.14.1 checks the range of `@intFromFloat` in Sema: the operand less the integer, converted back strictly.
EXCEPTIONS = {('strict', '0.14.1'): {'toInt': [STRICT, SHARED]}}
# Every flagged tag that the source language reaches in these versions, but `div_ceil_optimized` (0.17).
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
    assert (out.returncode, report['status']) in ((0, 'checked'), (1, 'rejected')), report['status']
    return report['diagnostics']


def translate(directory):
    """The translation, or None with the diagnostic."""
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'Gen.lean'
        run = subprocess.run([*command, directory, '-o', out, '--namespace', 'Regions'], capture_output=True, text=True)
        assert (run.returncode == 0) == out.exists(), run.stderr
        return (out.read_text() if run.returncode == 0 else None), run.stdout + run.stderr


def regions(items):
    """The program-phase rejections, by function."""
    found = {}
    for d in items:
        if d['code'] == 'OPTIMIZED_UNSUPPORTED' and d['phase'] == 'program':
            found.setdefault(d['function'].split('.')[-1], []).append(d['message'])
    return found


def differences(version, programs=REJECTED):
    """The functions, as `program.function`, whose rejections are not the expected ones, with what was found."""
    wrong = {}
    for name in programs:
        functions = {**REJECTED[name], **EXCEPTIONS.get((name, version), {})}
        found = regions(diagnostics(HERE / 'air' / name / version))
        for function in {*functions, *found}:
            messages, fragments = found.get(function, []), functions.get(function, [])
            if len(messages) != len(fragments) or \
                    any(sum(f in m for m in messages) != fragments.count(f) for f in fragments):
                wrong[f'{name}.{function}'] = messages
    return wrong


class Regions(unittest.TestCase):
    def test_every_program_has_an_expectation(self):
        programs = {p.name for p in (HERE / 'air').iterdir()}
        self.assertEqual({*ACCEPTED, *REJECTED}, programs)

    def test_expected_rejections(self):
        for version in VERSIONS:
            with self.subTest(version=version):
                self.assertEqual(differences(version), {})

    def test_every_operation_has_operands(self):
        for version in VERSIONS:
            seen = [i for name in ('ops', 'strict') for p in (HERE / 'air' / name / version).glob('*.json')
                    for i in instructions(json.loads(p.read_text())) if '_optimized' in i['tag']]
            self.assertFalse([i for i in seen if 'args' not in i or 'unsupported' in i])
            tags = {i['tag'].replace('_optimized_safe', '_optimized') for i in seen}
            self.assertEqual(tags, TAGS)

    def test_translations(self):
        """Closed regions translate, and the general fast operations of the model carry them. A rejected
        program writes nothing."""
        for name, versions in ACCEPTED.items():
            for version in versions:
                with self.subTest(program=name, version=version):
                    text, message = translate(HERE / 'air' / name / version)
                    self.assertIsNotNone(text, message)
                    self.assertIn('Zig.Float.fast', text)
                    self.assertEqual(diagnostics(HERE / 'air' / name / version), [])
        for name in REJECTED:
            for version in VERSIONS:
                with self.subTest(program=name, version=version):
                    text, message = translate(HERE / 'air' / name / version)
                    self.assertIsNone(text)
                    self.assertIn('premise MTH-09', message)

    def edited(self, name, version, edit, act=diagnostics):
        """`act` on the export with `edit` applied to each document."""
        with tempfile.TemporaryDirectory() as tmp:
            for path in (HERE / 'air' / name / version).iterdir():
                text = path.read_text()
                if path.suffix == '.json':
                    document = json.loads(text)
                    edit(document)
                    text = json.dumps(document)
                (Path(tmp) / path.name).write_text(text)
            return act(tmp)

    def test_outside_the_premise(self):
        """Another backend (the self-hosted `@mod` has another rounding) and another target are rejected."""
        def profile(**fields):
            return lambda document: document['profile'].update(fields)
        cases = (('ops', profile(backend='stage2_x86_64', build_mode='Debug'), "compiled by backend 'stage2_x86_64'"),
                 ('dot', profile(backend='stage2_c'), "compiled by backend 'stage2_c'"),
                 ('dot', profile(target_triple='aarch64-linux.5.10...7.2-gnu', abi='gnu', cpu='generic', features=['fp_armv8', 'neon']),
                  'on aarch64-linux'))
        for version in VERSIONS:
            for name, edit, reason in cases:
                with self.subTest(version=version, reason=reason):
                    text, message = self.edited(name, version, edit, translate)
                    self.assertIsNone(text)
                    self.assertIn(reason, message)

    def test_an_export_without_operands(self):
        def drop(document):
            for instruction in list(instructions(document)):
                if instruction['tag'] == 'mul_optimized':
                    del instruction['args']
                    instruction['unsupported'] = True
        for version in VERSIONS:
            items = self.edited('dot', version, drop)
            self.assertEqual(regions(items), {})
            self.assertTrue(any("'mul_optimized' is explicitly unsupported" in d['message'] for d in items))


if __name__ == '__main__':
    if len(sys.argv) > 1 and not sys.argv[1].startswith('-'):
        command = [Path(sys.argv.pop(1)).resolve()]
    unittest.main()
