#!/usr/bin/env python3
"""P08 residual sites (docs/counterexamples.md §Residual goals).

    test_residual_sites.py TRANSLATOR LEAN_OUTPUT

Unit cases of `scripts/residual-sites.py` on hand-made sidecars, then the end-to-end check: the
`fsym` reports `Sites.lean` prints (LEAN_OUTPUT) resolved against the sidecar of a fresh
translation of the committed goldens, the diagnostic text checked line by line (`expected.txt`).
"""
import argparse
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from example_args import example_args  # noqa: E402
spec = importlib.util.spec_from_file_location('residual_sites', ROOT / 'scripts/residual-sites.py')
RS = importlib.util.module_from_spec(spec); spec.loader.exec_module(RS)


def revision(modules):
    t = dict(lean='4.34.0', modules=modules, revision='')
    t['revision'] = RS._fingerprints.translator_revision(t)
    return t


def sidecar(sites, locals_='fLocals', ns='Demo'):
    record = dict(source='demo.f', air_name='demo.f', air_file='f.json', definition='f', proof_api=None,
                  callees=[], lines=[], locals=locals_, sites=sites, canonical=dict(body=[]))
    return dict(format=RS.SIDECAR, namespace=ns, metadata=dict(profile='p'),
                options=dict(spawn_policy='available', models=None),
                translator=revision([['Air2Lean.Emit', 'e' * 64]]), runtime=revision([['ZigLean.Basic', 'b' * 64]]),
                functions=[record])


def site(id, tag, span=None, rel=None, depth=0):
    status = 'unavailable_in_AIR' if span is None else ('statement' if span.get('column') else 'declaration')
    return dict(id=id, tag=tag, source_span=span, source_span_status=status, nearest_dbg_line=rel, inline_depth=depth)


def functions(doc, work):
    path = work / 'side.json'; path.write_text(json.dumps(doc))
    return RS.load_sidecar(path, None)  # a hand-made record has no translation to bind


def test_statement_span(work):
    fs = functions(sidecar([site(4, 'add_safe', dict(file='demo.zig', module='demo', line=12, column=15))]), work)
    got = RS.resolve(dict(inst=4, binder='i4', locals='Demo.fLocals'), fs)
    assert RS.describe(0, got) == 'residual 0: demo.f %4 (add_safe) at demo.zig:12:15 [statement]', got


def test_without_src_no_absolute_line_is_derived(work):
    fs = functions(sidecar([site(4, 'add_safe', rel=3)]), work)
    got = RS.resolve(dict(inst=4, binder='i4', locals='Demo.fLocals'), fs)
    assert got['source_span'] is None and got['status'] == 'unavailable_in_AIR', got
    assert RS.describe(0, got) == ('residual 0: demo.f %4 (add_safe): no source span in this export '
                                   '(unavailable_in_AIR); nearest dbg_stmt line 3 relative to the declaration'), got


def test_unnamed_binder_is_unresolved(work):
    fs = functions(sidecar([site(4, 'store_safe')]), work)
    got = RS.resolve(dict(binder='x', locals='Demo.fLocals', reason='unnamed_binder'), fs)
    assert got['status'] == 'unresolved' and got['reason'] == 'unnamed_binder' and 'inst' not in got, got
    assert RS.describe(1, got) == 'residual 1: no AIR site for its command (unnamed_binder)', got


def test_other_function_or_id_is_unresolved(work):
    fs = functions(sidecar([site(4, 'add_safe')]), work)
    other = RS.resolve(dict(inst=4, binder='i4', locals='Demo.gLocals'), fs)
    assert other['reason'] == 'function_not_in_sidecar', other
    missing = RS.resolve(dict(inst=5, binder='i5', locals='Demo.fLocals'), fs)
    assert missing['reason'] == 'instruction_not_in_sidecar', missing
    assert RS.resolve(None, fs)['reason'] == 'no_command'


def test_old_sidecar_is_rejected(work):
    doc = sidecar([]); doc['format'] = 'air2lean-source-map-v3'
    try: functions(doc, work)
    except ValueError: return
    raise AssertionError('a v3 sidecar was accepted')


def test_duplicate_locals_are_rejected(work):
    doc = sidecar([]); doc['functions'].append(dict(doc['functions'][0], source='demo.g', air_name='demo.g'))
    try: functions(doc, work)
    except ValueError: return
    raise AssertionError('two functions with the same locals were accepted')


def test_reason_is_kept_with_an_id(work):
    fs = functions(sidecar([site(4, 'add_safe')]), work)
    got = RS.resolve(dict(inst=4, binder='i4', locals=None, reason='unknown_function'), fs)
    assert RS.describe(0, got) == 'residual 0: no AIR site for %4 of an unknown function (unknown_function)', got


# The diagnostic text the reports of Sites.lean resolve to, in the order Lean prints them.
EXPECTED = HERE / 'expected.txt'


def test_goldens(binary, lean_output, work):
    out = []
    reports = RS.reports(lean_output.read_text(encoding='utf-8'))
    assert reports, 'Sites.lean printed no fsym report'
    sidecars = {}
    # (the public slices export mixes two Zig versions; the 0.17.1 one gives the same translation)
    for ex, golden in (('basic', 'basic'), ('pointers', 'pointers'), ('slices', '0.17.1/slices')):
        command = [str(binary), str(ROOT / 'tests/golden' / golden / 'air'), '-o', str(work / f'{ex}.lean'),
                   '--namespace', ex.capitalize(), '--prefix', ex + '.',
                   '--source-map-json', str(work / f'{ex}.json')]
        command += example_args(ROOT, ex)
        result = subprocess.run(command, capture_output=True, timeout=300)
        assert result.returncode == 0, (ex, result.stderr.decode())
        # the translation is the committed one (the report's IDs are its binders), up to the
        # first-line profile record that committed translations omit
        fresh = (work / f'{ex}.lean').read_text()
        if fresh.startswith('-- air2lean-profile:'): fresh = fresh.split('\n', 1)[1]
        assert fresh == (ROOT / 'Proofs' / ex.capitalize() / 'Gen.lean').read_text(), ex
        loaded = RS.load_sidecar(work / f'{ex}.json', work / f'{ex}.lean')
        assert not loaded.keys() & sidecars.keys(), (ex, sorted(loaded.keys() & sidecars.keys()))
        # the sites' IDs are the generated binders' IDs: every `let i<id> ←` of a function's
        # definition is one of its sites
        decls = dict(re.findall(r'^def (\S+)(.*?)(?=^def |\Z)', fresh, re.MULTILINE | re.DOTALL))
        for record in loaded.values():
            bound = {int(n) for n in re.findall(r'\blet _?i(\d+) ←', decls.get(record['definition'], ''))}
            missing = bound - {s['id'] for s in record['sites']}
            assert not missing, (ex, record['definition'], sorted(missing))
        sidecars.update(loaded)
    for k, rep in enumerate(reports):
        for i, r in enumerate(rep['residuals']):
            out.append(f'report {k} ' + RS.describe(i, RS.resolve(r['origin'].get('air'), sidecars)))
    want = EXPECTED.read_text().splitlines()
    assert out == want, '\n'.join(['residual-sites: the resolved reports differ from expected.txt',
                                   'got:', *out, 'want:', *want])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--self-test', action='store_true', help='run the offline sidecar checks only')
    p.add_argument('translator', type=Path, nargs='?')
    p.add_argument('lean_output', type=Path, nargs='?', help="the output of `lake env lean Sites.lean`")
    args = p.parse_args()
    if args.self_test:
        if args.translator or args.lean_output:
            p.error('--self-test takes no paths')
    elif not args.translator or not args.lean_output:
        p.error('expected TRANSLATOR LEAN_OUTPUT or --self-test')
    with tempfile.TemporaryDirectory(prefix='air2lean-residual-sites-') as tmp:
        work = Path(tmp)
        for name, test in sorted(globals().items()):
            if name.startswith('test_') and name != 'test_goldens':
                (work / name).mkdir(); test(work / name)
        if not args.self_test:
            (work / 'goldens').mkdir()
            test_goldens(args.translator.resolve(strict=True), args.lean_output, work / 'goldens')
    print('residual-sites: ok')


if __name__ == '__main__':
    main()
