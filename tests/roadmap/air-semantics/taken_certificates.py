#!/usr/bin/env python3
"""Certificates of registry models that a program calls through their address alone (`Air2Lean/CertTaken.lean`, V02).

    python3 -B tests/roadmap/air-semantics/taken_certificates.py BINARY [--jobs N] [--takencalls]

Two fixtures: fixtures/takencalls (takencalls/takencalls.zig), five models of other types each at every exported Zig
version and target, and tests/roadmap/callbacks, sequential and spawned, at every exported version. Every function has a
certificate, with the equation of each model that it can call, whose types are those of the exported signature. Lean
checks those of `CHECKED` (64-bit and 32-bit) and of all callbacks; the translator has no registry model on a big-endian
target (docs/profiles.md §Byte order). An export whose signature does not
have the types has no such certificate (`UNTYPED`). Each mutant of a certificate or of the generated module must fail
first at the theorem named with it. The runner is test_lean.py's.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

HERE = test_lean.ROOT / 'tests/roadmap/air-semantics'
TAKEN = HERE / 'fixtures/takencalls'
FILL = test_lean.ROOT / 'tests/roadmap/models/fill_registry.py'
MODELS = [f'extern:ext_{name}' for name in ('half', 'note', 'scale', 'span', 'tick')]
CHECKED = ['0.17.1/x86_64-linux', '0.17.1/wasm32-freestanding', '0.16.0/x86_64-linux',
           '0.15.2/x86_64-linux', '0.14.1/x86_64-linux']
CALLBACKS = test_lean.ROOT / 'tests/roadmap/callbacks'
VERSIONS = ['0.14.1', '0.15.2', '0.16.0', '0.17.1']
# directory -> (prefix, registry).
PARTS = {'air': ('callbacks.', 'registry-'), 'air-async': ('async_cb.', 'registry-async-')}
# Changes of the signature of `ext_visit` in every file, and the reason without its types.
UNTYPED = {
    'parameter': (lambda sig: sig['params'][1].update(ty=None), 'a parameter whose type its calls decide'),
    'variable arguments': (lambda sig: sig.update(varargs=True), 'takes variable arguments'),
}
# name -> (text of the certificate of `MUTATED`, its replacement, the theorem that must break first).
MUTATED = '0.17.1'
CERT_MUTANTS = {
    'taken-model-stuck': ('Models program := ⟨models⟩', 'Models program := ⟨fun _ _ => StateT.lift stuck⟩',
                          'air2lean_model_0_call'),
    'taken-other-function-type': ('(tns := ["fn (*u32, u32) callconv(.c) bool"', '(tns := ["fn (*u32, u32) bool"',
                                  'air2lean_model_0_type'),
}
# name -> (definition of the generated module, text, mutated text, the theorem that must break first).
MUTANTS = {
    'taken-model-other-argument': ('evaluate', 'air2lean_model_0 p1 p2', 'air2lean_model_0 p1 (p2 + 1)', 'evaluate_step'),
    'taken-model-other-address': ('evaluate', '⟨some 1, 0⟩', '⟨some 2, 0⟩', 'evaluate_step'),
    'taken-model-dropped': ('evaluate', 'Zig.callM (air2lean_model_0 p1 p2)', 'pure true', 'evaluate_step'),
}
# The same for `takencalls` at `CHECKED[0]`: `ext_note` has no result, only its store shows its argument.
TAKEN_MUTANTS = {
    'taken-model-void-argument': ('note', 'air2lean_model_4 p1 p2', 'air2lean_model_4 p1 (p2 + 1)', 'note_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/taken_certificates.py'


def certify(binary, air, here, prefix, registry, model=CALLBACKS / 'CallbackModel.lean'):
    here.mkdir(parents=True, exist_ok=True)
    shutil.copy(model, here)
    return test_lean.certify(binary, air, here, 'Taken', prefix, '--model-registry', str(registry))


def check(gen, cert, here, what, model='CallbackModel'):
    test_lean.compile_module(here / f'{model}.lean', here)
    test_lean.check_module(gen, cert, here)
    print(f'models called by address {what}: the certificates check')


def check_mutated(gen, cert, here, what):
    check(gen, cert, here, what)
    text = cert.read_text()
    for name, (old, new, theorem) in CERT_MUTANTS.items():
        assert text.count(old) == 1, (name, old)
        test_lean.reject_first(name, text.replace(old, new), theorem, here)
    test_lean.reject_definitions(gen, cert, MUTANTS, here, ['CallbackModel.olean'])


def check_void(gen, cert, here, what, model):
    check(gen, cert, here, what, model)
    test_lean.reject_definitions(gen, cert, TAKEN_MUTANTS, here, [f'{model}.olean'])


def refuse_untyped(binary, tmp):
    """No certificate of a caller where the signature of the model lacks a type."""
    for what, (change, reason) in UNTYPED.items():
        air = tmp / f'untyped-{what.split()[0]}'
        shutil.copytree(CALLBACKS / 'air' / MUTATED, air)
        changed = 0
        for path in air.glob('*.json'):
            document = json.loads(path.read_text())
            for sig in document.get('fn_types', []):
                if document['types'][sig['ty']].get('name') == 'fn (*u32, u32) callconv(.c) bool':
                    change(sig)
                    changed += 1
            path.write_text(json.dumps(document))
        assert changed, what
        _, cert, certified = certify(binary, air, tmp / f'refused-{what.split()[0]}', 'callbacks.',
                                     CALLBACKS / f'registry-{MUTATED}.json')
        assert certified == ['callbacks.sumVisit'], (what, certified)
        assert re.search(rf'^\* `callbacks\.evaluate`: .*{re.escape(reason)}', cert.read_text(), re.M), (what, reason)
        print(f'a signature without the types ({what}): refused')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    parser.add_argument('--takencalls', action='store_true', help='the takencalls exports alone')
    args = parser.parse_args()
    parts = {} if args.takencalls else PARTS
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        tmp, checks = Path(tmp), []
        for part, (prefix, registry) in parts.items():
            for version in VERSIONS:
                air = CALLBACKS / part / version
                here = tmp / part / version
                gen, cert, certified = certify(args.binary, air, here, prefix, CALLBACKS / f'{registry}{version}.json')
                names = {json.loads(p.read_text())['name'] for p in air.glob('*.json')}
                assert set(certified) == names, (part, version, sorted(names - set(certified)))
                assert test_lean.equations(cert) == ['extern:ext_visit'], (part, version)
                assert 'callRet?_of_taken ' in cert.read_text(), (part, version)
                print(f'models called by address {part} {version}: {len(certified)} functions have a certificate')
                checks.append((check_mutated if part == 'air' and version == MUTATED else check, gen, cert, here,
                               f'{part} {version}'))
        for air in sorted(p for p in TAKEN.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = tmp / export
            here.mkdir(parents=True)
            template, registry = here / 'template.json', here / 'registry.json'
            subprocess.run([str(args.binary), str(air), '-o', str(template), '--namespace', 'Taken',
                            '--model-registry-template'], check=True)
            subprocess.run([sys.executable, '-B', str(FILL), str(HERE / 'takencalls/bindings.json'), str(template),
                            str(registry)], check=True)
            gen, cert, certified = certify(args.binary, air, here, 'takencalls.', registry, HERE / 'takencalls/TakenModel.lean')
            assert set(certified) == {p.stem for p in air.glob('*.json')}, (export, certified)
            assert test_lean.equations(cert) == MODELS, (export, test_lean.equations(cert))
            assert cert.read_text().count('callRet?_of_taken ') == len(MODELS), export
            print(f'models called by address {export}: {len(certified)} functions have a certificate')
            if export in CHECKED:
                checks.append((check_void if export == CHECKED[0] else check, gen, cert, here, export, 'TakenModel'))
        assert len(checks) == len(CHECKED) + len(parts) * len(VERSIONS), 'an export of CHECKED is gone'
        if parts:
            refuse_untyped(args.binary, tmp)
        test_lean.together(checks)
    print('certificates of models called by their address alone: passed')


if __name__ == '__main__':
    main()
