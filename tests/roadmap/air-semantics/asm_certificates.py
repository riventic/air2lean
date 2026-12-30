#!/usr/bin/env python3
"""Certificates of functions with inline assembly (`Air2Lean/AsmCert.lean`, `Air2Lean/CertAsm.lean`, V02).

    python3 -B tests/roadmap/air-semantics/asm_certificates.py BINARY [--jobs N]

At every exported Zig version the functions of `PARTS` have a certificate and the others are refused with their
reason. At the last version the certificates check, with the premises `PREMISES`: a pair of aarch64 blocks that differ
in their operands' names only, an x86_64 block that can fault (and a caller of it), memory operands with the aliasing
guard, and environment reads.

Then the mutants. `GENERATED` changes the generated module: another block's definition, its operands, its fault, a
store or the guard; the certificate must fail first at the function's step theorem. `TABLE` changes the program's table
of answers in the certificate (`Program.asm`): without the row of a site, or with another definition in the row and in
its equation, no certificate checks. The runner is test_lean.py's.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

FIXTURES = test_lean.ROOT / 'tests/roadmap'
RUNTIME = json.loads((test_lean.ROOT / 'assurance/premises.json').read_text())['runtime_modules']
PLACED = 'a local that an assembly block writes: `Locals` in the generated code, a stack block in the semantics'
# namespace -> (the exports of a fixture, its certified functions, the others with their reason, the translator's flags).
PARTS = {
    'Pack': ('asm-identity/air/pack/*', ['pack.bgr565', 'pack.rgb565'], {}, []),
    'Blocks': ('air-semantics/fixtures/blocks/*', ['blocks.copy', 'blocks.divide', 'blocks.divideTwice'], {}, []),
    'Effects': ('asm-effects/air/*', ['asm_effects.barrier', 'asm_effects.incm', 'asm_effects.setm', 'asm_effects.swapm'],
                {'asm_effects.addr': PLACED, 'asm_effects.incLocal': PLACED}, ['--allow-unqualified-build-mode']),
    'Env': ('asm-effects/air-env/*', ['asm_env.elapsed', 'asm_env.loadm', 'asm_env.random', 'asm_env.ticks'],
            {'asm_env.copy': PLACED, 'asm_env.fill': PLACED, 'asm_env.rand64': PLACED}, []),
}
# The halves of ASM-07 that the certificates rest on. `Clock` has the functions of `Env` that only read the environment.
PREMISES = {
    'Pack': {'ASM-07', 'ASM-07/aarch64'},
    'Blocks': {'ASM-07', 'ASM-07/x86_64'},
    'Effects': {'ASM-07', 'ASM-07/x86_64'},
    'Env': {'ASM-07', 'ASM-07/x86_64'},
    'Clock': set(),
}
# The definitions that answer the two blocks of `Pack`.
RGB, BGR = 'airIsa_155194516', 'airIsa_1453363732'
# name -> (part, text of the generated module, its replacement, the theorem that fails first).
GENERATED = {
    # The finding of docs/architecture-audit/2026-12-30-asm-definition-identity.md: the other block's meaning.
    'asm-other-definition': ('Pack', f'pure ({RGB} p0 p1 p2)', f'pure ({BGR} p0 p1 p2)', 'pack_rgb565_step'),
    'asm-arguments-swapped': ('Pack', f'pure ({RGB} p0 p1 p2)', f'pure ({RGB} p2 p1 p0)', 'pack_rgb565_step'),
    'asm-fault-ignored': ('Blocks', re.compile(r'Zig\.Asm\.isaFault \(\w+_fault p0 p1\) \((\w+ p0 p1)\)'), r'pure (\1)',
                          'blocks_divide_step'),
    'asm-guard-dropped': ('Effects', 'let _i2 ← Zig.Asm.guard [(p0, 4), (p1, 4)]\n    ', '', 'asm_effects_swapm_step'),
    'asm-stored-elsewhere': ('Effects', '4 p1 a2.2', '4 p0 a2.2', 'asm_effects_swapm_step'),
    'asm-environment-read-once': ('Env', 'let i1 ← Zig.callM (asm_env_ticks )', 'let i1 ← pure i0', 'asm_env_elapsed_step'),
}
# name -> (text of the certificate of `Pack`, its replacement everywhere, the theorem that fails first).
TABLE = {
    'asm-row-missing': ('asmRows : List AsmRow := [asmRow_0, asmRow_1]', 'asmRows : List AsmRow := [asmRow_1]', 'asm_0'),
    'asm-row-other-definition': (f'Pack.{RGB} (i0', f'Pack.{BGR} (i0', 'pack_rgb565_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/asm_certificates.py'


def certify_part(binary, namespace, tmp):
    """The module and the certificate of the part at its last version."""
    pattern, names, excluded, flags = PARTS[namespace]
    for air in sorted(FIXTURES.glob(pattern)):
        here = tmp / f'{namespace}-{air.name}'
        here.mkdir()
        gen, cert, certified = test_lean.certify(binary, air, here, namespace, '', *flags)
        text = cert.read_text()
        assert certified == names, (air, certified)
        for name, reason in excluded.items():
            assert re.search(rf'^\* `{re.escape(name)}`: .*{re.escape(reason)}', text, re.M), (air, name, reason)
        assert len(names) + len(excluded) == len(list(air.glob('*.json'))), air
        assert f'{namespace}.AirCert' in text and 'import Air2Lean.CertAsm' in text, air
        print(f'{air.relative_to(FIXTURES)}: {len(certified)} functions have a certificate')
    return gen, cert


# The library modules that a file's constants reach, theorems by their proofs too.
CLOSURE = '''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let module? (c : Name) := (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)
  let mut todo := env.constants.map₂.toList.map (·.1)
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if let some m := module? c then modules := modules.insert m
    if [`Init, `Lean, `Std].any fun p => (module? c).any p.isPrefixOf then continue
    let some info := env.find? c | continue
    todo := info.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"modules: {modules.toList}"
'''


def check_with_premises(namespace, gen, cert):
    """The certificate `cert` checks against the generated module `gen`, and rests on the instruction model of the
    part's architecture and on no other."""
    test_lean.compile_module(gen, gen.parent)
    probe = cert.with_name(f'{cert.stem}Closure.lean')
    probe.write_text('import Lean\n' + cert.read_text() + CLOSURE)
    output = test_lean.check_certificate(probe, cert.parent).stdout
    modules = re.search(r'modules: \[(.*?)\]', output, re.S)[1].replace('\n', ' ').split(', ')
    assert 'Air2Lean.Sem' in modules, output
    premises = {p for m in modules for p in RUNTIME.get(m.strip(), []) if p.startswith('ASM-07')}
    assert premises == PREMISES[namespace], (namespace, premises)
    print(f'{namespace}: the certificates check, with the premises {sorted(premises)}')


def reject_generated(name, gen, cert, old, new, theorem):
    """`old`, a text or a pattern, names what `reject_generated_first` replaces."""
    if isinstance(old, re.Pattern):
        found = old.search(gen.read_text())
        assert found, (name, old)
        old, new = found[0], found.expand(new)
    test_lean.reject_generated_first(name, gen, cert, old, new, theorem, gen.parent)


def reject_table(name, cert, old, new, theorem):
    text = cert.read_text()
    assert old in text, (name, old)
    test_lean.reject_first(name, text.replace(old, new), theorem, cert.parent)


def check_part(namespace, gen, cert):
    check_with_premises(namespace, gen, cert)
    mutants = [(reject_generated, name, gen, cert, *mutation) for name, (part, *mutation) in GENERATED.items()
               if part == namespace]
    if namespace == 'Pack':
        mutants += [(reject_table, name, cert, *mutation) for name, mutation in TABLE.items()]
    if mutants:
        test_lean.together(mutants)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        parts = [(namespace, *certify_part(args.binary, namespace, Path(tmp))) for namespace in PARTS]
        clock = Path(tmp) / 'Clock'
        clock.mkdir()
        parts.append(('Clock', *test_lean.certify_some(args.binary, FIXTURES / 'asm-effects/air-env/0.17.1', 'asm_env.',
                                                       ['elapsed', 'random', 'ticks'], clock, 'Clock')))
        test_lean.together([(check_part, *part) for part in parts])
    print('certificates of assembly blocks: passed')


if __name__ == '__main__':
    main()
