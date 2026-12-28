#!/usr/bin/env python3
"""Certificates of calls through a function pointer (`Air2Lean/CertIndirect.lean`, V02).

    python3 -B tests/roadmap/air-semantics/indirect_certificates.py BINARY [--jobs N]

tests/roadmap/indirect-calls at every exported Zig version: the functions of `PARTS` have a certificate and
those of `EXCLUDED` are refused with their reason; at the last version the certificates check. Then each
mutant of the generated module (a call of another function, of a function at another address, at an address
that is no function) must fail the certificate, first at the function's step theorem.

Then the calls whose callee is defined with other C pointer types than its caller declares
(`Air2Lean/CertAbi.lean`): tests/roadmap/extern-abi/air-fnptr at every exported version and target, and the
mutants of the conversions in a part of it.

Then the calls that an implementation outside the program can answer: tests/roadmap/interfaces with the
allocator (`raw`) and the random source (`rnd`) open, at every exported version. The certificate holds for
every environment (`Ext`); the mutants change the call of the environment's function in the generated module.
The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import re
import shutil
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

# The functions of tests/roadmap/indirect-calls without a certificate, and why: a word of the reason.
EXCLUDED = {'applyOp': 'an operand outside the fragment'}  # a constant array of function pointers
# The certified ones in parts, each with every function that its calls can reach.
PARTS = [
    ['addPlain', 'addTwice', 'bump', 'bumpKind', 'getPlain', 'isOdd', 'oddPointer', 'testWith'],
    ['apply', 'applyOr', 'applyTwice', 'callCurrent', 'compose', 'composeAt', 'countdown', 'double', 'down', 'pick',
     'pickAndCall', 'pred', 'repeat', 'setCurrent', 'square', 'step'],
]
# name -> (text of the first part's generated module, its replacement, the theorem that fails first).
MUTANTS = {
    'fnptr-other-function': ('then Zig.callM (addTwice i5 p1)', 'then Zig.callM (addPlain i5 p1)', 'bump_step'),
    'fnptr-arm-dropped': ('else if i4 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (addPlain i5 p1) ', '', 'bump_step'),
    'fnptr-other-address': ('if p0 == (⟨some 5, 0⟩ : Zig.Ptr)', 'if p0 == (⟨some 2, 0⟩ : Zig.Ptr)', 'testWith_step'),
    'fnptr-inner-address': ('if p0 == (⟨some 5, 0⟩ : Zig.Ptr)', 'if p0 == (⟨some 5, 1⟩ : Zig.Ptr)', 'testWith_step'),
    'fnptr-no-function-called': ('Zig.callR (isOdd p1) else throw .illegal', 'Zig.callR (isOdd p1) else Zig.callR (isOdd p1)',
                                 'testWith_step'),
}

CONVERSIONS = test_lean.ROOT / 'tests/roadmap/extern-abi/air-fnptr'
CONVERSION_FLAG = '--assume-weak-exports'
OPTIONAL = 'an operand outside the fragment: an optional constant'
CONVERSION_EXCLUDED = {
    'fnptr.apply_case': OPTIONAL, 'fnptr.get_case': OPTIONAL, 'fnptr.other_case': OPTIONAL,
    'fnptr.same_case': OPTIONAL, 'fnptr.text_case': OPTIONAL, 'fnptr.withHalf': OPTIONAL,
    'fnptr_lib.lib_nest': 'can call `fnptr.withHalf`', 'fnptr.nest_case': 'calls `fnptr_lib.lib_nest`',
}
# Version or target of the export -> its further ones. 0.14.1 reads the table of `ops_case` at a constant address.
CONVERSION_EXCLUDED_AT = {
    '0.14.1': {'fnptr.ops_case': 'an access through a pointer outside the fragment: another constant'},
    'wasm32-wasi': {
        'fnptr.at_case': '(32-bit pointers)', 'fnptr.pick': '(32-bit pointers)', 'fnptr_lib.lib_at': '(32-bit pointers)',
        'fnptr.length': 'item load', 'fnptr_lib.lib_text': 'can call `fnptr.length`',
        'fnptr.pick_case': 'calls `fnptr_lib.lib_pick`', 'fnptr_lib.lib_drop': 'can call `fnptr.pick`',
        'fnptr_lib.lib_pick': 'can call `fnptr.pick`'},
}
# Arguments with an alignment (`lib_at`) and a sentinel (`lib_text`), and a result that is not null
# (`lib_pick`, and `lib_drop`, which does not read it).
CONVERSION_PART = ['fnptr.address', 'fnptr.aligned', 'fnptr.at_case', 'fnptr.length', 'fnptr.pick',
                   'fnptr.pick_case', 'fnptr.text_case', 'fnptr.untouched', 'fnptr_lib.lib_at',
                   'fnptr_lib.lib_drop', 'fnptr_lib.lib_pick', 'fnptr_lib.lib_text']


def request(non_null='false', align=1, sentinel='none'):
    """The generated text of a conversion's check."""
    return f'({{ nonNull := {non_null}, align := {align}, sentinel := {sentinel} }} : Zig.AbiPtrReq)'


ZERO = 'some (0 : BitVec 8)'
CONVERSION_MUTANTS = {
    'conversion-argument-dropped': (f'fnptr_address (← Zig.callM (Zig.abiPtr {request(align=4)} i4))', 'fnptr_address i4',
                                    'fnptr_lib_lib_at_step'),
    'conversion-alignment-dropped': (f'fnptr_aligned (← Zig.callM (Zig.abiPtr {request(align=4)}',
                                     f'fnptr_aligned (← Zig.callM (Zig.abiPtr {request()}', 'fnptr_lib_lib_at_step'),
    'conversion-sentinel-dropped': (f'fnptr_untouched (← Zig.callM (Zig.abiPtr {request(sentinel=ZERO)}',
                                    f'fnptr_untouched (← Zig.callM (Zig.abiPtr {request()}', 'fnptr_lib_lib_text_step'),
    'conversion-sentinel-value': (f'fnptr_length (← Zig.callM (Zig.abiPtr {request(sentinel=ZERO)}',
                                  f'fnptr_length (← Zig.callM (Zig.abiPtr {request(sentinel=ZERO.replace("0", "1", 1))}',
                                  'fnptr_lib_lib_text_step'),
    'conversion-null-result': (f'Zig.callM (fnptr_pick p1) >>= fun r => Zig.callM (Zig.abiPtr {request("true")} '
                               '(Zig.ptrOfOptional r))) else throw .illegal)\n    pure (.ret (1',
                               f'Zig.callM (fnptr_pick p1) >>= fun r => Zig.callM (Zig.abiPtr {request()} '
                               '(Zig.ptrOfOptional r))) else throw .illegal)\n    pure (.ret (1', 'fnptr_lib_lib_drop_step'),
}

INTERFACES = test_lean.ROOT / 'tests/roadmap/interfaces'
# part -> its registry.
OPEN_PARTS = {'raw': 'registry-alloc.json', 'rnd': 'registry-random.json'}
BYTES = r'calls `mem\.sliceAsBytes__\w+`'
RESIZE = r'calls `mem\.Allocator\.resize__\w+`'
# The functions without a certificate at the versions that have any: start of the name -> the reason.
OPEN_OLD = {'raw': {'mem.sliceAsBytes__': 'an operand outside the fragment: a slice constant',
                    'mem.Allocator.free__': BYTES, 'mem.Allocator.resize__': BYTES, 'raw.refit': RESIZE},
            'rnd': {'rnd.roll': 'a value with undefined parts'}}
OPEN_EXCLUDED = {'0.14.1': OPEN_OLD, '0.15.2': OPEN_OLD}
MOVE = 'let i9 ← (Zig.callC (Zig.extCall (Ext.call2 i7 i8 p1 mem_Alignment.«4» p2 i3)))'
FIT = 'Ext.call1 i7 i8 p1 mem_Alignment.«4» p2 i3'
GIVE = 'let _i8 ← (Zig.callC (Zig.extCall (Ext.call3 i6 i7 p1 mem_Alignment.«4» i2)))'
TAKE = 'Ext.call0 i6 i7 p1 mem_Alignment.«4» i2'
OPEN_MUTANTS = {
    'environment-call-illegal': (MOVE, 'let i9 ← (throw .illegal)', 'raw_move_step'),
    'environment-arguments-swapped': (FIT, FIT.replace('p2 i3', 'i3 p2'), 'raw_fit_step'),
    'environment-other-pointer': (GIVE, GIVE.replace('i6 i7', 'i7 i7'), 'raw_give_step'),
    'environment-called-twice': (GIVE, f'{GIVE}\n      {GIVE}', 'raw_give_step'),
    'environment-other-tag': (TAKE, TAKE.replace('«4»', '«8»'), 'raw_take_step'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/indirect_certificates.py'


def check_conversions(binary, tmp):
    """Every function of the conversions but `CONVERSION_EXCLUDED` certifies; a part of the last version's checks."""
    for air in sorted(p for p in CONVERSIONS.glob('*/*') if p.is_dir()):
        here = tmp / f'conversions-{air.parent.name}-{air.name}'
        here.mkdir()
        _, cert, certified = test_lean.certify(binary, air, here, 'Conversions', '', CONVERSION_FLAG)
        text = cert.read_text()
        names = {p.stem for p in air.glob('*.json')}
        reasons = CONVERSION_EXCLUDED.copy()
        for key in (air.parent.name, air.name):
            reasons |= CONVERSION_EXCLUDED_AT.get(key, {})
        excluded = {n: r for n, r in reasons.items() if n in names}
        assert set(certified) == names - set(excluded), (air, certified)
        for name, reason in excluded.items():
            assert re.search(rf'^\* `{re.escape(name)}`: .*{re.escape(reason)}', text, re.M), (air, name, reason)
        print(f'conversions {air.parent.name} {air.name}: {len(certified)} functions have a certificate')
    part, here = tmp / 'conversions-air', tmp / 'conversions'
    part.mkdir()
    here.mkdir()
    for name in CONVERSION_PART:
        shutil.copy(CONVERSIONS / '0.17.1/x86_64-linux' / f'{name}.json', part)
    gen, cert, certified = test_lean.certify(binary, part, here, 'Conversions', '', CONVERSION_FLAG)
    assert certified == [n for n in CONVERSION_PART if n not in CONVERSION_EXCLUDED], certified
    test_lean.check_module(gen, cert, here)
    print('conversions: the certificates check')
    return gen, cert, here


def check_open(binary, tmp):
    """Every function of `OPEN_PARTS` but `OPEN_EXCLUDED` certifies for every environment; the last version checks."""
    checked = {}
    for part, registry in OPEN_PARTS.items():
        for air in sorted(INTERFACES.glob(f'air/*/{part}')):
            version = air.parent.name
            here = tmp / f'open-{version}-{part}'
            here.mkdir()
            gen, cert, certified = test_lean.certify(binary, air, here, 'Open', '',
                                                     '--model-registry', str(INTERFACES / registry))
            text = cert.read_text()
            assert 'variable [Open.Ext]' in text, air
            excluded = OPEN_EXCLUDED.get(version, {}).get(part, {})
            for name, reason in excluded.items():
                assert re.search(rf'^\* `{re.escape(name)}\w*`: .*{reason}', text, re.M), (air, name, reason)
            assert len(certified) + len(excluded) == len(list(air.glob('*.json'))), (air, certified)
            print(f'open interfaces {version} {part}: {len(certified)} functions have a certificate')
        test_lean.check_module(gen, cert, here)
        checked[part] = gen, cert, here
    print('open interfaces: the certificates check')
    return checked['raw']


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        modules, here = test_lean.check_values(args.binary, Path(tmp), 'indirect_calls', PARTS, EXCLUDED)
        test_lean.together([(test_lean.reject_generated_first, name, *modules[0], *mutation, here)
                            for name, mutation in MUTANTS.items()])
        gen, cert, here = check_conversions(args.binary, Path(tmp))
        test_lean.together([(test_lean.reject_generated_first, name, gen, cert, *mutation, here)
                            for name, mutation in CONVERSION_MUTANTS.items()])
        gen, cert, here = check_open(args.binary, Path(tmp))
        test_lean.together([(test_lean.reject_generated_first, name, gen, cert, *mutation, here)
                            for name, mutation in OPEN_MUTANTS.items()])
    print('certificates of indirect calls: passed')


if __name__ == '__main__':
    main()
