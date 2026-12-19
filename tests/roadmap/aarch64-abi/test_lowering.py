#!/usr/bin/env python3
"""Tests of the `lower` rows (the instructions of every atomic operation) and their check
(Lowering.lean, docs/aarch64-abi.md#lowering-of-atomics): the driver's tokens from LLVM assembly;
the recorded files pass, with exactly the declared divergences; an ordering weaker than the ARMv8
mapping (a `seq_cst` access that is not RCsc included), an access that is not single-copy atomic, a
store-exclusive without its retry, a wrong size, an unknown instruction, a missing, repeated or
unknown row, a helper that is missing or weaker than its name, and a stale declared divergence
fail; and the designated mutants of the check are killed by those rows. No compiler runs here, so nothing
qualifies a profile. Lowering.lean imports only Lean's core: nothing needs to be built."""
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('aarch64_abi', ROOT / 'scripts/aarch64-abi.py')
abi = importlib.util.module_from_spec(spec)
spec.loader.exec_module(abi)
spec = importlib.util.spec_from_file_location('mutation_kill_log', ROOT / 'scripts/mutation_kill_log.py')
kill_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(kill_log)
CHECK = ROOT / 'tests/roadmap/aarch64-abi/Lowering.lean'
SELF = 'tests/roadmap/aarch64-abi/test_lowering.py'
VERSIONS = ('0.17.1', '0.16.0', '0.15.2', '0.14.1')
TRIPLES = tuple(abi.PROFILES)
FUNCTIONS = 581


def expected(version, triple):
    return abi.expected_path(version, triple, 'ReleaseSafe').read_text()


def run(check, triple, paths):
    done = subprocess.run(['lake', 'env', 'lean', '--run', str(check), triple, *map(str, paths)],
                          cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return done.returncode, done.stdout + done.stderr


def edited(triple, key, tokens):
    """The 0.17.1 file of `triple` with the tokens of the row `lower <key>` replaced by `tokens`
    (`None`: the row removed; a tuple `('add', row)`: `row` appended)."""
    lines, found = [], False
    for line in expected('0.17.1', triple).splitlines():
        if line.startswith(f'lower {key} ') and isinstance(tokens, (str, type(None))):
            found = True
            if tokens is None:
                continue
            line = f'lower {key} {tokens}'
        lines.append(line)
    if isinstance(tokens, tuple):
        found = True
        lines.append(tokens[1])
    assert found, key
    return '\n'.join(lines) + '\n'


# Rows weaker than the mapping, or malformed: (triple, row key, new tokens, the reported problem).
LINUX, MACOS = 'aarch64-linux-gnu', 'aarch64-macos-none'
WEAKENED = {
    'plain acquire load': (MACOS, 'baseline load u32 - acquire', 'ldr:w ret', 'an acquire whose read'),
    'plain seq_cst load': (LINUX, 'baseline load u64 - seq_cst', 'ldr:x ret', 'an acquire whose read'),
    'plain release store': (MACOS, 'baseline store u64 - release', 'str:x ret', 'a release whose write'),
    'fence after a release store': (LINUX, 'baseline store u32 - seq_cst', 'str:w dmb:ish ret',
                                    'a release whose write'),
    'acquire-only exclusive pair for acq_rel': (LINUX, 'baseline rmw u32 Add acq_rel',
                                                'L0: ldaxr:w stxr:w cbnz>L0 ret', 'a release whose write'),
    'relaxed cas for acquire': (MACOS, 'baseline rmw u64 Nand acquire', 'ldr:x L0: casl:x b.ne>L0 ret',
                                'an acquire whose read'),
    'ldp without lse2': (LINUX, 'baseline load u128 - monotonic', 'ldp:x ret', 'without lse2'),
    'stp without lse2': (MACOS, 'generic store u128 - monotonic', 'stp:x ret', 'without lse2'),
    'store-exclusive without retry': (LINUX, 'baseline rmw u32 Add monotonic', 'ldxr:w stxr:w ret',
                                      'may fail without a retry'),
    'strong cmpxchg without retry': (LINUX, 'baseline cmpxchg u64 - monotonic/monotonic',
                                     'ldxr:x b.ne>L0 stxr:x L1: ret L0: clrex b>L1',
                                     'a strong cmpxchg whose store-exclusive may fail'),
    'weak 16-byte cmpxchg without retry': (LINUX, 'baseline cmpxchgweak u128 - monotonic/monotonic',
                                           'ldxp:x b.ne>L0 stxp:x L1: ret L0: clrex b>L1',
                                           'a weak 16-byte cmpxchg'),
    'lone 16-byte exclusive load': (LINUX, 'baseline load u128 - monotonic', 'ldxp:x ret',
                                    'without its store-exclusive'),
    'two loads': (LINUX, 'baseline rmw u32 Xchg monotonic', 'ldr:w str:w ret',
                  'a read-modify-write that is not one atomic access'),
    'write before the operation': (MACOS, 'baseline store u32 - release', 'str:w stlr:w ret',
                                   'a write before'),
    'loop with a plain write': (LINUX, 'baseline rmw u32 Add monotonic', 'L0: ldxr:w str:w cbnz>L0 ret',
                                'a write that always happens'),
    'unconditional loop': (LINUX, 'baseline rmw u32 Add monotonic', 'L0: ldxr:w stxr:w b>L0',
                           'unconditional branch back'),
    'narrow access': (MACOS, 'baseline load u32 - acquire', 'ldaprb:w ret', 'an access of 1 bytes'),
    'unknown instruction': (MACOS, 'baseline load u32 - acquire', 'ldfoo:w ret', 'unknown instruction'),
    'unknown barrier': (MACOS, 'baseline store u32 - release', 'dmb:ishst str:w ret', 'unknown instruction'),
    'unknown encoding': (MACOS, 'baseline rmw u32 Add acq_rel', 'inst:d503201f ret', 'not an instruction'),
    'path off the end': (MACOS, 'baseline load u32 - acquire', 'ldar:w', 'past the end'),
    'missing row': (MACOS, 'baseline load u32 - acquire', None, 'load u32 - acquire: no row'),
    'repeated row': (MACOS, 'baseline load u32 - acquire',
                     ('add', 'lower baseline load u32 - acquire ldar:w ret'), 'a function row twice'),
    'unknown function': (MACOS, 'baseline load u32 - acquire',
                         ('add', 'lower baseline load u33 - acquire ldar:w ret'), 'unknown function'),
    'unknown CPU': (MACOS, 'baseline load u32 - acquire',
                    ('add', 'lower apple_m9 load u32 - acquire ldar:w ret'), 'CPUs [apple_m9]'),
    'call of an unknown symbol': (MACOS, 'baseline rmw u32 Add acq_rel', 'bl>memcpy ret',
                                  'not an outline-atomics helper'),
    'call of a helper without its body': (MACOS, 'baseline rmw u32 Add acq_rel',
                                          'bl>aarch64_ldadd4_acq_rel ret', 'whose body is not recorded'),
    # `seq_cst` is RCsc (C10): each passes as `acq_rel` and fails only the SC rule.
    'RCpc seq_cst load': (MACOS, 'baseline load u64 - seq_cst', 'ldapr:x ret', 'a seq_cst read'),
    'RCpc unscaled seq_cst load': (LINUX, 'baseline load u32 - seq_cst', 'ldapur:w ret',
                                   'a seq_cst read'),
    'barrier only after a seq_cst load': (LINUX, 'baseline load u64 - seq_cst', 'ldr:x dmb:ish ret',
                                          'a seq_cst read'),
    'load barrier before a seq_cst load': (LINUX, 'baseline load u64 - seq_cst',
                                           'dmb:ishld ldr:x dmb:ishld ret', 'a seq_cst read'),
    'barrier only before a seq_cst store': (LINUX, 'baseline store u64 - seq_cst', 'dmb:ish str:x ret',
                                            'a seq_cst write'),
    'seq_cst rmw read fenced only after': (LINUX, 'baseline rmw u32 Add seq_cst',
                                           'L0: ldxr:w stlxr:w cbnz>L0 dmb:ishld ret', 'a seq_cst read'),
    'seq_cst rmw write fenced only before': (LINUX, 'baseline rmw u32 Add seq_cst',
                                             'dmb:ish L0: ldaxr:w stxr:w cbnz>L0 ret', 'a seq_cst write'),
    'seq_cst cmpxchg write fenced only before': (MACOS, 'baseline cmpxchg u64 - seq_cst/seq_cst',
                                                 'dmb:ish casa:x ret', 'a seq_cst write'),
    'weak seq_cst cmpxchg read fenced only after': (
        LINUX, 'baseline cmpxchgweak u32 - seq_cst/monotonic',
        'ldxr:w b.ne>L0 stlxr:w dmb:ishld ret L0: clrex dmb:ishld ret', 'a seq_cst read'),
    'seq_cst call of a helper that is not RCsc': (
        LINUX, 'generic+outline_atomics helper aarch64_ldadd4_acq_rel',
        'cbz>L0 inst:b8e00020 ret L0: L1: ldxr:w stlxr:w cbnz>L1 dmb:ishld ret',
        'rmw u32 Add seq_cst: a seq_cst call of `aarch64_ldadd4_acq_rel`, whose body is not RCsc'),
    'RCpc3 pair load': (MACOS, 'baseline load u128 - seq_cst', 'ldiapp:x ret', 'unknown instruction'),
    # The declared divergence (`divergentRows`): only with `lse2`, only with its own problem.
    'declared divergence fixed': (MACOS, 'baseline load u128 - seq_cst', 'dmb:ish ldp:x dmb:ish ret',
                                  'declared divergence now passes (stale)'),
    'declared divergence with another problem': (MACOS, 'baseline load u128 - seq_cst', 'ldp:x ret',
                                                 'load u128 - seq_cst: an acquire whose read'),
    'non-RCsc 16-byte load without lse2': (MACOS, 'generic load u128 - seq_cst',
                                           'L0: ldxp:x stlxp:x cbnz>L0 dmb:ishld ret',
                                           'generic load u128 - seq_cst: a seq_cst read'),
}

# The declared divergence of `divergentRows`, as each recorded file prints it at a CPU with `lse2`.
DIVERGENCE = 'load u128 - seq_cst: a seq_cst read that is neither an RCsc acquire nor after a dmb ish'


def lse2_cpus(version, triple):
    """The number of CPUs of a recorded file with `lse2` (a `cpu` row's feature overrides the
    baseline's, as in Lowering.lean)."""
    lines = [l.split() for l in expected(version, triple).splitlines()]
    base = ['feature', 'lse2', '1'] in lines
    cpus = {'baseline': base}
    for l in lines:
        if l[:1] == ['cpu'] and len(l) > 1:
            cpus.setdefault(l[1], base)
            if l[2:4] == ['feature', 'lse2']:
                cpus[l[1]] = l[4] == '1'
    return sum(cpus.values())

# The designated mutants of the check (assurance/mutation-map.json, T04): each drops one rule;
# the row of `WEAKENED` named next to it then passes, so that row's failure is the rule's.
MUTANTS = {
    'lowering-acquire-unchecked': (
        'unless r.acq || fenced do throw', 'unless true do throw', 'plain acquire load'),
    'lowering-release-unchecked': (
        'unless w.rel || fenced do throw', 'unless true do throw', 'plain release store'),
    'lowering-retry-unchecked': (
        '| _, _ => throw "a conditional write that may fail without a retry"', '| _, _ => pure ()',
        'store-exclusive without retry'),
    'lowering-lse2-unchecked': (
        'if single && wide last && !lse2 then', 'if false then', 'ldp without lse2'),
    # C10: `seq_cst` is RCsc.
    'lowering-sc-read-unchecked': (
        'unless (r.acq && !r.rcpc) || fullFence (evs.take readPos) do throw scReadWeak',
        'unless true do throw scReadWeak', 'barrier only after a seq_cst load'),
    'lowering-sc-write-unchecked': (
        'unless w.rel || fullFence (evs.drop (writePos + 1)) do throw scWriteWeak',
        'unless true do throw scWriteWeak', 'barrier only before a seq_cst store'),
    'lowering-rcpc-as-rcsc': (
        'rcpc := base.startsWith "ldap"', 'rcpc := false', 'RCpc seq_cst load'),
    'lowering-sc-cmpxchg-unchecked': (
        'kind := .cmpxchg false, acq := orderAcq s || orderAcq f, rel := orderRel s, sc := orderSc s',
        'kind := .cmpxchg false, acq := orderAcq s || orderAcq f, rel := orderRel s, sc := false',
        'seq_cst cmpxchg write fenced only before'),
    'lowering-sc-helper-unchecked': (
        'if need.sc && !rcsc then throw', 'if false then throw',
        'seq_cst call of a helper that is not RCsc'),
    'lowering-divergence-any-problem': (
        'if e == why then pure (some e) else throw e', 'pure (some e)',
        'declared divergence with another problem'),
}


class Tokens(unittest.TestCase):
    def test_macho_alias_branches_and_frame(self):
        text = '\n'.join([
            '"_lowering.Rmw(u32,.Add,.acq_rel).f":', 'Lfunc_begin1:', '\tstp\tx29, x30, [sp, #-16]!',
            'LBB1_1:', '\tldaxr\tw8, [x0]', '\tadd\tw9, w8, w1', '\tstlxr\tw10, w9, [x0]',
            '\tcbnz\tw10, LBB1_1', '\tldp\tx29, x30, [sp], #16', '\tret', 'Lfunc_end1:',
            '\t.globl\t"_t04.rmw.u32.Add.acq_rel"',
            '"_t04.rmw.u32.Add.acq_rel" = "_lowering.Rmw(u32,.Add,.acq_rel).f"'])
        bodies = abi.asm_functions(text, 't04.')
        self.assertEqual(list(bodies), ['t04.rmw.u32.Add.acq_rel'])
        self.assertEqual(abi.lowering_tokens(bodies['t04.rmw.u32.Add.acq_rel']),
                         ['L0:', 'ldaxr:w', 'stlxr:w', 'cbnz>L0', 'ret'])

    def test_elf_inline_assembly_helper(self):
        text = '\n'.join([
            '__aarch64_cas4_acq_rel = compiler_rt.aarch64_outline_atomics.__aarch64_cas4_acq_rel',
            'compiler_rt.aarch64_outline_atomics.__aarch64_cas4_acq_rel:', '.Lfunc_begin66:',
            '\tmov\tw16, wzr', '\t//APP', '\tcbz\tw16, .Ltmp648', '\t.inst\t0x88a07c41 + 0x400000 + 0x008000',
            '\tret', '.Ltmp648:', '\tadrp\tx8, __aarch64_have_lse_atomics',
            '\tldrb\tw8, [x8, :lo12:__aarch64_have_lse_atomics]', '.Ltmp649:', '\tldaxr\tw0, [x2]',
            '\tcmp\tw0, w16', '\tb.ne\t.Ltmp650', '\tstlxr\tw17, w1, [x2]', '\tcbnz\tw17, .Ltmp649',
            '.Ltmp650:', '\tret', '\t//NO_APP', '.Lfunc_end66:'])
        bodies = abi.asm_functions(text, 'aarch64_')
        self.assertEqual(abi.lowering_tokens(bodies['aarch64_cas4_acq_rel']),
                         ['cbz>L0', 'inst:88e0fc41', 'ret', 'L0:', 'L1:', 'ldaxr:w', 'b.ne>L2', 'stlxr:w',
                          'cbnz>L1', 'L2:', 'ret'])

    def test_calls_and_jumps_out(self):
        tokens = abi.lowering_tokens(['\tbl\t___aarch64_ldadd4_acq_rel', '\tdmb\tishld',
                                      '\tb\t___aarch64_swp4_relax'])
        self.assertEqual(tokens, ['bl>aarch64_ldadd4_acq_rel', 'dmb:ishld', 'jmp>aarch64_swp4_relax'])


class Check(unittest.TestCase):
    def test_every_file_records_every_function_at_every_cpu(self):
        for version in VERSIONS:
            for triple in TRIPLES:
                lines = expected(version, triple).splitlines()
                rows = [l.split() for l in lines if l.startswith('lower ') and l.split()[2] != 'helper']
                cpus = ('baseline',) + abi.CPUS[triple]
                self.assertEqual(tuple(dict.fromkeys(r[1] for r in rows)), cpus, (version, triple))
                self.assertEqual(len(rows), FUNCTIONS * len(cpus), (version, triple))

    def test_recorded_files_pass(self):
        for triple in TRIPLES:
            paths = [abi.expected_path(v, triple, 'ReleaseSafe') for v in VERSIONS]
            code, output = run(CHECK, triple, paths)
            self.assertEqual(code, 0, output)
            self.assertEqual(output.count(f'({FUNCTIONS} each)'), len(VERSIONS), output)
            # The `seq_cst` 16-byte load at each CPU with `lse2` (aarch64-macos: three), in every
            # version.
            lse2 = sum(lse2_cpus(v, triple) for v in VERSIONS)
            self.assertEqual(output.count(DIVERGENCE), lse2, output)
            self.assertEqual(lse2 > 0, triple == MACOS)

    def test_weakened_rows_fail(self):
        with tempfile.TemporaryDirectory() as tmp:
            for triple in TRIPLES:
                cases = {name: case for name, case in WEAKENED.items() if case[0] == triple}
                paths = []
                for i, (name, (_, key, tokens, _)) in enumerate(cases.items()):
                    path = Path(tmp) / f'{triple}-{i}.txt'
                    path.write_text(edited(triple, key, tokens), encoding='utf-8')
                    paths.append(path)
                code, output = run(CHECK, triple, paths)
                self.assertEqual(code, 1, output)
                for path, (name, (_, _, _, problem)) in zip(paths, cases.items()):
                    reported = [l for l in output.splitlines() if l.startswith(f'lowering: {path}:')]
                    self.assertTrue(any(problem in l for l in reported), (name, reported))

    def test_helpers_are_checked_as_their_names_say(self):
        text = expected('0.17.1', LINUX)
        helper = next(l for l in text.splitlines() if l.startswith('lower generic+outline_atomics helper '
                                                                    'aarch64_cas4_acq_rel '))
        weak = helper.replace('inst:88e0fc41', 'inst:88a07c41')  # the acquire and release bits off
        self.assertNotEqual(weak, helper)
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / 'weak.txt', Path(tmp) / 'gone.txt']
            paths[0].write_text(text.replace(helper + '\n', weak + '\n'), encoding='utf-8')
            paths[1].write_text(text.replace(helper + '\n', ''), encoding='utf-8')
            code, output = run(CHECK, LINUX, paths)
        self.assertEqual(code, 1, output)
        self.assertIn(f'lowering: {paths[0]}: generic+outline_atomics helper aarch64_cas4_acq_rel: an acquire',
                      output)
        self.assertIn('whose body is not recorded', output.split(f'lowering: {paths[1]}:', 1)[1])

    def test_designated_mutants_are_killed(self):
        source = CHECK.read_text(encoding='utf-8')
        with tempfile.TemporaryDirectory() as tmp:
            for name, (anchor, replacement, case) in MUTANTS.items():
                self.assertEqual(source.count(anchor), 1, name)
                mutant = Path(tmp) / f'{name}.lean'
                mutant.write_text(source.replace(anchor, replacement), encoding='utf-8')
                triple, key, tokens, _ = WEAKENED[case]
                path = Path(tmp) / f'{name}.txt'
                path.write_text(edited(triple, key, tokens), encoding='utf-8')
                # The unmutated check rejects the row and the mutant passes it, so the negative
                # test (test_weakened_rows_fail) kills the mutant.
                code, output = run(CHECK, triple, [path])
                self.assertEqual(code, 1, (name, output))
                code, output = run(mutant, triple, [path])
                self.assertEqual(code, 0, (name, output))
                kill_log.killed(SELF, name, SELF)


if __name__ == '__main__':
    unittest.main()
