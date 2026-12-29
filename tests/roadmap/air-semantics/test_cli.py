"""AIR semantics certificates (V01 slice): translator-side checks, no Zig extraction.

Runs the built translator on the golden AIR (`golden`) of every example whose Proofs/<Ex>/Gen.lean
is that AIR's translation, and checks that
(a) `--air-certificate` leaves the generated Lean byte-identical (and equal to the committed
    Proofs/<Ex>/Gen.lean body);
(b) the certificate equals the committed Proofs/<Ex>/AirCert.lean;
(c) the certified set is the expected one, and every other function of the example is listed
    with a reason (fail closed); an example without a certificate is in EXCLUDED with its reason;
    the census (census.py, `--semantics-census-json`) gives the same reasons;
(d) the flag's argument checks reject incomplete or clashing outputs, and a fired Canon rewrite
    leaves a `trusted-Canon` line only where its native binding to a theorem holds;
(e) the semantics, the generator and the certificates contain no sorry/admit/native_decide.
Recursive emitted cliques prepare exact Gen through Lean to read compiler induction facts;
acyclic-only certificates need no preparation. Confined preparation controls use no compiler.
`lake build Proofs` kernel-checks the committed certificates; test_lean.py runs the round
trip and mutation checks. `--write` regenerates the committed certificates instead
(`scripts/regen.sh`, step `aircert`).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402
from example_args import example_args  # noqa: E402

# The examples with a committed certificate: those whose committed Gen.lean is the translation of
# `golden(ex)`. The others are in EXCLUDED.
EXAMPLES = ['asm', 'atomics', 'basic', 'errors', 'floatconv', 'floats', 'iogroup', 'options', 'pointers',
            'recursion', 'slices', 'threads', 'variants', 'vectors']
# The examples without a committed certificate. census.py counts the functions of every example.
OVERLAY = 'its Gen.lean translates golden directories laid over each other (scripts/check.sh), not one'
VERSION_GOLDEN = 'its goldens are one directory per Zig version, and no certificate is committed for one yet'
EXCLUDED = {
    'floatops': OVERLAY,
    'layout': VERSION_GOLDEN,
    'lists': VERSION_GOLDEN,
    'sync': OVERLAY,
    'threadsync': OVERLAY,
}
# The certified functions (none for an example not listed); every other function must be listed
# as excluded.
CERTIFIED = {
    'atomics': ['atomic.Value(u32).init', 'atomics.mpRelAcq', 'atomics.mpRelaxed', 'atomics.mpWriter',
                'atomics.mpWriterRelaxed', 'atomics.push', 'atomics.sb', 'atomics.sbRelaxed', 'atomics.stackPush',
                'atomics.twoPlusTwoW', 'atomics.ww'],
    'basic': ['basic.absDiff', 'basic.clampAdd', 'basic.classify', 'basic.scale', 'basic.sum', 'basic.tardiness',
              'basic.totalWeightedTardiness', 'basic.weightedTardiness'],
    'errors': ['errors.digitOrZero', 'errors.parseDigit', 'errors.sumDigits'],
    'floatconv': ['floatconv.bits32', 'floatconv.f16ToF128', 'floatconv.f64ToF16', 'floatconv.f80ToF64',
                  'floatconv.fromI64', 'floatconv.fromU128', 'floatconv.ofBits64', 'floatconv.toByte',
                  'floatconv.toI32', 'floatconv.toU64'],
    'floats': ['floats.celsius', 'floats.clamp', 'floats.dot', 'floats.fitness', 'floats.hypot2', 'floats.isNan',
               'floats.lerp'],
    'iogroup': ['Io.Mutex.lock', 'Io.Mutex.lockUncancelable', 'Io.Mutex.tryLock', 'Io.Mutex.unlock', 'debug.assert'],
    'options': ['options.find', 'options.findOr', 'options.firstIndexPlusOne'],
    'pointers': ['pointers.addDown', 'pointers.addTo', 'pointers.bumpOpt', 'pointers.copyJob', 'pointers.delay', 'pointers.dueOf',
                 'pointers.maxPtr', 'pointers.same', 'pointers.setOpt', 'pointers.setOptJob', 'pointers.sumTo', 'pointers.swap'],
    'recursion': ['recursion.fact', 'recursion.gcd', 'recursion.isEven', 'recursion.isOdd'],
    'slices': ['slices.at', 'slices.bump', 'slices.bumpAt', 'slices.clear', 'slices.colorName', 'slices.copy',
               'slices.copyWithin', 'slices.factorial', 'slices.failName', 'slices.fill', 'slices.indexOfScalar',
               'slices.lenOr', 'slices.localArr', 'slices.prevItem', 'slices.second', 'slices.sentinelArr',
               'slices.subZ', 'slices.sumMid', 'slices.sumSlice', 'slices.sumZ', 'slices.total'],
    'threads': ['atomic.Value(threads.Phase).init', 'atomic.Value(u32).init', 'threads.bump', 'threads.claim',
                'threads.claimOnce', 'threads.disjoint', 'threads.race', 'threads.swapFlag', 'threads.writeFlag', 'threads.xchgRace'],
    'variants': ['variants.advance', 'variants.area', 'variants.codeOf', 'variants.isRound', 'variants.isUrgent',
                 'variants.lightOf', 'variants.next', 'variants.prioValue', 'variants.radius', 'variants.severity'],
    'vectors': ['vectors.addTo', 'vectors.andLanes', 'vectors.checkedAdd', 'vectors.interleave', 'vectors.maxLane', 'vectors.minLane',
                'vectors.orLanes', 'vectors.pick', 'vectors.reverse', 'vectors.sMod', 'vectors.sRem', 'vectors.satAdd',
                'vectors.splatAdd', 'vectors.twiceInMem', 'vectors.uDotWrap', 'vectors.uMinLane', 'vectors.vAbs', 'vectors.vBits',
                'vectors.vLess', 'vectors.vMinMax', 'vectors.vNarrow', 'vectors.vShift', 'vectors.xorLanes'],
}


def golden(ex):
    """The golden AIR that Proofs/<Ex>/Gen.lean translates: tests/golden/slices/air mixes versions."""
    return 'tests/golden/' + {'slices': '0.17.1/slices'}.get(ex, ex) + '/air'


def run(binary, ex, out, *flags, env=None):
    # Shared goldens carry the compiler's profile.
    admissions = example_args(ROOT, ex)
    command = [str(binary), str(ROOT / golden(ex)), '-o', str(out),
               '--namespace', ex.capitalize(), '--prefix', ex + '.',
               *admissions, *flags]
    return subprocess.run(command, capture_output=True, text=True, timeout=300, env=env)


def certificate_sets(text):
    certified = re.search(r'^/-! Certified: (.*)$', text, re.M).group(1)
    certified = re.findall(r'`([^`]+)`', certified)
    excluded = re.findall(r'^\* `([^`]+)`: ', text, re.M)
    return certified, excluded


# The Canon rewrites in pipeline order (Air2Lean/Air/Canon.lean `canonicalizeTraced`).
CANON_PASSES = ['laneElemPtrs', 'versionTags', 'boolOps', 'argRanks', 'errTraces',
                'dropDeadAllocPlaceholders', 'dropDeadRuntimeLanePtrs', 'forwardReadOnlyCopies',
                'itemReads', 'dropTrueChecks', 'sinkPastChecks', 'renumber']

# The rewrites that a native binding to a theorem in `=` or `⊑` can take off a `trusted-Canon`
# line (`CanonCertificate.bound`).
BOUND_REWRITES = {'renumber', 'dropTrueChecks', 'versionTags', 'boolOps', 'argRanks', 'errTraces',
                  'forwardReadOnlyCopies', 'laneElemPtrs'}


def report_line(text, line):
    """Each function's fired Canon rewrites on the report's `line` lines (`trusted-Canon`, or
    `ub-refined-Canon`: bound only up to `≼`, a line only for a function with such a rewrite)."""
    fired = {}
    for name, passes in re.findall(rf'^\* `([^`]+)` {line}: (.*)$', text, re.M):
        assert name not in fired, name
        fired[name] = [] if passes == 'none' else passes.split(', ')
        indices = [CANON_PASSES.index(p) for p in fired[name]]
        assert indices == sorted(set(indices)), (name, passes)
    return fired


def trusted_canon(text):
    return report_line(text, 'trusted-Canon')


def claim_trusted(text, needs_le):
    """The Canon rewrites that a claim about each function trusts. A claim that needs `⊑` (no
    illegal behaviour, carried to the native function) trusts the `ub-refined-Canon` ones too;
    one that only needs the outcome of a run free of illegal behaviour does not."""
    trusted, ub = trusted_canon(text), report_line(text, 'ub-refined-Canon')
    assert set(ub) <= set(trusted), ub
    for name, passes in ub.items():
        assert passes and not set(passes) & set(trusted[name]), (name, passes)
    return {name: sorted(passes + (ub.get(name, []) if needs_le else []), key=CANON_PASSES.index)
            for name, passes in trusted.items()}


# Concurrent functions that call certified functions: every behaviour of the AIR run is the generated
# definition's, and no theorem has the other direction (docs/air-semantics.md, §Concurrent functions).
SOUND_ONLY = {'atomics.mpRelAcq', 'atomics.mpRelaxed', 'atomics.sbRelaxed', 'atomics.stackPush', 'atomics.twoPlusTwoW',
              'threads.claimOnce', 'threads.xchgRace'}
# Certified functions without a theorem about the exported function, and the reason in the certificate.
RAW_OUTSIDE = {}


def stem(ex, name):
    """The certificate's name of the function NAME: `mangleName` of `Air2Lean/Emit.lean`."""
    return re.sub(r'\W', '_', name.removeprefix(ex + '.').replace(')', ''))


def check_example(binary, ex, work):
    plain = work / f'{ex}.lean'
    cert = work / f'{ex}.cert.lean'
    with_cert = work / f'{ex}.with-cert.lean'
    result = run(binary, ex, plain)
    assert result.returncode == 0, result.stderr
    module = f'Proofs.{ex.capitalize()}.Gen'
    result = run(binary, ex, with_cert, '--air-certificate', str(cert), '--air-certificate-import', module)
    assert result.returncode == 0, result.stderr
    assert plain.read_bytes() == with_cert.read_bytes(), f'{ex}: --air-certificate changed generated Lean'
    committed_gen = ROOT / 'Proofs' / ex.capitalize() / 'Gen.lean'
    assert with_cert.read_bytes().split(b'\n', 1)[1] == committed_gen.read_bytes(), f'{ex}: Gen.lean body changed'
    committed = ROOT / 'Proofs' / ex.capitalize() / 'AirCert.lean'
    assert cert.read_bytes() == committed.read_bytes(), \
        f'{ex}: stale {committed.relative_to(ROOT)}; regenerate with --air-certificate'
    text = cert.read_text()
    certified, excluded = certificate_sets(text)
    assert certified == CERTIFIED.get(ex, []), (ex, certified)
    names = sorted(json.loads(path.read_text())['name'] for path in (ROOT / golden(ex)).glob('*.json'))
    assert sorted(certified + excluded) == names, (ex, certified, excluded, names)
    # Every function, certified or not, names the Canon rewrites it trusts. `renumber` is never
    # among them: the native binding (`CanonCertificate.renumberBound`) matches each function's
    # renumbering to `renFunc` of its input, so `execFunc_rename` covers it, in `Zig.MemM` and in
    # `Zig.ConcM`.
    trusted = claim_trusted(text, needs_le=True)
    assert sorted(trusted) == names, ex
    assert not [name for name, passes in trusted.items() if 'renumber' in passes], ex
    # No canonicalizer step is without a theorem (census.py checks every other committed export).
    assert not any(trusted_canon(text).values()), (ex, trusted_canon(text))
    # The Canon trace (scripts/gen-integrity.py's rewrite coverage) leaves the Lean output alone
    # and names every rewrite that fired: the trusted ones (on either line) and the natively
    # bound ones (`CanonCertificate.bound`), which only a rewrite with a theorem in
    # `BOUND_REWRITES` can be.
    traced, trace = work / f'{ex}.traced.lean', work / f'{ex}.canon-trace.json'
    result = run(binary, ex, traced, '--canon-trace-json', str(trace))
    assert result.returncode == 0, result.stderr
    assert plain.read_bytes() == traced.read_bytes(), f'{ex}: --canon-trace-json changed generated Lean'
    record = json.loads(trace.read_text())
    assert record['rewrites'] == CANON_PASSES, record['rewrites']
    fired = {f['name']: f['fired'] for f in record['functions']}
    assert sorted(fired) == names, ex
    for name, passes in fired.items():
        assert [p for p in passes if p in trusted[name]] == trusted[name], (ex, name)
        assert set(passes) - set(trusted[name]) <= BOUND_REWRITES, (ex, name, passes)
    # The census (census.py) gives the same functions, with the certificate's reasons and lines.
    counted, report = work / f'{ex}.counted.lean', work / f'{ex}.census.json'
    result = run(binary, ex, counted, '--semantics-census-json', str(report))
    assert result.returncode == 0, result.stderr
    assert plain.read_bytes() == counted.read_bytes(), f'{ex}: --semantics-census-json changed generated Lean'
    record = {f['name']: f for f in json.loads(report.read_text())['functions']}
    assert sorted(record) == names, ex
    reasons = dict(re.findall(r'^\* `([^`]+)`: (.*)$', text, re.M))
    assert {name: f['certificate'] for name, f in record.items()} == {name: reasons.get(name) for name in names}, ex
    assert {name: f['trusted_canon'] for name, f in record.items()} == trusted_canon(text), ex
    canon = work / f'{ex}.canon.json'
    result = run(binary, ex, canon, '--canon-certificate')
    assert result.returncode == 0, result.stderr
    assert not canon.exists(), f'{ex}: certificate mode wrote an output file'
    binding = json.loads(result.stdout)
    assert binding['kind'] == 'canon-debug-native-binding' and binding['functions'] == len(names), ex
    assert 'theorem ' not in result.stdout, 'native evidence must not emit per-case proofs'
    combined = run(binary, ex, canon, '--canon-certificate-with-source')
    assert combined.returncode == 0, combined.stderr
    assert not canon.exists(), f'{ex}: combined mode wrote an output file'
    assert combined.stdout == result.stdout + plain.read_text(), ex
    for name in certified:
        decl = stem(ex, name)
        # Equality with `run`. A function without memory with a slice parameter is certified at the
        # call boundary through its view (`_view`, and `_step` up to read entries; when it calls
        # certified functions, `_call` from their answers and `_run` for the program). Only the
        # concurrent functions with certified calls have one direction (`_sound`).
        if re.search(rf'^theorem {decl}_view ', text, re.M):
            assert re.search(rf'^theorem {decl}_step ', text, re.M) or (
                re.search(rf'^theorem {decl}_call ', text, re.M) and
                re.search(rf'^theorem {decl}_run ', text, re.M)), (ex, name)
            continue
        assert re.search(rf'^theorem {decl}_step ', text, re.M), (ex, name)
        both = re.search(rf'^theorem {decl}_(run|eq) ', text, re.M)
        assert bool(both) != (name in SOUND_ONLY), (ex, name)
        assert both or re.search(rf'^theorem {decl}_sound ', text, re.M), (ex, name)
    # The theorem about the function as exported (`_raw`), where every rewrite of it and of its callees is bound.
    raw = dict(re.findall(r'^\* `([^`]+)` raw: (.*)$', text, re.M))
    assert sorted(raw) == sorted(certified), (ex, raw)
    outside = {name: why for name, why in raw.items() if why.startswith('no theorem')}
    assert outside == {name: f'no theorem ({why})' for name, why in RAW_OUTSIDE.items() if name in certified}, (ex, outside)
    for name in certified:
        assert bool(re.search(rf'^theorem {stem(ex, name)}_raw ', text, re.M)) == (name not in outside), (ex, name)
    if any(not re.search(rf'^theorem {stem(ex, n)}_view ', text, re.M) for n in certified):
        assert re.search(r'^theorem run_le_gen ', text, re.M)
    if certified:
        # The step policies are one kernel evaluation (the call graph computed once); each
        # function's `policy_`/`entry_` lemma is a projection of it.
        assert len(re.findall(r'^theorem policies : program\.tickPolicies =', text, re.M)) == 1, ex
        assert not re.search(r'^theorem (policy|entry)_\w+ .*\n.*decide \+kernel', text, re.M), ex


def check_flags(binary, work):
    def native_result(result):
        assert result.returncode == 0, result
        report = json.loads(result.stdout)
        assert report['kind'] == 'canon-debug-native-binding' and report['version'] == 1, report

    out = work / 'flags.lean'
    lone = run(binary, 'basic', out, '--air-certificate', str(work / 'c.lean'))
    assert lone.returncode == 1 and 'go together' in lone.stderr, lone
    lone = run(binary, 'basic', out, '--air-certificate-import', 'Proofs.Basic.Gen')
    assert lone.returncode == 1 and 'go together' in lone.stderr, lone
    clash = run(binary, 'basic', out, '--air-certificate', str(out), '--air-certificate-import', 'M')
    assert clash.returncode == 1 and 'another output' in clash.stderr, clash
    split_out = work / 'Collision/Gen.lean'
    for destination in (work / 'Collision/Gen/Types.lean', work / 'Collision/Gen/types.lean',
                        work / 'Collision/Gen.modules.json'):
        clash = run(binary, 'basic', split_out, '--split-modules', 'Collision.Gen',
                    '--air-certificate', str(destination), '--air-certificate-import', 'Collision.Gen')
        assert clash.returncode == 1 and 'must not name' in clash.stderr, clash
        assert not destination.exists() and not split_out.exists(), 'collision wrote a public output'
    for option in ('--timing-json', '--source-map-json'):
        clash = run(binary, 'basic', split_out, '--split-modules', 'Collision.Gen',
                    '--air-certificate', str(work / 'SeparateCert.lean'),
                    '--air-certificate-import', 'Collision.Gen', option, str(work / 'Collision/Gen/Types.lean'))
        assert clash.returncode == 1 and 'must not name' in clash.stderr, clash
        assert not split_out.exists(), 'sidecar collision wrote a public output'
    linked = work / 'Linked/Gen/Types.lean'
    linked.parent.mkdir(parents=True)
    linked.write_bytes(b'preserve linked output\n')
    linked_cert = work / 'LinkedCert.lean'
    linked_cert.hardlink_to(linked)
    clash = run(binary, 'basic', work / 'Linked/Gen.lean', '--split-modules', 'Linked.Gen',
                '--air-certificate', str(linked_cert), '--air-certificate-import', 'Linked.Gen')
    assert clash.returncode == 1 and 'hard-linked output' in clash.stderr, clash
    assert linked.read_bytes() == linked_cert.read_bytes() == b'preserve linked output\n'
    # A requested certificate that cannot be built (here: recursion's compiler metadata, without
    # python3 on PATH) fails the whole translation closed with one diagnostic; nothing is written.
    no_meta_out, no_meta_cert = work / 'NoMeta.lean', work / 'NoMetaCert.lean'
    failed = run(binary, 'recursion', no_meta_out, '--air-certificate', str(no_meta_cert),
                 '--air-certificate-import', 'Proofs.Recursion.Gen', env={'PATH': ''})
    assert failed.returncode == 1 and \
        '--air-certificate: cannot build the AIR certificate, nothing written: compiler metadata' \
        in failed.stderr, failed
    assert not no_meta_out.exists() and not no_meta_cert.exists(), 'a failed certificate wrote output'
    twice = run(binary, 'basic', out, '--air-certificate', 'a.lean', '--air-certificate', 'b.lean',
                '--air-certificate-import', 'M')
    assert twice.returncode == 1 and 'duplicate --air-certificate' in twice.stderr, twice
    twice = run(binary, 'basic', out, '--canon-certificate', '--canon-certificate')
    assert twice.returncode == 1 and 'duplicate --canon-certificate' in twice.stderr, twice
    for flags in (('--canon-certificate', '--canon-certificate-with-source'),
                  ('--canon-certificate-with-source', '--canon-certificate')):
        duplicate = run(binary, 'basic', out, *flags)
        assert duplicate.returncode == 1 and 'duplicate --canon-certificate' in duplicate.stderr, duplicate
    clash = run(binary, 'basic', out, '--canon-trace-json', str(out))
    assert clash.returncode == 1 and '--canon-trace-json must not name another output' in clash.stderr, clash
    counted = '--semantics-census-json'
    clash = run(binary, 'basic', out, counted, str(out))
    assert clash.returncode == 1 and f'{counted} must not name another output' in clash.stderr, clash
    twice = run(binary, 'basic', out, counted, 'a.json', counted, 'b.json')
    assert twice.returncode == 1 and f'duplicate {counted}' in twice.stderr, twice
    for flags in (['--canon-certificate'], ['--model-registry-template'], ['--split-modules', 'Flags']):
        clash = run(binary, 'basic', work / 'Flags.lean', counted, str(work / 's.json'), *flags)
        assert clash.returncode == 1 and f'{counted} cannot be combined' in clash.stderr, clash
    clash = run(binary, 'basic', out, '--model-registry-template',
                '--air-certificate', str(work / 'r.lean'), '--air-certificate-import', 'M')
    assert clash.returncode == 1 and 'cannot be combined with --model-registry-template' in clash.stderr, clash
    clash = run(binary, 'basic', out, '--canon-trace-json', str(work / 't.json'), '--canon-certificate')
    assert clash.returncode == 1 and 'cannot be combined' in clash.stderr, clash
    extra = run(binary, 'basic', out, '--canon-certificate', 'unexpected.lean')
    assert extra.returncode == 1 and 'unexpected argument' in extra.stderr, extra
    cert = str(work / 'clash.lean')
    out.write_text('preserve existing output\n')
    Path(cert).write_bytes(b'preserve existing sidecar\x00\n')
    for option in ('--timing-json', '--source-map-json'):
        result = run(binary, 'basic', out, '--canon-certificate', option, cert)
        native_result(result)
        assert out.read_text() == 'preserve existing output\n'
        assert Path(cert).read_bytes() == b'preserve existing sidecar\x00\n'
    result = run(binary, 'basic', out, '--canon-certificate', '--air-certificate', cert,
                 '--air-certificate-import', 'M')
    native_result(result)
    assert out.read_text() == 'preserve existing output\n'
    assert Path(cert).read_bytes() == b'preserve existing sidecar\x00\n'
    split = run(binary, 'basic', work / 'Gen.lean', '--canon-certificate', '--split-modules', 'Gen')
    native_result(split)
    assert not (work / 'Gen.lean').exists() and not (work / 'Gen').exists()
    template = run(binary, 'basic', out, '--canon-certificate', '--model-registry-template')
    native_result(template)
    assert out.read_text() == 'preserve existing output\n'
    for mode in ('--diagnostics-json', '--print-op-table'):
        conflict = run(binary, 'basic', out, '--canon-certificate', mode)
        assert conflict.returncode == 1 and 'unknown option' in conflict.stderr, conflict
        assert not conflict.stdout, conflict
    conflict = subprocess.run([str(binary), '--diagnostics-json', str(ROOT / 'tests/golden/basic/air'),
                               '--canon-certificate'], capture_output=True, text=True, timeout=300)
    assert conflict.returncode == 1 and 'emission flags are incompatible' in conflict.stdout, conflict
    assert 'import Air2Lean.CanonCertificate' not in conflict.stdout, conflict


def check_bound_rewrites(binary, work):
    """A fired rewrite leaves a `trusted-Canon` line exactly where its actual input and output are
    bound to a theorem (`CanonCertificate.bound`), on Zig 0.15.2 goldens that no committed
    certificate covers: `0 <= x` checks (`TrueCheck.execFunc_zeroLe`) and a duplicate check with
    only still instructions between (`DupCheck.execFunc_dupTyped`: `s[a..b]`'s second `a <= b`) or
    with an integer constant past a store (`layout.writeTable`'s second `i < 3`) go, and so does
    `x <= x + y` after its unsigned `add` (`slices.copyWithin`, the same theorem, `DupCheck.addLe`).
    Such a constant duplicate past a store or a load goes in the other versions too. A copy that whole
    `load`s read (`forwardReadOnlyCopies`, `Copies.execFunc_forward_le`) goes as well, also beside a
    store of an aggregate constant (`toOwnedSlice`; `Sem.clearOf`). On Zig 0.17.1, `versionTags` (a
    renaming of tags that the decoder applies too, bound by `renumberBound`) goes;
    `None` as the fired list asks only that `versionTags` fired."""
    fro, dtc = 'forwardReadOnlyCopies', 'dropTrueChecks'
    expected = {
        ('0.15.2', 'lists'): {'array_list.Aligned(u32,null).allocatedSlice': ([], [dtc]),
                              'array_list.Aligned(u32,null).ensureTotalCapacityPrecise':
                                  ([], [fro, dtc]),
                              'array_list.Aligned(u32,null).toOwnedSlice': ([], [fro])},
        ('0.15.2', 'layout'): {'layout.writeTable': ([], [dtc])},
        ('0.15.2', 'slices'): {'slices.subZ': ([], [fro, dtc]), 'slices.sumMid': ([], [fro, dtc]),
                               'slices.sentinelArr': ([], [dtc]),
                               'slices.copyWithin': ([], [fro, dtc])},
        # `boolOps` (a `bool` `bit_and`/`bit_or`, `BoolOps.execFunc_boolOps`) goes too.
        # A duplicate with an integer constant past a store (`writeTable`) or a load (`sentinelArr`).
        ('0.14.1', 'layout'): {'layout.writeTable': ([], [dtc])},
        ('0.16.0', 'layout'): {'layout.writeTable': ([], [dtc])},
        ('0.16.0', 'slices'): {'slices.sentinelArr': ([], ['itemReads', dtc])},
        ('0.17.1', 'layout'): {'layout.writeTable': ([], ['versionTags', dtc])},
        ('0.17.1', 'slices'): {'slices.copy': ([], ['boolOps']),
                               'slices.sentinelArr': ([], ['versionTags', 'itemReads', dtc]),
                               **{name: ([], None) for name in (
                                   'slices.colorName', 'slices.sumSlice', 'slices.failName')}},
    }
    for (version, ex), functions in expected.items():
        stem = f'{ex}-{version}'
        out, cert, trace = work / f'{stem}.lean', work / f'{stem}.cert.lean', work / f'{stem}.json'
        result = subprocess.run([str(binary), str(ROOT / 'tests/golden' / version / ex / 'air'), '-o', str(out),
                                 '--namespace', 'X', '--air-certificate', str(cert),
                                 '--air-certificate-import', 'X', '--canon-trace-json', str(trace)],
                                capture_output=True, text=True, timeout=300)
        assert result.returncode == 0, result.stderr
        text = cert.read_text()
        trusted = trusted_canon(text)
        fired = {f['name']: [p for p in f['fired'] if p != 'renumber']
                 for f in json.loads(trace.read_text())['functions']}
        for name, (want_trusted, want_fired) in functions.items():
            got = (trusted[name], fired[name])
            if want_fired is None:
                assert got[0] == want_trusted and 'versionTags' in got[1], (version, ex, name, got)
            else:
                assert got == (want_trusted, want_fired), (version, ex, name, got)
        # A rewrite bound only up to `≼` (`itemReads`) is off `trusted-Canon` but on
        # `ub-refined-Canon`: a claim of no illegal behaviour still trusts it, a claim about a run
        # that is neither stuck nor illegal does not.
        want_ub = {f'{ex}.{name}': ['itemReads'] for name in UB_ITEM_READS[version, ex]}
        got_ub = report_line(text, 'ub-refined-Canon')
        assert got_ub == want_ub, (version, ex, got_ub, want_ub)
        assert not any('itemReads' in ps for ps in trusted.values()), (version, ex, trusted)
        assert {n for n, ps in fired.items() if 'itemReads' in ps} == set(want_ub), (version, ex, fired)
        strong, defined = claim_trusted(text, needs_le=True), claim_trusted(text, needs_le=False)
        for name, ub in want_ub.items():
            assert set(ub) <= set(strong[name]), (version, ex, name)
            assert not set(ub) & set(defined[name]), (version, ex, name)


# Adjacent item pointer and load pairs meeting Drop.pairOk and Drop.foldOk.
SLICE_ITEMS = ('at', 'bumpAt', 'indexOfScalar', 'localArr', 'prevItem', 'reverse', 'second', 'sentinelArr', 'sumZ')
UB_ITEM_READS = {
    ('0.14.1', 'layout'): ('bumpTagged', 'laneSet'),
    ('0.15.2', 'layout'): ('bumpTagged', 'laneSet'),
    ('0.15.2', 'lists'): ('allocatorWord',),
    ('0.15.2', 'slices'): ('bumpAt', 'indexOfScalar'),
    ('0.16.0', 'layout'): ('bumpTagged', 'laneSet', 'wordByte'),
    ('0.16.0', 'slices'): SLICE_ITEMS,
    ('0.17.1', 'layout'): ('bumpTagged', 'wordByte'),
    ('0.17.1', 'slices'): SLICE_ITEMS,
}

# The rewrite leaves the whole-array loads of localArr and wordByte on 0.14.1 and 0.15.2 alone, and
# lowByte of layout on 0.16.0 and 0.17.1: its item pointer has alignment 4, the item read
# min(4, 1) (itemPtrAligned).


def check_error_traces(binary, work):
    """`errTraces` fires on six functions of every version's error tracing fixture and is off both
    lines of each: its meaning is part of decoding (`Raw.decodeRaw`), so the function before decodes
    as the function after, and the copy forwarding of the trace's local is bound by its own theorem."""
    for version in ('0.14.1', '0.15.2', '0.16.0', '0.17.1'):
        out, cert, trace = (work / f'traces-{version}.{ext}' for ext in ('lean', 'cert.lean', 'json'))
        result = subprocess.run([str(binary), str(ROOT / 'tests/roadmap/error-tracing/air' / version), '-o', str(out),
                                 '--namespace', 'X', '--air-certificate', str(cert),
                                 '--air-certificate-import', 'X', '--canon-trace-json', str(trace)],
                                capture_output=True, text=True, timeout=300)
        assert result.returncode == 0, result.stderr
        text = cert.read_text()
        fired = {f['name']: f['fired'] for f in json.loads(trace.read_text())['functions']}
        traced = [name for name, passes in fired.items() if 'errTraces' in passes]
        assert len(traced) == 6, (version, fired)
        trusted, strong = trusted_canon(text), claim_trusted(text, needs_le=True)
        assert not [name for name in traced if trusted[name] or 'errTraces' in strong[name]], (version, strong)


def check_carried(binary, work):
    """The functions that carry a value as bytes, and their callers, have `_raw_defined` and no `_raw`, and the report
    names the weaker relation. One whose carried value is in a register local has neither, with the reason."""
    out, cert = work / 'carried.lean', work / 'carried.cert.lean'

    def report(air):
        result = subprocess.run([str(binary), str(ROOT / 'tests/roadmap' / air), '-o', str(out), '--namespace', 'X',
                                 '--air-certificate', str(cert), '--air-certificate-import', 'X'],
                                capture_output=True, text=True, timeout=300)
        assert result.returncode == 0, result.stderr
        text = cert.read_text()
        return text, dict(re.findall(r'^\* `(.*)` raw: (.*)$', text, re.M))

    text, raw = report('undef-operands/air-observe/0.15.2')
    alike = '`EndsAlike` (`_raw_defined`), only for runs whose loaded values have no undefined part'
    carried = {name for name, line in raw.items() if line == alike}
    assert carried == {f'observe.{name}' for name in (
        'arrayItem', 'itemOfItem', 'realArrayItem', 'realItemOfItem', 'undefArrayItem', 'undefItemOfItem')}, raw
    for name in raw:
        made = {suffix for suffix in ('raw', 'raw_defined') if f'\ntheorem {name.replace(".", "_")}_{suffix} ' in text}
        assert made == {'raw_defined' if name in carried else 'raw'}, (name, made)


def check_census(binary, work):
    """census.py on the translator's records: a function that leaves the interpreter's coverage is a
    rise that names it, its certificate goes with it, and a function that the checker rejects counts
    by its diagnostic's code while the others of its program keep their records."""
    source = sorted((ROOT / golden('floats')).glob('*.json'))

    def counted(change):
        def stage(air):
            for path in source:
                document = json.loads(path.read_text())
                if document['name'] == 'floats.hypot2':
                    document = json.loads(change(json.dumps(document)))
                (air / path.name).write_text(json.dumps(document))
            return []
        translation = census.Translation(tuple(str(p.relative_to(ROOT)) for p in source), (), stage)
        return census.tables_of([(translation, census.Census(binary).functions(translation))])

    base = census.counts(counted(lambda text: text))
    assert 'rejected' not in base or not base['rejected'], base['rejected']
    # Of a float: no later stage gives it a meaning.
    outside = counted(lambda text: text.replace('"sqrt"', '"is_named_enum_value"'))
    rises, falls = census.compare(outside, base)
    assert not falls and [(t, g) for t, _, g, _, _ in rises] == \
        [('semantics', 'examples/floats'), ('certificates', 'examples/floats')], (rises, falls)
    (_, name, reason), = outside['semantics'][rises[0][1]]['examples/floats']
    assert name == 'floats.hypot2.json' and '`is_named_enum_value` of a value that is no enum' in reason, (name, reason)
    rejected = counted(lambda text: text.replace('"sqrt"', '"no_such_tag"'))
    assert [(code, [name for _, name, _ in groups['examples/floats']]) for code, groups in rejected['rejected'].items()] \
        == [('AIR_DECODE', ['floats.hypot2.json'])], rejected['rejected']
    assert census.compare(rejected, base)[0][0][0] == 'rejected'


def check_no_escape_hatches():
    paths = [*sorted((ROOT / 'Air2Lean').glob('Sem*.lean')), *sorted((ROOT / 'Air2Lean').glob('Canon*.lean')),
             *sorted((ROOT / 'Air2Lean').glob('Renumber*.lean')), ROOT / 'Air2Lean/Certificate.lean',
             *(ROOT / 'Proofs' / ex.capitalize() / 'AirCert.lean' for ex in EXAMPLES)]
    for path in paths:
        code = re.sub(r'/-.*?-/|--[^\n]*', '', path.read_text(), flags=re.S)
        for word in ('sorry', 'admit', 'native_decide'):
            assert not re.search(rf'\b{word}\b', code), (path, word)


def check_coverage():
    """Every example with a committed certificate is checked here, and every certificate that
    certifies a function is in the round trip (RoundTrip.lean)."""
    committed = sorted(p.parent.name.lower() for p in (ROOT / 'Proofs').glob('*/AirCert.lean'))
    assert committed == EXAMPLES, (committed, EXAMPLES)
    examples = sorted(p.parent.name for p in (ROOT / 'examples').glob('*/*.zig') if p.stem == p.parent.name)
    assert sorted([*EXAMPLES, *EXCLUDED]) == examples, (examples, 'an example without a certificate or a reason')
    round_trip = (ROOT / 'tests/roadmap/air-semantics/RoundTrip.lean').read_text()
    evals = re.findall(r'^#eval checkTable "([^"]+)" (\w+)\.AirCert\.(table|views|concTable) \2\.AirCert\.program$', round_trip, re.M)
    listed = [(ns.lower(), table) for _, ns, table in evals]
    assert all(air == golden(ns.lower()) for air, ns, _ in evals), (evals, 'RoundTrip.lean')
    assert sorted({ex for ex, _ in listed}) == sorted(CERTIFIED), (listed, 'RoundTrip.lean')
    raws = re.findall(r'^#eval checkRaw "([^"]+)" (\w+)\.AirCert\.rawProgram$', round_trip, re.M)
    assert raws == [(golden(ex), ex.capitalize()) for ex in sorted(CERTIFIED)], (raws, 'RoundTrip.lean')
    # Every table of a certificate (`table`: the fixpoint program, `views`: functions with a viewed
    # slice parameter, `concTable`: concurrent functions) is checked.
    for ex in CERTIFIED:
        text = (ROOT / 'Proofs' / ex.capitalize() / 'AirCert.lean').read_text()
        for table in ('table', 'views', 'concTable'):
            assert (re.search(rf'^def {table} : Table', text, re.M) is not None) == ((ex, table) in listed), \
                (ex, table, 'RoundTrip.lean')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='concurrent example translations')
    parser.add_argument('--write', action='store_true',
                        help='regenerate the committed Proofs/<Ex>/AirCert.lean, then check')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    controls = subprocess.run([sys.executable, '-I', '-B', str(Path(__file__).with_name('test_prepare.py'))],
                              cwd=ROOT, capture_output=True, text=True, timeout=60)
    assert controls.returncode == 0, controls.stdout + controls.stderr
    if args.write:
        with tempfile.TemporaryDirectory() as tmp:
            for ex in EXAMPLES:
                cert = ROOT / 'Proofs' / ex.capitalize() / 'AirCert.lean'
                result = run(args.binary, ex, Path(tmp) / f'{ex}.lean', '--air-certificate', str(cert),
                             '--air-certificate-import', f'Proofs.{ex.capitalize()}.Gen')
                assert result.returncode == 0, result.stderr
    check_no_escape_hatches()
    check_coverage()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        # Each example owns its output names. Consume results in the registry's
        # order, so failures propagate before the shared flag tests run.
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(lambda ex: check_example(args.binary, ex, work), EXAMPLES))
        check_bound_rewrites(args.binary, work)
        check_error_traces(args.binary, work)
        check_carried(args.binary, work)
        check_flags(args.binary, work)
        check_census(args.binary, work)
    print('AIR semantics certificate checks passed')


if __name__ == '__main__':
    main()
