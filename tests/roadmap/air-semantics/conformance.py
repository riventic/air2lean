#!/usr/bin/env python3
"""Conformance of the AIR interpreter on the differential corpus (V01 stage 7,
docs/air-semantics.md §Conformance).

    python3 -B tests/roadmap/air-semantics/conformance.py [--zig-version V] [--examples "a b"]
        [--air-dir DIR] [--diff-out DIR] [--diff-report FILE] [--coverage-only] [--update]
        [--report FILE]

For every function of the differential corpus (`tests/diff/<ex>/inputs/<fn>.jsonl`) of the
selected examples, the compiled `Conformance.lean` runs the interpreter (`Sem.run`) on the
function's exported AIR with every corpus input, or records why the function is outside the
interpreter's coverage. The AIR is the patched compiler's export for Zig version V on this host:
`--air-dir` (the AIR2LEAN_OUT_DIR of a scripts/check.sh run, which also compares it with the
goldens), else exported here by check.sh's command. Then each outcome is compared three ways,
with the native outcome and with the generated Lean model's outcome, both as `scripts/diff.sh`
left them (`--diff-out`, default tests/diff/out; its summary must be a complete run of the same
Zig version on this host):

- the interpreter and the model must give the same outcome (the same value, buffers and returned
  error, or the same `Zig.Error`);
- the interpreter's outcome must match the native one as the model's does: by
  scripts/diff-report.py's classifier, a value, returned-error, panic or trap match, or the
  model's own pinned exclusion (`unspecified.txt`: both Lean sides give that `.illegal` or
  `.unspecified`).

Anything else is a disagreement: it is printed with the function, the input line number and the
three outcomes, and fails the run. A run of a function inside the coverage that is stuck fails
the run too (the classifier of `Conformance.lean` missed a reason).

Nothing is skipped silently. Each function outside the coverage is counted under each of its
reasons (an instruction kind without an arm, a value kind without a value, a call out of the
program), and the table of reasons is printed: it is the work list of stages 4 to 6.
`conformance/<V>.txt` pins the functions that run; `--update` rewrites it. `--coverage-only`
stops after that check and needs no native outcome.

The runner links the archive of the transcendental functions that `scripts/diff.sh` built; when
there is none (`--diff-out`, tests/diff/out/libm), it is built here with the stock Zig (AIR2LEAN_ZIG,
default `zig`).

The whole corpus (the heavy run; under scripts/build-guard.py on a shared machine):

    AIR2LEAN_ZIG_VERSION=V AIR2LEAN_OUT_DIR=OUT scripts/check.sh
    python3 -B tests/roadmap/air-semantics/conformance.py --zig-version V --air-dir OUT \\
        --diff-out "$(cat .lake/check-reports/V/diff-tree)/tests/diff/out" \\
        --diff-report tests/diff/out/report.json

`--targets` runs the committed exports of other targets (s390x, mips64: big endian; wasm32: 32-bit pointers)
on the cases whose outcome was observed natively there (tests/roadmap/big-endian/observed and
pointer-width/observed): every outcome must be the native one, and `conformance/targets.txt` pins the
functions compared. It also runs the fixtures of assembly blocks (x86_64 and aarch64) on their `rows.txt`,
which their check.sh compares with the generated code, and the locals of locals/locals.zig (x86_64-linux) on what
locals/native.zig printed (locals/rows.txt).

census.py counts the reasons over every committed AIR export instead, each function by itself.

A bounded run: `AIR2LEAN_EXAMPLES="basic recursion" scripts/diff.sh`, then this script with
`--examples "basic recursion"`. The runner is built here with scripts/fixtures.py (Lake).
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from example_args import example_args  # noqa: E402
HERE = Path(__file__).resolve().parent
# The compiled Conformance.lean (tests/roadmap/lakefile.toml).
RUNNER = 'air-semantics-conformance'
LIBM = 'air2lean_libm.a'


def load_script(name):
    spec = importlib.util.spec_from_file_location(name.replace('-', '_'), ROOT / 'scripts' / f'{name}.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def export_air(example, version, zig_air, dest):
    """Export the example's AIR with the patched compiler, as scripts/check.sh step 1 does (the
    same command, the filter of scripts/fixture-exports.py and the same CPU; through the shared
    cache when AIR2LEAN_CAS_DIR is set)."""
    command = [zig_air, 'build-obj', '-fno-emit-bin', '-OReleaseSafe', '-fno-error-tracing']
    if platform.system() == 'Linux':
        command.append('-mcpu=baseline')
    command.append(f'examples/{example}/{example}.zig')
    if os.environ.get('AIR2LEAN_CAS_DIR'):
        command = [sys.executable, '-B', str(ROOT / 'scripts/cas.py'), 'air', '--'] + command
    dest.mkdir(parents=True)
    env = dict(os.environ, ZIG_AIR_JSON_DIR=str(dest),
               ZIG_AIR_JSON_FILTER=load_script('fixture-exports').example_filter(example, version))
    run = subprocess.run(command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode != 0 or not list(dest.glob('*.json')):
        sys.exit(f'conformance: the AIR export of {example} failed:\n{run.stdout}')


def examples_of(version, host, requested):
    """The requested examples (default: every example with corpus inputs) that scripts/diff.sh
    runs for this Zig version on this host: (selected, {example: why it is not run})."""
    names = requested or sorted(p.parent.name for p in (ROOT / 'tests/diff').glob('*/inputs'))
    selected, excluded = [], {}
    for name in names:
        if not (ROOT / 'tests/diff' / name / 'inputs').is_dir():
            sys.exit(f'conformance: no corpus inputs for example {name}')
        versions = ROOT / 'examples' / name / 'zig-versions'
        if versions.is_file() and version not in versions.read_text().splitlines():
            excluded[name] = f'the example is not built with Zig {version} (examples/{name}/zig-versions)'
        elif name == 'asm' and not host.endswith('-x86_64'):
            excluded[name] = 'inline x86_64 assembly: only on an x86_64 host'
        else:
            selected.append(name)
    return selected, excluded


def dialect_options(example):
    """The translation options of the example (examples/<ex>/translate.args, as scripts/check.sh
    passes them) that its functions' dialect carries, so that the interpreter states the model's
    semantics (`Dialect.floatSemantics`, `Dialect.noLibc`; `Air2Lean/Main.lean` sets both)."""
    words = example_args(ROOT, example, platform.system().lower())
    semantics = 'ieee'
    if '--float-semantics' in words:
        # Conformance.lean rejects a mode it does not know (`FloatSemantics.ofName?`).
        semantics = (words[words.index('--float-semantics') + 1:] or [''])[0]
    return {'float_semantics': semantics, 'no_libc': '--assume-no-libc' in words}


def interpret(version, examples, air_dir, model, diff_out, log):
    """Run Conformance.lean on each example's exported AIR (`air_dir/<ex>/*.json`, the
    AIR2LEAN_OUT_DIR of scripts/check.sh; None: exported here): {(example, fn): record}.
    `model`: the directory of the generated model's outcomes, to run the functions inside the coverage on
    their inputs, a concurrent one at the schedule of the model's outcome (None: only classify them).
    AIR of another Zig version is never interpreted as this version's."""
    records = {}
    with tempfile.TemporaryDirectory(prefix='air2lean-conformance.') as tmp:
        if air_dir is None:
            zig_air = str(load_script('fixture-exports').patched_compiler(version))
            air_dir = Path(tmp) / 'air'
            for example in examples:
                export_air(example, version, zig_air, air_dir / example)
        manifest = []
        for example in examples:
            files = sorted((air_dir / example).glob('*.json'))
            other = sorted({str(json.loads(p.read_text()).get('zig_version')) for p in files} - {version})
            if not files or other:
                sys.exit(f'conformance: {air_dir / example} is not an AIR export of {example} by Zig {version}'
                         + (f' (found {", ".join(other)})' if other else ''))
            functions = sorted(p.stem for p in (ROOT / 'tests/diff' / example / 'inputs').glob('*.jsonl'))
            entry = {'name': example, 'air': [str(p) for p in files],
                     'functions': functions, 'inputs': f'tests/diff/{example}/inputs',
                     **dialect_options(example)}
            manifest.append(entry)
        for record in run_runner({'examples': manifest, **({'model': str(model)} if model else {})}, diff_out,
                                 tmp, log):
            records[record['example'], record['fn']] = record
    for entry in manifest:
        for fn in entry['functions']:
            if (entry['name'], fn) not in records:
                sys.exit(f'conformance: no record for {entry["name"]}.{fn}')
    return records


def libm_archive(diff_out, tmp, log):
    """Put the archive of the transcendental functions where the runner links it from
    (tests/roadmap/lakefile.toml, `[[input_file]] libm`): `scripts/diff.sh`'s own copy in `diff_out`,
    so that the interpreter and the model run the same routines; else the one already there; else
    built here with the stock Zig (`scripts/diff.sh --build-only`)."""
    linked = ROOT / 'tests/diff/out/libm' / LIBM
    source = diff_out / 'libm' / LIBM
    if not source.is_file():
        if linked.is_file():
            return
        source = Path(tmp) / 'native' / LIBM
        command = ['bash', str(ROOT / 'scripts/diff.sh'), '--build-only', str(source.parent)]
        run = subprocess.run(command, cwd=ROOT, env=dict(os.environ, AIR2LEAN_EXAMPLES='basic'), text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode != 0 or not source.is_file():
            print(run.stdout, file=log)
            sys.exit('conformance: scripts/diff.sh --build-only built no libm archive')
    if not linked.is_file() or linked.read_bytes() != source.read_bytes():
        linked.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, linked)


def run_runner(manifest, diff_out, tmp, log):
    """Build Conformance.lean and run it on `manifest`: its records, in order."""
    libm_archive(diff_out, tmp, log)
    out = Path(tmp) / 'out.jsonl'
    (Path(tmp) / 'manifest.json').write_text(json.dumps({'out': str(out), **manifest}))
    for command in ([sys.executable, '-B', str(ROOT / 'scripts/fixtures.py'), 'build', RUNNER],
                    [str(ROOT / 'tests/roadmap/.lake/build/bin' / RUNNER), str(Path(tmp) / 'manifest.json')]):
        run = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode != 0:
            print(run.stdout, file=log)
            sys.exit(f'conformance: {" ".join(command[:4])} failed')
    return [json.loads(line) for line in out.read_text().splitlines()]


# The fixtures with native observations of other targets: (AIR directory, observation, module prefix,
# the program that printed it; None: the lines name the function and its arguments). `{v}` and `{t}` are
# the Zig version and the target directory, `{w}` the observation's target name.
BIG, WIDTH = ROOT / 'tests/roadmap/big-endian', ROOT / 'tests/roadmap/pointer-width'
TARGET_LINES = [
    (BIG, 'air/{v}/{t}', '{v}-{t}-musl-ReleaseSafe.txt', 'big_endian', None),
    (BIG, 'air/{v}/f80/{t}', 'f80-{v}-{t}.txt', 'f80', None),
    *((WIDTH, f'air/{{v}}/{s}/{{t}}', f'{s}-{{w}}.txt', s, f'{s}_native.zig')
      for s in ('cptrs', 'vectors', 'vectors_runtime', 'c_char')),
]
# The bound extern calls and the calls through a converted function pointer: (exports, checks of the
# translations). Their outcomes are what the `#guard` lines say of the generated code, illegal ones too
# (extern-abi/check.sh evaluates them, and has the defined ones natively).
ABI = ROOT / 'tests/roadmap/extern-abi'
GUARD_FILES = [('air/*', ['ExternAbi/Eval.lean']), ('air-order/*', ['ExternAbi/OrderEval.lean']),
               ('air-fnptr/0.1[45].*/*', ['Fnptr/Eval.lean']),
               ('air-fnptr/0.1[67].*/*', ['Fnptr/Eval.lean', 'Fnptr/Text.lean'])]
TARGETS = {'s390x-linux': 64, 'mips64-linux': 64, 'x86_64-linux': 64, 'aarch64-linux': 64,
           'wasm32-wasi': 32, 'wasm32-freestanding': 32}


def named_cases(source, bits):
    """`name -> (function, arguments)` of the lines `p("name: {d}\\n", .{f(args)})` of a native program,
    at a `usize` of `bits` bits; a float argument as its `f32` bits."""
    names = {'max': 2 ** bits - 1, 'true': 1, 'false': 0, 'min': -2 ** (bits - 1)}
    cases = {}
    for line in source.splitlines():
        m = re.search(r'p\("(\w+): \{d\}\\n", \.\{(?:@intFromBool\()?\w+\.(\w+)\((.*?)\)+\}\);',
                      line.replace('std.math.minInt(isize)', 'min'))
        if not m:
            if 'p("' in line:
                sys.exit(f'conformance: a native case that is not understood: {line.strip()}')
            continue
        args = []
        for word in filter(None, (w.strip() for w in m[3].split(','))):
            base, _, less = word.partition(' - ')
            if re.fullmatch(r'\d+\.\d+', base):
                args.append(struct.unpack('<I', struct.pack('<f', float(base)))[0])
            else:
                args.append((names[base] if base in names else int(base, 0)) - int(less or 0))
        cases[m[1]] = (m[2], args)
    return cases


def guard_cases(source):
    """`[(function, arguments, row)]` of the `#guard` lines about the functions `*_case` of a translation."""
    num = r'\(?(-?\d+)(?:#\d+| : BitVec \d+\))?'
    ints = lambda text: [int(re.fullmatch(num, w)[1]) for w in re.findall(r'\([^()]*\)|\S+', text)]
    called = re.search(r'def run \(k : BitVec 32\) := \(\(\w+\.(\w+) k\)', source)
    cases = []
    for line in source.splitlines():
        if not line.startswith('#guard '):
            continue
        guard = line[len('#guard '):]
        if m := re.fullmatch(r'ok \((?:\w+\.)*(\w+_case)((?: \S+)*)\) \(?(-?\d+)(?:#\d+| : BitVec \d+\))?', guard):
            cases.append((m[1], ints(m[2]), m[3]))
        elif m := re.fullmatch(r'illegal \(?(?:\w+\.)*(\w+_case)((?: [^\s()]+)*)\)?', guard):
            cases.append((m[1], ints(m[2]), 'illegal'))
        elif m := re.fullmatch(r'(\[.*\])\.all fun off => illegal \((?:\w+\.)*(\w+_case) off\)', guard):
            cases += [(m[2], [k], 'illegal') for k in json.loads(m[1])]
        elif m := re.fullmatch(r'run (\S+) matches some \(\.(?:ok (\d+)|error \.illegal)\)', guard):
            cases.append((called[1], ints(m[1]), m[2] or 'illegal'))
        elif m := re.fullmatch(r'row \(?(\w+_case)((?: [^\s()\[\]]+)*)\)? (\[.*\])', guard):
            # `row f rows`: the outcomes at 0, 1, … in the place of `·`, or last.
            words = m[2].split()
            words = words if '·' in words else [*words, '·']
            cases += [(m[1], [k if w == '·' else ints(w)[0] for w in words], str(row))
                      for k, row in enumerate(json.loads(m[3]))]
        else:
            sys.exit(f'conformance: a guard that is not understood: {line}')
    return cases


def guard_programs():
    """The exports of extern-abi with the cases of their translations' checks, as `target_programs`."""
    programs = []
    for pattern, checks in GUARD_FILES:
        cases = [case for path in checks for case in guard_cases((ABI / path).read_text())]
        for air in sorted(ABI.glob(pattern)):
            files = sorted(air.glob('*.json'))
            module = {'air': 'abi', 'air-order': 'order', 'air-fnptr': 'fnptr'}[pattern.partition('/')[0]]
            table = air / 'export-table.air2lean'
            programs.append({'name': str(air.relative_to(ROOT / 'tests/roadmap')), 'air': [str(p) for p in files],
                             'bind': True, **({'exports': str(table)} if table.is_file() else {}),
                             'cases': [{'fn': f'{module}.{fn}', 'args': args} for fn, args, _ in cases],
                             'native': [row for *_, row in cases]})
    return programs


def target_programs():
    """Every committed export with native lines: {name, air, cases: [{fn, args}], native: [row]}."""
    programs = []
    for case_dir, air, observed, module, source in TARGET_LINES:
        for version in sorted(p.name for p in (case_dir / 'air').iterdir()):
            for target, bits in TARGETS.items():
                files = sorted((case_dir / air.format(v=version, t=target)).glob('*.json'))
                path = case_dir / 'observed' / observed.format(
                    v=version, t=target, w='wasm32' if bits == 32 else target)
                if not files or not path.is_file():
                    continue
                named = named_cases((case_dir / source).read_text(), bits) if source else None
                cases, native = [], []
                for line in path.read_text().splitlines():
                    if named is None:
                        call, _, row = line.partition(' -> ')
                        fn, *args = call.split()
                        args = [int(x) for x in args]
                    else:
                        name, _, row = line.partition(': ')
                        fn, args = named[name]
                    cases.append({'fn': f'{module}.{fn}', 'args': args})
                    native.append(row)
                programs.append({'name': f'{files[0].parent.relative_to(ROOT / "tests/roadmap")}',
                                 'air': [str(p) for p in files], 'cases': cases, 'native': native})
    return programs + undefined_programs() + local_programs() + asm_programs()


# The fixtures of values with undefined parts: (AIR directory, expected rows, module prefix). Their check.sh gives
# the same rows for the generated code, at every Zig version; a row `unspecified` reads an undefined part. A row of
# words.zig (` -> `) runs over the oracle words `WORDS` and ends with the number of words read.
WORDS = [10, 20, 30, 40, 50, 60]
UNDEFINED = [('undef-operands', 'air-args', 'expected-args.txt', 'args'),
             ('undef-operands', 'air-args', 'expected-reads.txt', 'args'),
             ('undef-operands', 'air-observe', 'expected-observe.txt', 'observe'),
             ('undef-operands', 'air-words', 'expected-words.txt', 'words'),
             ('undef-operands', 'air-words-wasm32', 'expected-words.txt', 'words'),
             ('undef-values', 'air', 'expected.txt', 'values')]


# The fixtures with assembly blocks: their rows (asm-semantics/Rows.lean), which their check.sh compares with the
# generated code, run on every export of a function, of each Zig version and target. The exporter refuses the
# assembly of Zig 0.14.1 (it marks the instruction `unsupported`), so that version has no program.
ASM = ['asm-effects', 'asm-a64', 'asm-crc32']


def asm_rows(text):
    """`[(function, case, native)]` of the lines `function arguments | memory | words | result | memory after`."""
    rows = []
    for line in text.splitlines():
        call, mem, words, result, after = (' '.join(part.split()) for part in line.split('|'))
        fn, *args = call.split()
        rows.append((fn, {'args': args, 'mem': mem, 'words': [int(w) for w in words.split()]},
                     f'{result} | {after}'))
    return rows


def refused_export(air):
    """Whether the exporter marked an instruction of the directory as one that it does not decode."""
    return any(inst.get('unsupported') for path in air.glob('*.json')
               for inst in objects(json.loads(path.read_text())))


def objects(value):
    """Every JSON object in `value`, itself included."""
    if isinstance(value, dict):
        yield value
    for item in value.values() if isinstance(value, dict) else value if isinstance(value, list) else ():
        yield from objects(item)


def asm_programs():
    programs = []
    for fixture in ASM:
        here = ROOT / 'tests/roadmap' / fixture
        rows = asm_rows((here / 'rows.txt').read_text())
        for air in sorted({path.parent for path in here.glob('air*/**/*.json')}):
            if refused_export(air):
                continue
            names = {p.name.split('.')[-2]: p.name[:-len('.json')] for p in air.glob('*.json') if not p.name.startswith('~')}
            mine = [(names[fn], case, native) for fn, case, native in rows if fn in names]
            if not mine:
                sys.exit(f'conformance: no row for {air.relative_to(ROOT)}')
            programs.append({'name': str(air.relative_to(ROOT / 'tests/roadmap')),
                             'air': [str(p) for p in sorted(air.glob('*.json'))],
                             'cases': [{'fn': fn, **case} for fn, case, _ in mine], 'native': [n for *_, n in mine]})
    return programs


def undefined_case(module, line):
    """The case of a line `function arguments result`, or `function arguments -> results`, and its row."""
    names = {'true': '1', 'false': '0'}
    call, words, row = line.replace('error Zig.Error.', '').partition(' -> ')
    if not words:
        call, _, row = call.rpartition(' ')
    fn, *args = call.split()
    case = {'fn': f'{module}.{fn}', 'args': [int(names.get(a, a)) for a in args]}
    return case | ({'words': WORDS} if words else {}), names.get(row, row)


def undefined_programs():
    programs = []
    for fixture, air, expected, module in UNDEFINED:
        here = ROOT / 'tests/roadmap' / fixture
        rows = [undefined_case(module, line) for line in (here / expected).read_text().splitlines()]
        for version in sorted(p.name for p in (here / air).iterdir()):
            programs.append({
                'name': f'{fixture}/{air}/{version}', 'air': [str(p) for p in sorted((here / air / version).glob('*.json'))],
                'cases': [case for case, _ in rows], 'native': [row for _, row in rows]})
    return programs


def local_programs():
    """The exports of locals/locals.zig for x86_64-linux with the lines that locals/native.zig printed there, the same ones
    at each Zig version (rows.txt): locals that are values, and locals that are blocks."""
    rows = [undefined_case('locals', line) for line in (HERE / 'locals/rows.txt').read_text().splitlines()]
    cases = [({k: v for k, v in case.items() if k != 'words'}, row) for case, row in rows]
    return [{'name': f'air-semantics/locals/{air.parent.name}', 'air': [str(p) for p in sorted(air.glob('*.json'))],
             'cases': [case for case, _ in cases], 'native': [row for _, row in cases]}
            for air in sorted((HERE / 'fixtures/locals').glob('*/x86_64-linux'))]


def compare_targets(programs, rows, log):
    """The functions whose every case has the native outcome, and the disagreements. A function
    outside the coverage is neither (the pin tells when one leaves)."""
    agree, differ, wrong, outside = Counter(), [], set(), {}
    cases = [(program['name'], case, native) for program in programs
             for case, native in zip(program['cases'], program['native'])]
    if len(rows) != len(cases):
        sys.exit(f'conformance: {len(rows)} outcomes for {len(cases)} cases')
    for (name, case, native), row in zip(cases, rows):
        where = f'{name}:{case["fn"]}'
        if row.get('row') == native or (native == 'unspecified' and row.get('error') == 'Zig.Error.unspecified'):
            agree[where] += 1
        elif row.get('error', '').startswith('outside the coverage: '):
            outside[where] = row['error'].partition(': ')[2]
        else:
            wrong.add(where)
            differ.append(f'{where} {case["args"]}: interpreter {row.get("row", row.get("error"))}, native {native}')
    for where in wrong:
        agree.pop(where, None)
    for line in differ:
        print(f'DISAGREE {line}', file=log)
    for where, reason in sorted(outside.items()):
        print(f'outside: {where}: {reason}', file=log)
    print(f'targets: {len(programs)} exports, {len(agree)} functions, {sum(agree.values())} cases as natively, '
          f'{len(differ)} disagree, {len(outside)} functions outside the coverage', file=log)
    return sorted(agree), differ


def targets(update, diff_out, log):
    """Run the interpreter on the cases that were observed natively on other targets."""
    programs = target_programs() + guard_programs()
    with tempfile.TemporaryDirectory(prefix='air2lean-targets.') as tmp:
        rows = run_runner({'targets': True, 'examples': [
            {k: v for k, v in p.items() if k != 'native'} for p in programs]}, diff_out, tmp, log)
    agree, differ = compare_targets(programs, rows, log)
    return check_pin('targets', agree, update, log) and not differ


def named_rows(table):
    return {reason: dict(zip(('functions', 'only', 'instructions'), row)) for reason, row in table.items()}


def print_table(table, log):
    print('reason | functions | only this reason | instructions', file=log)
    for reason, (functions, alone, insts) in sorted(table.items(), key=lambda kv: (-kv[1][0], kv[0])):
        print(f'{reason} | {functions} | {alone} | {insts}', file=log)


def reason_table(records):
    """reason -> [corpus functions it keeps out, those it alone keeps out, instructions]. An
    instruction of a shared callee counts once."""
    table = defaultdict(lambda: [0, 0, 0])
    seen = set()
    for (example, fn), record in sorted(records.items()):
        if record['status'] != 'skip':
            continue
        own = {r['reason'] for r in record['reasons']}
        for reason in own:
            table[reason][0] += 1
            table[reason][1] += len(own) == 1
        for r in record['reasons']:
            key = (example, r['where'], r['reason'])
            if key not in seen:
                seen.add(key)
                table[r['reason']][2] += r['insts']
    return table


def stage_of(reason):
    found = re.search(r'(stage [0-9]+|not staged)\)$', reason)
    return found[1] if found else 'harness' if reason.startswith('harness:') else 'not staged'


def print_coverage(records, excluded, log):
    run = sorted(k for k, r in records.items() if r['status'] == 'run')
    skip = sorted(k for k, r in records.items() if r['status'] == 'skip')
    print(f'coverage: {len(run)} of {len(records)} corpus functions run in the interpreter, '
          f'{len(skip)} are outside its coverage', file=log)
    for example, why in sorted(excluded.items()):
        print(f'coverage: example {example} not selected: {why}', file=log)
    table = reason_table(records)
    stages = Counter()
    for (example, fn) in skip:
        for stage in {stage_of(r['reason']) for r in records[example, fn]['reasons']}:
            stages[stage] += 1
    print('coverage: functions outside, by stage of a reason (a function counts once per stage): '
          + ', '.join(f'{stage} {count}' for stage, count in sorted(stages.items())), file=log)
    print_table(table, log)
    return run, skip, table


def check_pin(name, current, update, log, excluded=()):
    """The functions that run, `current`, are the ones of `conformance/<name>.txt`. The functions of the
    examples `excluded`, which this host does not run (`asm`: x86_64 only), stay pinned as they are. A version's
    pin was written on aarch64-macos, and a host whose export differs in the set reports it here."""
    # One function per line. Not JSON: scripts/validate-air.py reads every committed `.json`
    # below a directory named `air…` as AIR.
    path = HERE / 'conformance' / f'{name}.txt'
    pinned = path.read_text().split() if path.is_file() else []
    kept = [fn for fn in pinned if fn.partition('.')[0] in excluded]
    if update:
        path.parent.mkdir(exist_ok=True)
        path.write_text(''.join(line + '\n' for line in sorted(current + kept)))
        return True
    if not path.is_file():
        print(f'conformance: no pinned coverage {path.relative_to(ROOT)} (--update writes it)', file=log)
        return False
    pinned = [fn for fn in pinned if fn not in kept]
    if pinned == current:
        return True
    gone = sorted(set(pinned) - set(current))
    new = sorted(set(current) - set(pinned))
    print(f'conformance: coverage differs from {path.relative_to(ROOT)}: no longer run {gone}, newly run {new} '
          '(--update after review)', file=log)
    return False


def same_outcome(dr, model, mkind, sem, skind):
    """The two Lean sides agree exactly: no defined-bit matching, no panic table."""
    if mkind.value != skind:
        return False
    if 'ok' not in model or 'ok' not in sem:
        return dr.json_equal(model, sem)
    return (dr.json_equal(dr.normalized(model['ok']), dr.normalized(sem['ok']))
            and model.get('bufs') == sem.get('bufs') and model.get('live') == sem.get('live'))


def compare(dr, version, records, run, diff_out, summary, host, log):
    """Three-way comparison of every run function: (agreement counts, disagreements, stuck)."""
    if not summary.is_file():
        sys.exit(f'conformance: no differential summary {summary}: run scripts/diff.sh first')
    report = dr.read_summary(summary)
    profile = report.get('profile') or {}
    if not report.get('complete') or profile != {'host': host, 'zig_version': version}:
        sys.exit(f'conformance: {summary} is not a complete differential run of Zig {version} on {host} '
                 f'(complete={report.get("complete")}, profile={profile})')
    agreed, disagreements, stuck = Counter(), [], Counter()
    agree_statuses = set(dr.MATCHES) | {dr.Status.ILLEGAL, dr.Status.UNSPECIFIED}
    for example, fn in run:
        pinned = dr.pins(dr.pin_file(ROOT / 'tests/diff' / example, 'unspecified', host)).get(fn, {})
        inputs = list(dr.lines(ROOT / 'tests/diff' / example / 'inputs' / f'{fn}.jsonl'))
        sides = []
        for side in ('zig', 'lean'):
            path = diff_out / side / example / f'{fn}.jsonl'
            if not path.is_file():
                sys.exit(f'conformance: {path} is missing: run scripts/diff.sh for example {example} first')
            sides.append((list(dr.lines(path)), list(dr.lines(Path(str(path) + '.outcomes')))))
        outcomes = records[example, fn]['outcomes']
        if not all(len(rows) == len(inputs) for pair in sides for rows in pair) or len(outcomes) != len(inputs):
            sys.exit(f'conformance: {example}.{fn}: the outcome counts differ from the input count')
        for index, raw in enumerate(inputs):
            native = dr.wire(sides[0][0][index])
            model = dr.wire(sides[1][0][index])
            nkind, _ = dr.observation(sides[0][1][index], native, 'native')
            mkind, search = dr.observation(sides[1][1][index], model, 'model')
            sem = json.loads(outcomes[index]['line'])
            skind = outcomes[index]['kind']
            if skind == 'stuck':
                stuck[example, fn] += 1
                continue
            is_pinned = hashlib.sha256(raw.encode()).hexdigest() in pinned
            model_status = dr.classify(native, model, nkind, mkind, search, pinned=is_pinned)
            sem_status = dr.classify(native, dr.wire(sem), nkind, dr.Kind(skind), None, pinned=is_pinned)
            lean_agree = same_outcome(dr, model, mkind, sem, skind)
            if lean_agree and sem_status == model_status and sem_status in agree_statuses:
                agreed[sem_status.value] += 1
            else:
                disagreements.append({
                    'function': f'{example}.{fn}', 'input_line': index + 1, 'input': raw.strip(),
                    'native': sides[0][0][index].strip(), 'model': sides[1][0][index].strip(),
                    'interpreter': outcomes[index]['line'],
                    'interpreter_vs_model': 'same' if lean_agree else 'differs',
                    'interpreter_vs_native': sem_status.value, 'model_vs_native': model_status.value})
    for d in disagreements:
        print(f'DISAGREE {d["function"]} input line {d["input_line"]}: interpreter {d["interpreter"]} '
              f'(vs native: {d["interpreter_vs_native"]}; vs model: {d["interpreter_vs_model"]}), '
              f'model {d["model"]} (vs native: {d["model_vs_native"]}), native {d["native"]}, '
              f'input {d["input"][:200]}', file=log)
    for (example, fn), count in sorted(stuck.items()):
        print(f'STUCK {example}.{fn}: {count} input(s) stuck inside the coverage '
              '(a reason is missing in Conformance.lean)', file=log)
    return agreed, disagreements, stuck


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--zig-version', default=None, help="default: compatibility.json's zig.default")
    ap.add_argument('--examples', default='', help='space-separated examples (default: every example with inputs)')
    ap.add_argument('--air-dir', help="the examples' exported AIR, <ex>/*.json (scripts/check.sh's "
                    'AIR2LEAN_OUT_DIR); default: exported here with the patched compiler')
    ap.add_argument('--diff-out', default=str(ROOT / 'tests/diff/out'),
                    help="scripts/diff.sh's output directory (in the check tree, when check.sh used one)")
    ap.add_argument('--diff-report', help="scripts/diff.sh's summary (default: DIR/report.json)")
    ap.add_argument('--coverage-only', action='store_true', help='check the coverage only (no native outcome needed)')
    ap.add_argument('--update', action='store_true', help='rewrite the pinned coverage (all examples only)')
    ap.add_argument('--report', help='write the coverage table, the counts and the disagreements as JSON')
    ap.add_argument('--targets', action='store_true',
                    help='run the committed exports of other targets on the cases observed natively there '
                    '(no patched compiler needed)')
    args = ap.parse_args()
    diff_out = Path(args.diff_out).resolve()
    if args.targets:
        return 0 if targets(args.update, diff_out, sys.stdout) else 1
    version = args.zig_version or json.loads((ROOT / 'compatibility.json').read_text())['zig']['default']
    requested = args.examples.split()
    host = f'{platform.system()}-{platform.machine()}'
    log = sys.stdout
    examples, excluded = examples_of(version, host, requested)
    records = interpret(version, examples, Path(args.air_dir).resolve() if args.air_dir else None,
                        None if args.coverage_only else diff_out / 'lean', diff_out, log)
    run, skip, table = print_coverage(records, excluded, log)
    ok = True
    if requested:
        if args.update:
            sys.exit('conformance: --update pins every example; drop --examples')
    else:
        ok = check_pin(version, [f'{ex}.{fn}' for ex, fn in run], args.update, log, excluded)
    result = {'zig_version': version, 'host': host, 'examples': examples, 'excluded': excluded,
              'run': [f'{ex}.{fn}' for ex, fn in run],
              'outside': {f'{ex}.{fn}': records[ex, fn]['reasons'] for ex, fn in skip},
              'reasons': named_rows(table)}
    if not args.coverage_only:
        dr = load_script('diff-report')
        summary = Path(args.diff_report).resolve() if args.diff_report else diff_out / 'report.json'
        agreed, disagreements, stuck = compare(dr, version, records, run, diff_out, summary, host, log)
        cases = sum(agreed.values()) + len(disagreements) + sum(stuck.values())
        print(f'conformance: Zig {version}: {len(run)} functions, {cases} cases: '
              + ' '.join(f'{k}={v}' for k, v in sorted(agreed.items()))
              + f' disagree={len(disagreements)} stuck={sum(stuck.values())}', file=log)
        result.update(agreed=dict(agreed), disagreements=disagreements,
                      stuck={f'{ex}.{fn}': n for (ex, fn), n in stuck.items()})
        ok = ok and not disagreements and not stuck
    if args.report:
        Path(args.report).write_text(json.dumps(result, indent=1, sort_keys=True) + '\n')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
