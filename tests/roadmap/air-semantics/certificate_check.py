#!/usr/bin/env python3
"""Does Lean accept the certificates that the census counts? (V02, docs/air-semantics.md §Checked certificates)

    certificate_check.py run    [--shard I/N] [--only TEXT] [--jobs N] [--mem-mib M] [--state DIR]
    certificate_check.py report [--only TEXT] [--state DIR]        the results so far, nothing elaborated
    certificate_check.py update [--accept-rise] [--state DIR]      write certificate-failures.json

The translations are the census's (census.py `translations`), with its option sets and, where the
translator rejects a program, its closures of single functions. For each one with a certificate the
translator writes the generated module and the certificate; Lean compiles the module, elaborates the
certificate and then reads the axioms of every theorem of it (`AUDIT`). A function is checked when all
theorems named for it are there and rest on Lean's three standard axioms only: a theorem whose proof
fails rests on `sorryAx`, and so does every theorem that uses it. Anything else that Lean rejects
without such a theorem fails all functions of the certificate.

Equal pairs of a module and a certificate are one unit, elaborated once. A result is kept in the
state directory (default .lake/certificate-check) under the hash of the pair, the sources of the
library modules that it imports, the toolchain and the lakefile (scripts/lean-deps.py `input_key`), so
a stopped run goes on where it was and the shards of several hosts are merged by copying their files
together. A unit that a signal or the time limit stopped has no result and counts as failing.

The functions of a module with a recursive declaration group are a class of their own (`metadata`): the
census takes the generator's choice only, and their proofs need Lean's metadata of the module. They are
neither checked nor failing here.

certificate-failures.json pins the functions whose certificate Lean rejects, by cause. It may only
shrink: a failing function outside it fails the run, and so does one in it that checks or is gone. The
census counts the pinned functions as functions without a certificate.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import dataclasses
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402

ROOT = census.ROOT
PIN = census.FAILURES
STATE = ROOT / '.lake/certificate-check'
NAMESPACE, GEN, CERT = 'Census', 'CertGen', 'Cert'
UNCLASSIFIED = 'unclassified'
TIMEOUT_S = 3600
MARKER = 'AIR2LEAN_CERTIFICATE_AXIOMS:'
STANDARD_AXIOMS = frozenset(('Classical.choice', 'Quot.sound', 'propext'))
# After the certificate, in the same file (a file with an error gives no module to import): every
# theorem of the file with its axioms.
AUDIT = f'''
open Lean in
run_meta do
  let mut found : Array (String × Json) := #[]
  for (name, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      let axioms ← collectAxioms name
      found := found.push (((privateToUserName? name).getD name).toString (escape := false),
        toJson (axioms.map (·.toString)))
  IO.println ("{MARKER}" ++ (Json.mkObj found.toList).compress)
'''


@dataclasses.dataclass
class Unit:
    """A generated module and its certificate, with the functions counted for it: `(translation, AIR
    file, function name)`."""
    gen: str
    cert: str
    users: list = dataclasses.field(default_factory=list)
    key: str = ''


class Certificates(census.Census):
    """The census, which also writes the certificate of each accepted program with one. A record of a
    certified function gets `unit`, the certificate that it is in."""
    def __init__(self, binary):
        super().__init__(binary)
        self.units = {}

    def accepted(self, air, args, work):
        records = super().accepted(air, args, work)
        certified = [r for r in (records or {}).values() if r['certificate'] is None and r['generated'] == 'built']
        if certified:
            gen, cert = work / f'{GEN}.lean', work / f'{CERT}.lean'
            run = self.run(air, '-o', gen, '--namespace', NAMESPACE, *args,
                           '--air-certificate', cert, '--air-certificate-import', GEN)
            if run.returncode:
                raise census.Error(f'{air}: the census counts a certificate, but: {run.stderr.strip()[:300]}')
            unit = Unit(gen.read_text(), cert.read_text())
            named = {name for name, _ in stems(unit.cert)}
            if named != {r['name'] for r in certified}:
                raise census.Error(f'{air}: the census and the certificate name other functions: '
                                   f"{sorted(named ^ {r['name'] for r in certified})}")
            digest = hashlib.sha256(f'{len(unit.gen)}\n{unit.gen}{unit.cert}'.encode()).hexdigest()
            self.units.setdefault(digest, unit)
            for record in certified:
                record['unit'] = digest
        return records


def stems(cert):
    """`(function, its stem in the names of the theorems)` of each certified function."""
    return re.findall(r'^/-- The decoded canonical AIR of `(.*)` in the original program\. -/\n'
                      r'def air_(\w+) : ', cert, re.M)


def theorems(cert):
    """`(line, name)` of each theorem of a certificate."""
    return [(n, m[1]) for n, text in enumerate(cert.split('\n'), 1)
            if (m := re.match(r'(?:private )?theorem ([^\s:({\[]+)', text))]


def verdict(cert, result):
    """`{function: failing theorems}` of a certificate, `[]` for a checked function. `result`:
    `elaborate`'s record, or None for a unit without one."""
    functions = dict(stems(cert))
    if result is None:
        return {name: ['(no result: stopped, or never run)'] for name in functions}
    if result['module']:
        return {name: ['(the generated module does not compile)'] for name in functions}
    if result['axioms'] is None:
        return {name: ['(no axiom report)'] for name in functions}
    prefix = f'{NAMESPACE}.AirCert.'
    declared = [name for _, name in theorems(cert)]
    bad = [name for name in declared
           if (axioms := result['axioms'].get(prefix + name)) is None or not STANDARD_AXIOMS.issuperset(axioms)]
    if not declared or (result['errors'] or result['status']) and not bad:
        where = sorted({declaration(cert, line) for line, _ in result['errors']})
        return {name: [f"(an error outside every theorem: {', '.join(where)})"] for name in functions}
    # A theorem is named for the function with the longest stem in it.
    by_length = sorted(functions.items(), key=lambda item: -len(item[1]))
    out, owned = {name: [] for name in functions}, defaultdict(set)
    for theorem in declared:
        own = theorem.removeprefix('completeHelpers.')
        for name, stem in by_length:
            if re.match(rf'(?:air_|lookup_|policy_|entry_|frame_)?{re.escape(stem)}(?:[_.]|$)', own):
                owned[name].add(own.partition(stem)[2])
                if theorem in bad:
                    out[name].append(theorem)
                break
    for name in functions:
        # The final statements (docs/air-semantics.md §Emission preservation).
        if not owned[name] & {'_run', '_eq', '_sound', '_view'}:
            out[name].append('(no final theorem)')
    return out


def declaration(cert, line):
    """The declaration around `line` of a certificate."""
    for text in reversed(cert.split('\n')[:line]):
        if m := re.match(r'(?:private |noncomputable )*(?:theorem|def|instance|attribute|inductive|structure) .*', text):
            return m[0][:80]
    return f'line {line}'


def lean(directory, *args, timeout=TIMEOUT_S):
    started = time.monotonic()
    path = os.pathsep.join(filter(None, [str(directory), os.environ.get('LEAN_PATH')]))
    # `AIR2LEAN_LEAN_BIN`: the toolchain's own binary, which `lake env` names.
    run = subprocess.run([os.environ['AIR2LEAN_LEAN_BIN'], '--json', f'--root={directory}', *map(str, args)],
                         env=dict(os.environ, LEAN_PATH=path), capture_output=True, text=True, timeout=timeout)
    errors, rest = [], []
    for text in run.stdout.splitlines():
        try:
            message = json.loads(text)
        except ValueError:
            rest.append(text)
            continue
        if message.get('severity') == 'error':
            errors.append([message['pos']['line'], message['data']])
        else:
            rest.append(str(message.get('data', '')))
    if run.returncode and not errors:
        errors.append([0, f'status {run.returncode}: {run.stderr[-2000:]}'])
    return run.returncode, errors, rest, round(time.monotonic() - started, 1)


def elaborate(directory, output):
    """Elaborate the unit in `directory` and write its result. A signal (memory) leaves none."""
    def peak():
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        return rss >> (20 if sys.platform == 'darwin' else 10)

    status, errors, _, gen_s = lean(directory, '-o', directory / f'{GEN}.olean', directory / f'{GEN}.lean')
    result = dict(module=errors, status=status, errors=[], axioms=None, gen_s=gen_s, gen_mib=peak(), cert_s=0)
    if not status:
        audited = directory / f'{CERT}.lean'
        audited.write_text(audited.read_text() + AUDIT)
        status, errors, rest, result['cert_s'] = lean(directory, audited)
        reports = [text[len(MARKER):] for text in rest if text.startswith(MARKER)]
        result.update(status=status, errors=[[n, text[:1500]] for n, text in errors],
                      axioms=json.loads(reports[0]) if len(reports) == 1 else None)
    result['mib'] = peak()
    if status not in (0, 1):
        print(f'certificate-check: Lean ended with status {status}: {errors[:1]}', file=sys.stderr)
        return 1
    partial = output.with_suffix(f'.{os.getpid()}')
    partial.write_text(json.dumps(result))
    partial.replace(output)
    return 0


def read_result(state, key):
    path = state / f'{key}.json'
    return json.loads(path.read_text()) if path.is_file() else None


def key_of(unit, work, toolchain, memo):
    """The name of the unit's result: its texts, the library sources below them, the toolchain."""
    deps = census.load('lean-deps')
    digest = hashlib.sha256(AUDIT.encode())
    for name, text in ((GEN, unit.gen), (CERT, unit.cert)):
        path = work / f'{name}.lean'
        path.write_text(text)
        digest.update(deps.input_key(str(path), toolchain, memo).encode())
    return digest.hexdigest()


def collect(selected, binary, jobs):
    """The records of the census over `selected`, and the units by key."""
    certificates = Certificates(binary)
    with ThreadPoolExecutor(census.load('par').workers(jobs)) as pool:
        results = list(zip(selected, pool.map(certificates.functions, selected)))
    for translation, records in results:
        for file, record in sorted(records.items()):
            if 'unit' in record:
                certificates.units[record['unit']].users.append((translation, file, record['name']))
    toolchain = b''.join((ROOT / name).read_bytes() for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'))
    memo, units = {}, []
    with tempfile.TemporaryDirectory(prefix='air2lean-certificate-key.') as tmp:
        for unit in certificates.units.values():
            if unit.users:  # a closure whose certificate leaves out the function it is made for has none
                unit.key = key_of(unit, Path(tmp), toolchain, memo)
                units.append(unit)
    return results, sorted(units, key=lambda unit: unit.key)


def estimate_mib(unit):
    """The memory request of a unit without a result (`--mem-mib` bounds the sum of the running ones)."""
    return min(9000, 1800 + len(unit.cert) // 1000)


def elaborate_all(units, state, jobs, mem_mib):
    """Elaborate the units without a result, large ones first. Lake builds the library modules before."""
    par, deps = census.load('par'), census.load('lean-deps')
    todo = [unit for unit in units if not (state / f'{unit.key}.json').is_file()]
    print(f'certificate-check: {len(todo)} of {len(units)} units to elaborate', flush=True)
    if not todo:
        return
    roots = deps.lib_roots()
    modules = sorted({m for unit in todo for text in (unit.gen, unit.cert)
                      for m in deps.source_imports(text.encode()) if m.split('.')[0] in roots})
    subprocess.run(['lake', 'build', *modules], cwd=ROOT, check=True, stdout=sys.stderr)
    lean_path = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, check=True, capture_output=True,
                               text=True).stdout.strip()
    prefix = subprocess.run(['lake', 'env', 'lean', '--print-prefix'], cwd=ROOT, check=True, capture_output=True,
                            text=True).stdout.strip()
    lean_path = os.pathsep.join(str((ROOT / p).resolve()) for p in lean_path.split(os.pathsep) if p)
    env = dict(os.environ, LEAN_PATH=lean_path, AIR2LEAN_LEAN_BIN=f'{prefix}/bin/lean')
    state.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='air2lean-certificate-check.') as tmp:
        work = []
        for unit in todo:
            directory = Path(tmp) / unit.key[:16]
            directory.mkdir()
            (directory / f'{GEN}.lean').write_text(unit.gen)
            (directory / f'{CERT}.lean').write_text(unit.cert)
            work.append(par.Job(f'{unit.key[:16]} {unit.users[0][0].label}'[:110], [
                sys.executable, '-B', str(Path(__file__).resolve()), 'elaborate', str(directory),
                str(state / f'{unit.key}.json')], cwd=str(ROOT), env=env, mem_mib=estimate_mib(unit),
                timeout_s=TIMEOUT_S))
        order = sorted(range(len(todo)), key=lambda k: -len(todo[k].cert))
        par.run(work, par.workers(jobs), order=order, mem_budget_mib=mem_mib, progress=sys.stderr)


def failures_of(units, state):
    """`{(translation key, AIR file): failing theorems}` over the functions of `units`."""
    out = {}
    for unit in units:
        found = verdict(unit.cert, read_result(state, unit.key))
        for translation, file, name in unit.users:
            out[census.key_of(translation), file] = found[name]
    return out


def compare(found, pinned, whole=()):
    """The messages about functions `found` (`failures_of`) against the pinned `(key, file)` ones. `whole`:
    the keys of the translations that were looked at completely, where a pinned function must be found."""
    out = [f"{key}: {file.removesuffix('.json')}: does not check: {', '.join(bad[:4])}"
           for (key, file), bad in sorted(found.items()) if bad and (key, file) not in pinned]
    out += [f"{key}: {file.removesuffix('.json')}: checks; take it out of {PIN.name}"
            for (key, file), bad in sorted(found.items()) if not bad and (key, file) in pinned]
    return out + [f"{key}: {file.removesuffix('.json')}: has no certificate any more; take it out of {PIN.name}"
                  for key, file in sorted(pinned) if key in whole and (key, file) not in found]


def update(found, pinned, accept_rise):
    """The pin's `{cause: {translation: [file]}}` for `found`. A new failure needs `accept_rise`."""
    failing = {place for place, bad in found.items() if bad}
    if (new := failing - set(pinned)) and not accept_rise:
        raise census.Error(f'{len(new)} failing functions are not in {PIN.name}, which may only shrink')
    out = defaultdict(lambda: defaultdict(list))
    for key, file in sorted(failing):
        out[pinned.get((key, file), UNCLASSIFIED)][key].append(file)
    return out


def print_report(units, state, found, metadata, translations):
    """The failing functions of each unit and the counts, with the measured cost."""
    results = [read_result(state, unit.key) for unit in units]
    for unit, result in zip(units, results):
        bad = {name: theorems for name, theorems in verdict(unit.cert, result).items() if theorems}
        used = {name for _, _, name in unit.users}
        if used & set(bad):
            places = sorted({census.key_of(t) for t, _, _ in unit.users})
            print(f"{unit.key[:16]} {places[0]}{f' and {len(places) - 1} more' if len(places) > 1 else ''}: "
                  f'{len(used & set(bad))} of {len(used)} functions fail')
            for name in sorted(used & set(bad)):
                print(f"  {name}: {', '.join(bad[name][:6])}")
            for line, text in ((result or {}).get('module') or (result or {}).get('errors') or [])[:4]:
                print(f'    line {line}, {declaration(unit.cert, line)}: ' + ' '.join(text.split())[:300])
    done = [r for r in results if r]
    ok = sum(not bad for bad in found.values())
    print(f'certificate-check: {translations} translations, {len(units)} different certificates '
          f'({len(done)} elaborated) for {len(found)} functions: {ok} checked, {len(found) - ok} failing; '
          f'{metadata} more need compiler metadata and are neither')
    if done:
        print(f"certificate-check: {sum(r['gen_s'] + r['cert_s'] for r in done) / 3600:.2f} hours of Lean, at most "
              f"{max(r['gen_s'] + r['cert_s'] for r in done):.0f} s and {max(r['mib'] for r in done)} MiB for one")


def shard_of(text):
    index, _, count = text.partition('/')
    if not (index.isdigit() and count.isdigit() and 1 <= int(index) <= int(count)):
        raise argparse.ArgumentTypeError('want I/N with 1 <= I <= N')
    return int(index), int(count)


def main(argv=None):
    if argv is None and sys.argv[1:2] == ['elaborate']:
        return elaborate(Path(sys.argv[2]), Path(sys.argv[3]))
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('command', choices=('run', 'report', 'update'))
    parser.add_argument('--translator', type=Path, default=ROOT / '.lake/build/bin/air2lean')
    parser.add_argument('--state', type=Path, default=STATE, help='the directory of the results')
    parser.add_argument('--jobs', type=int, help='processes at once (default: scripts/par.py)')
    parser.add_argument('--mem-mib', type=int, help='memory of the elaborations at once (default: scripts/par.py)')
    parser.add_argument('--shard', type=shard_of, help='I/N: every N-th unit from the I-th')
    parser.add_argument('--only', default='', help='translations whose label contains TEXT')
    parser.add_argument('--accept-rise', action='store_true', help='update: pin new failures too')
    args = parser.parse_args(argv)
    if args.command == 'update' and (args.only or args.shard):
        parser.error('update takes every translation')
    try:
        if not args.translator.is_file():
            raise census.Error(f'no translator {args.translator} (lake build air2lean)')
        selected = [t for t in census.translations(census.exports()) if args.only in t.label]
        results, units = collect(selected, args.translator.resolve(), args.jobs)
        if args.shard:
            units = units[args.shard[0] - 1::args.shard[1]]
        if args.command == 'run':
            elaborate_all(units, args.state.resolve(), args.jobs, args.mem_mib or census.load('par').memory_budget_mib())
        found = failures_of(units, args.state)
        metadata = sum(r.get('generated') == 'selected' and r['certificate'] is None
                       for _, records in results for r in records.values())
        print_report(units, args.state, found, metadata, len(selected))
        pinned = census.read_failures()
        if args.command == 'update':
            if missing := sum(read_result(args.state, unit.key) is None for unit in units):
                raise census.Error(f'{missing} units have no result yet (certificate_check.py run)')
            census.write_failures(update(found, pinned, args.accept_rise))
            return 0
        whole = set() if args.shard else {census.key_of(t) for t in selected}
        messages = compare(found, pinned, whole)
        if not args.only and not args.shard:
            messages += [f'{key}: no such translation; take it out of {PIN.name}'
                         for key in sorted({key for key, _ in pinned} - whole)]
        for message in messages:
            print(f'certificate-check: {message}')
        return 1 if messages else 0
    except (census.Error, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f'certificate-check: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
