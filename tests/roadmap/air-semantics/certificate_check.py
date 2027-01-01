#!/usr/bin/env python3
"""Does Lean accept the certificates that the census counts? (V02, docs/air-semantics.md §Checked certificates)

    certificate_check.py run    [--shard I/N] [--only TEXT] [--jobs N] [--mem-mib M] [--unit-mib M]
                               [--state DIR]
    certificate_check.py report [--only TEXT] [--state DIR]        the results so far, nothing elaborated
    certificate_check.py update [--accept-rise] [--state DIR]      write certificate-failures.json

The translations are the census's (census.py `translations`), with its option sets and, where the
translator rejects a program, its closures of single functions. For each one with a certificate the
translator writes the generated module and the certificate; Lean compiles the module, elaborates the
certificate and then reads the axioms of every theorem of it (`AUDIT`). A function is checked when all
theorems named for it are there and rest on Lean's three standard axioms only: a theorem whose proof
fails rests on `sorryAx`, and so does every theorem that uses it. Anything else that Lean rejects
without such a theorem fails all functions of the certificate.

A large certificate is elaborated in parts (`Command`, `cuts`), one Lean process after the other: a part imports
the one before it, which Lean has written with its failed theorems, and repeats the commands whose effect ends
with a file (`repeated`). The cuts are made by the weight of the text (`PART_WEIGHT`), where the theorems of
another function begin if there is such a place near the middle. A part above the limits of one process
(`TIMEOUT_S`, `MEMORY_MIB`) is cut again: the command that it had reached is alone, what is before it is halved.
A theorem that alone is above them is left out: it has no axiom report, so its function fails, and a theorem that
uses it does not elaborate. A definition that is fails the whole certificate. The last part audits the theorems of
all parts.

Equal pairs of a module and a certificate are one unit, elaborated once. A result is kept in the
state directory (default .lake/certificate-check) under the hash of the pair, the sources of the
library and model modules that it imports, the toolchain and the lakefile (scripts/lean-deps.py `input_key`), so
a stopped run goes on where it was and the shards of several hosts are merged by copying their files
together. The functions of a unit without a result (its process was killed) fail; a next run takes it again.

The proofs of a module with a recursive declaration group need Lean's metadata of it. The census takes the
generator's choice of functions there; here the translator compiles the module (scripts/certificate-query.py), and the
state directory keeps the certificate. A function that the census counts has a certificate here, or the run fails.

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
import threading
import time
import tomllib
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402

ROOT = census.ROOT
PIN = census.FAILURES
STATE = ROOT / '.lake/certificate-check'
NAMESPACE, GEN, CERT, PARTS = 'Census', 'CertGen', 'Cert', 'CertPart'
UNCLASSIFIED = 'unclassified'
# The limits of one Lean process: a part above them is stopped and cut again.
TIMEOUT_S, MEMORY_MIB = 1800, 12000
# What one process takes of a certificate at first: characters, those of theorems ten times. (Measured: 1.5 s for
# 1000 characters of theorems and 15 ms for those of quoted functions, whose memory is what counts.)
PART_WEIGHT, THEOREM_WEIGHT = 2_000_000, 10
# One declaration after the other: asynchronous proofs wait for the kernel in memory, all at once in a large certificate.
SEQUENTIAL = '-DElab.async=false'
MARKER = 'AIR2LEAN_CERTIFICATE_AXIOMS:'
STANDARD_AXIOMS = frozenset(('Classical.choice', 'Quot.sound', 'propext'))
# The end of the last part: every theorem of the parts with its axioms, read from the environment that holds them all
# (a file with an error gives no module to import, so this is in the file). `Lean.collectAxioms` walks the file's
# declarations again for each theorem, which takes longer than the certificate for one of 1500. Here a theorem passes
# over what an earlier one has reached (`seen`), if that rests on the standard axioms only; so a theorem's list may
# have a standard axiom that only an earlier one uses. The declarations of the imported parts are walked as the
# file's own are, not looked up in what Lean exported for them.
AUDIT = f'''
open Lean in
def certificatePart (module : Name) : Bool := module.toString.startsWith "{PARTS}"

open Lean in
partial def certificateAudit (env : Environment) (todo : Array Name) (seen axioms : NameSet) : MetaM (NameSet × NameSet) := do
  if todo.isEmpty then return (seen, axioms)
  let name := todo.back!
  let todo := todo.pop
  if seen.contains name then return ← certificateAudit env todo seen axioms
  let seen := seen.insert name
  unless (env.getModuleIdxFor? name).all (certificatePart env.header.moduleNames[·]!) do
    return ← certificateAudit env todo seen ((← collectAxioms name).foldl .insert axioms)
  let some info := env.checked.get.find? name | certificateAudit env todo seen axioms
  let axioms := if info matches .axiomInfo _ then axioms.insert name else axioms
  let constructors := if let .inductInfo value := info then value.ctors.toArray else #[]
  let value := ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  certificateAudit env (todo ++ info.type.getUsedConstants ++ value ++ constructors) seen axioms

open Lean in
run_meta do
  let standard := #[{', '.join('`' + name for name in sorted(STANDARD_AXIOMS))}]
  let env ← getEnv
  let mut (seen, axioms) : NameSet × NameSet := (.empty, .empty)
  let mut found : Array (String × Json) := #[]
  let mut names := env.constants.map₂.toList.toArray.map (·.1)
  for name in env.header.moduleNames, data in env.header.moduleData do
    if certificatePart name then names := names ++ data.constNames
  for name in names do
    if (env.checked.get.find? name) matches some (.thmInfo _) then
      let (reached, used) ← certificateAudit env #[name] seen axioms
      if used.toList.all standard.contains then (seen, axioms) := (reached, used)
      found := found.push (((privateToUserName? name).getD name).toString (escape := false),
        toJson (used.toList.map (·.toString)))
  IO.println ("{MARKER}" ++ (Json.mkObj found.toList).compress)
'''
# Before each command of a part: how far it came, if it is stopped.
REACHED = 'run_cmd _root_.IO.FS.writeFile {path} "{index}"'
# The end of another part: its module, which Lean itself (`-o`) does not write for a file with an error.
WRITE = '\nrun_meta _root_.Lean.writeModule (← _root_.Lean.MonadEnv.getEnv) {path}\n'
# The memory of one compilation of a module for its metadata (`Certificates.texts`; measured: 1.7 GB).
COMPILER_MIB = 2500
# In a unit's directory: what a pass of `elaborate_all` with a smaller limit left, for the next one.
LEFT = 'left.json'


@dataclasses.dataclass
class Unit:
    """A generated module and its certificate (`texts`, compressed: 750 MB for all units), with the
    functions counted for it: `(translation, AIR file, function name)`."""
    texts: bytes
    size: int  # of the certificate
    users: list = dataclasses.field(default_factory=list)
    key: str = ''
    found: dict = None

    @classmethod
    def of(cls, gen, cert):
        return cls(zlib.compress(json.dumps([gen, cert]).encode(), 1), len(cert))

    def write(self, directory):
        for path, text in zip(files_of(directory), json.loads(zlib.decompress(self.texts))):
            path.write_text(text)

    @property
    def cert(self):
        return json.loads(zlib.decompress(self.texts))[1]

    def verdict(self, state):
        if self.found is None:
            self.found = verdict(self.cert, read_result(state, self.key))
        return self.found


def files_of(directory):
    """The generated module and the certificate in a unit's directory."""
    return directory / f'{GEN}.lean', directory / f'{CERT}.lean'


class Certificates(census.Census):
    """The census, which also writes the certificate of each accepted program with one. A record of a
    certified function gets `unit`, the certificate that it is in."""
    def __init__(self, binary, state, mem_mib=COMPILER_MIB):
        super().__init__(binary)
        self.units, self.kept = {}, state / 'certificates'
        self.version = hashlib.sha256(Path(binary).read_bytes()).hexdigest()
        self.compilers = threading.Semaphore(max(1, mem_mib // COMPILER_MIB))
        self.making = defaultdict(threading.Lock)  # of a kept certificate: programs are alike in several translations

    def accepted(self, air, args, work):
        records = super().accepted(air, args, work)
        certified = [r for r in (records or {}).values() if r['certificate'] is None]
        if certified:
            texts = self.texts(air, args, work, certified[0]['generated'] == 'built')
            named = {name for name, _ in stems(texts[1])}
            if named != {r['name'] for r in certified}:
                raise census.Error(f'{air}: the census and the certificate name other functions: '
                                   f"{sorted(named ^ {r['name'] for r in certified})}")
            digest = hashlib.sha256(json.dumps(texts).encode()).hexdigest()
            if digest not in self.units:
                self.units[digest] = Unit.of(*texts)
            for record in certified:
                record['unit'] = digest
        return records

    def texts(self, air, args, work, alone):
        """The generated module and the certificate of `air`. Not `alone`: the translator compiles the module for it,
        which takes a minute, so the two are kept by what decides them."""
        if alone:
            return self.translate(air, args, work)
        digest = hashlib.sha256(self.version.encode())
        for path in sorted(air.iterdir()):
            digest.update(f'{path.name}\0{path.read_text()}\0'.encode())
        for arg in args:
            path = ROOT / arg.removeprefix('@')
            digest.update(f'{arg}\0{path.read_text() if path.is_file() else ""}\0'.encode())
        digest.update((ROOT / 'scripts/certificate-query.py').read_bytes())
        digest.update(census.load('lean-deps').input_key(str(work / 'Gen.lean'), toolchain(), {}).encode())
        kept = self.kept / f'{digest.hexdigest()}.json'
        with self.making[kept]:
            if not kept.is_file():
                with self.compilers:
                    text = json.dumps(self.translate(air, args, work))
                write_whole(kept, text)
        return json.loads(kept.read_text())

    def translate(self, air, args, work):
        gen, cert = files_of(work)
        run = self.run(air, '-o', gen, '--namespace', NAMESPACE, *args,
                       '--air-certificate', cert, '--air-certificate-import', GEN)
        if run.returncode:
            raise census.Error(f'{air}: the census counts a certificate, but: {run.stderr.strip()[:300]}')
        return [gen.read_text(), cert.read_text()]


def toolchain():
    return b''.join((ROOT / name).read_bytes() for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'))


def write_whole(path, text):
    """Write a file of the state directory, which another process never sees half written."""
    path.parent.mkdir(parents=True, exist_ok=True)
    partial = path.with_suffix(f'.{os.getpid()}')
    partial.write_text(text)
    partial.replace(path)


def stems(cert):
    """`(function, its stem in the names of the theorems)` of each certified function."""
    return re.findall(r'^/-- The decoded canonical AIR of `(.*)` in the original program\. -/\n'
                      r'def air_(\w+) : ', cert, re.M)


def theorems(cert):
    """`(line, name)` of each theorem of a certificate."""
    return [(n, m[1]) for n, text in enumerate(cert.split('\n'), 1)
            if (m := re.match(r'(?:@\[[^]]*\] ?)?(?:private )?theorem ([^\s:({\[]+)', text))]


def owner(functions, name):
    """The function that a theorem or definition of a certificate is named for: the one with the longest stem in the
    name. `functions`: `{function: stem}`."""
    own = name.removeprefix('completeHelpers.')
    names = {own, re.sub('^(?:air|lookup|tick|policy|entry|frame)_', '', own)}
    return max((function for function, stem in functions.items()
                if any(n == stem or n.startswith((f'{stem}_', f'{stem}.')) for n in names)),
               key=lambda function: len(functions[function]), default=None)


def verdict(cert, result):
    """`{function: failing theorems}` of a certificate, `[]` for a checked function. `result`:
    `elaborate`'s record, or None for a unit without one."""
    functions = dict(stems(cert))
    if result is None:
        return {name: ['(no result: stopped, or never run)'] for name in functions}
    if result['stopped']:
        return {name: [f"(stopped: {result['stopped']})"] for name in functions}
    if result['module']:
        return {name: ['(the generated module does not compile)'] for name in functions}
    if result['axioms'] is None:
        return {name: ['(no axiom report)'] for name in functions}
    prefix = f'{NAMESPACE}.AirCert.'
    declared = [name for _, name in theorems(cert)]
    bad = {name for name in declared
           if (axioms := result['axioms'].get(prefix + name)) is None or not STANDARD_AXIOMS.issuperset(axioms)}
    if not declared or (result['errors'] or result['status']) and not bad:
        where = sorted({declaration(cert, line) for line, _ in result['errors']})
        return {name: [f"(an error outside every theorem: {', '.join(where)})"] for name in functions}
    out, owned = {name: [] for name in functions}, defaultdict(set)
    for theorem in declared:
        if (name := owner(functions, theorem)) is not None:
            owned[name].add(theorem.removeprefix('completeHelpers.').partition(functions[name])[2])
            if theorem in bad:
                reason = result['left_out'].get(theorem)
                out[name].append(f'{theorem} ({reason})' if reason else theorem)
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


@dataclasses.dataclass(frozen=True)
class Command:
    """A command of a certificate with the comments and the `… in` lines before it. The generator starts each in
    the first column, where no later line of it starts with a keyword (`KEYWORD`)."""
    line: int  # the first one in the certificate
    text: str
    attributes: str
    keyword: str
    rest: str  # after the keyword, in its line

    @property
    def name(self):
        """The name that it declares, or the first one to which it gives an attribute."""
        found = re.match(r'(?:\[[^]]*\] *)?([^\s:({\[]+)', self.rest)
        return found[1] if found else ''

    @property
    def weight(self):
        return len(self.text) * (THEOREM_WEIGHT if self.keyword == 'theorem' else 1)

    def repeated(self):
        """What a later part repeats of it: its effect on the rest of its file."""
        if self.keyword in ('namespace', 'section', 'open', 'variable', 'set_option') \
                or self.keyword == 'attribute' and self.rest.startswith(('[local ', '[-')):
            return self.text
        return f'attribute {self.attributes} {self.name}' if self.attributes.startswith('[local ') else None


KEYWORD = re.compile(r'(?:@(\[[^]]*\]) ?)?(?:private |noncomputable )*'
                     r'(theorem|def|abbrev|instance|attribute|set_option|namespace|section|open|variable|end|import|seal)\b ?(.*)')


def commands(cert):
    """The commands of a certificate, in order: their texts are the whole of it. Comments at its end belong to the last."""
    out, lines, start, head, comment = [], [], 1, None, False

    def close():
        nonlocal lines, start, head
        out.append(Command(start, '\n'.join(lines), head[1] or '', head[2], head[3]))
        start, lines, head = start + len(lines), [], None
    for line in cert.split('\n'):
        match = None if comment else KEYWORD.match(line)
        if head and (match or line.startswith(('/-', '--')) and not comment):
            close()
        comment = (comment or line.startswith('/-')) and '-/' not in line
        if match and not line.endswith(' in'):
            head = match
        lines.append(line)
    if head is not None:
        close()
    elif out and not re.sub(r'/-.*?-/|--[^\n]*', '', '\n'.join(lines), flags=re.S).strip():
        out[-1] = dataclasses.replace(out[-1], text='\n'.join([out[-1].text, *lines]))
    else:
        raise census.Error(f'line {start} of the certificate begins no command')
    return out


def halves(items, first, last, owners):
    """Where to cut `items[first:last]`: near the middle of its weight, before a command of another function if
    there is one in the middle half."""
    weights = [c.weight for c in items[first:last]]
    total, before, places = sum(weights), 0, []
    for index, weight in enumerate(weights[:-1], first + 1):
        before += weight
        places.append((2 * abs(2 * before - total) > total or owners[index] == owners[index - 1],
                       abs(2 * before - total), index))
    return min(places)[2]


def cuts(cert, limit):
    """`(commands, the function of each, the first parts)` of a certificate: ranges of its commands after the imports,
    each of at most the weight `limit` or one command."""
    items, functions = commands(cert), dict(stems(cert))
    owners = [owner(functions, command.name) for command in items]

    def cut(first, last):
        if last - first < 2 or sum(c.weight for c in items[first:last]) <= limit:
            return [(first, last)]
        middle = halves(items, first, last, owners)
        return cut(first, middle) + cut(middle, last)
    return items, owners, cut(next(i for i, c in enumerate(items) if c.keyword != 'import'), len(items))


def mark(reached, index):
    """The command that notes in the file `reached` that the one at `index` comes next. JSON's escapes are Lean's."""
    return REACHED.format(path=json.dumps(str(reached)), index=index)


def part_text(items, first, last, previous, reached, end):
    """`(text, the certificate's line of each of its lines)` of the part `items[first:last]` after the module
    `previous`, if any, with its progress in the file `reached`. A later part sees no `private` theorem, so a part
    declares it as a public one."""
    scopes = [[]]
    for command in items[:first]:
        if command.keyword == 'end':
            scopes.pop()
        elif command.keyword in ('namespace', 'section'):
            scopes.append([])
        if text := command.repeated():
            scopes[-1].append((command.line, text))
    chunks = [(c.line, c.text) for c in items if c.keyword == 'import'] + [(0, f'import {previous}')] * bool(previous)
    chunks += [chunk for scope in scopes for chunk in scope]
    for index, command in enumerate(items[first:last], first):
        chunks += [(command.line, mark(reached, index)),
                   (command.line, re.sub(r'^private theorem ', 'theorem ', command.text, flags=re.M))]
    lines = [(line + n if line else 0, text) for line, chunk in chunks for n, text in enumerate(chunk.split('\n'))]
    lines += [(items[-1].line, text) for text in end.split('\n')]
    return '\n'.join(text for _, text in lines), [line for line, _ in lines]


def lean(directory, limit_mib, *args):
    """`(status, errors, other output, reason to stop it, seconds)` of Lean on `args`."""
    started = time.monotonic()
    path = os.pathsep.join(filter(None, [str(directory), os.environ.get('LEAN_PATH')]))
    stopped = None
    # `AIR2LEAN_LEAN_BIN`: the toolchain's own binary, which `lake env` names.
    # `replace`: the output of a stopped process may end within a character.
    with tempfile.TemporaryFile('w+', errors='replace') as out, tempfile.TemporaryFile('w+', errors='replace') as err:
        run = subprocess.Popen([os.environ['AIR2LEAN_LEAN_BIN'], '--json', f'--root={directory}', *map(str, args)],
                               env=dict(os.environ, LEAN_PATH=path), stdout=out, stderr=err)
        while run.poll() is None:
            rss = subprocess.run(['ps', '-o', 'rss=', '-p', str(run.pid)], capture_output=True, text=True).stdout
            if int(rss.strip() or 0) >> 10 > limit_mib:
                stopped = f'more than {limit_mib} MiB'
            elif time.monotonic() - started > TIMEOUT_S:
                stopped = f'more than {TIMEOUT_S} s'
            if stopped:
                run.kill()
            try:
                run.wait(1)
            except subprocess.TimeoutExpired:
                pass
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read(), err.read()
    errors, rest = [], []
    for text in stdout.splitlines():
        try:
            message = json.loads(text)
        except ValueError:
            rest.append(text)
            continue
        if message.get('severity') == 'error':
            errors.append([message['pos']['line'], message['data'][:1500]])
        else:
            rest.append(str(message.get('data', '')))
    if run.returncode and not errors:
        errors.append([0, f'status {run.returncode}: {stderr[-1500:]}'])
    return run.returncode, errors, rest, stopped, round(time.monotonic() - started, 1)


def peak():
    """The memory of the largest process so far, in MiB."""
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss >> (20 if sys.platform == 'darwin' else 10)


def elaborate(directory, output, limit_mib=MEMORY_MIB, part_weight=PART_WEIGHT):
    """Elaborate the unit in `directory` and write its result; none when another process killed Lean, or when it
    needs more than a `limit_mib` below `MEMORY_MIB`: `elaborate_all` then repeats the call with more, which goes on
    from the parts that are there."""
    gen, cert = files_of(directory)
    result = dict(module=[], errors=[], axioms=None, left_out={}, parts=[], gen_s=0, gen_mib=0, cert_s=0, mib=0)
    status, stopped = 0, None
    if not (directory / LEFT).is_file():
        status, errors, _, stopped, seconds = lean(directory, limit_mib, '-o', gen.with_suffix('.olean'), gen)
        result.update(module=errors, gen_s=seconds, gen_mib=peak())
    if not status:
        status, stopped = elaborate_parts(directory, cert.read_text(), limit_mib, part_weight, result)
    result.update(status=status, stopped=stopped, mib=max(result['mib'], peak()))
    if stopped and 'MiB' in stopped and limit_mib < MEMORY_MIB:
        return 0
    if status not in (0, 1) and not stopped:
        print(f'certificate-check: Lean ended with status {status}: {result["errors"][-1:]}', file=sys.stderr)
        return 1
    write_whole(output, json.dumps(result))
    return 0


def elaborate_parts(directory, text, limit_mib, part_weight, result):
    """Elaborate a certificate part by part into `result`; `(status, reason to stop)`, where status 1 is for an error
    in any part. `result['parts']`: the first line, the number of commands, the seconds and the reason to stop of
    each process. Each part goes on from the modules that are there, so what is left out is in no later one."""
    items, owners, ranges = cuts(text, part_weight)
    reached, left = directory / 'reached', directory / LEFT
    todo, previous, worst = ranges[::-1], '', 0
    if left.is_file():
        kept, todo, previous, worst = json.loads(left.read_text())
        result.update(kept)
    while todo:
        first, last = todo.pop()
        name = f"{PARTS}{len(result['parts'])}"
        path = directory / f'{name}.lean'
        module = path.with_suffix('.olean')
        module.unlink(missing_ok=True)  # of a pass that was killed
        reached.write_text(str(first))
        end = WRITE.format(path=json.dumps(str(module))) if todo else mark(reached, last) + AUDIT
        source, lines = part_text(items, first, last, previous, reached, end)
        path.write_text(source)
        status, errors, rest, stopped, seconds = lean(directory, limit_mib, SEQUENTIAL, path)
        result['parts'].append([items[first].line if first < last else 0, last - first, seconds, stopped])
        result['cert_s'] = round(result['cert_s'] + seconds, 1)
        at = int(reached.read_text() or first)  # empty: stopped while it wrote
        if stopped and at == last > first:  # in the audit, which then has a process of its own
            todo += [(last, last), (first, last)]
            continue
        if stopped and last - first > 1:
            # What is before it was just below the limit: in one process it would be stopped again, one command earlier.
            middle = halves(items, first, at, owners) if at - first > 1 else first
            todo += [part for part in ((at + 1, last), (at, at + 1), (middle, at), (first, middle)) if part[0] < part[1]]
            continue
        if stopped:
            if limit_mib < MEMORY_MIB and 'MiB' in stopped:
                left.write_text(json.dumps([result | {'mib': peak()}, [*todo, (first, last)], previous, worst]))
                return status, stopped
            if first == last or items[first].keyword != 'theorem':
                return status, stopped
            result['left_out'][items[first].name] = stopped
            if not todo:  # the audit is still to come
                todo.append((last, last))
            continue
        result['errors'] += [[lines[min(line, len(lines)) - 1] if line else 0, message] for line, message in errors]
        if status not in (0, 1):
            return status, None
        worst = max(worst, status)
        if todo:
            previous = name
        else:
            reports = [text[len(MARKER):] for text in rest if text.startswith(MARKER)]
            result['axioms'] = json.loads(reports[0]) if len(reports) == 1 else None
    return worst, None


def read_result(state, key):
    path = state / f'{key}.json'
    return json.loads(path.read_text()) if path.is_file() else None


def model_places(translations, package=ROOT / 'tests/roadmap'):
    """The directories that hold the modules of model registries (`model_modules`): those of the registries of
    `translations`, those of the proof-fixture package's libraries, and the repository."""
    registries = {arg for t in translations for arg in census.split_args(t.args, {'--model-registry': 1})[0][1::2]}
    libraries = tomllib.loads((package / 'lakefile.toml').read_text())['lean_lib']
    return sorted({(ROOT / arg.removeprefix('@')).resolve().parent for arg in registries}
                  | {(package / lib.get('srcDir', '.')).resolve() for lib in libraries} | {ROOT})


def model_modules(files, places):
    """The modules that `files` import from outside the library: the models that a registry names
    (docs/external-models.md) and their own such imports. `[(module, its place)]`, imported ones first."""
    deps = census.load('lean-deps')
    known, out = deps.lib_roots() | deps.BUILTIN | {GEN}, {}

    def visit(path):
        for module in sorted(deps.imports(path)):
            if module.split('.')[0] not in known and module not in out:
                found = [place for place in places if module_file(place, module).is_file()]
                if len(found) != 1:
                    raise census.Error(f'{path.name} imports {module}, which has {len(found)} sources')
                visit(module_file(found[0], module))
                out[module] = found[0]
    for path in files:
        visit(path)
    return list(out.items())


def module_file(place, module):
    return place.joinpath(*module.split('.')).with_suffix('.lean')


def key_of(unit, work, places, toolchain, memo):
    """The name of the unit's result: its texts, its first parts, the library and model sources below them, the
    toolchain."""
    deps = census.load('lean-deps')
    ranges = cuts(unit.cert, PART_WEIGHT)[2]
    digest = hashlib.sha256(f'{AUDIT}{REACHED}{WRITE}{TIMEOUT_S} {MEMORY_MIB} {ranges}'.encode())
    unit.write(work)
    files = files_of(work)
    for path in (*files, *(module_file(place, module) for module, place in model_modules(files, places))):
        digest.update(deps.input_key(str(path), toolchain, memo).encode())
    return digest.hexdigest()


def collect(selected, binary, state, mem_mib):
    """The records of the census over `selected`, and the units by key, with at most `mem_mib` for Lean's compiler."""
    certificates = Certificates(binary, state, mem_mib)
    with ThreadPoolExecutor(min(8, census.load('par').cpu_count())) as pool:
        results = list(zip(selected, pool.map(certificates.functions, selected)))
    units = units_of(results, certificates.units)
    version, memo, places = toolchain(), {}, model_places(selected)
    with tempfile.TemporaryDirectory(prefix='air2lean-certificate-key.') as tmp:
        for unit in units:
            unit.key = key_of(unit, Path(tmp), places, version, memo)
    return results, sorted(units, key=lambda unit: unit.key)


def units_of(results, units):
    """The units with a function of `results`, each with its `users`. Each function with a certificate is in one. (A
    closure whose certificate leaves out the function it is made for gives a unit without users.)"""
    for translation, records in results:
        for file, record in sorted(records.items()):
            if 'rejected' not in record and record['certificate'] is None:
                if record.get('unit') not in units:
                    raise census.Error(f'{census.key_of(translation)}: {file}: the census counts a certificate that '
                                       'was not collected')
                units[record['unit']].users.append((translation, file, record['name']))
    return [unit for unit in units.values() if unit.users]


def estimate_mib(unit):
    """The memory of a unit in the first pass of `elaborate_all`: its request (`--mem-mib` bounds the sum of the
    running ones) and its limit. (Measured: 2400 MiB for the parts of 200 kB, 4800 for those of 3 MB.)"""
    return min(MEMORY_MIB, 3000 + min(unit.size // 280, 1500) + min(unit.size // 1500, 1500))


def lean_env():
    """The environment of `elaborate`: the built library, and the toolchain's own `lean`."""
    def lake(*command):
        return subprocess.run(['lake', 'env', *command], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    paths = [str((ROOT / p).resolve()) for p in lake('printenv', 'LEAN_PATH').split(os.pathsep) if p]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(paths), AIR2LEAN_LEAN_BIN=f"{lake('lean', '--print-prefix')}/bin/lean")


def command_of(directory, output, *limits):
    return [sys.executable, '-B', str(Path(__file__).resolve()), 'elaborate', str(directory), str(output), *map(str, limits)]


def elaborate_all(units, state, jobs, mem_mib, unit_mib=MEMORY_MIB):
    """Elaborate the units without a result, small ones first: most functions are in them. Then again those that
    needed more than their estimate (a proof that fails may take several times it), from the command that did, with
    twice that and then with `MEMORY_MIB`. Lake builds the library modules before. Under an elastic build guard each
    elaboration is a part with slots of its own."""
    par, deps, checks = census.load('par'), census.load('lean-deps'), census.load('fixture-checks')
    grant = checks.elastic_grant()
    todo = [unit for unit in units if not (state / f'{unit.key}.json').is_file()]
    print(f'certificate-check: {len(todo)} of {len(units)} units to elaborate', flush=True)
    if not todo:
        return
    env = lean_env()
    state.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='air2lean-certificate-check.') as tmp:
        directories, sources = [], []
        for unit in todo:
            directory = Path(tmp) / unit.key[:16]
            directory.mkdir()
            sources += files_of(directory)
            unit.write(directory)
            directories.append(directory)
        models = model_modules(sources, model_places(translation for unit in todo for translation, _, _ in unit.users))
        sources += [module_file(place, module) for module, place in models]
        roots, imported = deps.lib_roots(), set().union(*(deps.imports(path) for path in sources))
        subprocess.run(['lake', 'build', *sorted(m for m in imported if m.split('.')[0] in roots)], cwd=ROOT,
                       check=True, stdout=sys.stderr)
        # The models of the registries are in no library: Lean compiles them here.
        built = Path(tmp) / 'models'
        env['LEAN_PATH'] = os.pathsep.join((str(built), env['LEAN_PATH']))
        for module, place in models:
            output = module_file(built, module).with_suffix('.olean')
            output.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([env['AIR2LEAN_LEAN_BIN'], f'--root={place}', '-o', str(output), str(module_file(place, module))],
                           env=env, check=True, stdout=sys.stderr)

        def job(unit, directory, output, mib):
            command = command_of(directory, output, mib)
            if grant:  # room for the process that watches Lean
                command = checks.admitted(command, min(mib + 256, checks.GUARD.PROCESS_MIB), grant)
            return par.Job(f'{unit.key[:16]} {unit.users[0][0].label}'[:110], command, cwd=str(ROOT), env=env, mem_mib=mib)

        for limit in (estimate_mib, lambda unit: min(2 * estimate_mib(unit), MEMORY_MIB), lambda unit: MEMORY_MIB):
            work = [(unit, directory, state / f'{unit.key}.json') for unit, directory in zip(todo, directories)
                    if limit(unit) <= unit_mib and not (state / f'{unit.key}.json').is_file()]
            work.sort(key=lambda item: item[0].size)
            par.run([job(*item, limit(item[0])) for item in work], par.workers(jobs), mem_budget_mib=mem_mib,
                    progress=sys.stderr)


def failures_of(units, state):
    """`{(translation key, AIR file): failing theorems}` over the functions of `units`."""
    out = {}
    for unit in units:
        found = unit.verdict(state)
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


def update(found, pinned, accept_rise, undecided=()):
    """The pin's `{cause: {translation: [file]}}` for `found`. A new failure needs `accept_rise`. `undecided`: the
    places in units without a result, which stay as they are."""
    failing = {place for place, bad in found.items() if bad and (place in pinned or place not in undecided)}
    if (new := failing - set(pinned)) and not accept_rise:
        raise census.Error(f'{len(new)} failing functions are not in {PIN.name}, which may only shrink')
    out = defaultdict(lambda: defaultdict(list))
    for key, file in sorted(failing):
        out[pinned.get((key, file), UNCLASSIFIED)][key].append(file)
    return out


def print_report(units, state, found, translations):
    """The failing functions of each unit and the counts, with the measured cost."""
    results = [read_result(state, unit.key) for unit in units]
    for unit, result in zip(units, results):
        bad = {name: theorems for name, theorems in unit.verdict(state).items() if theorems}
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
          f'({len(done)} elaborated) for {len(found)} functions: {ok} checked, {len(found) - ok} failing')
    if done:
        print(f"certificate-check: {sum(r['gen_s'] + r['cert_s'] for r in done) / 3600:.2f} hours of Lean, at most "
              f"{max(r['gen_s'] + r['cert_s'] for r in done):.0f} s and {max(r['mib'] for r in done)} MiB for one")


def shard_of(text):
    index, _, count = text.partition('/')
    if not (index.isdigit() and count.isdigit() and 1 <= int(index) <= int(count)):
        raise argparse.ArgumentTypeError('want I/N with 1 <= I <= N')
    return int(index), int(count)


def in_shard(key, index, count):
    """By the unit's own key: another certificate that changes moves no unit to another shard."""
    return int(key[:12], 16) % count == index - 1


def main(argv=None):
    if argv is None and sys.argv[1:2] == ['elaborate']:
        return elaborate(Path(sys.argv[2]), Path(sys.argv[3]), *map(int, sys.argv[4:]))
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('command', choices=('run', 'report', 'update'))
    parser.add_argument('--translator', type=Path, default=ROOT / '.lake/build/bin/air2lean')
    parser.add_argument('--state', type=Path, default=STATE, help='the directory of the results')
    parser.add_argument('--jobs', type=int, help='processes at once (default: scripts/par.py)')
    parser.add_argument('--mem-mib', type=int, help='memory of the elaborations at once (default: scripts/par.py)')
    parser.add_argument('--unit-mib', type=int, default=MEMORY_MIB,
                        help='on a small host: leave the units that need more than this without a result, for another host')
    parser.add_argument('--shard', type=shard_of, help='I/N: one of N parts of the units, by their keys')
    parser.add_argument('--only', default='', help='translations whose label contains TEXT')
    parser.add_argument('--accept-rise', action='store_true', help='update: pin new failures too')
    args = parser.parse_args(argv)
    if args.command == 'update' and (args.only or args.shard):
        parser.error('update takes every translation')
    try:
        if not args.translator.is_file():
            raise census.Error(f'no translator {args.translator} (lake build air2lean)')
        selected = [t for t in census.translations(census.exports()) if args.only in t.label]
        mem_mib = args.mem_mib or census.load('par').memory_budget_mib()
        _, units = collect(selected, args.translator.resolve(), args.state.resolve(), mem_mib)
        if args.shard:
            units = [unit for unit in units if in_shard(unit.key, *args.shard)]
        if args.command == 'run':
            elaborate_all(units, args.state.resolve(), args.jobs, mem_mib, args.unit_mib)
        found = failures_of(units, args.state)
        print_report(units, args.state, found, len(selected))
        pinned = census.read_failures()
        if args.command == 'update':
            missing = [unit for unit in units if read_result(args.state, unit.key) is None]
            census.write_failures(update(found, pinned, args.accept_rise, failures_of(missing, args.state)))
            if missing:
                print(f'certificate-check: {len(missing)} units have no result yet (certificate_check.py run); '
                      f'{PIN.name} names the same functions of them as before')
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
