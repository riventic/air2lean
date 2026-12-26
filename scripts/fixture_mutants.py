"""The runner of a proof fixture's table of Lean mutants (docs/mutation-map.md#tables-of-lean-mutants).

A fixture states its mutants as data, in `tests/roadmap/<fixture>/mutants.py`:

    MUTANTS = {
        'NAME': {
            'group': 'GROUP',       # the CI step that runs it
            'edits': [('Module/Path.lean', 'DEFINITION', BEFORE, AFTER)],
            'fails': 'Module.Name',  # the module that must reject it
            'expect': ['TEXT'],     # optional: each occurs in the build output
        },
    }
    if __name__ == '__main__':
        sys.exit(fixture_mutants.main(__file__, MUTANTS))

    python3 -B tests/roadmap/<fixture>/mutants.py [--group GROUP]... [--only NAME]... [--jobs N] [--list]

Each selected mutant (all of them without a selection; an unknown name or group is an error) is an
independent build of its own: the fixture's sources that `fails` imports, with the edits applied,
judged by `scripts/fixtures.py mutant` (what counts as a rejection is stated there). An edit
replaces BEFORE, which must occur exactly once in its scope (a fifth component N: exactly N times),
by AFTER. The scope is the text of one definition, from its `def` line to the next one's (a
generic instance is named without its `__anon_` hash), or, for None, the whole file.

--jobs N builds N of them at the same time, all within the memory of the enclosing guard. The default is
one, also in a fixture unit: AIR2LEAN_JOBS there is the number of units of the whole run, and a unit that
starts as many Lean processes outgrows its admission and is stopped. Every mutant runs and has its result printed, also after one that was not
rejected; the run then fails and names it. Each rejected mutant is a kill by the fixture's
`check-mutants.sh` (scripts/mutation_kill_log.py).

CI runs one step, so one fixture unit (scripts/fixture-checks.py) with its own admission, per
group. tests/roadmap/fixture-mutants/test_fixture_mutants.py fails unless these steps cover every
mutant of every table exactly once.
"""
from __future__ import annotations

import argparse
import importlib.util
import os
from pathlib import Path
import re
import sys
import tempfile

import mutation_kill_log
import par

ROOT = Path(__file__).resolve().parent.parent
DEF = r'^(?:@\[[^\]\n]*\] )*def '
REQUIRED, OPTIONAL = {'group', 'edits', 'fails'}, {'expect'}


def _lean_imports():
    spec = importlib.util.spec_from_file_location('air2lean_lean_deps', ROOT / 'scripts/lean-deps.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.imports


def problems(table: dict) -> list[str]:
    """What is wrong with the form of TABLE."""
    found = []
    for name, mutant in table.items():
        if not re.fullmatch(r'[A-Za-z0-9_-]+', name):
            found.append(f'{name!r}: not a mutant name')
        if not REQUIRED <= mutant.keys() <= REQUIRED | OPTIONAL:
            found.append(f'{name}: needs {sorted(REQUIRED)}, may have {sorted(OPTIONAL)}, has {sorted(mutant)}')
        elif not mutant['edits']:
            found.append(f'{name}: changes nothing')
    return found


def scope(text: str, definition: str | None) -> tuple[int, int]:
    """The range of DEFINITION in the Lean source TEXT; None: all of it."""
    if definition is None:
        return 0, len(text)
    starts = [m.start() for m in re.finditer(rf'{DEF}{re.escape(definition)}(?:__anon_\w+)?(?=\s)', text, re.M)]
    if len(starts) != 1:
        raise ValueError(f'{definition} is defined {len(starts)} times')
    following = re.compile(DEF, re.M).search(text, starts[0] + 1)
    return starts[0], following.start() if following else len(text)


def edited(text: str, definition: str | None, before: str, after: str, count: int = 1) -> str:
    start, end = scope(text, definition)
    if (found := text.count(before, start, end)) != count:
        raise ValueError(f'the mutated text occurs {found} times in {definition or "the file"}, not {count}: {before!r}')
    if before == after:
        raise ValueError(f'the edit changes nothing: {before!r}')
    return text[:start] + text[start:end].replace(before, after) + text[end:]


def sources(fixture: Path, module: str, imports=None) -> dict[str, str]:
    """Path -> text of MODULE and of the modules of FIXTURE that it imports, directly or not."""
    imports = imports or _lean_imports()
    found, pending = {}, [module]
    while pending:
        path = pending.pop().replace('.', '/') + '.lean'
        if path not in found and (fixture / path).is_file():
            found[path] = (fixture / path).read_text(encoding='utf-8')
            pending += imports(fixture / path)
    return found


def mutated(fixture: Path, mutant: dict, imports=None) -> dict[str, str]:
    """Path -> text of the sources of one mutant; ValueError when an edit does not apply."""
    texts = sources(fixture, mutant['fails'], imports)
    for path, *edit in mutant['edits']:
        if path not in texts:
            raise ValueError(f'{mutant["fails"]} does not import {path}, so the edit cannot reject it')
        try:
            texts[path] = edited(texts[path], *edit)
        except ValueError as error:
            raise ValueError(f'{path}: {error}') from None
    return texts


def run(fixture: Path, table: dict, names: list[str], jobs: int) -> int:
    """Build the mutants NAMES of TABLE; 0 when each was rejected."""
    label, check = fixture.name, fixture / 'check-mutants.sh'
    imports, failed, builds = _lean_imports(), {}, []
    with tempfile.TemporaryDirectory(prefix=f'air2lean-{label}-mutants.', dir=os.environ.get('RUNNER_TEMP')) as work:
        for name in names:
            mutant = table[name]
            try:
                texts = mutated(fixture, mutant, imports)
            except ValueError as error:
                failed[name] = str(error)
                continue
            for path, text in texts.items():
                target = Path(work) / name / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text, encoding='utf-8')
            builds.append(par.Job(name, [
                sys.executable, '-B', str(ROOT / 'scripts/fixtures.py'), 'mutant', name,
                '--src', str(Path(work) / name), '--fails', mutant['fails'],
                *(arg for text in mutant.get('expect', ()) for arg in ('--expect', text))], cwd=str(ROOT)))
        stats: list = []
        statuses = par.run(builds, par.workers(jobs, count=len(builds)), stats=stats)
    for job, status, used in zip(builds, statuses, stats, strict=True):
        cost = f'{used["elapsed_s"]:.0f} s, {used["peak_rss_kib"] // 1024} MiB'
        if status:
            failed[job.name] = f'not rejected by {table[job.name]["fails"]} as required (exit {status}, {cost}; output above)'
        else:
            print(f'{label} mutant {job.name}: rejected ({table[job.name]["fails"]} fails for it; {cost})')
            mutation_kill_log.killed((fixture / 'mutants.py').relative_to(ROOT).as_posix(), job.name,
                                     check.relative_to(ROOT).as_posix())
    sys.stdout.flush()
    for name, reason in failed.items():
        print(f'{label} mutant {name}: FAILED: {reason}', file=sys.stderr)
    print(f'{label} mutants: {len(names) - len(failed)} of {len(names)} rejected')
    return 1 if failed else 0


def main(file: str, table: dict, argv: list[str] | None = None) -> int:
    fixture = Path(file).resolve().parent
    groups = sorted({mutant.get('group') for mutant in table.values()}, key=str)
    parser = argparse.ArgumentParser(description=f'The Lean mutants of {fixture.name} (scripts/fixture_mutants.py).')
    parser.add_argument('--group', action='append', default=[], help=f'one of {", ".join(map(str, groups))}')
    parser.add_argument('--only', action='append', default=[], metavar='NAME')
    parser.add_argument('--jobs', type=int, default=1, help='mutants built at the same time (default: 1)')
    parser.add_argument('--list', action='store_true', help='print the selected mutants with their groups')
    args = parser.parse_args(argv)
    if found := problems(table):
        parser.error('; '.join(found))
    if unknown := sorted(set(args.group) - set(groups)):
        parser.error(f'unknown groups: {", ".join(unknown)}')
    if unknown := sorted(set(args.only) - table.keys()):
        parser.error(f'unknown mutants: {", ".join(unknown)}')
    if args.jobs < 1:
        parser.error('--jobs needs a positive number')
    names = [name for name, mutant in table.items()
             if not (args.group or args.only) or mutant['group'] in args.group or name in args.only]
    if args.list:
        print('\n'.join(f'{table[name]["group"]} {name}' for name in names))
        return 0
    return run(fixture, table, names, args.jobs)
