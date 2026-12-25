#!/usr/bin/env python3
"""Which checks of a CI step no other local gate runs: they are units of the full build.

    python3 -B scripts/ci_steps.py      every workflow step with such a check, and where it runs

CI does not gate merges (CLAUDE.md, Workflow), so a check that only a workflow step runs can stay
red on main unnoticed: tests/roadmap/error-storage/Qualifier.lean did from 2026-12-24 (#1421). The
full build therefore runs every such step as a unit of scripts/fixture-checks.py (docs/ci.md#full-build).
Nothing lists them. `unchecked(run)` reads the commands of a step's script and drops the ones that
the other local gates run, read from those gates' sources:

- scripts/preflight.sh names the same file with the same first argument, or is the file;
- scripts/regen.py (main health's `scripts/regen.sh`) runs it so: the checks of the whole-tree
  generated files, which are stale in a checkout until that run makes them;
- it is a test of scripts/unit-tests.py;
- it only elaborates Lean (`lake build`, `lake env lean FILE`) of the checkout, which the full build
  does. A file run with `lean --run` is elaborated there but not run, and after a `cd` the step
  elaborates another tree (a check tree with another version's translations): both are kept.

An inline `python3 -` program judges what the step made, so it is kept too. Any other command that
names no file of tests/ or scripts/ checks nothing of this repository's, and the ones in `HELPERS`
give no verdict on it. A step is a unit on the kind of host its job runs on
(`local`); this script names each step's host, and tests/roadmap/fixture-checks/test_ci_steps.py
fails for a step that would be a unit on no host.

A step that reads what an earlier step of its job wrote (a name under runner.temp or
.lake/check-reports, `state`) cannot run alone: `joined` makes one unit of such steps, in the
workflow's order. Each runs in a shell of its own, also after an earlier one failed.
"""
from __future__ import annotations

import functools
import importlib.util
from pathlib import Path
import re
import shlex
import sys

ROOT = Path(__file__).resolve().parent.parent

COMMAND = re.compile(
    r'python3(?: -[A-Za-z]+)* -m unittest discover -s (?P<directory>[\w/.-]+)'
    r'|lake env lean(?P<options>(?: -[Ro] \S+)*(?: --run)?) "?(?P<lean>[\w${}*/.-]+)'
    r'|(?P<build>lake build[^|;&<>\n]*?)(?=\s*(?:\d?[|;&<>]|$))|(?P<inline>python3(?: -[A-Za-z]+)* -(?=\s))|^\s*(?P<cd>cd) '
    r'|(?<![\w/.-])(?P<file>(?:tests|scripts)/[\w${}*/.-]+\.(?:py|sh))"?(?P<arguments>[^|;&<>\n]*)', re.M)
REGEN = re.compile(r"\[PY, (?:'-B', )?'(scripts/[\w/.-]+)'(?:, '([^']*)')?")
STATE = re.compile(r'(?:@RUNNER_TEMP@|\$\{?RUNNER_TEMP\}?)"?/(?!host-zig)([\w.-]+)|(\.lake/check-reports/[\w.-]+)')
GATES = {'scripts/preflight.sh', 'scripts/full-build.sh', 'scripts/unit-tests.py'}

# Commands that give no verdict on the tree: they prepare or record for the check beside them.
HELPERS = {
    'scripts/check-tree.py': 'makes a check tree',
    'scripts/ci-cache.py': 'cache keys of a CI job',
    'scripts/ci-reuse.py': "a CI job's restricted checkout and recorded result",
    'scripts/generated.py': 'makes or installs the whole-tree generated files (their checks: `regen`)',
    'scripts/lean-deps.py': 'builds the imports of the Lean file that runs next',
    'scripts/local-ci-steps.py': 'prunes the Lake cache of a CI job',
    'scripts/mutation_kill_log.py': 'records the kills of the run before it',
}


def load(name: str, path: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(ROOT / 'scripts'))
    try:
        spec.loader.exec_module(module)
    finally:
        sys.path.pop(0)
    return module


def commands(script: str) -> list[re.Match]:
    """The commands of a shell script that run a file of tests/ or scripts/, Lean or an inline
    Python program, and its `cd`s."""
    script = re.sub(r'\\\n\s*', ' ', script)
    script = re.sub(r"<<-?'?(\w+)'?\n.*?^\s*\1$", '', script, flags=re.S | re.M)  # here-documents
    script = re.sub(r'^\s*#.*$', '', script, flags=re.M)
    return list(COMMAND.finditer(script))


def key(command: re.Match) -> tuple[str, str]:
    """A command's file and first argument (its subcommand or mode)."""
    return command['file'], (command['arguments'].split() or [''])[0]


@functools.cache
def preflight() -> tuple[set[tuple[str, str]], set[str]]:
    """What scripts/preflight.sh runs: the `key`s of its files, and its unittest directories."""
    found = commands((ROOT / 'scripts/preflight.sh').read_text(encoding='utf-8'))
    return {key(c) for c in found if c['file']}, {c['directory'] for c in found if c['directory']}


@functools.cache
def regen() -> set[tuple[str, str]]:
    """The `key`s of the commands of scripts/regen.py."""
    return set(REGEN.findall((ROOT / 'scripts/regen.py').read_text(encoding='utf-8')))


@functools.cache
def unit_tests() -> dict[str, bool]:
    """The tests of scripts/unit-tests.py: does the whole test run there (or only its --self-test)?"""
    tests = load('air2lean_unit_tests', 'scripts/unit-tests.py')
    return {path: tests.OUTSIDE.get(path) is None
            for path in tests.discover() if tests.OUTSIDE.get(path) in (None, tests.SELF_TEST)}


def covered(command: re.Match, checkout: bool = True) -> bool:
    """Does another gate run COMMAND? CHECKOUT: it runs in the checkout, not in another tree."""
    if command['lean'] or command['build']:
        return checkout and '--run' not in (command['options'] or '')
    if command['inline']:
        return False
    files, directories = preflight()
    if directory := command['directory']:
        tests = [str(p.relative_to(ROOT)) for p in (ROOT / directory).glob('test*.py')]
        return directory in directories or bool(tests) and all(unit_tests().get(test) for test in tests)
    file, first = key(command)
    return file in HELPERS or file in GATES or unit_tests().get(file) is True or \
        (file, first) in files | regen() or file in unit_tests() and first == '--self-test'


def unchecked(script: str) -> list[str]:
    """SCRIPT's checks that no other local gate runs: their files, or the command of one without."""
    found, checkout = set(), True
    for c in commands(script):
        if c['cd']:
            checkout = False
        elif not covered(c, checkout):
            found.add(c['lean'] or c['directory'] or c['file'] or c[0].strip())
    return sorted(found)


def local(script: str, runner: str | None, host: str) -> list[str]:
    """The checks for which a step of a job on RUNNER is a unit on HOST; [] on another host."""
    return unchecked(script) if runner == host else []


def state(run: str, env: dict) -> set[str]:
    """The names a rendered step uses under runner.temp and .lake/check-reports."""
    return {temp or report for text in (run, *env.values()) for temp, report in STATE.findall(text)}


# Where a unit's script records what failed, as NUL-ended records (scripts/fixture-checks.py names
# them at the end of the unit's log).
FAILURES = 'AIR2LEAN_UNIT_FAILURES'
RECORD = '>>"${%s:-/dev/null}"' % FAILURES


def traced(name: str, run: str) -> str:
    """The script RUN of step NAME, recording each command of it that fails."""
    record = 'printf %s "$?" "$BASH_COMMAND" %s' % (
        ' '.join(map(shlex.quote, ('step "%s": exit %s: %s\\0', name))), RECORD)
    return 'trap %s ERR\n%s' % (shlex.quote(record), run)


def joined(units: list[dict]) -> list[dict]:
    """UNITS with the ones of a job row that share state made one unit of that row. A unit without
    'state' (every fixture's) stays as it is."""
    rows: dict[str, list[dict]] = {}
    for unit in units:
        for row in unit['rows'] if unit['state'] else ():
            rows.setdefault(row, []).append(unit)
    groups: dict[tuple[int, ...], tuple[list[dict], list[str]]] = {}
    for row, members in rows.items():
        while members:
            group, names = [members[0]], set(members[0]['state'])
            while more := [u for u in members if u not in group and names & u['state']]:
                group += more
                names.update(*(u['state'] for u in more))
            members = [u for u in members if u not in group]
            if len(group) > 1:
                group.sort(key=lambda u: u['step'])
                groups.setdefault(tuple(map(id, group)), (group, []))[1].append(row)
    grouped = {(id(u), row) for group, where in groups.values() for u in group for row in where}
    out = []
    for unit in units:
        if alone := [row for row in unit['rows'] if (id(unit), row) not in grouped]:
            out.append({**unit, 'rows': alone})
    for group, where in groups.values():
        steps = ''.join('step %s env %s bash --noprofile --norc -e -o pipefail -c %s\n' % (
            shlex.quote(u['name']), ' '.join(shlex.quote('%s=%s' % kv) for kv in u['env'].items()),
            shlex.quote(traced(u['name'], u['run']))) for u in group)
        out.append({**group[0], 'rows': where, 'env': {}, 'checks': sorted({c for u in group for c in u['checks']}),
                    'steps': (names := [u['steps'][0] for u in group]),
                    'name': '%s: %s' % (group[0]['job'], ' + '.join(names)),
                    'error': next((u['error'] for u in group if u['error']), None),
                    **{key: any(u.get(key) for u in group)
                       for key in ('generated', 'package', 'alone', 'uncached', 'own_tree')},
                    'tools': sorted({t for u in group for t in u.get('tools', ())}),
                    'run': 'failed=()\nstep() {\n  echo "== $1"\n  "${@:2}" || { printf \'step "%s": exit %s\\0\' "$1" "$?" '
                           + RECORD + '; failed+=("$1"); }\n}\n' + steps +
                           '[ "${#failed[@]}" = 0 ] || { printf \'failed: %s\\n\' "${failed[@]}" >&2; exit 1; }\n'})
    return out


def steps() -> list[tuple[str, str, list[str], str | None]]:
    """(job, step, its unchecked files, its runner's host) of each workflow step that has such a check."""
    checks = load('air2lean_fixture_checks', 'scripts/fixture-checks.py')
    return [(job_id, step.get('name', '?'), found, checks.TM.runner_host(str(job.get('runs-on', ''))))
            for job_id, job in (checks.CR.load_workflow(ROOT).get('jobs') or {}).items()
            for step in job.get('steps') or [] if (found := unchecked(step.get('run') or ''))]


def main() -> int:
    for job, step, found, host in steps():
        print('%s: %s\n    on %s: %s' % (job, step, host, ' '.join(found)))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
