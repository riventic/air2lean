#!/usr/bin/env python3
"""A wrong program gets no checking invariant (P09, docs/invariant-synthesis.md, "Acceptance").

    python3 -B tests/roadmap/loop-tactics/invgen_program_mutants.py MUTANTS_JSON CHECK [NAME...]

invgen_mutants.py changes the generated invariants. Here the program changes and the invariants are
generated again from it, as a regeneration after an edit of the source would. Each mutant of
MUTANTS_JSON (default: all) names a target of scripts/invgen.py (`inv`), replaces `old` by `new`
in the function `def` of its translated module (where `old` occurs exactly once) and runs the
generator on the result. The mutant is rejected in exactly one of two ways, which it states:

* `none`: the generator writes no invariant for the loop or allocator state `item`, and its reason
  contains the text `none`;
* `proof` and `in`: the generator writes an invariant for `item`, and the hand-written file `proof`,
  unchanged, fails over the mutated program and its own invariants inside one of the theorems `in`.

A run in which the generator stops, a file before the proof fails or the other way occurs is an
error. Every target is first generated from the unchanged program, by the same way: the result must
be the committed file up to the record, so a rejection is the mutation's.

Needs a built translator (lake build air2lean); builds the generator and the library modules it
needs itself; no Zig compiler. CHECK is the check script that runs this one: the kills are logged as
its (scripts/mutation_kill_log.py). Lean runs unguarded: run it under scripts/build-guard.py.
AIR2LEAN_MUTANT_JOBS mutants run at a time (default 1).
"""
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import invgen  # noqa: E402
import invgen_mutants  # noqa: E402
import lean_overlay  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

TARGETS = {target[0]: target for target in invgen.TARGETS}


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def regenerate(target, text, work):
    """The invariants that the generator writes for `target` with the translated module `text`, and
    its messages. The module is left in `work`/src."""
    src = work / 'src'
    write(src / invgen.module_path(target[2]), text.encode())
    (work / 'gen').mkdir()
    return invgen.generate(target, work / 'gen', over=src)


def control(path):
    """Why the unchanged program of the target `path` does not give the committed file, or None."""
    target = TARGETS[path]
    with tempfile.TemporaryDirectory(prefix='air2lean-program-mutant.') as work:
        fresh, _ = regenerate(target, (ROOT / invgen.source(*target[1:3])).read_text(), Path(work))
    if fresh.split(b'\n', 1)[1] != (ROOT / path).read_bytes().split(b'\n', 1)[1]:
        return f'{path}: the unchanged program does not give the committed invariants'
    return None


def run(mutant, work):
    """Why `mutant` was not rejected as it states, or None."""
    target = TARGETS[mutant['inv']]
    path, root, module, _ = target
    text, why = invgen_mutants.mutated((ROOT / invgen.source(root, module)).read_text(), mutant)
    if why:
        return why
    inv, messages = regenerate(target, text, work)
    item = mutant['item']
    has = re.search(rf'^(?:@\[[^\]]*\] )?(?:def|abbrev) {re.escape(item)}\.inv ', inv.decode(), re.M)
    if 'none' in mutant:
        reasons = [line for line in messages.splitlines() if line.startswith(f'air2lean-invgen: {item}: no invariant: ')]
        if has or not reasons or mutant['none'] not in reasons[0]:
            return f"an invariant for {item}" if has else f'another reason than stated: {reasons or messages[-600:]}'
        return None
    if not has:
        return f'no invariant for {item}, though the mutant states a failing proof: {messages[-600:]}'
    write(work / 'src' / Path(path).relative_to(root), inv)
    proof, theorems = mutant['proof'], invgen_mutants.spans(ROOT / mutant['proof'])
    missing = [t for t in mutant['in'] if t not in theorems]
    if missing:
        return f"{proof} has no theorem {', '.join(missing)}"
    overlay = lean_overlay.Overlay([work / 'src', *([root] if root != '.' else [])], work / 'olean')
    try:
        result = overlay.elaborate(proof, root)
    except lean_overlay.Failed as error:  # a file between the program and the proof
        return f'{error}: {error.output[-600:]}'
    return invgen_mutants.survived(result.returncode, result.stdout, Path(proof).name, mutant, theorems)


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    file, check, chosen = Path(argv[0]).resolve(), Path(argv[1]).resolve(), argv[2:]
    mutants = json.loads(file.read_text())
    names = [m['name'] for m in mutants]
    unknown = [name for name in chosen if name not in names]
    if not mutants or len(set(names)) != len(names) or unknown:
        sys.exit(f"{file}: no mutants, two with one name, or none named {', '.join(unknown)}")
    for m in mutants:
        if m['inv'] not in TARGETS or ('none' in m) == ('proof' in m):
            sys.exit(f"{file}: {m['name']} needs a target of scripts/invgen.py and `none` or `proof`")
    mutants = [m for m in mutants if m['name'] in (chosen or names)]
    subprocess.run(invgen.BUILD_COMMAND, cwd=ROOT, check=True)

    def reject(mutant):
        with tempfile.TemporaryDirectory(prefix='air2lean-program-mutant.') as work:
            return run(mutant, Path(work))

    with ThreadPoolExecutor(max_workers=int(os.environ.get('AIR2LEAN_MUTANT_JOBS', '1'))) as pool:
        failed = [why for why in pool.map(control, sorted({m['inv'] for m in mutants})) if why]
        results = list(pool.map(reject, mutants))
    rejected = []
    for mutant, why in zip(mutants, results):
        if why:
            failed.append(f"mutant {mutant['name']}: {why}")
            continue
        rejected.append(mutant['name'])
        how = 'no invariant is generated' if 'none' in mutant else f"{Path(mutant['proof']).name} fails over the invariant generated for it"
        print(f"mutant {mutant['name']} of the program rejected: {how}", flush=True)
    # Q02: each rejected mutant is a kill by the check that runs this (assurance/mutation-map.json, P09).
    log_kill(file.relative_to(ROOT).as_posix(), rejected, check.relative_to(ROOT).as_posix())
    if failed:
        sys.exit('\n'.join(failed))


if __name__ == '__main__':
    main(sys.argv[1:])
