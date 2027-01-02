#!/usr/bin/env python3
"""P09 retranslation (docs/invariant-synthesis.md, "Retranslation"): another translation of a
program needs a regeneration of its invariants and no hand edit.

    python3 -B tests/roadmap/loop-tactics/invgen_variants.py CLIENT [VARIANT...]
    python3 -B tests/roadmap/loop-tactics/invgen_variants.py --all
    python3 -B tests/roadmap/loop-tactics/invgen_variants.py --same-but SOURCE VARIANT DECLARATION

A client (`CLIENTS`) is a program with generated loop invariants and the hand-written files that
are proved over them: specifications and proofs, which exist once. Each of its variants
(scripts/invgen.py `VARIANTS`: another Zig version, permuted struct fields) is a fixture root with
another translation under the same module names and the invariants generated from it. For each
variant (default: all of the client):

* the translation is the translator's output for the variant's committed AIR
  (scripts/gen-integrity.py) and each generated `Inv.lean` is the generator's output for that
  translation (scripts/invgen.py check): both are regenerated, nothing else is;
* the client's hand-written files are elaborated against the variant as they are
  (scripts/lean_overlay.py: the variant's modules replace the first translation's, and every
  module that imports one is compiled again);
* each seeded mutant of the client's `mutants.json` (invgen_mutants.py: `old` replaced by `new` in
  the variant's generated invariants) still elaborates and makes the proof fail inside one of the
  mutant's theorems. A mutant may name its generated file (`inv`, a path below the fixture root, the
  invariants or the translation; default: the client's first) and the hand-written file that must
  fail (`proof`; default: the client's first). Where a variant's translation numbers its loops or
  values differently, the mutant's `variants` has the keys that differ (`def`, `old`, `new`) by the
  variant's name; a text that does not apply is an error;
* each negative control of the client's `controls` that names the variant (`variants`) is
  rejected: the hand-written file `proof` with `old` replaced by `new`, a specification that
  states another layout or another field type than the variant's, fails inside every theorem of
  the control's `in`.

A variant with a source of its own (`source`: permuted struct fields) must differ from the
client's source only in the field order of the declaration it names (a regular expression) and in
the fields that `added` lists for the variant; `--same-but` checks the order alone for a fixture
that builds its variant itself.

Needs a built translator (lake build air2lean); builds the generator and the library modules it
needs itself; no Zig compiler. Lean runs unguarded: run it under scripts/build-guard.py.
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

LOOPS = 'tests/roadmap/loop-tactics'
# root: the fixture root of the first translation (the key of scripts/invgen.py VARIANTS);
# files: the hand-written files, relative to the repository; mutants: the seeded mutants;
# only: the variants of a file that is not checked against all of them;
# controls: the negative controls of the specification;
# source: the program, and the declaration in which a variant's own source may differ;
# added: by variant, the fields that its source adds to the declaration, each with a default value.
CLIENTS = {
    'counted': {'root': f'{LOOPS}/counted', 'files': [f'{LOOPS}/counted/Proof.lean'],
                'mutants': f'{LOOPS}/counted/mutants.json'},
    'nested': {'root': f'{LOOPS}/nested', 'files': [f'{LOOPS}/nested/Proof.lean'],
               'mutants': f'{LOOPS}/nested/mutants.json'},
    'search': {'root': f'{LOOPS}/search', 'files': [f'{LOOPS}/search/Proof.lean'],
               'mutants': f'{LOOPS}/search/mutants.json'},
    'fill': {'root': f'{LOOPS}/fill', 'files': [f'{LOOPS}/fill/Proof.lean'],
             'mutants': f'{LOOPS}/fill/mutants.json'},
    'offer': {'root': f'{LOOPS}/offer', 'files': [f'{LOOPS}/offer/Proof.lean'],
              'mutants': f'{LOOPS}/offer/mutants.json'},
    'keep': {'root': f'{LOOPS}/keep', 'files': [f'{LOOPS}/keep/Proof.lean'],
             'mutants': f'{LOOPS}/keep/mutants.json',
             'source': (f'{LOOPS}/keep/keep.zig', r'const Node = struct \{[^}]*\};\n')},
    'sweep': {'root': f'{LOOPS}/sweep', 'files': [f'{LOOPS}/sweep/Proof.lean'],
              'mutants': f'{LOOPS}/sweep/mutants.json'},
    'items': {'root': f'{LOOPS}/items', 'files': [f'{LOOPS}/items/Proof.lean'],
              'mutants': f'{LOOPS}/items/mutants.json'},
    'indexed': {'root': f'{LOOPS}/indexed', 'files': [f'{LOOPS}/indexed/Proof.lean'],
                'mutants': f'{LOOPS}/indexed/mutants.json'},
    'sift': {'root': f'{LOOPS}/sift', 'files': [f'{LOOPS}/sift/Proof.lean'],
             'mutants': f'{LOOPS}/sift/mutants.json'},
    'switch': {'root': f'{LOOPS}/switch', 'files': [f'{LOOPS}/switch/Proof.lean'],
               'mutants': f'{LOOPS}/switch/mutants.json'},
    'moves': {'root': f'{LOOPS}/moves', 'files': [f'{LOOPS}/moves/Proof.lean'],
              'mutants': f'{LOOPS}/moves/mutants.json'},
    'tokenizer': {'root': 'tests/roadmap/dispatch-templates',
                  'files': ['tests/roadmap/dispatch-templates/TokenizerProof.lean'],
                  'mutants': 'tests/roadmap/dispatch-templates/mutants.json'},
    'digest': {'root': f'{LOOPS}/digest', 'files': [f'{LOOPS}/digest/Proof.lean'],
               'mutants': f'{LOOPS}/digest/mutants.json'},
    'blocks': {'root': f'{LOOPS}/blocks', 'files': [f'{LOOPS}/blocks/Proof.lean'],
               'mutants': f'{LOOPS}/blocks/mutants.json'},
    'partial': {'root': f'{LOOPS}/partial', 'files': [f'{LOOPS}/partial/Proof.lean'],
                'mutants': f'{LOOPS}/partial/mutants.json'},
    'upto': {'root': f'{LOOPS}/upto', 'files': [f'{LOOPS}/upto/Proof.lean'],
             'mutants': f'{LOOPS}/upto/mutants.json'},
    'wait': {'root': f'{LOOPS}/wait', 'files': [f'{LOOPS}/wait/Proof.lean'],
             'mutants': f'{LOOPS}/wait/mutants.json'},
    'joins': {'root': f'{LOOPS}/joins', 'files': [f'{LOOPS}/joins/Proof.lean'],
              'mutants': f'{LOOPS}/joins/mutants.json',
              'source': (f'{LOOPS}/joins/joins.zig', r'const Node = struct \{[^}]*\};\n')},
    'retry': {'root': f'{LOOPS}/retry', 'files': [f'{LOOPS}/retry/Proof.lean'],
              'mutants': f'{LOOPS}/retry/mutants.json'},
    'consume': {'root': f'{LOOPS}/consume', 'files': [f'{LOOPS}/consume/Proof.lean'],
                'mutants': f'{LOOPS}/consume/mutants.json'},
    'lists': {'root': '.', 'mutants': f'{LOOPS}/lists/mutants.json',
              'files': ['Proofs/Lists/Linked.lean', 'Proofs/Lists/Alloc.lean', 'Proofs/Lists/Bounded.lean',
                        'Proofs/Lists/Client.lean', 'Proofs/Lists/Container.lean', f'{LOOPS}/Queue.lean'],
              # `append` of the older versions has another name or another growth call, stated per
              # version (Proofs/Lists/GrowthCases.lean, AppendCases.lean, ContainerCases.lean).
              'only': {'Proofs/Lists/Container.lean': ['0.16.0', 'permuted', 'layout', 'wide']},
              'source': ('examples/lists/lists.zig', r'pub const Node = (?:extern )?struct \{.*?\n\};\n'),
              'added': {'wide': ['mark: u128 = 0']},
              'controls': f'{LOOPS}/lists/spec-controls.json'},
}


def same_but(source, variant, declaration, added=()):
    """Why the variant's source is not `source` with only the fields of the declarations matched by
    `declaration` in another order and the fields `added` to each, or None."""
    texts = [(ROOT / p).read_text() for p in (source, variant)]
    found = [re.findall(declaration, t, re.S) for t in texts]
    if not found[0] or len(found[0]) != len(found[1]):
        return f'{variant}: {len(found[1])} declarations {declaration!r}, {len(found[0])} in {source}'
    rest = [re.sub(declaration, '', t, flags=re.S) for t in texts]
    if rest[0] != rest[1]:
        return f'{variant} differs from {source} outside the declarations {declaration!r}'
    for old, new in zip(*found):
        if old == new:
            return f'{variant} is {source}: its declaration {old!r} is not changed'
        fields = [sorted(re.split(r'[,\n]\s*', re.search(r'\{\s*(.*?)\s*(?:\}|$)', d, re.S).group(1)))
                  for d in (old, new)]
        if sorted([*fields[0], *added]) != fields[1]:
            return f"{variant}: the fields of a declaration are not {' and '.join(['those of ' + source, *added])}"
    return None


def targets_of(vroot):
    """The generated files of the variant at `vroot` (scripts/invgen.py), relative to the
    repository."""
    return [target[0] for root, _, target in invgen.variants() if root == vroot]


def mutate(client, overlay, vroot, work, mutant, spans):
    """Why `mutant` was not rejected inside its theorems, or None."""
    inv = mutant.get('inv', Path(targets_of(vroot)[0]).relative_to(vroot).as_posix())
    proof = mutant.get('proof', client['files'][0])
    if proof not in spans:
        spans[proof] = invgen_mutants.spans(ROOT / proof)
    missing = [t for t in mutant['in'] if t not in spans[proof]]
    if missing:
        return f"{proof} has no theorem {', '.join(missing)}"
    text, why = invgen_mutants.mutated((ROOT / vroot / inv).read_text(), mutant)
    if why:
        return f'{vroot}/{inv}: {why}'
    mdir = work / f"mutant-{mutant['name']}"
    (mdir / 'src' / inv).parent.mkdir(parents=True)
    (mdir / 'src' / inv).write_text(text)
    layer = lean_overlay.Overlay([mdir / 'src'], mdir / 'olean', below=overlay)
    try:
        result = layer.elaborate(proof, client['root'])
    except lean_overlay.Failed as error:  # the mutant itself, or a file between it and the proof
        return f'{error}: {error.output[-600:]}'
    return invgen_mutants.survived(result.returncode, result.stdout, Path(proof).name, mutant, spans[proof])


def control(overlay, work, item):
    """Why the specification changed by the negative control `item` was not rejected inside each of
    its theorems, or None."""
    proof = item['proof']
    text, why = invgen_mutants.mutated((ROOT / proof).read_text(), item)
    if why:
        return f'{proof}: {why}'
    cdir = work / f"control-{item['name']}"
    path = cdir / 'src' / proof
    path.parent.mkdir(parents=True)
    path.write_text(text)
    theorems = invgen_mutants.spans(path)
    missing = [t for t in item['in'] if t not in theorems]
    if missing:
        return f"{proof} has no theorem {', '.join(missing)}"
    try:
        result = lean_overlay.Overlay([], cdir / 'olean', below=overlay).elaborate(path, cdir / 'src')
    except lean_overlay.Failed as error:  # a file that the specification imports
        return f'{error}: {error.output[-600:]}'
    # The changed specification itself elaborates: only the proofs about it fail.
    start = min(theorems[t][0] for t in item['in'])
    if invgen_mutants.errors_in(result.stdout, path.name, [''], {'': (0, start)}):
        return f'the changed specification is no statement: {result.stdout[:600]}'
    hit = invgen_mutants.errors_in(result.stdout, path.name, item['in'], theorems)
    if hit != item['in']:
        return f"rejected only in {', '.join(hit) or 'none of them'}: {result.stdout[-600:]}"
    return None


def check(name, client, vroot, work):
    """The errors of the variant at `vroot`."""
    variant = Path(vroot).name
    for command in (['scripts/gen-integrity.py', 'check', '--only', vroot + '/'],
                    ['scripts/invgen.py', 'check', '--offline', *targets_of(vroot)]):
        if subprocess.run([sys.executable, '-B', *command], cwd=ROOT).returncode:
            return [f"{vroot}: {' '.join(command)} failed"]
    # A variant that is not another Zig version's translation has a source of its own.
    if not variant[0].isdigit():
        source, declaration = client['source']
        error = same_but(source, (Path(vroot).parent.parent / variant / Path(source).name).as_posix(), declaration,
                         client.get('added', {}).get(variant, ()))
        if error:
            return [error]
    # The variant's modules in front of the first translation's (a fixture's own root, or the
    # Lake package).
    overlay = lean_overlay.Overlay([vroot] + ([client['root']] if client['root'] != '.' else []),
                                   work / 'olean')
    try:
        for file in client['files']:
            if variant not in client.get('only', {}).get(file, [variant]):
                continue
            overlay.check(file, client['root'])
            print(f'{name}/{variant}: {file} checked against the retranslation, unchanged', flush=True)
    except lean_overlay.Failed as error:
        return [f'{vroot}: {error} (regeneration was not enough):\n{error.output[-3000:]}']
    mutants = [{**m, **m.get('variants', {}).get(variant, {})} for m in json.loads((ROOT / client['mutants']).read_text())]
    spans = {}
    with ThreadPoolExecutor(max_workers=int(os.environ.get('AIR2LEAN_MUTANT_JOBS', '1'))) as pool:
        results = list(pool.map(lambda m: mutate(client, overlay, vroot, work, m, spans), mutants))
    for mutant, why in zip(mutants, results):
        if not why:
            what = mutant.get('inv', 'the generated invariant')
            print(f"{name}/{variant}: mutant {mutant['name']} of {what} rejected", flush=True)
    errors = [f"{vroot}: mutant {m['name']}: {why}" for m, why in zip(mutants, results) if why]
    controls = json.loads((ROOT / client['controls']).read_text()) if 'controls' in client else []
    for item in controls:
        if variant not in item['variants']:
            continue
        why = control(overlay, work, item)
        if why:
            errors.append(f"{vroot}: control {item['name']}: {why}")
        else:
            print(f"{name}/{variant}: specification with {item['name']} rejected", flush=True)
    return errors


def check_client(name, variants):
    client = CLIENTS[name]
    directory, names = invgen.VARIANTS[client['root']]
    unknown = [v for v in variants if v not in names]
    if unknown:
        sys.exit(f"{name}: no variant {', '.join(unknown)} (scripts/invgen.py VARIANTS: {', '.join(names)})")
    # scripts/invgen.py builds the generator before checking each translation.
    errors = []
    for variant in variants or names:
        with tempfile.TemporaryDirectory(prefix=f'air2lean-variant-{name}.') as work:
            errors += check(name, client, f'{directory}/{variant}', Path(work))
    if errors:
        sys.exit('\n'.join(errors))
    print(f"{name}: {len(variants or names)} retranslation(s) checked")


def main(argv):
    if argv == ['--all']:
        if {c['root'] for c in CLIENTS.values()} != set(invgen.VARIANTS):
            sys.exit('invgen_variants.py CLIENTS must cover scripts/invgen.py VARIANTS')
        for name in CLIENTS:
            check_client(name, [])
    elif len(argv) == 4 and argv[0] == '--same-but':
        error = same_but(*argv[1:])
        if error:
            sys.exit(error)
    elif argv and argv[0] in CLIENTS:
        check_client(argv[0], argv[1:])
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
