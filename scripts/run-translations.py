#!/usr/bin/env python3
"""T06: the translations of a differential run's own build profile.

  run-translations.py --version V --backend B --mode M --examples "EX ..." --out DIR
                      [--target T] [--zig-air ZIG]

A build-mode run compares the native build with the model of its backend, under the rules of its
mode. The committed translations are those of a ReleaseSafe build with LLVM. For each example, this exports
the AIR with the patched compiler (scripts/zig-air.sh V, or --zig-air; the filters of
scripts/check.sh) for the run's backend, mode and target, and translates it under that profile
(`--allow-unqualified-build-mode`, plus the example's arguments, scripts/example_args.py). M is
Debug for a Debug run of an example that `mode_translations` lists, else ReleaseSafe
(docs/build-modes.md §Native runs).

* `--backend stage2_x86_64` (`-fno-llvm -target x86_64-linux-gnu`): a run translates every
  example. One that a backend rule rejects (`CheckCtx.checkStage2Backend`) is left out of the run,
  with the diagnostics, in DIR/excluded-examples.json (the format of scripts/build-modes.py record
  --excluded-examples).
* `--backend llvm` (`-fllvm`, target T): a run translates the examples whose translation the mode
  changes (`mode_translations` in assurance/build-modes.json, checked by
  tests/roadmap/build-modes/mode_translations.py). A rejection fails the run. The export's profile
  must be that of the committed AIR of T, in mode M.

DIR/gen/<ex>/Gen.lean is an accepted translation. DIR/replacements lists one
`Proofs/<Ex>/Gen.lean=<abs path>` line per accepted example (scripts/check-tree.py create
--replace), DIR/examples the accepted examples (space-separated), and DIR/own-lowering those whose
translation differs from the committed one after the profile header
(scripts/normalize-generated.py). Exit 0 unless an export fails or a rejection is no backend rule.
"""
import argparse
import functools
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from example_args import example_args  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
REPRODUCER = 'tests/roadmap/build-modes/reproducers/stage2-x86_64-divergences.zig'
# Examples that the self-hosted backend cannot compile (no code, nothing to compare).
COMPILE_ERRORS = ROOT / 'tests/roadmap/build-modes/reproducers/excluded-asm-stage2.json'
# Diagnostic fragments of the translator's backend rules: `CheckCtx.checkStage2Backend` ("outside
# the stage2_x86_64 profile") and the LLVM-only layouts ("for the LLVM backend").
BACKEND_RULES = ('stage2_x86_64', 'LLVM backend')
BACKEND_FLAG = {'llvm': '-fllvm', 'stage2_x86_64': '-fno-llvm'}
# Target -> (`uname -s`, `uname -m`, scripts/check.sh's export target).
TARGETS = {'x86_64-linux': ('Linux', 'x86_64', 'x86_64-linux-gnu'),
           'aarch64-linux': ('Linux', 'aarch64', 'aarch64-linux-gnu'),
           'aarch64-macos': ('Darwin', 'arm64', 'aarch64-macos')}


def namespace(ex):
    return ex[:1].upper() + ex[1:]


@functools.lru_cache(maxsize=None)
def load_script(name):
    spec = importlib.util.spec_from_file_location(name.replace('-', '_')[:-3], ROOT / 'scripts' / name)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def filters(ex, version):
    return load_script('fixture-exports.py').example_filter(ex, version)


def committed_gen(ex, version, target):
    system, machine, _ = TARGETS[target]
    return (load_script('check-tree.py').host_golden(version, ex, ROOT, system, machine)
            or ROOT / 'Proofs' / namespace(ex) / 'Gen.lean')


def run(argv, **kw):
    return subprocess.run(argv, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, check=False, **kw)


def committed_profile(ex, version, target):
    """The profile of the committed AIR that `committed_gen` translates, for a translation with its
    own host golden (`Gen-<host>.lean` beside `air-<host>/`)."""
    gen = committed_gen(ex, version, target)
    air = gen.parent / ('air' + gen.stem.removeprefix('Gen'))
    first = next(iter(sorted(air.glob('*.json'))), None)
    if first is None or gen.parent.parent.name != version:
        raise RuntimeError(f'{ex}: no committed {version} AIR of {target} to check the profile against')
    return load_script('normalize-generated.py').profile_for_air(json.loads(first.read_text(encoding='utf-8')))


def own_body(gen, ex, version, backend, mode, target):
    """A run may substitute only a translation carrying its own export profile."""
    norm = load_script('normalize-generated.py')
    try:
        metadata, body = norm.split_generated(gen.read_bytes(), required=True)
        profile = metadata['profile']
        if backend == 'stage2_x86_64':
            norm.linux_baseline_profile(profile, version, backend, {'gnu'}, mode)
        elif profile != committed_profile(ex, version, target) | {'build_mode': mode}:
            raise ValueError(f'the profile is not that of the committed {target} AIR in mode {mode}')
    except ValueError as error:
        raise RuntimeError(f'{gen}: invalid {backend} {mode} translation: {error}') from error
    return body


def translate(ex, args, zig_air, tmp):
    """(translation, diagnostics, own lowering?): the translation is out/gen/<ex>/Gen.lean, or None
    with the diagnostics when a backend rule rejects the export."""
    build = f'{args.backend} {args.mode}'
    air = tmp / ex / 'air'
    air.mkdir(parents=True)
    env = dict(os.environ, ZIG_AIR_JSON_DIR=str(air), ZIG_AIR_JSON_FILTER=filters(ex, args.version))
    exported = run([zig_air, 'build-obj', '-fno-emit-bin', '-O' + args.mode, '-fno-error-tracing',
                    BACKEND_FLAG[args.backend], '-target', TARGETS[args.target][2], '-mcpu=baseline',
                    f'examples/{ex}/{ex}.zig'], env=env)
    if exported.returncode or not any(air.glob('*.json')):
        raise RuntimeError(f'{ex}: the {build} AIR export failed:\n{exported.stderr[-2000:]}')
    load_script('fixture-exports.py').keep_example_closure(air, ex)
    extra = example_args(ROOT, ex, host=TARGETS[args.target][0].lower())
    gen = args.out / 'gen' / ex / 'Gen.lean'
    gen.parent.mkdir(parents=True, exist_ok=True)
    done = run(['.lake/build/bin/air2lean', str(air), '-o', str(gen), '--namespace', namespace(ex),
                '--prefix', f'{ex}.', '--allow-unqualified-build-mode', *extra])
    if done.returncode:
        report = run(['.lake/build/bin/air2lean', '--diagnostics-json', str(air),
                      '--allow-unqualified-build-mode'])
        try:
            diagnostics = [f'{d["function"]}: {d["message"]}' for d in json.loads(report.stdout)['diagnostics']
                           if d.get('function')]
        except (ValueError, KeyError):
            diagnostics = [done.stderr.strip()[-1000:]]
        # Only a backend rule excludes the example: any other rejection of the export (a
        # translator regression, a construct outside the subset) fails the run, never shrinks it.
        if args.backend == 'llvm' or not any(
                rule in text for rule in BACKEND_RULES for text in [done.stderr, *diagnostics]):
            raise RuntimeError(f'{ex}: the {build} export is rejected by no backend rule:\n'
                               f'{done.stderr[-2000:]}')
        return None, diagnostics, False
    split = load_script('normalize-generated.py').split_generated
    own = (own_body(gen, ex, args.version, args.backend, args.mode, args.target)
           != split(committed_gen(ex, args.version, args.target).read_bytes())[1])
    return gen, [], own


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n', 1)[0])
    parser.add_argument('--version', required=True)
    parser.add_argument('--backend', required=True, choices=sorted(BACKEND_FLAG))
    parser.add_argument('--mode', required=True, choices=('Debug', 'ReleaseSafe'))
    parser.add_argument('--target', default='x86_64-linux', choices=sorted(TARGETS))
    parser.add_argument('--examples', required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--zig-air')
    args = parser.parse_args(argv)
    if args.backend == 'stage2_x86_64' and args.target != 'x86_64-linux':
        parser.error('the stage2_x86_64 backend only generates x86_64 code')
    args.out = args.out.resolve()
    zig_air = args.zig_air or run(['scripts/zig-air.sh', args.version]).stdout.strip()
    if not zig_air or not Path(zig_air).is_file():
        print(f'error: no patched compiler for {args.version}', file=sys.stderr)
        return 1
    # The translator of this checkout, not a stale .lake/build/bin/air2lean.
    built = run(['lake', 'build', 'air2lean'])
    if built.returncode:
        print(f'error: lake build air2lean failed:\n{built.stdout[-2000:]}{built.stderr[-2000:]}', file=sys.stderr)
        return 1
    compile_errors = {e['example']: e for e in json.loads(COMPILE_ERRORS.read_text(encoding='utf-8'))
                      if args.backend == 'stage2_x86_64'}
    accepted, excluded, replacements, own = [], [], [], []
    with tempfile.TemporaryDirectory(prefix='air2lean-run-') as tmp:
        for ex in args.examples.split():
            if ex in compile_errors:
                excluded.append(compile_errors[ex])
                continue
            try:
                gen, diagnostics, differs = translate(ex, args, zig_air, Path(tmp))
            except RuntimeError as error:
                print(f'error: {error}', file=sys.stderr)
                return 1
            if gen is None:
                excluded.append({'example': ex, 'reason': 'rejected by the translator',
                                 'reproducer': REPRODUCER,
                                 'note': f'The {args.backend} export is outside the subset '
                                         '(CheckCtx.checkStage2Backend): ' + ' | '.join(diagnostics)})
                print(f'{ex}: rejected on the {args.backend} profile ({len(diagnostics)} diagnostics)')
            else:
                accepted.append(ex)
                replacements.append(f'Proofs/{namespace(ex)}/Gen.lean={gen}')
                committed = committed_gen(ex, args.version, args.target).relative_to(ROOT)
                if differs:
                    own.append(ex)
                    print(f'{ex}: {args.backend} {args.mode} translation differs from {committed}')
                else:
                    print(f'{ex}: {args.backend} {args.mode} translation = {committed}')
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    (out / 'excluded-examples.json').write_text(json.dumps(excluded, indent=2) + '\n', encoding='utf-8')
    (out / 'examples').write_text(' '.join(accepted) + '\n', encoding='utf-8')
    (out / 'replacements').write_text(''.join(f'{r}\n' for r in replacements), encoding='utf-8')
    (out / 'own-lowering').write_text(' '.join(own) + '\n', encoding='utf-8')
    return 0


if __name__ == '__main__':
    sys.exit(main())
