#!/usr/bin/env python3
"""Bounded project preflight, translation, and hash-bound evidence (stdlib only)."""
import argparse
from contextlib import ExitStack
import datetime
import functools
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import re
import resource
import signal
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple, Optional


def _sibling_path(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module


def _sibling(name):
    return _sibling_path(name, Path(__file__).resolve().parent / f'{name}.py')


outcomes = _sibling('outcomes')
assurance_report = _sibling('assurance_report')


@functools.cache
def _export_module():
    return _sibling('project-export')


@functools.cache
def _lean_deps():
    path = Path(__file__).resolve().with_name('lean-deps.py')
    spec = importlib.util.spec_from_file_location('project_lean_deps', path)
    module = importlib.util.module_from_spec(spec)
    exec(compile(path.read_bytes(), str(path), 'exec', dont_inherit=True), module.__dict__)
    return module

claims = _sibling('claims')
ARTIFACT_MANIFEST = Path(__file__).resolve().with_name('artifact-manifest.py')
CLAIM_HEADS = claims.load_heads()

SCHEMA = 1
STAGES = ('analyzed', 'exported', 'translated', 'compiled', 'tested', 'proved')
OUTCOMES = ('exact_match', 'host_difference', 'undefined_behavior', 'unspecified_behavior', 'unspecified_timer',
            'nondeterministic_valid', 'unsupported_semantics', 'panic', 'error_return',
            'illegal_behavior', 'deadlock', 'hardware_trap', 'stack_overflow', 'divergence', 'search_cap', 'skipped',
            'proof_exclusion')
LIMITS = {'max_file_bytes': 8 * 1024 * 1024, 'max_total_bytes': 64 * 1024 * 1024,
          'max_json_depth': 128, 'max_files': 4096, 'max_roots': 256, 'max_total_output_bytes': 64 * 1024 * 1024, 'timeout_seconds': 60, 'max_output_bytes': 8 * 1024 * 1024}
IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z')


class Invalid(ValueError):
    pass


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def obj(value, required, optional=()):
    if not isinstance(value, dict) or set(value) - set(required) - set(optional) or set(required) - set(value):
        raise Invalid(f'expected object with required keys {list(required)} and optional keys {list(optional)}')


def string(value):
    if not isinstance(value, str) or not value or '\0' in value:
        raise Invalid('expected nonempty string without NUL')
    return value


def strings(value, nonempty=False):
    if not isinstance(value, list) or (nonempty and not value):
        raise Invalid('expected string list' + (' with at least one entry' if nonempty else ''))
    for item in value:
        string(item)
    if len(set(value)) != len(value):
        raise Invalid('duplicate list entry')


def reject_constant(value):
    raise Invalid(f'invalid JSON number: {value}')


def bounded_json(data, limits):
    if len(data) > limits['max_file_bytes']:
        raise Invalid('input exceeds max_file_bytes')
    # Reject depth before json.loads can recurse. Braces inside strings are ignored.
    depth = 0
    quoted = escaped = False
    for ch in data.decode('utf-8'):
        if quoted:
            if escaped:
                escaped = False
            elif ch == '\\':
                escaped = True
            elif ch == '"':
                quoted = False
        elif ch == '"':
            quoted = True
        elif ch in '[{':
            depth += 1
            if depth > limits['max_json_depth']:
                raise Invalid('input exceeds max_json_depth')
        elif ch in ']}':
            depth -= 1
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise Invalid(f'duplicate JSON key: {key}')
            result[key] = value
        return result
    def finite_float(value):
        parsed = float(value)
        if not math.isfinite(parsed):
            raise Invalid(f'invalid nonfinite JSON number: {value}')
        return parsed
    return json.loads(data, object_pairs_hook=pairs, parse_float=finite_float,
                      parse_constant=reject_constant)


def path_under(base, name):
    string(name)
    relative = Path(name)
    if relative.is_absolute() or '..' in relative.parts:
        raise Invalid(f'path must be relative without parent traversal: {name}')
    path = base / relative
    if not path.resolve().is_relative_to(base.resolve()):
        raise Invalid(f'path escapes project directory: {name}')
    if not path.is_file():
        raise Invalid(f'input file missing: {name}')
    return path


def _file_chunks(path, cap, charge):
    # Unbuffered reads expose each returned chunk before a later read can fail.
    # O_NONBLOCK prevents FIFO/device opens from bypassing subprocess timeouts.
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK), 'rb', 0) as handle:
        if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
            raise Invalid(f'input is not a regular file: {path.name}')
        total = 0
        while True:
            chunk = handle.read(min(1024 * 1024, cap + 1 - total))
            if not chunk:
                return
            if charge is not None:
                charge(len(chunk))
            total += len(chunk)
            if total > cap:
                raise Invalid(f'input exceeds byte limit: {path.name}')
            yield chunk


def read_bounded(path, cap, *, charge=None):
    return b''.join(_file_chunks(path, cap, charge))


def hash_bounded(path, cap, *, charge=None):
    """Hash a regular file in chunks, detecting cap+1 bytes even if it grows."""
    hashed = hashlib.sha256()
    total = 0
    for chunk in _file_chunks(path, cap, charge):
        hashed.update(chunk)
        total += len(chunk)
    return hashed.hexdigest(), total


def load_manifest(path):
    raw = read_bounded(path, LIMITS['max_file_bytes'])
    manifest = bounded_json(raw, LIMITS)
    obj(manifest, ('schema', 'profile', 'float_semantics', 'source_closure', 'components', 'roots', 'allowed_assumptions'), ('limits', 'spawn_policy', 'check', 'export'))
    if type(manifest['schema']) is not int or manifest['schema'] != SCHEMA:
        raise Invalid('unsupported manifest schema')
    limits = dict(LIMITS)
    supplied = manifest.get('limits', {})
    obj(supplied, (), LIMITS)
    for key, value in supplied.items():
        if type(value) is not int or not 1 <= value <= LIMITS[key]:
            raise Invalid(f'{key} must be an integer from 1 through {LIMITS[key]}')
        limits[key] = value
    if manifest['float_semantics'] not in ('ieee', 'compiler-rt'):
        raise Invalid('float_semantics must be ieee or compiler-rt')
    spawn_policy(manifest)
    check_budget(manifest)
    if 'export' in manifest:
        _export_module().validate(manifest['export'])
    strings(manifest['source_closure'], True)
    strings(manifest['allowed_assumptions'])
    obj(manifest['components'], ('compiler_patch', 'runtime', 'toolchain'))
    for values in manifest['components'].values():
        strings(values, True)
    # Profile is a versioned externally validated artifact, never a target qualification claim.
    string(manifest['profile'])
    path_under(path.parent, manifest['profile'])
    if not isinstance(manifest['roots'], list) or not manifest['roots']:
        raise Invalid('roots must be a nonempty list')
    if len(manifest['roots']) > limits['max_roots']:
        raise Invalid('input exceeds max_roots')
    ids = set()
    for root in manifest['roots']:
        obj(root, ('id', 'function', 'air', 'namespace', 'prefix', 'contracts', 'goals', 'assumptions', 'exclusions'), ('generated',))
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]*', string(root['id'])) or root['id'] in ids:
            raise Invalid('invalid or duplicate root id')
        ids.add(root['id'])
        string(root['function'])
        if not IDENT.fullmatch(string(root['namespace'])):
            raise Invalid('namespace must contain dot-separated Lean identifiers')
        if not isinstance(root['prefix'], str) or '\0' in root['prefix']:
            raise Invalid('prefix must be a string without NUL')
        # With an export section the AIR comes from `project.py export`; a committed list is optional.
        for key in ('air', 'contracts', 'assumptions', 'exclusions'):
            strings(root[key], key == 'air' and 'export' not in manifest)
        if 'generated' in root:
            string(root['generated'])
        if set(root['assumptions']) - set(manifest['allowed_assumptions']):
            raise Invalid(f'root {root["id"]} uses assumptions outside allowlist')
        if not isinstance(root['goals'], list):
            raise Invalid('goals must be a list')
        for goal in root['goals']:
            obj(goal, ('theorem', 'strength', 'domain'), ('bound', 'outcomes'))
            string(goal['theorem'])
            string(goal['domain'])
            if goal['strength'] not in ('safety', 'partial_correctness', 'total_correctness', 'resource_bound', 'correspondence'):
                raise Invalid('invalid theorem strength')
            if 'outcomes' in goal:
                obj(goal['outcomes'], ('admits',))
                try:
                    outcomes.contract_admits(goal['strength'], goal['outcomes']['admits'])
                except ValueError as error:
                    raise Invalid(f'goal {goal["theorem"]}: {error}')
    return manifest, raw, limits


def spawn_policy(manifest):
    policy = manifest.get('spawn_policy', 'available')
    if not isinstance(policy, str) or policy not in ('available', 'fallible'):
        raise Invalid('spawn_policy must be available or fallible')
    return policy


def validate_profile(profile):
    if isinstance(profile, dict) and profile.get('name') == 'legacy-abi64-le':
        obj(profile, ('name', 'zig_version'))
        string(profile['zig_version'])
        return
    required = ('name', 'target_triple', 'pointer_bits', 'endian', 'abi', 'zig_version',
                'backend', 'cpu', 'features', 'build_mode', 'float_mode', 'error_set_bits',
                'error_layout', 'export_stage', 'error_tracing')
    # Older exporters omit linkage (docs/air-json.md).
    obj(profile, required, ('link_libc', 'link_mode'))
    for key in ('target_triple', 'abi', 'zig_version', 'backend', 'cpu'):
        string(profile[key])
    strings(profile['features'])
    if type(profile['error_tracing']) is not bool:
        raise Invalid('error_tracing must be boolean')
    if type(profile.get('link_libc', False)) is not bool:
        raise Invalid('link_libc must be boolean')
    if 'link_mode' in profile and profile['link_mode'] not in ('static', 'dynamic'):
        raise Invalid('link_mode must be static or dynamic')
    triple = profile['target_triple'].split('-')
    if (len(triple) != 3 or (triple[0], triple[1].split('.')[0]) not in (('x86_64', 'linux'), ('aarch64', 'macos'))
            or triple[2].split('.')[0] != profile['abi']):
        raise Invalid('profile requires a supported architecture/OS and matching ABI')
    if (profile['name'] != 'abi64-le-v1' or type(profile['pointer_bits']) is not int or profile['pointer_bits'] != 64
            or profile['endian'] != 'little' or type(profile['error_set_bits']) is not int
            or not 0 < profile['error_set_bits'] <= 32
            or profile['float_mode'] != 'per-instruction' or profile['error_layout'] != 'type-table'
            or profile['export_stage'] != 'analyzed-air'
            or profile['build_mode'] not in ('Debug', 'ReleaseSafe', 'ReleaseFast', 'ReleaseSmall')):
        raise Invalid('unsupported or malformed profile')


def git_state(base):
    def git(*args):
        return subprocess.run(['git', '-C', str(base), *args], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, timeout=5, check=True).stdout
    try:
        return {'revision': git('rev-parse', 'HEAD').decode().strip(),
                'dirty': bool(git('status', '--porcelain', '--untracked-files=all'))}
    except (OSError, subprocess.SubprocessError):
        return {'revision': None, 'dirty': None, 'reason': 'Git provenance unavailable'}


def diagnostic(code, message, root=None, path=None, category='malformed_input'):
    return {'code': code, 'category': category, 'message': str(message), 'root': root,
            'path': path, 'source_span': None, 'dependency_chain': [],
            'location_note': 'AIR lacks reliable source/dependency locations; none inferred'}


def input_names(manifest):
    names = set(manifest['source_closure']) | {manifest['profile']}
    for values in manifest['components'].values():
        names.update(values)
    for root in manifest['roots']:
        names.update(root['air'])
        names.update(root['contracts'])
        if 'generated' in root:
            names.add(root['generated'])
    return names


class AIRBoundary(NamedTuple):
    """Compact import/schema/profile observations; never retains decoded AIR trees."""
    syntax_error: Optional[str]
    schema_valid: bool
    version_endian_mismatch: bool
    profile_error: Optional[str]


def air_boundary(air, profile, syntax_error=None):
    schema_valid = (isinstance(air, dict) and type(air.get('schema')) is int
                    and 1 <= air['schema'] <= 12)
    mismatch = False
    profile_error = None
    if schema_valid and profile is not None:
        mismatch = (air.get('zig_version') != profile['zig_version'] or
            air.get('target_endian', profile.get('endian', 'little')) != profile.get('endian', 'little'))
        if profile['name'] == 'legacy-abi64-le':
            if air['schema'] > 11 or 'profile' in air:
                profile_error = 'profiled AIR cannot use a legacy manifest profile'
        else:
            try:
                validate_profile(air.get('profile'))
                if air['schema'] != 12 or air['profile'] != profile:
                    raise Invalid('AIR profile differs from manifest profile')
            except ValueError as error:
                profile_error = str(error)
    return AIRBoundary(syntax_error, schema_valid, mismatch, profile_error)


def summarize_air(content, profile, limits, *, include_boundary=False):
    """Root-independent observations, replayed with each root's ID and path."""
    observed = None
    unsupported = 0
    diagnostics = []
    air = None
    syntax_error = None
    try:
        try:
            air = bounded_json(content, limits)
        except (ValueError, UnicodeError) as error:
            syntax_error = str(error)
            raise
        if not isinstance(air, dict) or not isinstance(air.get('name'), str):
            raise Invalid('AIR must be an object with a function name')
        observed = air['name']
        if type(air.get('schema')) is not int or not 1 <= air['schema'] <= 12:
            raise Invalid('unsupported or malformed AIR schema')
        pending = [air.get('body', [])]
        while pending:
            node = pending.pop()
            if isinstance(node, list):
                pending.extend(node)
            elif isinstance(node, dict):
                if node.get('unsupported') is True:
                    unsupported += 1
                    diagnostics.append(('AIR_EXPORT_UNSUPPORTED',
                        f"exporter marked instruction {node.get('id')} tag {node.get('tag')} unsupported",
                        'unsupported_semantics'))
                pending.extend(node.values())
        # Preserve observations before metadata errors, including unsupported marker order.
        if profile and 'zig_version' in profile and air.get('zig_version') != profile['zig_version']:
            raise Invalid('AIR zig_version differs from declared profile')
        if profile and air.get('target_endian', profile.get('endian', 'little')) != profile.get('endian', 'little'):
            raise Invalid('AIR target_endian differs from declared profile')
        if profile and profile['name'] == 'abi64-le-v1':
            validate_profile(air.get('profile'))
            if air['schema'] != 12 or air['profile'] != profile:
                raise Invalid('AIR profile missing or differs from declared profile')
        if profile and profile['name'] == 'legacy-abi64-le' and (air['schema'] > 11 or 'profile' in air):
            raise Invalid('profiled AIR cannot be relabeled as legacy')
    except (ValueError, UnicodeError) as error:
        diagnostics.append(('AIR_JSON', str(error), 'malformed_input'))
    summary = (observed, unsupported, diagnostics)
    if include_boundary:
        return (*summary, air_boundary(air, profile, syntax_error))
    return summary


def collect(path, *, air_boundaries=None):
    """Return the existing four-tuple; optionally fill compact per-file boundaries."""
    manifest, raw, limits = load_manifest(path)
    files = {'manifest': {'sha256': digest(raw), 'bytes': len(raw)}}
    data = {}
    retained = {manifest['profile']} | {name for root in manifest['roots'] for name in root['air']}
    diagnostics = []
    total = len(raw)
    names = input_names(manifest)
    if len(names) > limits['max_files']:
        raise Invalid('input exceeds max_files')
    if total > limits['max_total_bytes']:
        raise Invalid('manifest exceeds max_total_bytes')
    def charge(size):
        nonlocal total
        total += size
    for name in sorted(names):
        try:
            if total > limits['max_total_bytes']:
                raise Invalid('input exceeds max_total_bytes')
            cap = min(limits['max_file_bytes'], limits['max_total_bytes'] - total)
            source = path_under(path.parent, name)
            if name in retained:
                content = read_bounded(source, cap, charge=charge)
                data[name] = content
                sha256, size = digest(content), len(content)
            else:
                sha256, size = hash_bounded(source, cap, charge=charge)
            files['input/' + name] = {'sha256': sha256, 'bytes': size}
        except (OSError, Invalid) as error:
            diagnostics.append(diagnostic('INPUT_FILE', error, path=name))
    profile = None
    if manifest['profile'] in data:
        try:
            profile = bounded_json(data[manifest['profile']], limits)
            validate_profile(profile)
        except (ValueError, UnicodeError) as error:
            diagnostics.append(diagnostic('PROFILE_JSON', error, path=manifest['profile']))
            profile = None
    shared_names = set(manifest['source_closure']) | {manifest['profile']}
    for component in manifest['components'].values():
        shared_names.update(component)
    shared_failed = any(d['path'] in shared_names for d in diagnostics)
    roots = []
    air_summaries = {}
    for root in manifest['roots']:
        statuses = {stage: {'status': 'not_run', 'reason': 'stage not executed by this command'} for stage in STAGES}
        statuses['exported']['reason'] = 'supplied AIR is input evidence; no compiler export was executed'
        statuses['proved']['reason'] = 'declared theorem goals are not checked proof evidence'
        record = dict(root, stages=statuses, observed_functions=[], outcomes={key: 0 for key in OUTCOMES})
        blockers_before = len(diagnostics)
        root_input_failed = any(d['path'] in set(root['air'] + root['contracts']) for d in diagnostics)
        for name in root['air']:
            if name not in data:
                diagnostics.append(diagnostic('AIR_MISSING', 'AIR unavailable', root['id'], name))
                continue
            if name not in air_summaries:
                summary = summarize_air(data[name], profile, limits,
                                        include_boundary=air_boundaries is not None)
                air_summaries[name] = summary[:3]
                if air_boundaries is not None:
                    air_boundaries[name] = summary[3]
            observed, unsupported, issues = air_summaries[name]
            if observed is not None:
                record['observed_functions'].append(observed)
            record['outcomes']['unsupported_semantics'] += unsupported
            diagnostics.extend(diagnostic(code, message, root['id'], name, category)
                               for code, message, category in issues)
        if root['function'] not in record['observed_functions']:
            diagnostics.append(diagnostic('ROOT_NOT_PRESENT', 'root function absent from supplied AIR', root['id']))
        record['input_validation'] = {'status': 'failed' if shared_failed or root_input_failed or len(diagnostics) > blockers_before else 'passed',
                                      'scope': 'declared input readability, bounded JSON syntax, root presence and profile metadata only'}
        record['stages']['analyzed'] = {'status': 'not_run', 'reason': 'JSON syntax preflight is not Zig semantic analysis'}
        record['outcomes']['proof_exclusion'] = len(root['exclusions'])
        roots.append(record)
    report = {'schema': SCHEMA, 'kind': 'air2lean-project-evidence', 'manifest_sha256': digest(raw),
              'float_semantics': manifest['float_semantics'], 'spawn_policy': spawn_policy(manifest), 'profile': profile, 'files': files, 'git': git_state(path.parent), 'roots': roots,
              'diagnostics': diagnostics, 'trust_scope': [
                  'Declared source closure is hashed; completeness is not established by compiler dependencies.',
                  'Input AIR does not attest source export or shipping backend correspondence.',
                  'Translator, exporter, compiler, runtime models and target assumptions remain trusted.',
                  'Theorem declarations, command success and sampled tests do not establish theorem dependency closure.'],
              'outcome_note': 'Zero denotes no recorded observations, not proved absence of an outcome.',
              'capabilities': {'json_preflight': True, 'translation': True, 'compiler_export': False,
                               'proof_checking': False, 'differential_testing': False, 'incremental_cache': False}}
    return manifest, limits, data, report


def _run_bounded(argv, cwd, limits, *, merged, env=None):
    """Raw bounded POSIX execution shared by adapters with different receipt policies."""
    with ExitStack() as streams:
        stdout = streams.enter_context(tempfile.TemporaryFile())
        stderr = stdout if merged else streams.enter_context(tempfile.TemporaryFile())
        logs = (stdout,) if merged else (stdout, stderr)
        def constrain():
            resource.setrlimit(resource.RLIMIT_FSIZE, (limits['max_output_bytes'], limits['max_output_bytes']))
        child = subprocess.Popen(argv, cwd=cwd, stdout=stdout, stderr=stderr, env=env,
                                 start_new_session=True, preexec_fn=constrain)
        def kill_group():
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass  # gone, or only zombies (macOS answers EPERM); wait() reaps the leader
            child.wait()
        def size():
            return sum(os.fstat(log.fileno()).st_size for log in logs)
        deadline = time.monotonic() + limits['timeout_seconds']
        failure = None
        try:
            while child.poll() is None:
                if time.monotonic() >= deadline:
                    failure = 'timeout'
                    break
                if size() > limits['max_output_bytes']:
                    failure = 'output_limit'
                    break
                time.sleep(.02)
            if failure:
                kill_group()
            else:
                # A wrapper exiting before its helpers finish has not completed the stage.
                members = True  # EPERM too: members that cannot be signalled are still there (fail closed)
                try:
                    os.killpg(child.pid, 0)
                except ProcessLookupError:
                    members = False
                except PermissionError:
                    pass
                if members:
                    kill_group()
                    failure = 'descendants'
        except BaseException:
            kill_group()
            raise
        if merged and failure:
            return {'returncode': child.returncode, 'stdout': b'', 'stderr': b'', 'failure': failure}
        if not merged and size() > limits['max_output_bytes']:
            failure = failure or 'output_limit'
        stdout.seek(0)
        out = stdout.read(limits['max_output_bytes'])
        err = b''
        if not merged:
            stderr.seek(0)
            err = stderr.read(max(0, limits['max_output_bytes'] - len(out)))
        if merged and size() > limits['max_output_bytes']:
            failure = failure or 'output_limit'
        return {'returncode': child.returncode, 'stdout': out, 'stderr': err, 'failure': failure}


def run_translation(argv, cwd, limits):
    result = _run_bounded(argv, cwd, limits, merged=True)
    failures = {'timeout': ('TRANSLATION_TIMEOUT', 'translator exceeded timeout'),
                'output_limit': ('TRANSLATION_OUTPUT_LIMIT', 'translator log exceeded limit'),
                'descendants': ('TRANSLATION_DESCENDANTS', 'translator exited with unfinished child processes')}
    if result['failure']:
        code, message = failures[result['failure']]
        return {'status': 'failed', 'code': code, 'message': message}
    passed = result['returncode'] == 0
    return {'status': 'passed' if passed else 'failed',
            'code': 'TRANSLATION_OK' if passed else 'TRANSLATION_FAILED',
            'returncode': result['returncode'],
            'message': result['stdout'].decode('utf-8', errors='replace'), 'argv': argv}


def translate(manifest, limits, data, report, translator, staging):
    if report['diagnostics']:
        return
    translator = translator.resolve(strict=True)
    report['translator'] = {'path': str(translator), 'sha256': hash_bounded(translator, 256 * 1024 * 1024)[0]}
    generated_bytes = 0
    log_bytes = 0
    for root, record in zip(manifest['roots'], report['roots']):
        if generated_bytes >= limits['max_total_output_bytes'] or log_bytes >= limits['max_total_output_bytes']:
            record['stages']['translated'] = {'status': 'not_run', 'reason': 'project output budget exhausted'}
            report['diagnostics'].append(diagnostic('PROJECT_OUTPUT_LIMIT', 'project output budget exhausted', root['id'], category='resource_limit'))
            continue
        rootdir = staging / root['id']
        rootdir.mkdir()
        air_dir = rootdir / 'air'
        air_dir.mkdir()
        for index, name in enumerate(root['air']):
            (air_dir / f'{index:06d}.json').write_bytes(data[name])
        output = rootdir / 'Gen.lean'
        # A legacy manifest profile is the explicit opt-in that legacy AIR needs.
        legacy = ['--profile', 'legacy-abi64-le'] if (report.get('profile') or {}).get('name') == 'legacy-abi64-le' else []
        argv = [str(translator), str(air_dir), '-o', str(output), '--namespace', root['namespace'], '--prefix', root['prefix'], *legacy, '--float-semantics', manifest['float_semantics'], '--spawn-policy', spawn_policy(manifest)]
        child_limits = dict(limits, max_output_bytes=min(limits['max_output_bytes'],
                            limits['max_total_output_bytes'] - generated_bytes,
                            limits['max_total_output_bytes'] - log_bytes))
        result = run_translation(argv, rootdir, child_limits)
        log_bytes += len(result.get('message', '').encode('utf-8'))
        if 'argv' in result:
            result['argv'] = [a.replace(str(staging), '${ARTIFACT_STAGING}') for a in result['argv']]
        if result['status'] == 'passed':
            try:
                generated = read_bounded(path_under(rootdir, 'Gen.lean'), child_limits['max_output_bytes'])
                generated_bytes += len(generated)
                if not generated:
                    raise Invalid('translator produced empty output')
                report['files'][f'generated/{root["id"]}/Gen.lean'] = {'sha256': digest(generated), 'bytes': len(generated)}
            except (OSError, Invalid) as error:
                result = {'status': 'failed', 'code': 'TRANSLATION_ARTIFACT', 'message': str(error)}
        shutil.rmtree(air_dir)
        record['stages']['translated'] = result
        if result['status'] == 'failed':
            shutil.rmtree(rootdir)  # Failed partial files must not accumulate outside the aggregate budget.
            report['diagnostics'].append(diagnostic(result['code'], result['message'], root['id'], category='translator_failure'))


def publish_translation(manifest, limits, data, report, translator, out):
    """Translate into private staging; rename to the fresh `out` only when every root passed."""
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        raise Invalid('artifact already exists; choose a fresh directory')
    with tempfile.TemporaryDirectory(prefix='.air2lean-', dir=out.parent) as temp:
        staging = Path(temp) / 'artifact'
        staging.mkdir()
        translate(manifest, limits, data, report, translator, staging)
        encoded = report_bytes(report, limits)
        if not report['diagnostics']:
            (staging / 'report.json').write_bytes(encoded)
            if out.exists():
                raise Invalid('artifact appeared during translation; refusing replacement')
            os.rename(staging, out)
    return encoded

def report_bytes(report, limits):
    encoder = json.JSONEncoder(sort_keys=True, indent=2, ensure_ascii=False)
    maximum = limits['max_total_output_bytes']
    encoded = bytearray()
    for chunk in encoder.iterencode(report):
        if len(chunk) > maximum - len(encoded):
            raise Invalid('report exceeds max_total_output_bytes')
        # A single string can be a large encoder chunk; bound each UTF-8 copy too.
        for offset in range(0, len(chunk), 65536):
            part = chunk[offset:offset + 65536].encode('utf-8')
            if len(part) > maximum - len(encoded):
                raise Invalid('report exceeds max_total_output_bytes')
            encoded.extend(part)
    if len(encoded) >= maximum:
        raise Invalid('report exceeds max_total_output_bytes')
    encoded.append(10)
    return bytes(encoded)


def atomic_report(path, encoded, overwrite):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        temp = Path(handle.name)
        try:
            handle.write(encoded)
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        if overwrite:
            os.replace(temp, path)
        else:
            os.link(temp, path)  # Atomic no-clobber publication, including concurrent writers.
    finally:
        temp.unlink(missing_ok=True)


def verify_spawn_policy(manifest, stored):
    effective = spawn_policy(manifest)
    historical = 'spawn_policy' not in stored
    if spawn_policy(stored) != effective:
        raise Invalid('artifact spawn_policy differs from manifest')
    # A pre-policy receipt can only describe the historical available default.
    # New receipts also bind each actual translation invocation to that selection.
    roots = stored.get('roots', [])
    if not isinstance(roots, list):
        raise Invalid('invalid artifact roots')
    if not historical and ([r.get('id') if isinstance(r, dict) else None for r in roots]
                           != [r['id'] for r in manifest['roots']]):
        raise Invalid('artifact policy evidence requires complete root inventory')
    for root in roots:
        if not isinstance(root, dict):
            raise Invalid('invalid artifact root')
        stages = root.get('stages', {})
        if not isinstance(stages, dict):
            raise Invalid('invalid artifact stages')
        translated = stages.get('translated', {})
        if not isinstance(translated, dict):
            raise Invalid('invalid artifact translation evidence')
        argv = translated.get('argv', [])
        if not isinstance(argv, list) or any(not isinstance(a, str) for a in argv):
            raise Invalid('invalid artifact translation argv')
        # The wrapper emits two positional arguments followed by option/value pairs.
        # Values (notably --prefix) may themselves look like option names.
        positions = []
        i = 2
        while i < len(argv):
            if argv[i] not in ('-o', '--namespace', '--prefix', '--float-semantics', '--spawn-policy', '--profile') or i + 1 >= len(argv):
                raise Invalid('invalid artifact translation argv')
            if argv[i] == '--spawn-policy':
                positions.append(i)
            i += 2
        if not positions and historical:
            continue
        if (translated.get('status') != 'passed' or len(positions) != 1
                or positions[0] + 1 >= len(argv) or argv[positions[0] + 1] != effective):
            raise Invalid('artifact translation argv does not match spawn_policy')


def verify(path, artifact):
    manifest, limits, data, current = collect(path)
    stored = bounded_json(read_bounded(path_under(artifact, 'report.json'), LIMITS['max_total_bytes']),
                          dict(LIMITS, max_file_bytes=LIMITS['max_total_bytes']))
    obj(stored, ('schema', 'kind', 'files', 'manifest_sha256', 'translator'),
        ('float_semantics', 'spawn_policy', 'profile', 'git', 'roots', 'diagnostics', 'trust_scope', 'outcome_note', 'capabilities'))
    if current['diagnostics'] or current['manifest_sha256'] != stored.get('manifest_sha256'):
        raise Invalid('manifest or inputs invalid/stale')
    if type(stored.get('schema')) is not int or stored.get('schema') != SCHEMA or stored.get('kind') != 'air2lean-project-evidence' or not isinstance(stored.get('files'), dict):
        raise Invalid('invalid artifact report')
    verify_spawn_policy(manifest, stored)
    expected_names = set(current['files']) | {f'generated/{root["id"]}/Gen.lean' for root in manifest['roots']}
    if set(stored['files']) != expected_names:
        raise Invalid('artifact inventory differs from complete project output')
    for name, expected in stored['files'].items():
        obj(expected, ('sha256', 'bytes'))
        if type(expected['bytes']) is not int or not 0 <= expected['bytes'] <= LIMITS['max_total_bytes']:
            raise Invalid('invalid artifact byte count')
        if not isinstance(expected['sha256'], str) or not re.fullmatch('[0-9a-f]{64}', expected['sha256']):
            raise Invalid('invalid artifact digest')
        if name.startswith('generated/'):
            if not re.fullmatch(r'generated/[A-Za-z][A-Za-z0-9_-]*/Gen\.lean', name):
                raise Invalid('invalid generated artifact path')
            source = path_under(artifact, name.removeprefix('generated/'))
            content = read_bounded(source, LIMITS['max_output_bytes'])
            actual = digest(content)
            actual_bytes = len(content)
        else:
            if name not in current['files']:
                raise Invalid('unknown artifact input path')
            actual = current['files'][name]['sha256']
            actual_bytes = current['files'][name]['bytes']
        if actual != expected['sha256'] or actual_bytes != expected['bytes']:
            raise Invalid(f'artifact hash mismatch: {name}')
    tool = stored['translator']
    obj(tool, ('path', 'sha256'))
    if hash_bounded(Path(string(tool['path'])), 256 * 1024 * 1024)[0] != tool['sha256']:
        raise Invalid('translator executable hash mismatch')
    return {'status': 'hashes_match', 'proof_status': 'not_attested', 'artifact': str(artifact)}


# ---------------------------------------------------------------------------
# Per-root verification coverage (I06). Joins manifest roots with a translation
# artifact, a proof receipt attempt (receipt/plan/audit/after JSON) and typed
# differential summaries. Every rule below can only lower a level; no evidence
# source can raise a root to functional verification on its own.

FUNCTIONAL = ('partial_correctness', 'total_correctness')
# `correct_if_returns` (formerly functionally_verified_partial): correct whenever the root
# returns, with a liveness witness that some admissible run returns; termination not proved.
LEVELS = ('none', 'translated', 'compiled', 'tested_sampled', 'proved_scoped',
          'correct_if_returns', 'functionally_verified_total')
# Receipt evidence but the audit: up to proof-receipt.py's MAX_JSON.
EVIDENCE_JSON = dict(LIMITS, max_file_bytes=256 * 1024 * 1024)
DIFF_FAILURES = ('mismatch', 'host_difference', 'input_failure', 'native_harness_failure')
DIFF_EXCLUSIONS = ('illegal_exclusion', 'unspecified_exclusion', 'unspecified_timer_exclusion', 'search_cap',
                   'bounded_no_result')
DIFF_MATCHES = ('value_match', 'error_return_match', 'panic_match', 'trap_match')


def stage(status, reason, **extra):
    return dict(extra, status=status, reason=reason)


def load_evidence(path, limits=EVIDENCE_JSON):
    return bounded_json(read_bounded(path, limits['max_file_bytes']), limits)


def load_audit(path):
    """The report in an audit file (scripts/assurance_report.py)."""
    return assurance_report.decode(load_evidence(path, dict(LIMITS, max_file_bytes=assurance_report.MAX_BYTES)))


def source_sha(row):
    return (row.get('target') or {}).get('sha256') if row.get('kind') == 'symlink' else row.get('sha256')


def run_receipt_verifier(verifier, attempt, limits):
    """The receipt tool owns staleness; any failure or non-current answer is stale."""
    result = _run_bounded([sys.executable, str(verifier), 'verify', str(attempt)], verifier.parent,
                          limits, merged=False)
    detail = (result['stderr'] or result['stdout']).decode('utf-8', errors='replace').strip()
    if result['failure'] or result['returncode'] != 0:
        return False, detail or result['failure'] or f'verifier exited {result["returncode"]}'
    try:
        answer = json.loads(result['stdout'])
    except ValueError:
        return False, 'verifier output is not JSON'
    if not isinstance(answer, dict) or answer.get('status') != 'current':
        return False, 'verifier did not report a current receipt'
    return True, 'proof receipt verifier reported current identities'


EXPORT_LINKS = ('source', 'compiler_patch', 'air', 'profile')


def export_evidence(manifest_path, repo_root):
    """Check an I07 artifact manifest with scripts/artifact-manifest.py (hashing is not reimplemented).

    Returns (links, None) when the manifest is intact, its provenance clean and the source,
    compiler_patch, air and profile links all recompute to the recorded digests; otherwise
    (None, reason). Nothing is rerun: the exporter and compiler stay trusted."""
    try:
        module = _sibling_path('artifact_manifest_evidence', ARTIFACT_MANIFEST)
        report = module.check_manifest(repo_root, manifest_path)
        if report['status'] == 'invalid':
            return None, f'export manifest invalid: {report["problems"]}'
        links = module.load(manifest_path)['links']
        stale = [n for n in EXPORT_LINKS if report['links'][n]['status'] != 'current']
    except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.SubprocessError) as error:
        return None, f'export manifest unusable: {error}'
    if stale or report['problems']:
        return None, f'stale export manifest: links {stale}; problems {report["problems"]}'
    return dict(links, manifest_sha256=report['manifest_sha256']), None


def export_stages(root, links, profile, file_hashes, source_closure):
    """(analyzed, exported) stages for one root from verified export-manifest links.

    exported: the root's AIR and the declared source closure are byte-identical to files recorded in
    the manifest's air and source links, under the same profile name and Zig version.
    analyzed: additionally the recorded profile exports analyzed AIR and equals the project
    profile; legacy AIR carries no such evidence and fails closed."""
    def recorded(name):
        return {row['sha256'] for row in links[name]['files']}
    export_profile = links['profile']['value']['profile']
    problems = [f'AIR {n} not among recorded AIR files' for n in root['air'] if file_hashes.get(n) not in recorded('air')]
    problems += [f'source {n} not among recorded source files' for n in source_closure
                 if file_hashes.get(n) not in recorded('source')]
    if any((profile or {}).get(k) != export_profile.get(k) for k in ('name', 'zig_version')):
        problems.append('project profile name/Zig version differ from the recorded export profile')
    if problems:
        failed = stage('failed', 'export manifest does not establish this root: ' + '; '.join(problems))
        return failed, failed
    common = dict(manifest_sha256=links['manifest_sha256'], links={n: links[n]['sha256'] for n in EXPORT_LINKS})
    exported = stage('passed', 'root AIR and source closure are byte-identical to files recorded in the export manifest, '
                     'whose source, compiler_patch, air and profile links are current; the exporter was not rerun', **common)
    if export_profile.get('export_stage') != 'analyzed-air':
        return stage('failed', f'export profile {export_profile.get("name")} has stage {export_profile.get("export_stage")!r}, '
                     'not analyzed-air: legacy AIR carries no analysis evidence'), exported
    if {k: v for k, v in export_profile.items() if k != 'schema'} != profile:  # the I07 profile link adds the AIR schema
        return stage('failed', 'project profile differs from the recorded analyzed-AIR export profile'), exported
    return stage('passed', 'the bound export profile yields analyzed AIR containing the root function; '
                 'compiler analysis itself is trusted', **common), exported


# The receipt schema scripts/proof-receipt.py seals and verifies (schema 3: caller obligations).
RECEIPT_SCHEMA = 3


def load_receipt(attempt, verifier, limits):
    """Return (bundle, None) or (None, reason). The format is consumed, never extended."""
    try:
        attempt = attempt.resolve(strict=True)
        receipt, plan, after = (load_evidence(path_under(attempt, name)) for name in
                                ('receipt.json', 'plan.json', 'after.json'))
        audit = load_audit(path_under(attempt, 'audit.json'))
        if (not isinstance(receipt, dict) or receipt.get('schema') != RECEIPT_SCHEMA or receipt.get('status') != 'audited'
                or not all(isinstance(x, dict) for x in (plan, audit, after))):
            return None, f'receipt is not a sealed audited schema-{RECEIPT_SCHEMA} receipt'
        if audit.get('status') != 'pass' or not isinstance(audit.get('theorems'), list) or not isinstance(audit.get('nodes'), list):
            return None, 'receipt audit did not pass or lacks theorem/declaration inventory'
        if not isinstance(plan.get('modules'), list) or not isinstance(plan.get('root'), str):
            return None, 'receipt plan lacks module scope or repository root'
        if not isinstance(after.get('profiles'), dict) or not isinstance(after.get('compiled'), list) \
                or not isinstance((after.get('context') or {}).get('sources'), list):
            return None, 'receipt post-build snapshot lacks compiled/profile/source inventory'
    except (OSError, ValueError, UnicodeError) as error:
        return None, f'receipt unreadable: {error}'
    current, detail = run_receipt_verifier(verifier, attempt, limits)
    if not current:
        return None, f'stale or unverifiable receipt: {detail}'
    nodes = {n['name']: n for n in audit['nodes'] if isinstance(n, dict) and isinstance(n.get('name'), str)}
    theorems = {t['name']: t for t in audit['theorems'] if isinstance(t, dict) and isinstance(t.get('name'), str)}
    sources = {row['path']: source_sha(row) for row in after['context']['sources']
               if isinstance(row, dict) and isinstance(row.get('path'), str)}
    compiled_paths = {row['path'] for row in after['compiled'] if isinstance(row, dict) and isinstance(row.get('path'), str)}
    return {'attempt': str(attempt), 'root': Path(plan['root']), 'nodes': nodes, 'theorems': theorems, 'sources': sources,
            'compiled': compiled_paths, 'profiles': after['profiles'],
            'trust': {k: receipt.get(k) for k in ('authentication', 'source_correspondence', 'native_adequacy', 'proof_scope')}}, None


def module_of(relative):
    path = Path(relative)
    if path.is_absolute() or path.suffix != '.lean':
        return None
    parts = path.with_suffix('').parts
    module_name = _lean_deps().MODULE_NAME
    return '.'.join(parts) if all('.' not in p and module_name.fullmatch(p) for p in parts) else None


def self_relation(theorem, definition):
    """How an audited equation relates the generated root to itself, from the kernel statement, else None.

    Both sides of an `Eq` conclusion are recorded (`statement.args`: type, left, right). When both
    apply the root, the equation fixes no result: `reflexive` when the applications are identical
    (`root x = root x`), otherwise a relational property between runs of the root. The relation is
    named when it can be read off the arguments: `commutative` (two arguments swapped),
    `argument_permutation`, `self_composition` (an argument is itself an application of the root,
    e.g. idempotence), `state_relation` (same arguments, other runners or initial states) or
    `other_arguments`. Returns (kind, left arguments, right arguments)."""
    statement = theorem.get('statement')
    args = statement.get('args') if isinstance(statement, dict) else None
    head = statement.get('head') if isinstance(statement, dict) else None
    if not (isinstance(args, list) and len(args) == 3 and isinstance(head, dict) and head.get('name') == 'Eq'):
        return None
    left, right = args[1], args[2]
    if not all(isinstance(side, dict) and side.get('fn') == definition for side in (left, right)):
        return None
    same = lambda key: left.get(key) == right.get(key)
    if same('args') and same('peeled') and same('extra'):
        return 'reflexive', left.get('args'), right.get('args')
    la, ra = left.get('args') or [], right.get('args') or []
    canonical = lambda atoms: sorted(json.dumps(a, sort_keys=True) for a in atoms)
    differing = [i for i, (x, y) in enumerate(zip(la, ra)) if x != y]
    if len(la) == len(ra) and len(differing) == 2 and la[differing[0]] == ra[differing[1]] \
            and la[differing[1]] == ra[differing[0]]:
        kind = 'commutative'  # exactly two arguments swapped
    elif len(la) == len(ra) and la != ra and canonical(la) == canonical(ra):
        kind = 'argument_permutation'
    elif any(isinstance(a, dict) and definition in (a.get('open'), a.get('closed')) for a in la + ra):
        kind = 'self_composition'
    elif la == ra:
        kind = 'state_relation'
    else:
        kind = 'other_arguments'
    return kind, la, ra


def trivial_conclusion(theorem, definition):
    """(binding, reason, relation) of an audited conclusion that names the root yet states no result, else None.

    `trivial_conclusion`: an `Eq` relating the generated root to itself with identical arguments
    (`root x = root x`) fixes no value. `relational_property`: both sides apply the root to different
    arguments or states (`root a b = root b a`): the property is interpreted and reported with its
    relation, but it constrains the root against itself, not against a specification, so it is never
    a direct goal and is refused for functional levels (fail closed). A conclusion without the
    statement structure falls back to the recorded right-hand side. Other conclusions are left to the
    derived strength: they are not called trivial without evidence."""
    relation = self_relation(theorem, definition)
    if relation is not None and relation[0] != 'reflexive':
        kind = relation[0]
        return ('relational_property',
                f'relational property ({kind}): the equation relates the generated root {definition} to itself under '
                'different arguments or states and fixes no result; it is reported but never counted as direct or '
                'functional (state the result against a specification)',
                {'kind': kind, 'left_arguments': relation[1], 'right_arguments': relation[2]})
    shape = theorem.get('conclusion')
    if not isinstance(shape, dict):
        return None
    args = shape.get('args')
    if relation is not None or (shape.get('head') == 'Eq' and isinstance(args, list) and len(args) == 1
                                and isinstance(args[0], dict) and args[0].get('head') == definition):
        return ('trivial_conclusion',
                f'trivial conclusion: the equation only relates the generated root {definition} to itself and fixes no result '
                '(state the result against a specification)', None)
    return None


def compiled_olean(bundle, module):
    suffix = '/.lake/build/lib/lean/' + module.replace('.', '/') + '.olean'
    return any(path.endswith(suffix) for path in bundle['compiled'])


def goal_rows(root, binding, reason):
    return [dict(goal, binding=binding, reason=reason, audited_theorem=None) for goal in root['goals']]


def generated_identity(artifact, stored, root_id):
    """(whole-file hash, hash without the first-line profile record) of a verified artifact's Gen.lean."""
    raw = read_bounded(path_under(artifact, f'{root_id}/Gen.lean'), EVIDENCE_JSON['max_file_bytes'])
    whole = stored['files'][f'generated/{root_id}/Gen.lean']['sha256']
    if digest(raw) != whole:
        raise Invalid(f'generated Lean of {root_id} changed after verification')
    return whole, digest(normalize_generated().split_generated(raw)[1])


def bind_receipt(root, base, generated, bundle, file_hashes):
    """Compiled status plus per-goal theorem bindings for one root.

    The receipt's committed generated module must equal the artifact's, or equal it without the
    first-line profile record when the committed module has none (the legacy layout that
    `check` also accepts)."""
    if generated is None:
        reason = 'no verified translation artifact; generated Lean cannot be bound to the receipt'
        return stage('not_run', reason), goal_rows(root, 'unbound', reason)
    whole, body = generated
    matches = sorted(path for path, entry in bundle['profiles'].items() if isinstance(entry, dict)
                     and (entry.get('sha256') == whole or (entry.get('metadata') is None and entry.get('sha256') == body)))
    gen_modules = sorted({module_of(p) for p in matches} - {None})
    if not gen_modules:
        reason = 'source hash mismatch: receipt compiled no generated Lean byte-identical to the translation artifact'
        return stage('failed', reason), goal_rows(root, 'source_hash_mismatch', reason)
    contracts = {}
    for name in root['contracts']:
        # Lexical path: the receipt inventories (and Lean names) the tracked path, not a symlink target.
        path = base / name
        if not path.is_relative_to(bundle['root']):
            reason = f'contract {name} lies outside the receipt repository'
            return stage('failed', reason), goal_rows(root, 'unbound', reason)
        # Preflight already hashed every declared contract; unreadable ones have no hash.
        recorded = bundle['sources'].get(str(path))
        if recorded is None or recorded != file_hashes.get(name):
            reason = f'source hash mismatch: contract {name} differs from receipt source inventory'
            return stage('failed', reason), goal_rows(root, 'source_hash_mismatch', reason)
        contracts[name] = module_of(path.relative_to(bundle['root']))
    gen_modules = [m for m in gen_modules if compiled_olean(bundle, m)]
    missing = [name for name, m in contracts.items() if not m or not compiled_olean(bundle, m)]
    if not gen_modules or missing:
        reason = f'receipt compiled inventory lacks generated module or contracts {missing}'
        return stage('failed', reason), goal_rows(root, 'unbound', reason)
    compiled = stage('passed', 'current receipt compiled byte-identical generated Lean and declared contracts',
                     generated_modules=gen_modules, generated_paths=matches, receipt=bundle['attempt'])
    definition = claims.root_definition(root)
    contract_modules = set(contracts.values())
    goals = []
    for goal in root['goals']:
        name = next((n for n in (goal['theorem'], root['namespace'] + '.' + goal['theorem']) if n in bundle['theorems']), None)
        row = dict(goal, audited_theorem=name)
        theorem = bundle['theorems'].get(name)
        if theorem is None:
            row.update(binding='missing', reason='theorem absent from receipt audit')
        elif theorem.get('module') not in contract_modules:
            row.update(binding='outside_contracts', reason='theorem module is not a declared contract file')
        elif theorem.get('allowed') is not True or theorem.get('violations'):
            row.update(binding='policy_violation', reason='audited theorem violates dependency policy')
        else:
            found = assess_goal(theorem, root, definition, bundle['nodes'], gen_modules, bundle['theorems'])
            binding, reason = goal_binding(found, definition, bundle['nodes'], gen_modules)
            relation = None
            if binding == 'direct' and (trivial := trivial_conclusion(theorem, definition)) is not None:
                binding, reason, relation = trivial
            if binding == 'direct' and 'bound' in goal and (problem := claims.check_bound(goal['bound'], found['bound'])):
                binding, reason = 'bound_mismatch', problem
            row['theorem_outcome_contract'] = outcomes.theorem_contract(
                goal['strength'], (goal.get('outcomes') or {}).get('admits'),
                (claims.statement_of(theorem) or {}).get('outcomes'))
            if binding == 'direct' and row['theorem_outcome_contract']['status'] == 'rejected':
                binding, reason = 'outcome_contract_mismatch', row['theorem_outcome_contract']['reason']
            row.update(binding=binding, reason=reason)
            if binding in ('trivial_conclusion', 'relational_property'):
                row.update(derived_strength=found['strength'], claim_class=found['claim_class'])
                if relation:
                    row['relation'] = relation
            elif binding == 'unwitnessed':
                row.update(witnesses=found['witnesses'], caps=found['caps'])
            elif binding == 'direct':
                row.update(audited_assumptions={k: sorted(theorem.get(k) or []) for k in
                                                ('axioms', 'opaque_dependencies', 'extern_dependencies', 'compiler_redirections')},
                           derived_strength=found['strength'], claim_class=found['claim_class'],
                           derived_domain=found['domain'], scope=found['scope'], caps=found['caps'],
                           witnesses=found['witnesses'], allocator_creation=found['allocator_creation'],
                           premises=claims.premises_of(theorem, found['claims']))
        goals.append(row)
    return compiled, goals


def assess_goal(theorem, root, definition, nodes, gen_modules, theorems):
    """scripts/claims.py's assessment of a goal theorem against the root's generated definition."""
    return claims.assess(theorem, CLAIM_HEADS, definition,
                         generated=claims.generated_definitions(nodes, set(gen_modules)),
                         allowed=root['assumptions'], audited=theorems, nodes=nodes)


def goal_binding(found, definition, nodes, gen_modules):
    """(binding, reason) of an assessed goal theorem: `direct` only when its conclusion is about
    the generated root definition (from a generated module) applied to its parameters, under a
    registered claim head, with no hypothesis about generated code or claim heads."""
    if found['binding'] == 'no_statement':
        return 'unbound', 'audit lacks the statement structure; regenerate it with the current extractor'
    if found['head_problem']:
        return 'spoofed_head', found['head_problem']
    if found['binding_problem']:
        return 'unsupported_runner', found['binding_problem']
    module = nodes.get(definition, {}).get('module')
    if found['binding'] != 'direct' or module not in gen_modules:
        return 'wrapper_or_unrelated', (f'theorem conclusion is about {found["subject"] or "no recognised computation"} '
                                        f'({found["binding"]}), not generated root definition {definition} in {gen_modules}')
    if found['rejected_hypotheses']:
        return 'rejected_hypothesis', next(c for c in found['caps'] if c.startswith('a hypothesis'))
    nonvacuity = (found['witnesses'] or {}).get('nonvacuity')
    if nonvacuity not in claims.NONVACUOUS:
        # No witness, no claim (audit soundness-2026-10-14 S1): unsatisfiable premises prove nothing.
        return 'unwitnessed', (f'non-vacuity witness {nonvacuity}: the premises may be unsatisfiable, so the theorem '
                               'may prove nothing about the root (nonvacuity_witness, ZigLean/Witness.lean)')
    creation_problem = claims.uncreated(found)
    if creation_problem:
        return 'unwitnessed', creation_problem
    unreached = claims.unreached(found)
    if unreached:
        # A root is an entry point: its premises must hold at program start (audit F3).
        return 'unwitnessed', unreached
    return 'direct', 'audited theorem states its conclusion about the hash-bound generated root definition'


def strength_supported(goal):
    """A type-derivable declared strength counts only up to the derived strength.

    Strengths claims.py cannot derive (resource_bound, correspondence) are never functional."""
    declared, derived = goal['strength'], goal.get('derived_strength')
    if declared not in claims.ORDERED:
        return True
    return derived is not None and claims.ORDERED[derived] >= claims.ORDERED[declared]


def diff_summary(path):
    """A complete schema-1 differential summary, or None."""
    summary = load_evidence(path)
    return summary if isinstance(summary, dict) and summary.get('schema') == 1 and summary.get('complete') is True else None


def diff_cases(path, function):
    """Case rows and skip reasons for an `example.function` root in a summary's case evidence."""
    example, function = function.rsplit('.', 1)
    rows, skipped = [], []
    for line in read_bounded(Path(str(path) + '.jsonl'), 128 * 1024 * 1024).splitlines():
        row = bounded_json(line, LIMITS)
        if not isinstance(row, dict) or row.get('example') != example:
            continue
        if row.get('status') == 'skipped' and function in (row.get('functions') or []):
            skipped.append(row.get('reason'))
        elif row.get('function') == function and isinstance(row.get('status'), str):
            rows.append(row)
    return rows, skipped


def diff_coverage(root, source_closure, file_hashes, summaries):
    """(tested stage, exclusions, case rows read for this root)."""
    if '.' not in root['function']:
        return stage('not_run', 'root function has no example.function form for differential binding'), [], []
    rows, skipped = [], []
    for path in summaries:
        try:
            summary = diff_summary(path)
            if summary is None:
                return stage('failed', f'differential summary {path.name} is incomplete or unsupported'), [], []
            runner = summary.get('runner_runtime_sources')
            bound = [n for n in source_closure if n in file_hashes and isinstance(runner, dict) and n in runner]
            if not bound:
                return stage('failed', f'differential summary {path.name} does not hash any declared source-closure file'), [], []
            stale = [n for n in bound if runner[n] != file_hashes[n]]
            if stale:
                return stage('failed', f'stale differential evidence: source hash differs for {stale}'), [], []
            found, reasons = diff_cases(path, root['function'])
            rows += found
            skipped += reasons
        except (OSError, ValueError, UnicodeError) as error:
            return stage('failed', f'differential evidence unreadable: {error}'), [], []
    counts = {}
    for row in rows:
        counts[row['status']] = counts.get(row['status'], 0) + 1
    exclusions = [f'differential {s}: {counts[s]} sampled case(s)' for s in DIFF_EXCLUSIONS if counts.get(s)]
    exclusions += [f'differential example skipped: {r}' for r in skipped]
    total = sum(counts.values())
    if not total:
        return stage('not_run', 'no differential cases recorded for this root function', counts=counts), exclusions, rows
    # Fail closed on statuses this reader does not know how to classify.
    failures = {s: n for s, n in counts.items() if s in DIFF_FAILURES or s not in DIFF_MATCHES + DIFF_EXCLUSIONS}
    if failures:
        return stage('failed', f'differential failures: {failures}', counts=counts, scope='sampled'), exclusions, rows
    if not any(counts.get(s) for s in DIFF_MATCHES):
        return stage('failed', 'no differential case matched; only exclusions recorded', counts=counts, scope='sampled'), exclusions, rows
    return stage('passed', 'all sampled differential cases matched or were classified exclusions',
                 counts=counts, scope='sampled'), exclusions, rows


def absence_backing(goal, claim):
    """Whether a goal backs an absence claim: a direct goal whose declared strength asserts the
    claim and is supported, with a verified non-vacuity witness, and whose derived domain is
    universal or declared scoped (audit soundness-2026-10-14 S1)."""
    return (goal['binding'] == 'direct' and strength_supported(goal)
            and claim in outcomes.STRENGTH_ABSENCE.get(goal['strength'], ())
            and (goal.get('witnesses') or {}).get('nonvacuity') in claims.NONVACUOUS
            and claims.uncreated(goal) is None
            and (goal.get('scope') == 'universal' or claims.declares_scoped(goal['domain'])))


def absence_claims(goals, counts):
    """Absence claims backed by direct goals, refused when outcome evidence blocks them.

    Sampled evidence never proves absence; it can only refuse a theorem-backed claim."""
    result = {}
    for claim in outcomes.ABSENCE_CLAIMS:
        backing = sorted(g['theorem'] for g in goals if absence_backing(g, claim))
        verdict = outcomes.absence(claim, counts)
        if not backing:
            status, reason = 'not_proved', 'no direct theorem goal asserts this claim; sampled evidence never proves absence'
        else:
            status = 'proved' if verdict['status'] == 'not_refuted' else 'refused'
            reason = verdict['reason']
        result[claim] = {'status': status, 'theorems': backing, 'blocking': verdict['blocking'], 'reason': reason}
    return result


def coverage_level(record, require_export=False):
    stages, goals = record['stages'], record['goals']
    ok = {name: stages[name]['status'] == 'passed' for name in stages}
    direct = [g for g in goals if g['binding'] == 'direct']
    blockers = []
    if record['input_validation']['status'] != 'passed':
        blockers.append('declared inputs failed preflight')
    if not ok['translated']:
        blockers.append('translation not established by a hash-verified artifact')
    for name in ('analyzed', 'exported'):
        if stages[name]['status'] == 'failed' or (require_export and not ok[name]):
            blockers.append(f'{name} not established by a current export manifest ({stages[name]["reason"]})')
    if not ok['compiled']:
        blockers.append('generated Lean not compiled by a current, hash-bound proof receipt')
    if not goals:
        blockers.append('no declared theorem goals')
    blockers += [f'absence claim {v["reason"]}' for v in record['absence_claims'].values() if v['status'] == 'refused']
    for goal in goals:
        if goal['binding'] != 'direct':
            blockers.append(f'goal {goal["theorem"]}: {goal["binding"]} ({goal["reason"]})')
    for goal in direct:  # Other goals already block, and their contracts are unbacked.
        contract = goal.get('outcome_contract') or {}  # Absent only in hand-built records, never in coverage().
        if contract.get('status') == 'refuted':
            blockers.append(f'goal {goal["theorem"]}: outcome contract refuted ({contract["reason"]}; '
                            f'admits {", ".join(contract["admits"])})')
    for goal in direct:
        if not strength_supported(goal):
            caps = '; '.join(goal.get('caps') or [])
            blockers.append(f'goal {goal["theorem"]}: declared {goal["strength"]} exceeds type-derived '
                            f'{goal.get("derived_strength") or "no claim"} ({goal.get("claim_class") or "unclassified"} conclusion'
                            + (f'; {caps})' if caps else ')'))
        elif goal['strength'] in FUNCTIONAL and goal.get('scope') != 'universal':
            blockers.append(f'goal {goal["theorem"]}: derived domain is scoped '
                            f'({json.dumps(goal.get("derived_domain"), sort_keys=True)}; non-vacuity '
                            f'{(goal.get("witnesses") or {}).get("nonvacuity")})')
        if goal.get('scope') != 'universal' and not claims.declares_scoped(goal['domain']):
            blockers.append(f'goal {goal["theorem"]}: declared domain {goal["domain"]!r} is not marked scoped, '
                            'but the derived domain is scoped')
    strengths = {g['strength'] for g in direct if strength_supported(g)}
    if not strengths & set(FUNCTIONAL):
        blockers.append('no direct theorem has functional strength (partial/total correctness)')
    # Every functional precondition (preflight, translated, compiled, all goals direct) is a blocker above.
    functional = not blockers
    total = 'total_correctness' in strengths
    if strengths & set(FUNCTIONAL) and not total:
        blockers.append('termination not proved: only partial_correctness theorems are direct')
    if record['input_validation']['status'] != 'passed' or not ok['translated']:
        level = 'none'
    elif functional:
        level = 'functionally_verified_total' if total else 'correct_if_returns'
    elif not ok['compiled']:
        level = 'translated'
    elif direct:
        level = 'proved_scoped'
    elif ok['tested']:
        level = 'tested_sampled'
    else:
        level = 'compiled'
    return level, blockers


def coverage(path, artifact=None, receipt=None, verifier=None, diffs=(), export_manifest=None,
             repo_root=None, require_export=False):
    manifest, limits, data, report = collect(path)
    base = path.parent
    file_hashes = {name.removeprefix('input/'): entry['sha256'] for name, entry in report['files'].items()
                   if name.startswith('input/')}
    generated, translated = {}, None
    if artifact is not None:
        try:
            verify(path, artifact)
            stored = load_evidence(path_under(artifact, 'report.json'))
            generated = {r['id']: generated_identity(artifact, stored, r['id']) for r in manifest['roots']}
            translated = stage('passed', 'translation artifact hashes match current inputs and translator',
                               artifact=str(artifact))
        except (OSError, ValueError, KeyError, TypeError, UnicodeError) as error:
            translated = stage('failed', f'stale or invalid translation artifact: {error}', artifact=str(artifact))
    bundle, receipt_error = (None, None)
    if receipt is not None:
        bundle, receipt_error = load_receipt(receipt, verifier, dict(limits, timeout_seconds=900))
    export_links, export_error = (None, None)
    if export_manifest is not None:
        export_links, export_error = export_evidence(export_manifest, repo_root or ARTIFACT_MANIFEST.parent.parent)
    roots = []
    for root, evidence in zip(manifest['roots'], report['roots']):
        stages = {name: dict(evidence['stages'][name]) for name in STAGES}
        if export_error:
            stages['analyzed'] = stages['exported'] = stage('failed', export_error)
        elif export_links:
            if evidence['input_validation']['status'] == 'passed':
                stages['analyzed'], stages['exported'] = export_stages(
                    root, export_links, report['profile'], file_hashes, manifest['source_closure'])
            else:
                stages['analyzed'] = stages['exported'] = stage('failed', 'declared inputs failed preflight')
        if translated is not None:
            stages['translated'] = translated
        if receipt is None:
            goals = goal_rows(root, 'no_receipt', 'no proof receipt supplied')
            stages['compiled'] = stage('not_run', 'no proof receipt supplied')
            stages['proved'] = stage('not_run', 'no proof receipt supplied')
        elif bundle is None:
            goals = goal_rows(root, 'stale_receipt', receipt_error)
            stages['compiled'] = stage('failed', receipt_error)
            stages['proved'] = stage('failed', receipt_error)
        else:
            stages['compiled'], goals = bind_receipt(root, base, generated.get(root['id']), bundle, file_hashes)
            bound = sum(g['binding'] == 'direct' for g in goals)
            if stages['compiled']['status'] != 'passed':
                stages['proved'] = stage(stages['compiled']['status'], stages['compiled']['reason'])
            elif goals and bound == len(goals):
                stages['proved'] = stage('passed', 'every declared goal is a direct audited theorem', direct_goals=bound)
            elif bound:
                stages['proved'] = stage('partial', f'{bound} of {len(goals)} declared goals are direct audited theorems', direct_goals=bound)
            else:
                stages['proved'] = stage('failed', 'no declared goal is a direct audited theorem of the generated root', direct_goals=0)
        diff_exclusions, rows = [], []
        if diffs:
            stages['tested'], diff_exclusions, rows = diff_coverage(root, manifest['source_closure'], file_hashes, diffs)
        else:
            stages['tested'] = stage('not_run', 'no differential summary supplied')
        counts = outcomes.count(rows)
        unsupported = evidence['outcomes']['unsupported_semantics']  # exporter-marked AIR instructions
        if unsupported:
            key = outcomes.Outcome.UNSUPPORTED.value
            counts[key] = counts.get(key, 0) + unsupported
        audited = {}
        for goal in goals:
            for key, names in goal.get('audited_assumptions', {}).items():
                audited[key] = sorted(set(audited.get(key, [])) | set(names))
        exclusions = list(root['exclusions']) + diff_exclusions
        if bundle is not None:
            exclusions += [f'proof receipt {k}: {v}' for k, v in bundle['trust'].items() if v and v != 'selected compiled Lean theorem dependency policy only']
        for goal in goals:  # The outcome contract of each goal, judged against the sampled outcomes.
            goal['outcome_contract'] = outcomes.contract(goal['strength'], (goal.get('outcomes') or {}).get('admits'), counts)
        record = {'id': root['id'], 'function': root['function'], 'input_validation': evidence['input_validation'],
                  'stages': stages, 'goals': goals,
                  'contract_domain': [{'theorem': g['theorem'], 'domain': g['domain'], 'scope': g.get('scope'),
                                       'derived': g.get('derived_domain'),
                                       'review': 'derived_from_kernel_type' if g['binding'] == 'direct' else 'unbound'}
                                      for g in goals],
                  'theorem_strength': {'declared': sorted({g['strength'] for g in root['goals']}),
                                       'direct': sorted({g['strength'] for g in goals if g['binding'] == 'direct'}),
                                       'derived': sorted({g['derived_strength'] for g in goals
                                                          if g['binding'] == 'direct' and g.get('derived_strength')}),
                                       'source': 'manifest declaration, counted only up to the strength scripts/claims.py '
                                                 'derives from the audited kernel conclusion'},
                  'assumptions': {'declared': root['assumptions'], 'audited': audited},
                  'exclusions': exclusions, 'outcomes': counts, 'absence_claims': absence_claims(goals, counts)}
        record['level'], record['blockers'] = coverage_level(record, require_export)
        record['fully_functionally_verified'] = record['level'] == 'functionally_verified_total'
        roots.append(record)
    return {'schema': SCHEMA, 'kind': 'air2lean-coverage-report', 'manifest_sha256': report['manifest_sha256'],
            'levels': list(LEVELS), 'roots': roots, 'diagnostics': report['diagnostics'],
            'rules': ['Sampled differential tests never raise a root above tested_sampled.',
                      'A theorem counts only when the computation its audited conclusion is about (kernel type: the '
                      'left side of an equation, the program of a registered triple head) is the generated root '
                      'definition, from a module byte-identical to the verified translation artifact; a root that occurs '
                      'only in a postcondition, a hypothesis or an ignored argument does not count. Claim heads count '
                      'only as the registered declarations (assurance/claim-heads.json: module and fingerprint). A '
                      'hypothesis mentioning a generated definition or claim head rejects the goal unless the definition '
                      'is a root assumption.',
                      'A declared safety/partial/total strength counts only up to the strength scripts/claims.py derives '
                      'from the audited conclusion head (Zig triples, Returns, exact-success equations), capped at safety '
                      'for partial correctness without a liveness witness (ZigLean/Witness.lean); an unclassified '
                      'conclusion derives none. A theorem without a verified non-vacuity witness is never a direct goal '
                      '(binding unwitnessed): it may prove nothing, so it backs no strength and no absence claim. An equation whose right-hand side is the generated root itself '
                      '(`root x = root x`) is a trivial_conclusion and a relational property between runs of the root (`root a b = '
                      'root b a`) a relational_property, reported with its relation: they name the root but fix no result, '
                      'so they are not direct goals and cannot reach proved_scoped.',
                      'The domain is derived from the kernel type: a fixed or derived root argument or initial state, a '
                      'repeated variable or a hypothesis over a quantified argument makes it scoped, which caps the root at '
                      'proved_scoped; a scoped goal must declare its domain as `scoped: ...`.',
                      'Functional verification requires every declared goal to be direct and at least one '
                      'partial/total correctness goal over a universal domain; correct_if_returns needs a partial goal '
                      'with a liveness witness, full verification requires total_correctness.',
                      'Each goal carries an outcome contract (scripts/outcomes.py): the outcomes it admits, by default values and error '
                      'returns, or the `outcomes.admits` the manifest declares (never an outcome its strength rules out or an '
                      'incomplete-evidence class). Sampled outcomes outside it refute the contract and block functional levels; '
                      'incomplete evidence leaves it unassessed; evidence never proves it.',
                      'Stale receipts, source hash mismatches and stale differential evidence fail their stages.',
                      'analyzed and exported pass only from an I07 artifact manifest whose source, compiler_patch, air and '
                      'profile links recompute to the recorded digests and whose air/source files include this root\'s '
                      'hashed AIR and source closure and equal the project profile; a failed stage blocks functional '
                      'levels, and --require-export-evidence also blocks them when no manifest is supplied. The exporter '
                      'and compiler are not rerun.',
                      'An absence claim (no-panic, guaranteed-return) is proved only by a direct goal of matching '
                      'strength. Capped searches, fuel-bounded no-result runs, unspecified results, unsupported timers '
                      '(unspecified_timer, kept apart from unspecified) and unsupported outcomes, or an observed '
                      'failure the claim denies, refuse it and block functional verification. Error returns are '
                      'values and never refuse no-panic.'],
            'trust_scope': report['trust_scope']}


def coverage_text(result):
    lines = []
    for root in result['roots']:
        lines.append(f'{root["id"]} ({root["function"]}): {root["level"]}'
                     + (' [fully functionally verified]' if root['fully_functionally_verified'] else ''))
        for name in STAGES:
            entry = root['stages'][name]
            lines.append(f'  {name:<11} {entry["status"]:<8} {entry.get("reason", entry.get("code", ""))}')
        for goal in root['goals']:
            lines.append(f'  goal {goal["theorem"]} [{goal["strength"]}] domain: {goal["domain"]} -> {goal["binding"]}')
            lines.append(f'    outcome contract: {goal["outcome_contract"]["status"]} (admits {", ".join(goal["outcome_contract"]["admits"])})')
            checked = goal.get('theorem_outcome_contract')
            if checked:
                lines.append(f'    theorem outcome contract: {checked["status"]}'
                             + (f' ({checked["reason"]})' if checked['reason'] else ''))
        lines.append(f'  assumptions: declared {root["assumptions"]["declared"]}; audited axioms '
                     f'{root["assumptions"]["audited"].get("axioms", [])}')
        lines.extend(f'  exclusion: {e}' for e in root['exclusions'])
        lines.extend(f'  absence {claim}: {v["status"]}' + (f' {v["blocking"]}' if v['blocking'] else '')
                     for claim, v in root['absence_claims'].items())
        lines.extend(f'  blocker: {b}' for b in root['blockers'])
    return '\n'.join(lines) + '\n'


def reject_input_overlap(out, manifest_path, manifest):
    protected = {manifest_path} | {manifest_path.parent / name for name in input_names(manifest)}
    if out.resolve() in {p.resolve() for p in protected}:
        raise Invalid('report destination overlaps an input file')


# ---------------------------------------------------------------------------
# Reproducible project check (I03). From one committed manifest: translate, require
# byte-identical committed generated modules, build the contract modules with Lake under
# scripts/build-guard.py, audit them with scripts/assumptions.py, bind the audit to the
# declared goal theorems and their allowed assumptions, check declared strengths with
# scripts/claims.py, and write a record whose `reproducible` section another qualified
# machine must reproduce exactly (`compare-records`).

CHECK_DEFAULTS = {'build_timeout_seconds': 3600, 'audit_timeout_seconds': 3600, 'rss_mib': 8192}
CHECK_MAXIMA = {'build_timeout_seconds': 6 * 3600, 'audit_timeout_seconds': 6 * 3600, 'rss_mib': 64 * 1024}
STANDARD_AXIOMS = ('Classical.choice', 'Quot.sound', 'propext')
# Trust classes assigned by scripts/assumptions.py to project-policy dependencies. Standard
# library opaques/externs/redirections are disclosed but need no manifest entry; unexpected
# classes already make the audited theorem `allowed: false`. Generated axioms and opaques
# (classified by premise) are project assumptions too: the root must declare them.
PROJECT_TRUST = frozenset({'allowed-project-axiom', 'allowed-project-opaque',
                           'allowed-runtime-redirection', 'allowed-project-extern',
                           'generated-premise-axiom', 'generated-premise-opaque'})
TRUST_FIELDS = ('trust_class', 'compiler_trust_class', 'extern_trust_class')
CHECK_STAGES = ('translate', 'reproduce', 'build', 'audit', 'claims', 'inputs_stable')
RECORD_KIND = 'air2lean-project-check-record'
CHECK_TOOLS = {'project': Path(__file__).resolve()}
CHECK_TOOLS.update({key: CHECK_TOOLS['project'].with_name(name) for key, name in
                    (('build_guard', 'build-guard.py'), ('assumptions', 'assumptions.py'), ('claims', 'claims.py'),
                     ('normalize', 'normalize-generated.py'))})


def script_inputs(tools):
    """Snapshot declared tools and their two known physical module-validator helpers.

    A custom auditor may omit its adjacent helper. An existing malformed helper fails;
    these known inputs do not resolve arbitrary Python imports or make execution immutable.
    """
    paths = dict(tools, lean_deps=Path(__file__).resolve().with_name('lean-deps.py'),
                 assumptions_lean_deps=tools['assumptions'].with_name('lean-deps.py'))
    hashes, identities, errors, read = {}, {}, {}, {}
    for role, path in sorted(paths.items()):
        try:
            path = Path(path)
            if role == 'assumptions_lean_deps':
                try:
                    path.lstat()
                except FileNotFoundError:
                    continue
            physical = path.resolve(strict=True)
            if physical not in read:
                read[physical] = hash_bounded(physical, 64 * 1024 * 1024)[0]
            hashes[role], identities[role] = read[physical], physical
        except (OSError, ValueError, RuntimeError) as error:
            errors[role] = str(error)
    return hashes, identities, errors


def check_budget(manifest):
    """Optional proof-checking budget: Lake build and audit timeouts, sampled RSS ceiling."""
    supplied = manifest.get('check', {})
    obj(supplied, (), CHECK_DEFAULTS)
    budget = dict(CHECK_DEFAULTS)
    for key, value in supplied.items():
        if type(value) is not int or not 1 <= value <= CHECK_MAXIMA[key]:
            raise Invalid(f'check.{key} must be an integer from 1 through {CHECK_MAXIMA[key]}')
        budget[key] = value
    return budget


_NORMALIZE = None


def normalize_generated():
    """The generated-profile header parser shared with check.sh (scripts/normalize-generated.py)."""
    global _NORMALIZE
    if _NORMALIZE is None:
        spec = importlib.util.spec_from_file_location('air2lean_normalize_generated', CHECK_TOOLS['normalize'])
        module = importlib.util.module_from_spec(spec)
        sys.dont_write_bytecode = True
        spec.loader.exec_module(module)
        _NORMALIZE = module
    return _NORMALIZE


def reproduced_body(split, manifest, profile, fresh, committed):
    """Header profile and body hash when the fresh translation reproduces the committed module.

    The fresh first-line profile record must agree with the manifest's profile artifact and
    float semantics. A committed module may omit that record (legacy layout) or carry the
    identical one; the remaining bytes must be identical either way."""
    header, body = split(fresh)
    committed_header, committed_body = split(committed)
    if header is not None:
        claimed = header['profile']
        if not isinstance(profile, dict) or any(claimed.get(k) != v for k, v in profile.items()):
            raise ValueError(f'generated profile record {claimed.get("name")}/{claimed.get("zig_version")} '
                             'differs from the manifest profile')
        if header['float_semantics'] != manifest['float_semantics']:
            raise ValueError('generated float_semantics differs from the manifest')
    if committed_header is not None and committed_header != header:
        raise ValueError('committed profile record differs from the fresh translation')
    if body != committed_body:
        raise ValueError('generated definitions differ from the committed module')
    return {'header_profile': header and header['profile'], 'committed_header': committed_header is not None,
            'body_sha256': digest(body)}


def check_modules(manifest):
    """Contract and committed generated modules per root; every root must name both."""
    modules = {}
    for root in manifest['roots']:
        if 'generated' not in root:
            raise Invalid(f'check requires root {root["id"]} to declare its committed generated module')
        names = {'generated': module_of(root['generated']),
                 'contracts': [module_of(name) for name in root['contracts']]}
        if not names['contracts'] or None in names['contracts'] or names['generated'] is None:
            raise Invalid(f'root {root["id"]} needs Lean module paths for generated and at least one contract')
        modules[root['id']] = names
    return modules


def run_guarded(tools, base, staging, name, phase, timeout, budget, lock, command, lock_wait=0):
    """Run one Lake-backed stage under build-guard; the guard's JSON report is the evidence."""
    report_path, log_path = staging / f'{name}-guard.json', staging / f'{name}.log'
    argv = [sys.executable, str(tools['build_guard']), '--cwd', str(base), '--report', str(report_path),
            '--log', str(log_path), '--profile', 'project-check', '--phase', phase,
            '--timeout', str(timeout), '--rss-mib', str(budget['rss_mib']), '--log-bytes', str(16 * 1024 * 1024)]
    argv += ['--lock', str(lock)] if lock else []
    # Always, 0 too (fail at once): omitted, the guard would wait AIR2LEAN_LOCK_WAIT seconds, past
    # the timeout of communicate() below.
    argv += ['--lock-wait', str(lock_wait)]
    child = subprocess.Popen([*argv, '--', *command], cwd=base, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        _, stderr = child.communicate(timeout=timeout + lock_wait + 120)
    except BaseException:
        # The guard owns its workload's process tree: ask it to stop the tree, then wait.
        child.send_signal(signal.SIGTERM)
        try:
            child.wait(timeout=60)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
        raise
    try:
        guard = json.loads(report_path.read_text())
        result = {'outcome': guard['outcome'], 'exit_code': guard['exit_code']}
    except (OSError, ValueError, KeyError, TypeError):
        detail = stderr.decode('utf-8', errors='replace').strip()[-2000:]
        return {'outcome': 'guard_error', 'exit_code': child.returncode, 'detail': detail}, {}
    return result, guard


def node_classes(node):
    return sorted({node.get(k) for k in TRUST_FIELDS if node.get(k)}) if node else ['unresolved']


def audit_goal(root, goal, theorems, nodes, modules):
    """Bind one declared goal to its audited theorem and confirm its assumptions are allowed."""
    name = next((n for n in (goal['theorem'], root['namespace'] + '.' + goal['theorem']) if n in theorems), None)
    row = {'theorem': goal['theorem'], 'audited_theorem': name, 'strength': goal['strength']}
    theorem = theorems.get(name)
    if theorem is None:
        return dict(row, status='missing', reason='goal theorem absent from the audit of the contract modules')
    if theorem.get('module') not in modules['contracts']:
        return dict(row, status='outside_contracts', reason=f'theorem module {theorem.get("module")} is not a declared contract')
    if theorem.get('allowed') is not True or theorem.get('violations'):
        return dict(row, status='policy_violation', violations=sorted(theorem.get('violations') or []),
                    reason='audited theorem violates the assurance dependency policy')
    used = set()
    for key in ('axioms', 'opaque_dependencies', 'extern_dependencies', 'compiler_redirections'):
        used.update(theorem.get(key) or [])
    standard, project = [], []
    for dep in sorted(used):
        node = nodes.get(dep)
        classes = node_classes(node)
        # Unknown nodes and non-standard axioms are never silently treated as standard.
        if dep in STANDARD_AXIOMS or (node and node.get('kind') != 'axiom' and not set(classes) & PROJECT_TRUST):
            standard.append(dep)
        else:
            project.append({'name': dep, 'classes': classes,
                            'policy_key': f'{node["module"]}::{node.get("user_name", dep)}' if node else None})
    declared = set(root['assumptions'])
    unallowed = [p['name'] for p in project if not {p['name'], p['policy_key']} & declared]
    definition = claims.root_definition(root)
    found = assess_goal(theorem, root, definition, nodes, [modules['generated']], theorems)
    row.update(standard_assumptions=standard, project_assumptions=project, subject=found['subject'],
               claim_binding=found['binding'], derived_strength=found['strength'], derived_domain=found['domain'],
               scope=found['scope'], caps=found['caps'], witnesses=found['witnesses'],
               allocator_creation=found['allocator_creation'],
               root_definition_module=nodes.get(definition, {}).get('module'))
    if unallowed:
        return dict(row, status='unallowed_assumption', unallowed=unallowed,
                    reason='project assumptions absent from the root assumptions (and allowlist)')
    binding, reason = goal_binding(found, definition, nodes, [modules['generated']])
    if binding == 'wrapper_or_unrelated' and found['binding'] == 'direct':
        return dict(row, status='unbound_generated',
                    reason=f'audited {definition} is not defined in the committed generated module {modules["generated"]}')
    if binding == 'direct' and (trivial := trivial_conclusion(theorem, definition)) is not None:
        binding, reason, _ = trivial
    if binding != 'direct':
        return dict(row, status=binding, reason=reason)
    if found['scope'] != 'universal' and not claims.declares_scoped(goal['domain']):
        return dict(row, status='domain_mismatch',
                    reason=f'declared domain {goal["domain"]!r} is not marked scoped, but the derived domain is scoped')
    if 'bound' in goal:
        problem = claims.check_bound(goal['bound'], found['bound'])
        if problem:
            return dict(row, status='bound_mismatch', bound=found['bound'], reason=problem)
    return dict(row, status='allowed', reason=None)


def run_claims(tools, manifest_path, audit_path, staging):
    out = staging / 'claims.json'
    # The audit was produced in this run, so a dirty tree is recorded in claims.json, not refused.
    result = subprocess.run([sys.executable, str(tools['claims']), 'check', str(manifest_path), '--allow-dirty',
                             '--assurance', str(audit_path), '--output', str(out)],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=600)
    try:
        claims = load_evidence(out)
        goals = {f'{r["id"]}/{g["theorem"]}': {k: g.get(k) for k in ('status', 'declared_strength', 'derived_strength', 'claim_class', 'reason')}
                 for r in claims['roots'] for g in r['goals']}
    except (OSError, ValueError, UnicodeError, KeyError, TypeError):
        return {'status': 'error', 'exit_code': result.returncode,
                'reason': result.stderr.decode('utf-8', errors='replace').strip()[-2000:]}
    return {'status': claims.get('status'), 'exit_code': result.returncode, 'goals': goals}


def project_check(path, translator, staging, tools=None, lock=None, lock_wait=0):
    """Run the whole check into `staging`; stage failures are recorded, not raised."""
    # A new check must validate with the helper whose current bytes it records.
    _lean_deps.cache_clear()
    overrides = set(tools or {}) & {'lean_deps', 'assumptions_lean_deps'}
    if overrides:
        raise Invalid(f'helper script roles are derived, not configurable: {sorted(overrides)}')
    tools = dict(CHECK_TOOLS, **(tools or {}))
    started = time.monotonic()
    base = path.parent
    try:
        tools['assumptions'] = (base / tools['assumptions']).resolve(strict=True)
    except (OSError, ValueError, RuntimeError) as error:
        raise Invalid(f'assumptions script unavailable: {error}') from error
    scripts, script_identities, script_errors = script_inputs(tools)
    if script_errors:
        raise Invalid(f'script inputs unavailable: {script_errors}')
    manifest, limits, data, report = collect(path)
    budget = check_budget(manifest)
    modules = check_modules(manifest)
    failures = []
    inputs = dict(report['files'])
    toolchain = base / 'lean-toolchain'
    reproducible = {'manifest_sha256': report['manifest_sha256'], 'inputs': inputs, 'check_budget': budget,
                    'modules': modules,
                    'scripts': scripts,
                    'lean_toolchain': toolchain.read_text().strip() if toolchain.is_file() else None,
                    'float_semantics': manifest['float_semantics'], 'spawn_policy': spawn_policy(manifest),
                    'stages': {name: {'status': 'not_run'} for name in CHECK_STAGES}, 'roots': []}
    stages = reproducible['stages']
    host = {'platform': {'system': platform.system(), 'machine': platform.machine(), 'release': platform.release()},
            'python': platform.python_version(), 'git': report['git'], 'manifest': str(path),
            'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
    record = {'schema': SCHEMA, 'kind': RECORD_KIND, 'status': 'failed', 'failures': failures,
              'reproducible': reproducible, 'host': host,
              'note': 'compare-records compares only `reproducible`; `host` holds machine-specific '
                      'evidence (translator and Lake binaries, paths, timing, Git state). '
                      'Script hashes cover declared tools and two known helper roles; Python execution '
                      'and other imports remain within the trusted runtime.'}

    def finish():
        host['elapsed_seconds'] = round(time.monotonic() - started, 3)
        record['status'] = 'failed' if failures else 'reproduced'
        return record

    def translation_failed():
        stages['translate'] = {'status': 'failed', 'codes': sorted({d['code'] for d in report['diagnostics']})}
        failures.extend(f'translate {d["root"] or "project"}: {d["code"]}' for d in report['diagnostics'])
        return finish()

    if report['diagnostics']:
        return translation_failed()
    # 1. Translation into a hash-bound artifact, then re-verification of every recorded hash.
    artifact = staging / 'artifact'
    publish_translation(manifest, limits, data, report, translator, artifact)
    host['translator'] = report.get('translator')
    if report['diagnostics']:
        return translation_failed()
    try:
        verify(path, artifact)
    except (OSError, ValueError, UnicodeError) as error:
        stages['translate'] = {'status': 'failed', 'codes': ['ARTIFACT_VERIFY'], 'reason': str(error)}
        failures.append(f'translation artifact did not verify: {error}')
        return finish()
    generated = {root['id']: report['files'][f'generated/{root["id"]}/Gen.lean']['sha256'] for root in manifest['roots']}
    stages['translate'] = {'status': 'passed', 'generated_sha256': generated}
    # 2. The translation must reproduce the committed module that the contracts import.
    # Only the first-line profile record may differ, and only by being absent from the committed file.
    split = normalize_generated().split_generated
    bodies, mismatched = {}, []
    for root in manifest['roots']:
        try:
            bodies[root['id']] = reproduced_body(split, manifest, report['profile'],
                                                 (artifact / root['id'] / 'Gen.lean').read_bytes(),
                                                 (base / root['generated']).read_bytes())
        except (OSError, ValueError, UnicodeError) as error:
            mismatched.append(root['id'])
            bodies[root['id']] = {'reason': str(error)}
    stages['reproduce'] = {'status': 'failed' if mismatched else 'passed', 'mismatched_roots': mismatched,
                           'roots': bodies}
    if mismatched:
        failures.append(f'fresh translation differs from committed generated module for {mismatched}')
        return finish()
    # 3. Build the contract modules (and their imports, including the generated modules).
    contract_modules = sorted({m for names in modules.values() for m in names['contracts']})
    stages['build'], guard = run_guarded(tools, base, staging, 'build', 'proof', budget['build_timeout_seconds'],
                                         budget, lock, ['lake', 'build', *contract_modules], lock_wait)
    stages['build']['status'] = 'passed' if stages['build']['outcome'] == 'success' else 'failed'
    host['build'] = {k: guard.get(k) for k in ('tools', 'pins', 'workload_seconds', 'peak_sampled_rss_kib', 'log_sha256')}
    if stages['build']['status'] != 'passed':
        failures.append(f'lake build failed: {stages["build"]["outcome"]}')
        return finish()
    # 4. Audit the just-built contract modules. assumptions.py exits 1 when any audited
    # theorem, possibly a non-goal one, violates policy; goal theorems are judged below.
    audit_path = staging / 'assumptions.json'
    audit_command = [sys.executable, str(tools['assumptions']), '--no-build', '--output', str(audit_path)]
    for module in contract_modules:
        audit_command += ['--module', module]
    stages['audit'], guard = run_guarded(tools, base, staging, 'audit', 'check', budget['audit_timeout_seconds'],
                                         budget, lock, audit_command, lock_wait)
    host['audit'] = {k: guard.get(k) for k in ('workload_seconds', 'peak_sampled_rss_kib', 'log_sha256')}
    try:
        if stages['audit']['outcome'] not in ('success', 'child_failed') or stages['audit']['exit_code'] not in (0, 1):
            raise Invalid(f'guard outcome {stages["audit"]["outcome"]}')
        audit = load_audit(audit_path)
        if not isinstance(audit, dict) or audit.get('status') not in ('pass', 'fail') \
                or not isinstance(audit.get('theorems'), list) or not isinstance(audit.get('nodes'), list):
            raise Invalid('assurance report is not a completed audit')
        if audit.get('modules') != contract_modules:
            raise Invalid('assurance audit scope differs from the contract modules')
    except (OSError, ValueError, UnicodeError) as error:
        stages['audit'].update(status='failed', reason=str(error))
        failures.append(f'assumption audit failed: {error}')
        return finish()
    nodes = {n['name']: n for n in audit['nodes'] if isinstance(n, dict) and isinstance(n.get('name'), str)}
    theorems = {t['name']: t for t in audit['theorems'] if isinstance(t, dict) and isinstance(t.get('name'), str)}
    stages['audit'].update(status='passed', audit_status=audit['status'], theorem_count=len(audit['theorems']),
                           policy_sha256=audit.get('policy_sha256'), lean_toolchain=audit.get('lean_toolchain'))
    for root in manifest['roots']:
        goals = [audit_goal(root, goal, theorems, nodes, modules[root['id']]) for goal in root['goals']]
        reproducible['roots'].append({'id': root['id'], 'goals': goals})
        failures.extend(f'goal {root["id"]}/{g["theorem"]}: {g["status"]}' for g in goals if g['status'] != 'allowed')
    if not any(root['goals'] for root in manifest['roots']):
        failures.append('manifest declares no theorem goals')
    # 5. Declared strengths may not exceed the strength derived from audited theorem types.
    stages['claims'] = run_claims(tools, path, audit_path, staging)
    if stages['claims']['status'] != 'pass':
        failures.append(f'claim strength check: {stages["claims"]["status"]}')
    # 6. Inputs (manifest, sources, contracts, committed generated modules) unchanged throughout.
    after = collect(path)[3]['files']
    changed = sorted(name for name in set(inputs) | set(after) if inputs.get(name) != after.get(name))
    after_scripts, after_identities, errors = script_inputs(tools)
    changed += ['script/' + role for role in sorted(set(scripts) | set(after_scripts) | set(errors))
                if (scripts.get(role) != after_scripts.get(role)
                    or script_identities.get(role) != after_identities.get(role) or role in errors)]
    stages['inputs_stable'] = {'status': 'failed' if changed else 'passed', 'changed': changed}
    if changed:
        failures.append(f'inputs changed during check: {changed}')
    return finish()


def check_command(path, translator, out, tools=None, lock=None, lock_wait=0):
    """Publish a fresh directory: artifact, guard reports and logs, audit, claims, record.json."""
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        raise Invalid('check output already exists; choose a fresh directory')
    with tempfile.TemporaryDirectory(prefix='.air2lean-check-', dir=out.parent) as temp:
        staging = Path(temp) / 'check'
        staging.mkdir()
        record = project_check(path, translator, staging, tools, lock, lock_wait)
        encoded = report_bytes(record, LIMITS)
        (staging / 'record.json').write_bytes(encoded)
        if out.exists():
            raise Invalid('check output appeared during the run; refusing replacement')
        os.rename(staging, out)
    return record, encoded


def load_record(path):
    record = load_evidence(path)
    if not isinstance(record, dict) or record.get('schema') != SCHEMA or record.get('kind') != RECORD_KIND \
            or not isinstance(record.get('reproducible'), dict) or not isinstance(record.get('host', {}), dict):
        raise Invalid(f'{path} is not a schema-{SCHEMA} project check record')
    return record


def json_differences(left, right, where, found):
    if len(found) >= 200:
        return
    if isinstance(left, dict) and isinstance(right, dict):
        for key in sorted(set(left) | set(right)):
            json_differences(left.get(key, '<absent>'), right.get(key, '<absent>'), f'{where}.{key}', found)
    elif isinstance(left, list) and isinstance(right, list) and len(left) == len(right):
        for index, (a, b) in enumerate(zip(left, right)):
            json_differences(a, b, f'{where}[{index}]', found)
    elif left != right:
        found.append({'path': where, 'left': left, 'right': right})


def compare_records(left_path, right_path):
    left, right = load_record(left_path), load_record(right_path)
    differences = []
    json_differences(left['reproducible'], right['reproducible'], 'reproducible', differences)
    statuses = {'left': left.get('status'), 'right': right.get('status')}
    reproduced = not differences and all(s == 'reproduced' for s in statuses.values())
    return {'schema': SCHEMA, 'kind': 'air2lean-project-record-comparison',
            'status': 'reproduced' if reproduced else 'not_reproduced', 'record_status': statuses,
            'differences': differences, 'differences_truncated': len(differences) >= 200,
            'hosts': {'left': left.get('host', {}).get('platform'), 'right': right.get('host', {}).get('platform')}}


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ['export']:
        try:
            return _export_module().main(argparse.Namespace(**globals()), argv[1:])
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            print(json.dumps({'schema': SCHEMA, 'diagnostics': [diagnostic('PROJECT_EXPORT', error)]}), file=sys.stderr)
            return 2
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('report', 'translate', 'verify', 'coverage', 'check', 'compare-records', 'closure', 'export'))
    parser.add_argument('manifest', type=Path, help='project manifest; compare-records: first check record')
    parser.add_argument('other', type=Path, nargs='?', help='compare-records: second check record')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--translator', type=Path)
    parser.add_argument('--artifact', type=Path)
    parser.add_argument('--overwrite', action='store_true', help='replace a report file; translation artifacts are immutable')
    parser.add_argument('--receipt', type=Path, help='coverage: proof receipt attempt directory')
    parser.add_argument('--receipt-verifier', type=Path, default=Path(__file__).resolve().with_name('proof-receipt.py'))
    parser.add_argument('--diff', type=Path, action='append', default=[], help='coverage: diff-report summary JSON')
    parser.add_argument('--export-manifest', type=Path,
                        help='coverage: I07 artifact manifest (scripts/proof-receipt.py manifest) binding analyzed/exported evidence')
    parser.add_argument('--export-root', type=Path, help='coverage: repository the export manifest was recorded in (default: this one)')
    parser.add_argument('--require-export-evidence', action='store_true',
                        help='coverage: analyzed and exported must pass for any functional level')
    parser.add_argument('--format', choices=('json', 'text'), default='json')
    parser.add_argument('--require-level', choices=LEVELS, help='coverage: exit 1 if any root is below this level')
    parser.add_argument('--model-registry', type=Path, help='closure: project model registry whose symbols are boundaries')
    parser.add_argument('--lock', type=Path, help='check: build-guard lock (default AIR2LEAN_BUILD_LOCK or the guard default)')
    parser.add_argument('--lock-wait', type=int, default=0, metavar='SECONDS',
                        help='check: seconds each guarded stage may wait for a busy lock (default 0: fail lock_busy)')
    parser.add_argument('--build-guard', type=Path, default=CHECK_TOOLS['build_guard'], help='check: build guard script')
    parser.add_argument('--assumptions-script', type=Path, default=CHECK_TOOLS['assumptions'], help='check: assurance audit script')
    parser.add_argument('--claims-script', type=Path, default=CHECK_TOOLS['claims'], help='check: claim strength script')
    args = parser.parse_args(argv)
    def cancel(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, cancel)
    try:
        if args.command == 'compare-records':
            if not args.other:
                raise Invalid('compare-records requires two check records')
            result = compare_records(args.manifest.resolve(), args.other.resolve())
            print(json.dumps(result, indent=2, sort_keys=True))
            return 0 if result['status'] == 'reproduced' else 1
        if args.command == 'closure':
            closure = _sibling('dependency-closure')
            result = closure.manifest_closure(args.manifest.resolve(), args.model_registry, project=argparse.Namespace(
                load_manifest=load_manifest, bounded_json=bounded_json, read_bounded=read_bounded, path_under=path_under))
            print(closure.text_summary(result) if args.format == 'text' else json.dumps(result, indent=2, sort_keys=True) + '\n', end='')
            return 0 if result['status'] == 'closed' else 1
        if args.command == 'check':
            if not args.out or not args.translator or args.overwrite:
                raise Invalid('check requires --out, --translator and no --overwrite; use a fresh record directory')
            if not 0 <= args.lock_wait <= 86400:
                raise Invalid('--lock-wait must be 0 through 86400 seconds')
            tools = {'build_guard': args.build_guard.resolve(), 'assumptions': args.assumptions_script.resolve(),
                     'claims': args.claims_script.resolve()}
            record, encoded = check_command(args.manifest.resolve(), args.translator, args.out.resolve(), tools,
                                            args.lock and args.lock.resolve(), args.lock_wait)
            print(encoded.decode('utf-8'), end='')
            return 0 if record['status'] == 'reproduced' else 1
        if args.command == 'coverage':
            result = coverage(args.manifest.resolve(), args.artifact and args.artifact.resolve(),
                              args.receipt, args.receipt_verifier.resolve(), [d.resolve() for d in args.diff],
                              args.export_manifest and args.export_manifest.resolve(),
                              args.export_root and args.export_root.resolve(), args.require_export_evidence)
            encoded = report_bytes(result, LIMITS)
            if args.out:
                reject_input_overlap(args.out, args.manifest.resolve(), load_manifest(args.manifest.resolve())[0])
                atomic_report(args.out, encoded, args.overwrite)
            print(coverage_text(result) if args.format == 'text' else encoded.decode('utf-8'), end='')
            if result['diagnostics']:
                return 1
            floor = LEVELS.index(args.require_level) if args.require_level else 0
            return 1 if any(LEVELS.index(r['level']) < floor for r in result['roots']) else 0
        if args.command == 'verify':
            if not args.artifact:
                raise Invalid('verify requires --artifact')
            print(json.dumps(verify(args.manifest.resolve(), args.artifact.resolve())))
            return 0
        manifest, limits, data, report = collect(args.manifest.resolve())
        if args.command == 'translate':
            if not args.out or not args.translator or args.overwrite:
                raise Invalid('translate requires --out, --translator and no --overwrite; use a fresh artifact directory')
            encoded = publish_translation(manifest, limits, data, report, args.translator, args.out.resolve())
        else:
            if args.out:
                reject_input_overlap(args.out, args.manifest.resolve(), manifest)
            encoded = report_bytes(report, limits)
            if args.out:
                atomic_report(args.out, encoded, args.overwrite)
        print(encoded.decode('utf-8'), end='')
        return 1 if report['diagnostics'] else 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print(json.dumps({'schema': SCHEMA, 'diagnostics': [diagnostic('PROJECT_INPUT', error)]}), file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print(json.dumps({'schema': SCHEMA, 'diagnostics': [diagnostic('CANCELLED', 'project command interrupted', category='cancelled')]}), file=sys.stderr)
        return 130


if __name__ == '__main__':
    sys.exit(main())
