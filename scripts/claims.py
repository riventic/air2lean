#!/usr/bin/env python3
"""Derive claim strength from checked theorem types and check declared manifest goals.

The input is an assurance report from scripts/assumptions.py. Its extractor (tools/Assurance.lean)
records each theorem's kernel statement: the binder telescope, the conclusion head as a
declaration (module and fingerprint), the computation each head argument runs, and companion
witness theorems whose statements it recomputes from the theorem's type. No definition is
unfolded for classification. Theorem names, comments and manifest labels never contribute to the
derived claim.
"""
from __future__ import annotations

import argparse
import functools
import importlib.util
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
HEADS_PATH = ROOT / 'assurance/claim-heads.json'

NO_PANIC = 'no-panic'
CORRECT_IF_RETURNED = 'correct-if-returned'
GUARANTEED_RETURN = 'guaranteed-return'
CLAIMS = (NO_PANIC, CORRECT_IF_RETURNED, GUARANTEED_RETURN)
# Return only for schedules satisfying a premise stated in the conclusion. It implies none of
# CLAIMS: it is silent on other schedules and vacuous when the premise is unsatisfiable.
GUARANTEED_RETURN_UNDER_PREMISE = 'guaranteed-return-under-premise'
REGISTRY_CLAIMS = (*CLAIMS, GUARANTEED_RETURN_UNDER_PREMISE)
# Units of an explicit return bound that a registered head can state (`bound` in the registry).
BOUND_UNITS = ('loop_body_runs', 'scheduler_turns')

# Lean's `Eq` (core; a redefinition cannot be imported next to it): the computation is the
# left-hand side.
EQ_HEAD = {'module': 'Init.Prelude', 'program': 1, 'state': []}
# `lhs = pure v` in these monads and `lhs = some (.ok v)` state an exact successful result.
EXACT_SUCCESS = frozenset(CLAIMS)
# `pure` in each of these is a success of the `Zig.Result` (`ExceptT Error Option`) layer.
# `pure` in `Option` is `some` and needs an `Except.ok` value; other monads are not classified.
SUCCESS_MONADS = {'Zig.Result', 'Zig.MemM', 'Zig.MM', 'Zig.M'}

ORDERED = {'safety': 1, 'partial_correctness': 2, 'total_correctness': 3}
FUNCTIONAL = ('partial_correctness', 'total_correctness')
# Witness statuses that establish an inhabited premise telescope (ZigLean/Witness.lean).
NONVACUOUS = ('verified', 'trivial')
# Reachability statuses that pin an entry-point root's premises to its start memory.
REACHED = ('verified', 'trivial', 'not_required')
FINGERPRINT = re.compile(r'[0-9a-f]{32}')
# Claims that the asm entries' fault conditions carry (ASM-04): the model throws `trap` exactly
# when an entry's `AsmFault` holds, so absence of a failure is only as good as that condition.
ABSENCE_CLAIMS = frozenset({NO_PANIC, GUARANTEED_RETURN})
FAULT_PREMISE = 'ASM-04'


@functools.cache
def generated_opaques() -> tuple:
    """(name regex, premises) of each numbered opaque a `generated_declarations` rule of
    assurance/policy.json classifies (`airAsm_<n>`, `airAsmFx_<n>`): the one source of truth for
    which opaque stands for which premise, shared with the assurance audit."""
    policy = ASSUMPTIONS.load_policy(ROOT / 'assurance/policy.json')
    return tuple((re.compile(r'(?:^|\.)' + re.escape(entry['name']).replace(re.escape('<n>'), '[0-9]+') + r'\Z'),
                  tuple(entry['premises']))
                 for entry, pattern in ASSUMPTIONS.generated_rules(policy)
                 if entry['kind'] == 'opaque' and pattern is not None and '<n>' in entry['name'])


def premises_of(theorem: dict, claims) -> list[str] | None:
    """Premises a theorem's claims rest on that its type does not show (S7): ASM-01 for an asm
    opaque in its closure, and ASM-04 too if it claims no-panic or guaranteed-return over one;
    the premises of the generated axioms and opaques it reaches (`declaration_premises`);
    the instruction-model premise (ASM-07) for a closure that reaches the model, so a defined asm
    block (A02); the memory-model adequacy premise (ORD-06) for a concurrency claim (C12). None
    if the report lacks the closure (`opaque_dependencies`, `runtime_modules`)."""
    opaques = theorem.get('opaque_dependencies')
    memory = memory_model_premises(theorem)
    if not isinstance(opaques, list) or memory is None:
        return None
    memory = instruction_model_premises(theorem) + memory
    found = []
    for name in opaques:
        for regex, premises in generated_opaques():
            if isinstance(name, str) and regex.search(name):
                found += [p for p in premises if p not in found]
    # An absence claim over an opaque whose premises imply ASM-04 (an asm opaque: ASM-01) carries
    # the entry's fault condition. A defined block's fault set is the instruction model's (ASM-07).
    if ABSENCE_CLAIMS & set(claims) and FAULT_PREMISE not in found \
            and FAULT_PREMISE in PREMISES.close(premise_config(), {p: [] for p in found}):
        found.append(FAULT_PREMISE)
    # The premises of the generated axioms and opaques it reaches (scripts/assumptions.py
    # `declaration_premises`: assumed model evidence, extern bindings, asm effect contracts).
    declared = [p for p in theorem.get('declaration_premises') or () if isinstance(p, str) and p not in found]
    return found + declared + [p for p in memory if p not in found and p not in declared]


def instruction_model_premises(theorem: dict) -> list[str]:
    """ASM-07 for each architecture (`ASM-07/aarch64`) whose instruction model the theorem's
    closure reaches (assurance/premises.json `runtime_modules`), and what it implies (ASM-08, the
    assembler): the value and the fault set of a defined asm block are the model's, which no
    hypothesis in the theorem's type shows."""
    config = premise_config()
    halves = {p for m in theorem.get('runtime_modules') or () for p in config['runtime_modules'].get(m, ())
              if p != PREMISES.base_id(p)}
    return sorted(PREMISES.close(config, {p: [] for p in halves}))


def memory_model_premises(theorem: dict) -> list[str] | None:
    """[ORD-06] when the runtime modules the theorem's closure reaches carry a concurrency premise
    (assurance/premises.json `memory_model`, closed under `implies`), else []. A concurrency claim
    never hides behind a race-freedom statement: the claim names the adequacy premise. None if
    the report lacks `runtime_modules` or one has no premise mapping (scripts/premises.py
    check rejects such a module)."""
    modules = theorem.get('runtime_modules')
    config = premise_config()
    if not isinstance(modules, list) or any(m not in config['runtime_modules'] for m in modules):
        return None
    via = {p: [] for m in modules for p in config['runtime_modules'][m]}
    reached = PREMISES.close(config, via)
    model = config['memory_model']
    return [model['premise']] if set(model['concurrency']) & set(reached) else []


@functools.cache
def premise_config() -> dict:
    return PREMISES.load_config(ROOT / PREMISES.CONFIG)


def load_heads(path: Path = HEADS_PATH) -> dict:
    """The registered claim heads (assurance/claim-heads.json)."""
    return load_registry(path)[0]


@functools.cache
def reserved_names() -> frozenset:
    """The reserved claim-head names of assurance/claim-heads.json."""
    return frozenset(load_registry()[1])


def load_registry(path: Path = HEADS_PATH) -> tuple[dict, dict]:
    """(registered heads, reserved names with the module that defined them) of a claim-head
    registry. A reserved name is a retired claim head: no audited declaration of that name
    supports a claim, so it needs no import."""
    data = json.loads(Path(path).read_text())
    if not isinstance(data, dict) or data.get('schema_version') != 1 or not isinstance(data.get('heads'), dict) \
            or not isinstance(data.get('reserved'), dict):
        raise ValueError('unsupported claim-head registry schema')
    for name, module in data['reserved'].items():
        if name in data['heads'] or name == 'Eq' or not name or not isinstance(module, str) or not module:
            raise ValueError(f'invalid reserved claim-head name: {name}')
    for name, entry in data['heads'].items():
        valid = (isinstance(entry, dict) and name != 'Eq'
                 and {'module', 'fingerprint', 'claims', 'program', 'state'} <= set(entry)
                 and isinstance(entry['module'], str) and bool(entry['module'])
                 and isinstance(entry['fingerprint'], str) and FINGERPRINT.fullmatch(entry['fingerprint'])
                 and isinstance(entry['claims'], list) and bool(entry['claims'])
                 and set(entry['claims']) <= set(REGISTRY_CLAIMS)
                 and entry.get('bound', None) in (None, *BOUND_UNITS)
                 and ('bound' in entry) == ('bound_arg' in entry)
                 and type(entry.get('bound_arg', 0)) is int and entry.get('bound_arg', 0) >= 0
                 and type(entry['program']) is int and entry['program'] >= 0
                 and isinstance(entry['state'], list) and all(type(i) is int and i >= 0 for i in entry['state']))
        if not valid:
            raise ValueError(f'invalid claim-head registry entry: {name}')
    return data['heads'], data['reserved']


def _head(shape) -> str | None:
    if not isinstance(shape, dict):
        return None
    head = shape.get('head')
    return head if isinstance(head, str) else None


def _args(shape) -> list:
    args = shape.get('args', []) if isinstance(shape, dict) else []
    return args if isinstance(args, list) else []


def _exact_success(value) -> bool:
    """Whether an equation's right-hand side is a successful result."""
    head, args = _head(value), _args(value)
    if head == 'Pure.pure' and len(args) == 2:
        monad, inner = _head(args[0]), args[1]
        if monad in SUCCESS_MONADS:
            return True
        head, args = ('Option.some', [inner]) if monad == 'Option' else (None, [])
    return head == 'Option.some' and len(args) == 1 and _head(args[0]) == 'Except.ok'


def statement_of(theorem) -> dict | None:
    statement = theorem.get('statement') if isinstance(theorem, dict) else None
    return statement if isinstance(statement, dict) else None


def head_entry(theorem, heads, nodes=None, reserved=None):
    """(head name, registry entry or None, identity problem or None).

    A head counts only as the registered declaration: the same defining module and fingerprint
    of its kernel type and value. A reserved name (`reserved`, default the registry's) is a
    problem whatever its declaration. Any other unregistered head has neither an entry nor a
    problem."""
    statement = statement_of(theorem)
    if statement is None:
        return None, None, 'audit lacks the statement structure; regenerate it with the current extractor'
    head = statement.get('head')
    if not isinstance(head, dict) or not isinstance(head.get('name'), str):
        return None, None, None
    name = head['name']
    if name in (reserved_names() if reserved is None else reserved):
        return name, None, (f'conclusion head {name} is a reserved claim-head name (a retired legacy judgment, '
                            'assurance/claim-heads.json): it supports no claim, whatever its module')
    entry = EQ_HEAD if name == 'Eq' else heads.get(name)
    if entry is None:
        return name, None, None
    expected = (entry['module'], entry.get('fingerprint'))
    found = (head.get('module'), head.get('fingerprint') if name != 'Eq' else None)
    node = (nodes or {}).get(name)
    if found != expected or (node is not None and node.get('module') != entry['module']):
        return name, None, (f'conclusion head {name} is the declaration in {found[0] or "?"} '
                            f'(fingerprint {found[1]}), not the registered one in {expected[0]}')
    return name, entry, None


def claims_of(theorem, heads, nodes=None, reserved=None) -> frozenset[str]:
    """Claims supported by a theorem's conclusion; unknown, unregistered or reserved heads
    support none."""
    name, entry, _ = head_entry(theorem, heads, nodes, reserved)
    if entry is None:
        return frozenset()
    if name == 'Eq':
        args = _args(theorem.get('conclusion'))
        return EXACT_SUCCESS if len(args) == 1 and _exact_success(args[0]) else frozenset()
    return frozenset(entry['claims'])


def claim_class(claims) -> str:
    for claim in reversed(CLAIMS):
        if claim in claims:
            return claim
    return GUARANTEED_RETURN_UNDER_PREMISE if GUARANTEED_RETURN_UNDER_PREMISE in claims else 'unclassified'


def bound_of(entry, statement=None) -> dict | None:
    """The explicit bound stated by a registered conclusion head, or None: its unit, and from the
    head's bound argument (`bound_arg`) its value when the argument is a closed number (`value`)
    and its printed form (`expr`), as the extractor records them."""
    unit = entry.get('bound') if isinstance(entry, dict) else None
    if not unit:
        return None
    args = _args(statement)
    index = entry.get('bound_arg')
    arg = args[index] if type(index) is int and index < len(args) and isinstance(args[index], dict) else {}
    nat = arg.get('nat') if isinstance(arg.get('nat'), dict) else {}
    value, expr = nat.get('value'), nat.get('pp')
    return {'unit': unit, 'value': value if type(value) is int and value >= 0 else None,
            'expr': expr if isinstance(expr, str) else None}


def cost_bound_status(bound: dict | None) -> str:
    """Describe the conclusion's bound without inferring one from mode atoms or ticks."""
    return 'no cost bound established' if bound is None else 'explicit bound in theorem conclusion'


def check_bound(declared, found) -> str | None:
    """Why a manifest goal's `bound` is not what the theorem proves, or None. A declared
    `{unit, max}` needs a closed proved bound of that unit at most `max` (a smaller bound implies
    it); a declared `{unit, expr}` needs exactly that printed bound (whitespace aside), for a bound
    over the theorem's variables. Anything else is rejected: the bound is checked, never assumed."""
    if not isinstance(declared, dict) or 'unit' not in declared or len(declared) != 2 or not (
            ('max' in declared and type(declared['max']) is int and declared['max'] >= 0) or
            ('expr' in declared and isinstance(declared['expr'], str) and declared['expr'].strip())):
        return 'a declared bound is {"unit": U, "max": N} or {"unit": U, "expr": "<printed bound>"}'
    if found is None:
        return f'declared a {declared["unit"]} bound, but the conclusion states no bound'
    if found['unit'] != declared['unit']:
        return f'declared a {declared["unit"]} bound, but the conclusion bounds {found["unit"]}'
    if 'max' in declared:
        if found['value'] is None:
            return (f'declared max {declared["max"]}, but the proved bound is not a closed number '
                    f'({found["expr"] or "unknown"}); declare it as "expr"')
        if found['value'] > declared['max']:
            return f'the proved bound {found["value"]} exceeds the declared max {declared["max"]}'
        return None
    norm = lambda text: ' '.join(text.split())
    if found['expr'] is None or norm(found['expr']) != norm(declared['expr']):
        return f'the proved bound {found["expr"] or "unknown"} is not the declared {declared["expr"]}'
    return None


def derived_strength(claims) -> str | None:
    if GUARANTEED_RETURN in claims and CORRECT_IF_RETURNED in claims:
        return 'total_correctness'
    if CORRECT_IF_RETURNED in claims:
        return 'partial_correctness'
    if NO_PANIC in claims:
        return 'safety'
    return None


def _bvar(atom):
    return atom.get('bvar') if isinstance(atom, dict) and type(atom.get('bvar')) is int else None


def _list(value):
    return value if isinstance(value, list) else []


def _subject(statement, entry):
    """The descriptor of the computation the claim is about, or None."""
    args = _list(statement.get('args'))
    index = entry['program']
    return args[index] if index < len(args) and isinstance(args[index], dict) else None


def _domain(statement, entry, subject):
    """Which root parameters (and initial state) are universally quantified, from the kernel
    type: a fixed or derived argument, a repeated variable, a fixed initial state or any other
    binder over a quantified argument (a hypothesis, also one wrapped in a non-Prop type such as
    `PLift`) makes the domain scoped. `variables` are the telescope indices of the arguments."""
    binders = _list(statement.get('binders'))
    name = lambda i: binders[i].get('name') if 0 <= i < len(binders) and isinstance(binders[i], dict) else f'#{i}'
    kinds, args = _list(subject.get('params')), _list(subject.get('args'))
    rows, used, fixed = [], [], []
    for position, atom in enumerate(args[:len(kinds)]):
        kind, var = kinds[position], _bvar(atom)
        if kind != 'default' and var is None:
            continue  # implicit/instance arguments are types and instances, not inputs
        rows.append({'position': position, 'argument': name(var) if var is not None else 'fixed'})
        (used.append(var) if var is not None else fixed.append(f'parameter {position}'))
    heads_args = _list(statement.get('args'))
    state = _list(subject.get('extra')) + args[len(kinds):] + [
        heads_args[i].get('atom') for i in entry['state'] if i < len(heads_args) and isinstance(heads_args[i], dict)]
    for position, atom in enumerate(state):
        var = _bvar(atom)
        rows.append({'state': position, 'argument': name(var) if var is not None else 'fixed'})
        (used.append(var) if var is not None else fixed.append(f'initial state {position}'))
    repeated = sorted({name(v) for v in used if used.count(v) > 1})
    constrained = [b.get('name') for i, b in enumerate(binders) if isinstance(b, dict) and i not in used
                   and set(_list(b.get('uses'))) & set(used)]
    scoped = bool(fixed or repeated or constrained)
    return {'scope': 'scoped' if scoped else 'universal', 'arguments': rows, 'fixed': fixed,
            'repeated': repeated, 'constrained_by': constrained, 'variables': sorted(set(used))}


def _witness(statement, kind, audited):
    """A companion's status; a verified companion must itself be an allowed audited theorem."""
    witness = (statement.get('witnesses') or {}).get(kind) if isinstance(statement.get('witnesses'), dict) else None
    if not isinstance(witness, dict):
        return 'absent'
    status = witness.get('status')
    if status == 'verified':
        companion = (audited or {}).get(witness.get('theorem'))
        if not isinstance(companion, dict) or companion.get('allowed') is not True:
            return 'unaudited'
    return status if isinstance(status, str) else 'absent'


def allocator_creation(statement, audited):
    """Creation triples for every concrete allocator contract in the checked proof closure.

    The extractor binds each triple's post to the exact invariant family, including an available
    positive fee and inhabited request domain, and recomputes its FAdmit companion. All three declarations must pass policy;
    a name, an unrelated total theorem, or an unaudited companion supplies no evidence.
    """
    entries = statement.get('allocator_creation')
    if not isinstance(entries, list):
        return {'status': 'absent', 'contracts': []}
    checked = []
    for entry in entries:
        if not isinstance(entry, dict):
            return {'status': 'malformed', 'contracts': checked}
        status = entry.get('status')
        if not isinstance(status, str) or not status:
            status = 'malformed'
        contract, creation = (audited or {}).get(entry.get('contract')), (audited or {}).get(entry.get('theorem'))
        admit = entry.get('admissibility')
        if status == 'verified':
            binding, applications = entry.get('admission_binding'), entry.get('applications')
            if binding == 'checked_client_context':
                bound = (isinstance(applications, list) and bool(applications)
                         and all(isinstance(use, dict) and use.get('root_bound') is True
                                 and all(isinstance(use.get(field), str) and use[field]
                                         for field in ('application', 'admission', 'evidence'))
                                 for use in applications))
            else:
                bound = binding == 'constant_precondition'
            if not bound:
                status = 'unbound_admissibility'
            elif not all(isinstance(t, dict) and t.get('allowed') is True for t in (contract, creation)):
                status = 'unaudited'
            elif not isinstance(admit, dict) or admit.get('status') != 'verified':
                status = 'inadmissible'
            elif _witness(statement_of(creation) or {}, 'nonvacuity', audited) != 'verified':
                status = 'inadmissible'
            elif ((statement_of(creation) or {}).get('witnesses') or {}).get('nonvacuity') != admit:
                status = 'mismatch'
        checked.append({**entry, 'status': status})
    failed = next((e for e in checked if e['status'] != 'verified'), None)
    return {'status': failed['status'] if failed else ('verified' if checked else 'not_required'),
            'contracts': checked}


def uncreated(found):
    """Why a claim lacks verified creation of an allocator it uses, or None."""
    creation = found.get('allocator_creation') or {}
    if creation.get('status') in ('verified', 'not_required'):
        return None
    return (f'allocator creation companion {creation.get("status", "absent")}: every concrete allocator '
            'contract needs a verified total creation triple into its invariant, positive fee and inhabited request domain, '
            'with an audited FAdmit companion (soundness audit F2)')


def assess(theorem, heads, definition=None, *, generated=(), allowed=(), audited=None, nodes=None,
           reserved=None) -> dict:
    """Everything a goal binding needs, derived from the theorem's kernel statement.

    `definition` is the root's generated definition, `generated` every definition of its
    generated module, `allowed` the root's declared assumptions, `audited` the audit's theorems
    by name, `reserved` the reserved head names (default the registry's). `strength` is the
    type-derived strength after the caps listed in `caps`."""
    reserved = reserved_names() if reserved is None else reserved
    name, entry, problem = head_entry(theorem, heads, nodes, reserved)
    found = claims_of(theorem, heads, nodes, reserved)
    result = {'head': name, 'head_problem': problem, 'claims': [c for c in REGISTRY_CLAIMS if c in found],
              'claim_class': claim_class(found), 'type_strength': derived_strength(found),
              'bound': bound_of(entry, statement_of(theorem)),
              'subject': None, 'binding': None, 'binding_problem': None, 'domain': None, 'rejected_hypotheses': [],
              'witnesses': None, 'allocator_creation': None, 'caps': [], 'strength': None, 'scope': 'scoped'}
    statement = statement_of(theorem)
    if statement is None:
        result['binding'] = 'no_statement'
        result['caps'].append(problem)
        return result
    subject = _subject(statement, entry) if entry is not None else None
    result['subject'] = subject.get('fn') if subject else None
    runner_error = subject.get('runner_error') if subject else None
    if isinstance(runner_error, str) and runner_error:
        result['binding_problem'] = runner_error
    if definition is None:
        result['binding'] = None
    elif subject is not None and subject.get('fn') == definition:
        result['binding'] = 'direct'
    else:
        mentioned = definition in _list(theorem.get('conclusion_dependencies'))
        result['binding'] = 'mentions' if mentioned else 'unrelated'
    domain = _domain(statement, entry, subject) if subject is not None else None
    variables = set(domain.pop('variables')) if domain else set()
    # Every binder other than the root's own arguments is a premise, whether a Prop or a
    # proposition wrapped in a type (`PLift`, a structure of proofs).
    # A declared root assumption may allow generated code, never a claim head (registered or reserved).
    code = (set(generated) | ({definition} if definition else set())) - set(allowed)
    blocked = code | set(heads) | set(reserved)
    for index, binder in enumerate(_list(statement.get('binders'))):
        if isinstance(binder, dict) and index not in variables:
            bad = sorted(set(_list(binder.get('defs'))) & blocked)
            if bad:
                result['rejected_hypotheses'].append({'hypothesis': binder.get('name'), 'mentions': bad})
    witnesses = {kind: _witness(statement, kind, audited) for kind in ('nonvacuity', 'liveness', 'reachability')}
    result['witnesses'] = witnesses
    result['allocator_creation'] = allocator_creation(statement, audited)
    strength, caps = result['type_strength'], result['caps']
    if creation_problem := uncreated(result):
        caps.append(creation_problem)
        strength = None
    if problem:
        caps.append(problem)
    if result['binding_problem']:
        caps.append(result['binding_problem'])
        strength = None
    if result['rejected_hypotheses']:
        caps.append('a hypothesis mentions a generated definition or claim head: '
                    + '; '.join(f'{h["hypothesis"]} mentions {", ".join(h["mentions"])}' for h in result['rejected_hypotheses']))
        strength = None
    nonvacuous = witnesses['nonvacuity'] in NONVACUOUS
    # No witness, no claim: unsatisfiable premises make the theorem prove nothing, not "safety"
    # (audit soundness-2026-10-14 S1).
    if strength is not None and not nonvacuous:
        caps.append(f'non-vacuity witness {witnesses["nonvacuity"]}: the premises may be unsatisfiable, so the '
                    'theorem may prove nothing and supports no claim (nonvacuity_witness, ZigLean/Witness.lean)')
        strength = None
    if strength == 'partial_correctness' and witnesses['liveness'] != 'verified':
        caps.append(f'liveness witness {witnesses["liveness"]}: no admissible run is shown to return '
                    '(liveness_witness, ZigLean/Witness.lean)')
        strength = 'safety'
    result['strength'] = strength
    if domain is not None:
        # Unwitnessed premises may be unsatisfiable: the domain may be empty.
        domain['nonvacuity'] = witnesses['nonvacuity']
        if not nonvacuous:
            domain['scope'] = 'scoped'
        result['domain'], result['scope'] = domain, domain['scope']
    return result


def audited_theorems(report: dict, companions: bool = True) -> dict:
    """The report's theorem entries by name, after validating the report's shape. With
    `companions`, also the theorems of the registered witness fixtures the audit loaded
    (`witness_theorems`, assurance/witness-fixtures.json): companions, not claims."""
    if not isinstance(report, dict) or report.get('schema_version') != 1:
        raise ValueError('unsupported assurance report schema')
    if report.get('status') not in ('pass', 'fail') or not isinstance(report.get('theorems'), list):
        raise ValueError('assurance report is not a completed audit')
    witnesses = report.get('witness_theorems', [])
    if not isinstance(witnesses, list):
        raise ValueError('invalid witness_theorems in assurance report')
    audited = {}
    # (a fixture's theorem backs a companion only: `check_goal` never takes it as a goal)
    fixture = [{**t, 'companion_only': True} if isinstance(t, dict) else t for t in witnesses]
    for theorem in report['theorems'] + (fixture if companions else []):
        if not isinstance(theorem, dict) or not isinstance(theorem.get('name'), str):
            raise ValueError('invalid theorem entry in assurance report')
        if 'conclusion' not in theorem or 'statement' not in theorem:
            raise ValueError(f'assurance report lacks a conclusion structure for {theorem["name"]}; regenerate it')
        if theorem['name'] in audited:
            raise ValueError('duplicate theorem in assurance report')
        audited[theorem['name']] = theorem
    return audited


def caller_obligations(report: dict) -> dict:
    """W1: a theorem over a function with a caller-supplied Allocator/Io parameter is about
    callers that pass the model one (docs/premises.md ALC-09, IOM-01); the claim names that
    premise. Theorem name -> premise IDs."""
    nodes = report.get('nodes')
    # A trimmed fixture report has no dependency graph; every extractor report has one.
    if not isinstance(nodes, list) or not all(isinstance(n, dict) and 'dependencies' in n for n in nodes):
        return {}
    return MARKERS.caller_obligations(report, ROOT)


def classify(report: dict, heads: dict | None = None, reserved=None) -> dict:
    audited = audited_theorems(report)
    heads = load_heads() if heads is None else heads
    nodes = nodes_of(report)
    obligations = caller_obligations(report)
    theorems = []
    for theorem in audited_theorems(report, companions=False).values():
        found = assess(theorem, heads, audited=audited, nodes=nodes, reserved=reserved)
        theorems.append({'name': theorem['name'], 'module': theorem.get('module', ''),
                         'conclusion_head': found['head'], 'head_problem': found['head_problem'],
                         'subject': found['subject'], 'claims': found['claims'],
                         'claim_class': found['claim_class'], 'derived_strength': found['strength'],
                         'type_strength': found['type_strength'], 'bound': found['bound'],
                          'cost_bound_status': cost_bound_status(found['bound']),
                         'witnesses': found['witnesses'], 'allocator_creation': found['allocator_creation'],
                         'caps': found['caps'],
                         'outcomes': (statement_of(theorem) or {}).get('outcomes'),
                         'caller_obligations': obligations.get(theorem['name'], []),
                         'premises': premises_of(theorem, found['claims']),
                         'allowed': theorem.get('allowed') is True})
    return {'schema_version': 1, 'theorems': sorted(theorems, key=lambda t: t['name'])}


def nodes_of(report) -> dict:
    return {n['name']: n for n in report.get('nodes') or [] if isinstance(n, dict) and isinstance(n.get('name'), str)}


def generated_definitions(nodes, modules) -> set:
    """Definitions of the root's generated module(s), from the audited declaration graph."""
    return {name for name, node in nodes.items() if node.get('module') in modules and node.get('kind') == 'definition'}


def declares_scoped(domain) -> bool:
    """A manifest domain that admits a scoped claim (docs/claim-strength.md)."""
    return isinstance(domain, str) and domain.strip().lower().startswith('scoped')


def unreached(found: dict) -> str | None:
    """Why a manifest goal (an entry-point root) is not shown reachable from the program start,
    or None. A claim about a root whose generated module has a start memory (`mem0`) and whose
    premises name a memory needs a verified reachability companion (`reachability_witness`,
    ZigLean/Witness.lean): its premises hold in `mem0`, not only in some memory (audit
    soundness-2026-10-14 F3). A pure function's claim names no memory (`not_required`)."""
    status = (found.get('witnesses') or {}).get('reachability')
    if status in REACHED:
        return None
    return (f'reachability witness {status}: the premises are not shown to hold in the root\'s memory at '
            'program start (reachability_witness, ZigLean/Witness.lean)')


def check_goal(goal: dict, theorems: dict, outcome_counts: dict | None = None, *, definition: str,
               heads: dict | None = None, generated=(), allowed=(), nodes=None, obligations=None,
               reserved=None, targets=()) -> dict:
    """`theorems` are the audit's theorem entries by name; `definition` is the root's generated
    definition, which the theorem's conclusion must be about. `targets` are the targets of the
    root's translation (`root_targets`): a goal that rests on a target-qualified premise
    (ORD-06) is rejected when one of them has no qualification entry (C12)."""
    result = {'theorem': goal['theorem'], 'declared_strength': goal['strength'],
              'derived_strength': None, 'claim_class': None, 'bound': None, 'domain': goal['domain'],
              'cost_bound_status': cost_bound_status(None),
              'derived_domain': None, 'binding': None, 'caps': [],
              'caller_obligations': (obligations or {}).get(goal['theorem'], []), 'premises': None}
    theorem = theorems.get(goal['theorem'])
    if theorem is None or theorem.get('companion_only'):
        return {**result, 'status': 'rejected',
                'reason': 'theorem absent from the audited report (names are exact, not namespace-resolved; '
                          'a witness fixture\'s theorems are companions, not claims)'}
    found = assess(theorem, load_heads() if heads is None else heads, definition, generated=generated,
                   allowed=allowed, audited=theorems, nodes=nodes, reserved=reserved)
    premises = premises_of(theorem, found['claims'])
    result.update(derived_strength=found['strength'], claim_class=found['claim_class'], bound=found['bound'],
                  cost_bound_status=cost_bound_status(found['bound']),
                  derived_domain=found['domain'], binding=found['binding'], caps=found['caps'], premises=premises,
                  allocator_creation=found['allocator_creation'])
    result['theorem_outcome_contract'] = OUTCOMES.theorem_contract(
        goal['strength'], (goal.get('outcomes') or {}).get('admits'), (statement_of(theorem) or {}).get('outcomes'))
    if theorem.get('allowed') is not True:
        return {**result, 'status': 'rejected', 'reason': 'theorem has assurance policy violations'}
    if premises is None:
        return {**result, 'status': 'rejected',
                'reason': 'assurance report lacks the dependency closure (opaque_dependencies, runtime_modules); '
                          'regenerate it'}
    unqualified = PREMISES.target_binding_problems(premise_config(), premises, targets)
    if unqualified:
        return {**result, 'status': 'rejected', 'reason': 'the claim ' + '; '.join(unqualified)}
    declared = goal['strength']
    if declared not in ORDERED:
        return {**result, 'status': 'rejected', 'reason': f'{declared} is not derivable from a theorem type'}
    if found['head_problem']:
        return {**result, 'status': 'rejected', 'reason': found['head_problem']}
    if found['binding_problem']:
        return {**result, 'status': 'rejected', 'reason': found['binding_problem']}
    if found['binding'] != 'direct':
        return {**result, 'status': 'rejected',
                'reason': f'the conclusion is about {found["subject"] or "no recognised computation"}, not the '
                          f'root definition {definition} applied to its parameters ({found["binding"]})'}
    if found['rejected_hypotheses']:
        return {**result, 'status': 'rejected', 'reason': found['caps'][-1]}
    problem = uncreated(found) or unreached(found)
    if problem:
        return {**result, 'status': 'rejected', 'reason': problem}
    derived = found['strength']
    if derived is None and found['claim_class'] == GUARANTEED_RETURN_UNDER_PREMISE:
        return {**result, 'status': 'rejected',
                'reason': f'declared {declared} needs an unconditional claim; the conclusion only guarantees '
                          'a return under a schedule premise it states'}
    if derived is None or ORDERED[derived] < ORDERED[declared]:
        detail = f' ({"; ".join(found["caps"])})' if found['caps'] else ''
        return {**result, 'status': 'rejected',
                'reason': f'declared {declared} exceeds type-derived {derived or "no claim"}{detail}'}
    if found['scope'] != 'universal' and not declares_scoped(goal['domain']):
        return {**result, 'status': 'rejected',
                'reason': f'declared domain {goal["domain"]!r} is not marked scoped, but the derived domain is '
                          f'scoped: {json.dumps(found["domain"])}'}
    if 'bound' in goal:
        problem = check_bound(goal['bound'], found['bound'])
        if problem:
            return {**result, 'status': 'rejected', 'reason': problem}
    if result['theorem_outcome_contract']['status'] == 'rejected':
        return {**result, 'status': 'rejected', 'reason': result['theorem_outcome_contract']['reason']}
    # Outcome evidence can only refuse an absence claim the declared strength asserts.
    for claim in OUTCOMES.STRENGTH_ABSENCE[declared] if outcome_counts is not None else ():
        verdict = OUTCOMES.absence(claim, outcome_counts)
        if verdict['status'] == 'refused':
            return {**result, 'status': 'rejected', 'reason': verdict['reason'], 'blocking': verdict['blocking']}
    if outcome_counts is not None:
        sampled = OUTCOMES.contract(declared, (goal.get('outcomes') or {}).get('admits'), outcome_counts)
        if sampled['status'] == 'refuted':
            return {**result, 'status': 'rejected', 'reason': sampled['reason']}
    return {**result, 'status': 'accepted', 'reason': None}


def _sibling(name, filename=None):
    spec = importlib.util.spec_from_file_location('claims_' + name,
                                                  Path(__file__).resolve().parent / (filename or f'{name}.py'))
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    sys.modules[spec.name] = module  # dataclasses resolve annotations through sys.modules
    spec.loader.exec_module(module)
    return module


OUTCOMES = _sibling('outcomes')
MARKERS = _sibling('premise_markers')
PREMISES = _sibling('premises')
ASSUMPTIONS = _sibling('assumptions')
ASSURANCE_REPORT = _sibling('assurance_report')
REPO = ROOT


def current_evidence(project, path: Path, current: dict) -> None:
    """Refuse a differential summary that is not bound to the current tree.

    Its `runner_runtime_sources` must equal the fingerprints `scripts/diff-report.py` computes
    for this checkout now (runner, harness, ZigLean, Proofs, examples, toolchain pins), and its
    `cases_sha256` must equal the case evidence beside it. `current` is
    `diff-report.py source_hashes` of this checkout. Stale or unbound evidence raises."""
    summary = project.diff_summary(path)
    if summary is None:
        raise ValueError(f'differential summary {path} is incomplete or unsupported')
    recorded = summary.get('runner_runtime_sources')
    if not isinstance(recorded, dict) or not recorded:
        raise ValueError(f'differential summary {path} records no source/runner fingerprints; '
                         'regenerate it with scripts/diff-report.py')
    stale = sorted(name for name in recorded.keys() | current.keys() if recorded.get(name) != current.get(name))
    if stale:
        shown = ', '.join(stale[:5]) + (f' and {len(stale) - 5} more' if len(stale) > 5 else '')
        raise ValueError(f'stale differential evidence {path}: source/runner fingerprints differ from '
                         f'the current tree for {shown}')
    cases = Path(str(path) + '.jsonl')
    digest = summary.get('cases_sha256')
    if not isinstance(digest, str) or project.hash_bounded(cases, 128 * 1024 * 1024)[0] != digest:
        raise ValueError(f'stale differential evidence {path}: case evidence {cases.name} does not '
                         'match the summary cases_sha256')


def root_outcomes(project, root: dict, diffs) -> dict | None:
    """Outcome counts for an `example.function` root from current differential case evidence."""
    if not diffs or '.' not in root['function']:
        return None
    rows = []
    for path in diffs:
        rows += project.diff_cases(path, root['function'])[0]
    return OUTCOMES.count(rows)


def root_definition(root: dict) -> str:
    return root['namespace'] + '.' + root['function'].removeprefix(root['prefix'])


def root_targets(module: str | None, root: Path | None = None) -> set:
    """The `RecordedTarget` of the root's generated module (`PREMISES.recorded_target`); None in
    the set when it records none or is not a file of the tree. Empty when the root definition is
    not in the audit."""
    if not module:
        return set()
    path = PREMISES.generated_path(root or REPO, module)
    return {PREMISES.recorded_target(PREMISES.profile_header(path.read_text())) if path.is_file() else None}


def check(manifest_path: Path, report: dict, diffs=()) -> dict:
    project = _sibling('project')
    manifest = project.load_manifest(manifest_path)[0]
    theorems = audited_theorems(report)
    heads = load_heads()
    nodes = nodes_of(report)
    obligations = caller_obligations(report)
    current = _sibling('diff_report', 'diff-report.py').source_hashes(REPO) if diffs else {}
    for path in diffs:
        current_evidence(project, path, current)
    roots = []
    for root in manifest['roots']:
        counts = root_outcomes(project, root, diffs)
        definition = root_definition(root)
        module = nodes.get(definition, {}).get('module')
        generated = generated_definitions(nodes, {module}) if module else set()
        targets = root_targets(module)
        roots.append({'id': root['id'], 'outcomes': counts,
                      'goals': [check_goal(goal, theorems, counts, definition=definition, heads=heads,
                                           generated=generated, allowed=root['assumptions'], nodes=nodes,
                                           obligations=obligations, targets=targets)
                                for goal in root['goals']]})
    rejected = any(g['status'] != 'accepted' for root in roots for g in root['goals'])
    return {'schema_version': 1, 'status': 'fail' if rejected else 'pass', 'roots': roots,
            'scope': 'Strength is derived from the registered conclusion head (module and fingerprint); a reserved '
                     'head name (a retired legacy judgment) supports no claim, a theorem without a verified '
                     'non-vacuity witness supports no claim, and a partial claim without a liveness witness is '
                     'capped at safety. The conclusion must be about the root '
                     'definition; hypotheses may not mention generated definitions or claim heads; a scoped derived '
                     'domain needs a domain declared `scoped: ...`. caller_obligations lists the premises '
                     '(ALC-09, IOM-01) under which a claim about a function with an Allocator or Io parameter '
                     'holds: the caller passes the model one. premises lists what an accepted goal rests on '
                     'beyond its type: an inline-asm opaque in the closure carries ASM-01, and ASM-04 (allowlist '
                     'fault conditions) for a no-panic or guaranteed-return claim; a closure that reaches the '
                     'instruction model of an architecture (a defined asm block) carries that half of ASM-07 '
                     '(ASM-07/x86_64, ASM-07/aarch64); a closure that reaches the '
                     'scheduler or the atomics model carries ORD-06 (memory-model adequacy), and is rejected when '
                     'the target its translation records has no qualification entry for that premise. Differential outcomes (when supplied) can only '
                     'refuse absence claims: capped, fuel-bounded, unsupported, unsupported-timer or unspecified '
                     'outcomes and observed failures reject a goal; error returns do not. Summaries must be bound to '
                     'the current tree (source/runner fingerprints and case hash) or the check fails. outcomes is '
                     'null for roots without evidence.'}


def head_identities(report: dict) -> dict:
    """Conclusion-head declarations seen in a report, for maintaining assurance/claim-heads.json."""
    seen = {}
    for theorem in report.get('theorems') or []:
        head = (statement_of(theorem) or {}).get('head')
        if isinstance(head, dict) and isinstance(head.get('name'), str):
            seen[head['name']] = {k: head.get(k) for k in ('module', 'kind', 'fingerprint')}
    return dict(sorted(seen.items()))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    report_cmd = sub.add_parser('report', help='classify every audited theorem')
    heads_cmd = sub.add_parser('heads', help='list conclusion-head declarations (module, fingerprint)')
    check_cmd = sub.add_parser('check', help='reject manifest goals stronger than their theorem types')
    check_cmd.add_argument('manifest', type=Path)
    check_cmd.add_argument('--diff', type=Path, action='append', default=[],
                           help='diff-report summary JSON bound to the current tree; its outcomes can only '
                                'refuse absence claims')
    check_cmd.add_argument('--allow-dirty', action='store_true',
                           help='accept a report or tree with uncommitted tracked changes (recorded in the output)')
    for cmd in (report_cmd, heads_cmd, check_cmd):
        cmd.add_argument('--assurance', type=Path, required=True, help='scripts/assumptions.py report')
        cmd.add_argument('--output', type=Path)
    args = parser.parse_args(argv)
    try:
        report = ASSURANCE_REPORT.load(args.assurance)
        if args.command == 'report':
            result = classify(report)
        elif args.command == 'heads':
            result = head_identities(report)
        else:
            # A claim is only as current as its evidence: recompute the report's source/olean
            # digests and revision binding instead of trusting `status: pass` (H1).
            freshness = _sibling('assumptions').verify_fresh(report, args.allow_dirty)
            result = dict(check(args.manifest, report, args.diff), freshness=freshness)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f'claims error: {error}', file=sys.stderr)
        return 2
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    else:
        sys.stdout.write(text)
    if result.get('status') == 'fail':
        for root in result['roots']:
            for goal in root['goals']:
                if goal['status'] != 'accepted':
                    print(f'  {root["id"]}: {goal["theorem"]}: {goal["reason"]}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
