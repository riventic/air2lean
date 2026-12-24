#!/usr/bin/env python3
"""Evaluate a generated Lean function on concrete inputs without Zig (P08).

Appends a small driver to a copy of a `Gen.lean` and runs it with `lake env lean --run`, so the
generated model is interpreted directly: no native toolchain, no libm archive. An optional
precondition and postcondition (Lean text over the parameter names and `r : Except Zig.Error T`)
are decided per input.

Supported functions: `Zig.Result` and `Zig.MemM` functions (the latter run from the program's
start memory `mem0 .fresh`). The value kinds are the classes below, one per kind the translator
emits; a type is resolved by walking the generated Lean type and the AIR type table together,
and every operation on a value (enumeration, the row encoding, the Lean decoder and renderer, the
Zig literal, reading a native result) is that class's method, so a nested type needs nothing of
its own. Anything else is `Unsupported` with the reason (a concurrent function, a Lean
declaration that does not line up with the AIR type, …); callers report it as unsolved. Nothing
is guessed.

A value is written the way the native differential harness renders it (tests/diff/common.zig,
`renderPayload`): an integer, a bool, an enum's tag value, `{"field":…}` for a struct,
`{"<active field>":…}` for a tagged union, `null` or the payload for an optional,
`{"err":"Name"}` or the payload for an error union, a JSON array for a read-only slice or a
vector, `"0x<bits>"` for a float (`"nan"` for a NaN result).

A `Zig.MemM` function over places in memory (`*T`, `*const T`, `[]T`, `[]const T`, `[*]T` whose
item count is a parameter named with `lengths`, and structs holding them) takes one input, a
`Frame`: the buffers and the arguments together, as a differential memory row
(`{"bufs":[…],"args":[…]}`, docs/generated-code.md §Differential test), where a buffer is its
bytes or, in the goal search, `{"items":[…]}` typed by the places into it. Two places of one item
type may share a buffer (equal, overlapping or adjacent windows): aliasing is part of the input
domain. A postcondition reads the contents of a place `p` before the call as `p` and after it as
`p'` (a place in a struct field `f` of parameter `p0`: `p0_f`, `p0_f'`); after a failure
(`r = .error _`) nothing is observable, and `p'` is `p`.

Unspecified outcomes decide nothing: a result `.error .unspecified`, contents the model holds as
undefined bytes, or a postcondition that changes when a NaN in the result or in the contents of a
place is replaced by another NaN (`A2LEval.nanVar`: the model leaves a NaN's sign and payload
open, and holds a NaN stored in memory with its bits undefined) is `U`, never a violation.

Output protocol of the driver (tab separated): `O idx obs` an observation, `V idx obs` a
postcondition violation, `U idx why` an outcome that decides nothing, `N idx` no result within
fuel, `S checked skipped none violations unspecified`.
"""
import copy
from dataclasses import dataclass
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import tempfile

MAX_CASES = 20000
SUPPORTED = ('integers, bool, void, floats, vectors, enums, structs, tagged unions, optionals, error unions and read-only '
             'slices of those; in a Zig.MemM function also places in memory (pointers, slices, structs holding them)')
# The NaNs a postcondition must agree on before a result holding a NaN decides it: the model's own and
# `A2LEval.nanVar` 1-4 (each sign of the quiet NaN, a signalling NaN, the largest payload).
NAN_VARIANTS = 5
# The constructors of `Zig.Error` a recorded outcome can carry (ZigLean/Basic.lean).
ERRORS = ('overflow', 'outOfBounds', 'divByZero', 'unreachable', 'panic', 'unspecified', 'illegal', 'deadlock',
          'unsupportedTimer', 'trap', 'stackOverflow')


class Unsupported(Exception):
    pass


class Mismatch(Unsupported):
    """A JSON value that is not a value of the type."""


def lean_str(text):
    """A Lean string literal (JSON escapes are Lean escapes)."""
    return json.dumps(text)


def combine(lists, rng, cap=64):
    """Tuples over `lists`: the whole product when small, else each list varied alone (all of them, also
    beyond `cap`: every value of every list occurs) plus seeded picks up to `cap`."""
    size = 1
    for values in lists: size *= len(values)
    if size <= cap: return list(itertools.product(*lists))
    first = tuple(values[0] for values in lists)
    out = [first]
    for k, values in enumerate(lists):
        out += [first[:k] + (v,) + first[k + 1:] for v in values[1:]]
    while len(out) < cap: out.append(tuple(rng.choice(values) for values in lists))
    return out


# --- Value kinds --------------------------------------------------------------------------
# Every kind has: `lean` (the Lean type), `size()` (the number of values, None when unbounded),
# `values()` (all of them, when bounded), `boundary(rng)` and `random(rng)` (candidates),
# `shrinks(v)` (the values one step simpler than `v`, for minimizing a violating input),
# `parse(j, wide)` (a JSON value of the differential format -> the value, or Mismatch), `flat(v)`
# (the row encoding, a list of naturals), `decoder(emit)` and `renderer(emit, wide)` (the names of
# Lean functions `List Nat -> Option (T × List Nat)` and `T -> String`), `zig(v)` (a Zig
# expression, typed by its result location) and `extern()` (its C-ABI spelling, for `export fn`).
# `renan(emit)` names a Lean function `Nat -> T -> T` that replaces every NaN in a value by NaN
# variant `i` (`A2LEval.nanVar`), or is None for a kind without floats; `has_place()` says whether
# a value holds a place in memory.


class Kind:
    def floats(self): return False
    def renan(self, emit): return None
    def has_place(self): return False

    def lift(self, emit, child, body):
        """`renan` of a kind whose floats are those of `child`: `body` applies `{r}` (the child's, at variant `i`) in `v`."""
        r = child.renan(emit)
        return None if r is None else emit.define(('nan', self), 'fun i v => ' + body.format(r=f'({r} i)'))

    # Every kind states these three itself: a kind that did not would be guessed about.
    def weight(self, v):
        """The size of a value, for the smallest-first order: the magnitude of a number, the items of a slice."""
        raise NotImplementedError

    def ints(self):
        """The integer kinds the rendered value contains (the harness quotes all of them or none)."""
        raise NotImplementedError

    def renders(self, what):
        """Whether a value can be rendered as `null` (`what='null'`) or as an object with the key `err`
        (`what='err'`): under an optional or an error union that rendering would not say which case it is."""
        raise NotImplementedError

    def extern(self):
        raise Unsupported(f'{self.lean} cannot cross an `export fn` boundary; declare the function `pub`')


@dataclass(frozen=True)
class Int(Kind):
    bits: int
    signed: bool

    @property
    def lean(self): return f'BitVec {self.bits}'
    def size(self): return 2 ** self.bits
    def of_bits(self, a): return a - 2 ** self.bits if self.signed and a >= 2 ** (self.bits - 1) else a
    def values(self): return (self.of_bits(a) for a in range(self.size()))

    def boundary(self, rng):
        top = self.size()
        vals = list(range(0, min(top, 9))) + [top - 1, top - 2, top // 2, top // 2 - 1, top // 2 + 1]
        return [self.of_bits(a) for a in sorted({v % top for v in vals})]

    def random(self, rng): return self.of_bits(rng.randrange(self.size()))

    def parse(self, j, wide=False):
        if wide and isinstance(j, str) and re.fullmatch(r'-?\d+', j): j = int(j)
        if type(j) is bool: j = int(j)
        # A signed integer is in its own range. An unsigned one may also be written as the signed value of
        # the same bits: without an AIR type table every integer is assumed unsigned, and rows carry signs.
        top = 2 ** (self.bits - 1) if self.signed else 2 ** self.bits
        if type(j) is not int or not -2 ** (self.bits - 1) <= j < top: raise Mismatch(f'{j!r} is not a {self.lean}')
        return self.of_bits(j % self.size())

    def shrinks(self, v):
        """Toward zero: zero, and `v` moved by each power of two (so a threshold is reached in few rounds)."""
        sign = 1 if v > 0 else -1
        return sorted({0} | {v - sign * 2 ** k for k in range(self.bits) if 2 ** k <= abs(v)} - {v}, key=abs)

    def weight(self, v): return abs(v)
    def ints(self): return [self]
    def renders(self, what): return False
    def flat(self, v): return [v % self.size()]
    def decoder(self, emit): return emit.define(('dec', self), f'| a :: l => some (BitVec.ofNat {self.bits} a, l)\n  | [] => none')

    def renderer(self, emit, wide):
        text = 'toString v.toInt' if self.signed else 'toString v.toNat'
        return emit.define(('ren', self, wide), 'fun v => ' + (f'"\\"" ++ {text} ++ "\\""' if wide else text))

    def zig(self, v): return str(v)
    def extern(self): return f"{'i' if self.signed else 'u'}{self.bits}"


@dataclass(frozen=True)
class Bool(Kind):
    lean = 'Bool'
    def size(self): return 2
    def values(self): return iter((False, True))
    def boundary(self, rng): return [False, True]
    def random(self, rng): return rng.random() < 0.5

    def parse(self, j, wide=False):
        if j is True or j is False: return j
        if type(j) is int and j in (0, 1): return bool(j)
        raise Mismatch(f'{j!r} is not a Bool')

    def shrinks(self, v): return [False] if v else []
    def weight(self, v): return int(v)
    def ints(self): return []
    def renders(self, what): return False
    def flat(self, v): return [int(v)]
    def decoder(self, emit): return emit.define(('dec', self), '| a :: l => some (a != 0, l)\n  | [] => none')
    def renderer(self, emit, wide): return emit.define(('ren', self), 'fun v => if v then "1" else "0"')
    def zig(self, v): return 'true' if v else 'false'
    def extern(self): return 'bool'


@dataclass(frozen=True)
class Unit(Kind):
    lean = 'Unit'
    def size(self): return 1
    def values(self): return iter((None,))
    def boundary(self, rng): return [None]
    def random(self, rng): return None

    def parse(self, j, wide=False):
        if j is not None: raise Mismatch(f'{j!r} is not void')
        return None

    def shrinks(self, v): return []
    def weight(self, v): return 0
    def ints(self): return []
    def renders(self, what): return what == 'null'
    def flat(self, v): return []
    def decoder(self, emit): return emit.define(('dec', self), 'fun l => some ((), l)')
    def renderer(self, emit, wide): return emit.define(('ren', self), 'fun _ => "null"')
    def zig(self, v): return '{}'
    def extern(self): return 'void'


@dataclass(frozen=True)
class Enum(Kind):
    """An enum is its tag value. `named` are the tag values with a name; a non-exhaustive enum has every tag value."""
    lean: str
    tag: Int
    named: tuple            # ((field name, tag value), ...)
    exhaustive: bool

    def size(self): return len(self.named) if self.exhaustive else self.tag.size()
    def values(self): return (v for _, v in self.named) if self.exhaustive else self.tag.values()

    def boundary(self, rng):
        out = [v for _, v in self.named[:16]]
        return out if self.exhaustive else out + [v for v in self.tag.boundary(rng) if v not in out]

    def random(self, rng): return rng.choice(self.named)[1] if self.exhaustive else self.tag.random(rng)

    def parse(self, j, wide=False):
        v = self.tag.parse(j)                      # the harness never quotes an enum's tag value
        if type(j) is not int or (self.exhaustive and all(v != n for _, n in self.named)): raise Mismatch(f'{j!r} is not a {self.lean}')
        return v

    def shrinks(self, v): return [n for _, n in self.named if n != v] if self.exhaustive else self.tag.shrinks(v)
    def weight(self, v): return abs(v)
    def ints(self): return []                      # a tag value is never quoted
    def renders(self, what): return False
    def flat(self, v): return self.tag.flat(v)

    def bits(self, text):
        return f'Zig.val {str(self.tag.signed).lower()} {text}'

    def decoder(self, emit):
        return emit.define(('dec', self), f'| a :: l => ({self.lean}.ofInt? ({self.bits(f"(BitVec.ofNat {self.tag.bits} a)")})).map (·, l)\n'
                                          '  | [] => none')

    def renderer(self, emit, wide):
        return emit.define(('ren', self), f'fun v => toString ({self.bits(f"({self.lean}.toBits v)")})')

    def zig(self, v):
        name = next((n for n, value in self.named if value == v), None)
        return f'.@"{name}"' if name is not None else f'@enumFromInt({v})'


@dataclass(frozen=True)
class Struct(Kind):
    lean: str
    fields: tuple           # ((Zig field name, Lean field name, kind), ...)
    offsets: tuple = ()     # the byte offset of each field (the AIR layout), where the AIR states them all

    def size(self):
        total = 1
        for _, _, t in self.fields:
            if t.size() is None: return None
            total *= t.size()
        return total

    def make(self, row): return {name: v for (name, _, _), v in zip(self.fields, row)}
    def values(self): return (self.make(row) for row in itertools.product(*[list(t.values()) for _, _, t in self.fields]))
    def boundary(self, rng): return [self.make(row) for row in combine([t.boundary(rng) for _, _, t in self.fields], rng, cap=256)]
    def random(self, rng): return self.make([t.random(rng) for _, _, t in self.fields])

    def parse(self, j, wide=False):
        if not isinstance(j, dict) or list(j) != [name for name, _, _ in self.fields]: raise Mismatch(f'{j!r} is not a {self.lean}')
        return {name: t.parse(j[name], wide) for name, _, t in self.fields}

    def shrinks(self, v): return [{**v, name: s} for name, _, t in self.fields for s in t.shrinks(v[name])]
    def weight(self, v): return sum(t.weight(v[name]) for name, _, t in self.fields)
    def ints(self): return [i for _, _, t in self.fields for i in t.ints()]
    def renders(self, what): return what == 'err' and any(name == 'err' for name, _, _ in self.fields)
    def flat(self, v): return [a for name, _, t in self.fields for a in t.flat(v[name])]

    def decoder(self, emit):
        steps = ''.join(f'    let (f{k}, l) ← {t.decoder(emit)} l\n' for k, (_, _, t) in enumerate(self.fields))
        init = ', '.join(f'{lean} := f{k}' for k, (_, lean, _) in enumerate(self.fields))
        return emit.define(('dec', self), f'fun l => do\n{steps}    pure (({{ {init} }} : {self.lean}), l)')

    def renderer(self, emit, wide):
        parts = [lean_str((',' if k else '{') + json.dumps(name) + ':') + f' ++ {t.renderer(emit, wide)} v.{lean}'
                 for k, (name, lean, t) in enumerate(self.fields)]
        return emit.define(('ren', self, wide), 'fun v => ' + ' ++ '.join(parts + [lean_str('}')]) if parts else 'fun _ => "{}"')

    def zig(self, v): return '.{ ' + ', '.join(f'.@"{name}" = {t.zig(v[name])}' for name, _, t in self.fields) + ' }'
    def floats(self): return any(t.floats() for _, _, t in self.fields)
    def has_place(self): return any(t.has_place() for _, _, t in self.fields)

    def renan(self, emit):
        if not self.floats(): return None
        parts = ', '.join(f'{lean} := {t.renan(emit)} i v.{lean}' for _, lean, t in self.fields if t.floats())
        return emit.define(('nan', self), f'fun i v => {{ v with {parts} }}')


@dataclass(frozen=True)
class Union(Kind):
    """A tagged union: `{"<active field>": payload}`. `undef` are the Lean constructors of a payload left undefined."""
    lean: str
    fields: tuple           # ((Zig field name, payload kind), ...)
    ctors: tuple            # the Lean constructor of each field
    undef: tuple            # Lean constructor names that are no Zig value

    def size(self):
        total = 0
        for _, t in self.fields:
            if t.size() is None: return None
            total += t.size()
        return total

    def values(self): return ({name: v} for name, t in self.fields for v in t.values())
    def boundary(self, rng): return [{name: v} for name, t in self.fields for v in t.boundary(rng)[:16]]

    def random(self, rng):
        name, t = rng.choice([f for f in self.fields if f[1].size() != 0])   # a payload type without values has no value
        return {name: t.random(rng)}

    def active(self, v):
        (name, payload), = v.items()
        return next((k, t, payload) for k, (field, t) in enumerate(self.fields) if field == name)

    def parse(self, j, wide=False):
        if not isinstance(j, dict) or len(j) != 1 or next(iter(j)) not in [name for name, _ in self.fields]:
            raise Mismatch(f'{j!r} is not a {self.lean}')
        (name, payload), = j.items()
        return {name: dict(self.fields)[name].parse(payload, wide)}

    def shrinks(self, v):
        k, t, payload = self.active(v)
        return [{self.fields[k][0]: s} for s in t.shrinks(payload)]

    def weight(self, v):
        _, t, payload = self.active(v)
        return t.weight(payload)

    def ints(self): return [i for _, t in self.fields for i in t.ints()]
    def renders(self, what): return what == 'err' and any(name == 'err' for name, _ in self.fields)

    def flat(self, v):
        k, t, payload = self.active(v)
        return [k] + t.flat(payload)

    def ctor(self, k, value):
        """The Lean constructor application of field `k` (a field without payload has no argument)."""
        return f'{self.lean}.{self.ctors[k]}' + ('' if isinstance(self.fields[k][1], Unit) else f' {value}')

    def decoder(self, emit):
        arms = ''.join(f'    | {k} => ({t.decoder(emit)} l).map fun (v, l) => (({self.ctor(k, "v")}), l)\n'
                       for k, (_, t) in enumerate(self.fields))
        return emit.define(('dec', self), f'| k :: l =>\n    match k with\n{arms}    | _ => none\n  | [] => none')

    def renderer(self, emit, wide):
        arms = ''.join(f'  | {self.ctor(k, "v")} => ' + lean_str('{' + json.dumps(name) + ':')
                       + (' ++ "null}"\n' if isinstance(t, Unit) else f' ++ {t.renderer(emit, wide)} v ++ "}}"\n')
                       for k, (name, t) in enumerate(self.fields))
        # A payload that a retag left undefined is no Zig value: it never equals a native result.
        if self.undef: arms += '  | ' + ' | '.join(f'{self.lean}.{c} ..' for c in self.undef) + ' => "{\\"undefined_payload\\":null}"\n'
        return emit.define(('ren', self, wide), 'fun\n' + arms.rstrip('\n'))

    def zig(self, v):
        (name, payload), = v.items()
        return f'.{{ .@"{name}" = {dict(self.fields)[name].zig(payload)} }}'

    def floats(self): return any(t.floats() for _, t in self.fields)

    def renan(self, emit):
        if not self.floats(): return None
        arms = ''.join(f'  | {self.ctor(k, "v")} => {self.ctor(k, f"({t.renan(emit)} i v)")}\n'
                       for k, (_, t) in enumerate(self.fields) if t.floats())
        return emit.define(('nan', self), f'fun i v => match v with\n{arms}  | v => v')


@dataclass(frozen=True)
class Opt(Kind):
    child: Kind

    @property
    def lean(self): return f'Option ({self.child.lean})'
    def size(self): return None if self.child.size() is None else 1 + self.child.size()
    def values(self): return itertools.chain((None,), self.child.values())
    def boundary(self, rng): return [None] + self.child.boundary(rng)
    def random(self, rng): return None if self.child.size() == 0 or rng.random() < 0.25 else self.child.random(rng)
    def parse(self, j, wide=False): return None if j is None else self.child.parse(j, wide)
    def shrinks(self, v): return [] if v is None else [None] + self.child.shrinks(v)
    def weight(self, v): return 0 if v is None else self.child.weight(v)
    def ints(self): return self.child.ints()
    def renders(self, what): return what == 'null' or self.child.renders(what)
    def flat(self, v): return [0] if v is None else [1] + self.child.flat(v)

    def decoder(self, emit):
        return emit.define(('dec', self), '| 0 :: l => some (none, l)\n'
                           f'  | _ :: l => ({self.child.decoder(emit)} l).map fun (v, l) => (some v, l)\n  | [] => none')

    def renderer(self, emit, wide):
        return emit.define(('ren', self, wide), f'fun\n  | none => "null"\n  | some v => {self.child.renderer(emit, wide)} v')

    def zig(self, v): return 'null' if v is None else self.child.zig(v)
    def floats(self): return self.child.floats()
    def renan(self, emit): return self.lift(emit, self.child, 'v.map {r}')


@dataclass(frozen=True)
class ErrUnion(Kind):
    errors: tuple
    payload: Kind

    @property
    def lean(self): return f'Except Zig.ErrName ({self.payload.lean})'
    def size(self): return None if self.payload.size() is None else len(self.errors) + self.payload.size()
    def error(self, v): return v['err'] if isinstance(v, dict) and list(v) == ['err'] and v['err'] in self.errors else None
    def values(self): return itertools.chain(({'err': e} for e in self.errors), self.payload.values())
    def boundary(self, rng): return [{'err': e} for e in self.errors] + self.payload.boundary(rng)

    def random(self, rng):
        error = self.errors and (self.payload.size() == 0 or rng.random() < 0.25)
        return {'err': rng.choice(self.errors)} if error else self.payload.random(rng)

    def parse(self, j, wide=False):
        if isinstance(j, dict) and list(j) == ['err']:
            if j['err'] not in self.errors: raise Mismatch(f'{j!r} is not an error of {self.lean}')
            return {'err': j['err']}
        return self.payload.parse(j, wide)

    def shrinks(self, v):
        return self.payload.shrinks(v) if self.error(v) is None else [{'err': e} for e in self.errors if e != v['err']]

    def weight(self, v): return self.payload.weight(v) if self.error(v) is None else 1
    def ints(self): return self.payload.ints()
    def renders(self, what): return what == 'err' or self.payload.renders(what)

    def flat(self, v):
        name = self.error(v)
        return [0] + self.payload.flat(v) if name is None else [1 + self.errors.index(name)]

    def decoder(self, emit):
        names = '[' + ', '.join(lean_str(e) for e in self.errors) + ']'
        return emit.define(('dec', self), f'| 0 :: l => ({self.payload.decoder(emit)} l).map fun (v, l) => (.ok v, l)\n'
                           f'  | k :: l => (({names} : List String)[k - 1]?).map fun e => (.error e, l)\n  | [] => none')

    def renderer(self, emit, wide):
        return emit.define(('ren', self, wide), 'fun\n  | .error e => "{\\"err\\":\\"" ++ e ++ "\\"}"\n'
                           f'  | .ok v => {self.payload.renderer(emit, wide)} v')

    def zig(self, v):
        name = self.error(v)
        return self.payload.zig(v) if name is None else f'error.@"{name}"'

    def floats(self): return self.payload.floats()
    def renan(self, emit): return self.lift(emit, self.payload, 'v.map {r}')


@dataclass(frozen=True)
class Slice(Kind):
    """A read-only slice of a function that uses no memory: the translator passes its items (`Array T`)."""
    child: Kind
    MAX_LEN = 4

    @property
    def lean(self): return f'Array ({self.child.lean})'
    def size(self): return None

    def boundary(self, rng):
        items = self.child.boundary(rng)
        out = [[]] + [[a] for a in items[:8]] + [[a, b] for a in items[:3] for b in items[:3]]
        return out + [self.random(rng) for _ in range(4)]

    def random(self, rng):
        return [] if self.child.size() == 0 else [self.child.random(rng) for _ in range(rng.randrange(self.MAX_LEN + 1))]

    def parse(self, j, wide=False):
        if not isinstance(j, list): raise Mismatch(f'{j!r} is not a slice')
        return [self.child.parse(item, wide) for item in j]

    def shrinks(self, v):
        """Without one item, or with one item shrunk."""
        return [v[:k] + v[k + 1:] for k in range(len(v))] + [v[:k] + [s] + v[k + 1:] for k in range(len(v)) for s in self.child.shrinks(v[k])]

    def weight(self, v): return len(v) + sum(self.child.weight(item) for item in v)
    def ints(self): return self.child.ints()
    def renders(self, what): return False
    def flat(self, v): return [len(v)] + [a for item in v for a in self.child.flat(item)]
    def decoder(self, emit): return emit.define(('dec', self), f'| n :: l => A2LEval.many {self.child.decoder(emit)} n l\n  | [] => none')
    def renderer(self, emit, wide): raise Unsupported('a slice result is a place in memory, not a value')
    def zig(self, v): return '&.{ ' + ', '.join(self.child.zig(item) for item in v) + ' }'
    def floats(self): return self.child.floats()
    def renan(self, emit): return self.lift(emit, self.child, 'v.map {r}')


# Per float width: (exponent bits, bits below the exponent, explicit integer bit), as scripts/diff-report.py's FLOAT_FORMATS.
FLOATS = {16: (5, 10, False), 32: (8, 23, False), 64: (11, 52, False), 80: (15, 64, True), 128: (15, 112, False)}


@dataclass(frozen=True)
class Float(Kind):
    """A float is its bits, `"0x"` + width/4 lowercase hex digits, as the harness writes inputs. A NaN result is
    rendered `"nan"` by both sides (the model does not determine a NaN's bits, docs/floats.md); read back it is the
    quiet NaN, and the driver decides a postcondition on it only when every NaN variant agrees."""
    bits: int

    @property
    def lean(self): return f'Zig.F{self.bits}'
    def size(self): return 2 ** self.bits
    def hex(self, a): return '0x' + format(a, f'0{self.bits // 4}x')
    def values(self): return (self.hex(a) for a in range(self.size()))

    def encode(self, sign, exp, frac):
        e, m, explicit = FLOATS[self.bits]
        return (sign << (e + m)) | (exp << m) | ((1 << (m - 1)) if explicit and exp else 0) | frac

    def special(self):
        """±0, the smallest and largest subnormal, the smallest normal, 0.5, 1, 1.5, 2, the largest finite value,
        ±inf, a quiet and a signalling NaN."""
        e, m, explicit = FLOATS[self.bits]
        f, top, bias = m - explicit, 2 ** e - 1, 2 ** (e - 1) - 1
        magnitudes = [(0, 0), (0, 1), (0, 2 ** f - 1), (1, 0), (bias - 1, 0), (bias, 0), (bias, 1 << (f - 1)), (bias + 1, 0),
                      (top - 1, 2 ** f - 1), (top, 0), (top, 1 << (f - 1)), (top, 1)]
        return [self.encode(sign, exp, frac) for exp, frac in magnitudes for sign in (0, 1)]

    def boundary(self, rng): return [self.hex(a) for a in self.special()]
    def random(self, rng): return self.hex(rng.randrange(self.size()) if rng.random() < 0.5 else rng.choice(self.special()))
    def nan(self):
        """The quiet NaN, positive."""
        e, m, explicit = FLOATS[self.bits]
        return self.encode(0, 2 ** e - 1, 1 << (m - explicit - 1))

    def bits_of(self, v): return self.nan() if v == 'nan' else int(v, 16)

    def parse(self, j, wide=False):
        if j == 'nan' or (isinstance(j, str) and re.fullmatch(rf'0x[0-9a-f]{{{self.bits // 4}}}', j)): return j
        raise Mismatch(f'{j!r} is not a {self.lean} ("0x" and {self.bits // 4} hex digits)')

    def shrinks(self, v):
        """Toward +0: +0, without the sign, and the magnitude moved toward 0 by each power of two."""
        a, sign = self.bits_of(v), 1 << (self.bits - 1)
        mag, neg = a & (sign - 1), a & sign
        out = {0, mag} | {neg | (mag - 2 ** k) for k in range(self.bits) if 2 ** k <= mag}
        return [self.hex(b) for b in sorted(out - {a}, key=lambda b: (b & (sign - 1), b))]

    def weight(self, v):
        a = self.bits_of(v)
        return (a & ((1 << (self.bits - 1)) - 1)) + (a >> (self.bits - 1))
    def ints(self): return []
    def renders(self, what): return False
    def flat(self, v): return [self.bits_of(v)]
    def decoder(self, emit): return emit.define(('dec', self), f'| a :: l => some (⟨BitVec.ofNat {self.bits} a⟩, l)\n  | [] => none')
    def renderer(self, emit, wide): return emit.define(('ren', self), 'fun v => A2LEval.floatStr v')
    def zig(self, v): return f'@bitCast(@as(u{self.bits}, 0x{format(self.bits_of(v), "x")}))'
    def extern(self): return f'f{self.bits}'
    def floats(self): return True
    def renan(self, emit): return emit.define(('nan', self), 'fun i v => A2LEval.nanVar i v')


@dataclass(frozen=True)
class Vec(Kind):
    """`@Vector(n, T)`: its lanes, lane 0 first, as a JSON array."""
    child: Kind
    n: int

    @property
    def lean(self): return f'Zig.Vec ({self.child.lean}) {self.n}'
    def size(self): return None if self.child.size() is None else self.child.size() ** self.n
    def values(self): return (list(row) for row in itertools.product(*[list(self.child.values())] * self.n))

    def boundary(self, rng):
        items = self.child.boundary(rng)
        return [[a] * self.n for a in items[:8]] + [list(row) for row in combine([items] * self.n, rng, cap=16)]

    def random(self, rng): return [self.child.random(rng) for _ in range(self.n)]

    def parse(self, j, wide=False):
        if not isinstance(j, list) or len(j) != self.n: raise Mismatch(f'{j!r} is not a {self.lean}')
        return [self.child.parse(item, wide) for item in j]

    def shrinks(self, v): return [v[:k] + [s] + v[k + 1:] for k in range(self.n) for s in self.child.shrinks(v[k])]
    def weight(self, v): return sum(self.child.weight(item) for item in v)
    def ints(self): return self.child.ints()
    def renders(self, what): return False
    def flat(self, v): return [a for item in v for a in self.child.flat(item)]

    def decoder(self, emit):
        return emit.define(('dec', self), f'fun l => do\n    let (vs, l) ← A2LEval.many {self.child.decoder(emit)} {self.n} l\n'
                                          f'    if h : vs.size = {self.n} then pure (⟨⟨vs, h⟩⟩, l) else none')

    def renderer(self, emit, wide):
        return emit.define(('ren', self, wide), f'fun v => "[" ++ ",".intercalate (v.lanes.toList.map {self.child.renderer(emit, wide)}) ++ "]"')

    def zig(self, v): return '.{ ' + ', '.join(self.child.zig(item) for item in v) + ' }'
    def extern(self): return f'@Vector({self.n}, {self.child.extern()})'
    def floats(self): return self.child.floats()
    def renan(self, emit): return self.lift(emit, self.child, '⟨v.lanes.map {r}⟩')


# --- Places in memory ---------------------------------------------------------------------


@dataclass(frozen=True)
class Place(Kind):
    """A pointer into a buffer of the input (`Frame`): `{"buf":i,"off":<byte offset>}`, with `"len":<items>` for a slice.
    A `[*]T` (`form='many'`) has its item count in another parameter (`Slot.length`). Its contents are items of
    `child`, `size` bytes apart (the AIR's ABI size; the driver checks that `Zig.Enc` agrees). A place is no value of
    its own: the `Frame` chooses it, so its domain is one placeholder."""
    child: Kind
    form: str               # 'one' (`*T`), 'slice' (`[]T`) or 'many' (`[*]T`)
    const: bool
    item_size: int
    align: int
    abi: int = 0            # the ABI size of the pointer (or slice) itself, as the AIR states it

    @property
    def lean(self): return 'Zig.Slice' if self.form == 'slice' else 'Zig.Ptr'
    def size(self): return 1
    def values(self): return iter((None,))
    def boundary(self, rng): return [None]
    def random(self, rng): return None
    def keys(self): return {'buf', 'off', 'len'} if self.form == 'slice' else {'buf', 'off'}

    def parse(self, j, wide=False):
        if not isinstance(j, dict) or set(j) != self.keys() or not all(type(j[k]) is int and j[k] >= 0 for k in j):
            raise Mismatch(f'{j!r} is not a place {sorted(self.keys())}')
        return dict(j)

    def shrinks(self, v): return []                 # the Frame shrinks the windows and the contents
    def weight(self, v): return 0                   # counted as the items of its buffer
    def ints(self): return []
    def renders(self, what): return False
    def has_place(self): return True
    def flat(self, v): return [v['buf'], v['off']] + ([v['len']] if self.form == 'slice' else [])

    def decoder(self, emit):
        ptr = '⟨some (A2LEval.G + b), (o : Int)⟩'
        if self.form == 'slice': return emit.define(('dec', self), f'| b :: o :: n :: l => some (⟨{ptr}, BitVec.ofNat 64 n⟩, l)\n  | _ => none')
        return emit.define(('dec', self), f'| b :: o :: l => some ({ptr}, l)\n  | _ => none')

    def renderer(self, emit, wide): raise Unsupported('a pointer or slice result is a place in memory, not a value')

    def zig(self, v):
        """The place as a pointer into buffer `r<buf>` (`[]align(16) u8`), typed by its result location."""
        r, off = f"r{v['buf']}", v['off']
        if self.form == 'one': return f'@ptrCast(@alignCast(&{r}[{off}]))'
        if self.form == 'many': return f'@ptrCast(@alignCast({r}[{off}..].ptr))'
        return f"@ptrCast(@alignCast({r}[{off}..{off + v['len'] * self.item_size}]))"

    def load(self, ptr, length=None):
        """The Lean action that reads the contents of the place `ptr` (a `T`, or an `Array T` of its items); `ptr`
        and `length` are Lean terms."""
        if self.form == 'one': return f'Zig.load ({self.child.lean}) 1 {ptr}'
        start, count = (f'{ptr}.ptr', f'{ptr}.len.toNat') if self.form == 'slice' else (ptr, f'{length}.toNat')
        return f'List.toArray <$> A2LEval.items (α := {self.child.lean}) {start} {count}'

    def vary(self, emit, v):
        """`v`, the contents of the place, with every NaN in it replaced by NaN variant `j` (`renan`)."""
        r = (self.child if self.form == 'one' else Slice(self.child)).renan(emit)
        return v if r is None else f'({r} j {v})'


def places_in(kind):
    """The places in a value of `kind` (itself, or the fields of a struct holding places, at any depth)."""
    if isinstance(kind, Place): return [kind]
    if not isinstance(kind, Struct): return []
    return [p for _, _, t in kind.fields for p in places_in(t)]


def depth(kind):
    """How many places deep a value of `kind` reaches: 0 for a value without places."""
    return max((1 + depth(p.child) for p in places_in(kind)), default=0)


def pointer_offsets(kind):
    """The byte offsets of the pointer words of the places in a value of `kind` (a place, or a struct holding places,
    laid out as the AIR states): where a native buffer holding such values has addresses to relocate. A place's
    pointer is its first 8 bytes (a slice's length follows it); any other layout is not covered."""
    if isinstance(kind, Place):
        if kind.abi != (16 if kind.form == 'slice' else 8): raise Unsupported('a place stored in memory needs 64-bit pointers')
        return [0]
    if not isinstance(kind, Struct) or not kind.has_place(): return []
    if len(kind.offsets) != len(kind.fields): raise Unsupported(f'{kind.lean}: the AIR states no field offsets')
    return [at + o for (_, _, t), at in zip(kind.fields, kind.offsets) for o in pointer_offsets(t)]


@dataclass(frozen=True)
class Slot:
    """A place in the arguments: parameter `param`, then the struct fields `path` ((index, Zig name), …); `lean` is
    its Lean expression in the driver, `name` the postcondition's name of its contents. `length`: the parameter that
    holds the item count of a `[*]T`. A place held in memory has a `parent`: the index of the slot (a `*T`) whose item
    holds it, and `path` is then the fields within that item (`lean` the Lean field projection, `.items`)."""
    param: int
    path: tuple
    lean: str
    name: str
    place: Place
    length: object = None
    parent: object = None

    def holder(self, frame, v):
        """The value that holds the place: the parameter, or the item of the parent's place (a buffer item)."""
        if self.parent is None: return v['args'][self.param]
        parent = frame.slots[self.parent]
        ref = parent.get(frame, v)
        buf = v['bufs'][ref['buf']]
        if not isinstance(buf, dict): raise Mismatch(f'{self.name} is held in the byte buffer {ref["buf"]}, not in typed items')
        return buf['items'][ref['off'] // parent.place.item_size]

    def get(self, frame, v):
        """The place `{"buf","off"[,"len"]}` in the frame value `v`."""
        x = self.holder(frame, v)
        for _, f in self.path: x = x[f]
        if not isinstance(x, dict): raise Mismatch(f'{self.name} is no place {x!r}')
        return x

    def zig_place(self, frame):
        """The Zig type of the place (a pointer or slice type), from the function's own parameter types (`Args`)."""
        t = f'common.FieldType(Args, {self.param})' if self.parent is None else f'std.meta.Child({frame.slots[self.parent].zig_place(frame)})'
        for k, _ in self.path: t = f'common.FieldType({t}, {k})'
        return t

    def zig_type(self, frame):
        """The Zig item type."""
        return f'std.meta.Child({self.zig_place(frame)})'

    def set(self, frame, v, ref):
        """The frame value `v` with the place replaced by `ref` (a copy; `v` is unchanged)."""
        v = copy.deepcopy(v)
        self.put(frame, v, ref)
        return v

    def put(self, frame, v, ref):
        """Replace the place in the frame value `v` by `ref`, in place."""
        if self.path:
            x = self.holder(frame, v)
            for _, f in self.path[:-1]: x = x[f]
            x[self.path[-1][1]] = ref
        elif self.parent is None: v['args'][self.param] = ref
        else:                                   # the item is itself a place (`*[]T`, `**T`): replace the item
            parent = frame.slots[self.parent]
            pref = parent.get(frame, v)
            v['bufs'][pref['buf']]['items'][pref['off'] // parent.place.item_size] = ref

    def load_action(self, frame, params):
        """The Lean action that reads the contents of the place. A place held in memory is read through its parent's
        current item, so after the call it is the place the item then points to."""
        binds, ptr = self.reach(frame)
        load = self.place.load(ptr, params[self.length][0] if self.length is not None else None)
        return f'({binds}{load})' if binds else load

    def reach(self, frame):
        """(the Lean binds that read the items holding this place, the Lean term of the place after them)."""
        if self.parent is None: return '', self.lean
        parent = frame.slots[self.parent]
        binds, ptr = parent.reach(frame)
        k = frame.slots.index(self)
        return binds + f'Zig.load ({parent.place.child.lean}) 1 {ptr} >>= fun h{k} => ', f'h{k}{self.lean}'


def pair_windows(a, b):
    """Windows `((at, len), (at, len))` of two places of one item type in one buffer: the same place, an overlap,
    one inside the other, and adjacent places (where the forms allow each)."""
    if a.form == b.form == 'one': return [((0, 1), (0, 1)), ((0, 1), (1, 1))]
    if a.form == 'one' or b.form == 'one':
        out = [((0, 1), (0, 2)), ((1, 1), (0, 2)), ((1, 1), (0, 1))]       # (the pointer, the slice)
        return out if a.form == 'one' else [(w, v) for v, w in out]
    return [((0, 2), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (0, 2)), ((0, 3), (1, 1)), ((0, 1), (1, 1))]


@dataclass(frozen=True)
class Frame(Kind):
    """The input of a function over places: `{"bufs":[…],"args":[…]}`, the buffers and the arguments together (one
    column of the row, so that the places and the buffers they point into are chosen jointly). A buffer is its bytes
    (a differential row) or `{"items":[…]}`, the items of the places into it (the goal search; one item type per
    buffer). Places of one item type share a buffer in some candidates: the same place, an overlap, adjacent
    windows. A buffer may hold an item after its places (a write past the end of a place is then seen)."""
    params: tuple           # ((name, kind), ...)
    slots: tuple            # (Slot, ...)
    MAX_ITEMS = 4
    lean = 'A2LEval.Frame'  # (never emitted: the driver binds the buffers and the arguments itself)

    def size(self): return 0 if any(s.place.child.size() == 0 for s in self.slots) else None   # (no item: no input)

    @property
    def items(self):
        """The item kinds of the places, each once, in slot order (the tag of a typed buffer)."""
        out = []
        for s in self.slots:
            if s.place.child not in out: out.append(s.place.child)
        return tuple(out)

    @property
    def links(self): return {s.length for s in self.slots if s.length is not None}

    @property
    def nested(self): return any(s.parent is not None for s in self.slots)

    def window(self, v, slot):
        """(buffer, byte offset, items) of `slot` in the frame value `v`."""
        ref = slot.get(self, v)
        n = ref['len'] if slot.place.form == 'slice' else 1 if slot.place.form == 'one' else v['args'][slot.length]
        return ref['buf'], ref['off'], n

    def region_slot(self, v, r):
        """The first slot whose place points into buffer `r` (None: no place does)."""
        return next((s for s in self.slots if s.get(self, v)['buf'] == r), None)

    def pointers(self, v):
        """The places stored in the buffers: (buffer, byte offset) of the pointer word of each, in buffer order."""
        out = []
        for r, buf in enumerate(v['bufs']):
            kind = self.region_kind(v, r) if isinstance(buf, dict) else None
            if kind is None or not kind.has_place(): continue
            size, offsets = self.region_slot(v, r).place.item_size, pointer_offsets(kind)
            out += [(r, i * size + o) for i in range(len(buf['items'])) for o in offsets]
        return out

    def region_kind(self, v, r):
        """The item kind of typed buffer `r`: the item type of the places into it."""
        slot = self.region_slot(v, r)
        return None if slot is None else slot.place.child

    def region_bytes(self, v):
        """The size in bytes of each buffer."""
        sizes = []
        for r, buf in enumerate(v['bufs']):
            if isinstance(buf, list): sizes.append(len(buf)); continue
            sizes.append(self.region_slot(v, r).place.item_size * len(buf['items']))
        return sizes

    # -- candidates --

    def groups(self):
        out = {}
        for k, s in enumerate(self.slots): out.setdefault(self.items.index(s.place.child), []).append(k)
        return out

    def group_layouts(self, ks):
        """Abstract layouts of the slots `ks` (one item type): (buffer sizes, per slot (buffer, at, items))."""
        slots = [self.slots[k] for k in ks]
        # An item holding places is the one item of its own buffer: the places it holds are chosen with their own item
        # type, and an item no slot reaches (a second place on it, an item after it) would hold no chosen place.
        if slots[0].place.child.has_place(): return [([1] * len(slots), [(j, 0, 1) for j in range(len(slots))])]
        lengths = [[1] if s.place.form == 'one' else [0, 1, 2, 3] for s in slots]
        out = []
        for ns in combine(lengths, random.Random(0), cap=16):     # disjoint, with or without an item after each
            for slack in (0, 1): out.append(([n + slack for n in ns], [(j, 0, n) for j, n in enumerate(ns)]))
        for a, b in itertools.combinations(range(len(slots)), 2):
            rest = [j for j in range(len(slots)) if j not in (a, b)]
            for wa, wb in pair_windows(slots[a].place, slots[b].place):
                wins = [None] * len(slots)
                wins[a], wins[b] = (0, *wa), (0, *wb)
                for j, k in enumerate(rest): wins[k] = (j + 1, 0, 1)
                out.append(([max(wa[0] + wa[1], wb[0] + wb[1])] + [1] * len(rest), wins))
        return out

    def random_group(self, ks, rng):
        if self.slots[ks[0]].place.child.has_place(): return self.group_layouts(ks)[0]
        count = rng.randint(1, len(ks))
        sizes, wins = [rng.randint(0, self.MAX_ITEMS) for _ in range(count)], []
        for k in ks:
            r = rng.randrange(count)
            if self.slots[k].place.form == 'one':
                sizes[r] = max(sizes[r], 1)
                wins.append((r, rng.randrange(sizes[r]), 1))
            else:
                at = rng.randint(0, sizes[r])
                wins.append((r, at, rng.randint(0, sizes[r] - at)))
        used = sorted({r for r, _, _ in wins})                    # a buffer no place points into has no item type
        return [sizes[r] for r in used], [(used.index(r), at, n) for r, at, n in wins]

    def assemble(self, values, groups, layouts, fill):
        """The frame value of the arguments `values` (places left as placeholders) and one layout per group;
        `fill(kind, buffer index, size)` gives a buffer's items."""
        bufs, args, counts, refs = [], list(values), {}, {}
        for (kidx, ks), (sizes, wins) in zip(groups.items(), layouts):
            base, kind, sizes, placed = len(bufs), self.items[kidx], list(sizes), []
            for k, (r, at, n) in zip(ks, wins):
                if self.slots[k].length is not None:
                    # `[*]T` parameters with one item count share it: the first chooses, the buffers of the others grow.
                    n = counts.setdefault(self.slots[k].length, n)
                    sizes[r] = max(sizes[r], at + n)
                placed.append((k, r, at, n))
            bufs += [{'items': fill(kind, base + j, size)} for j, size in enumerate(sizes)]
            for k, r, at, n in placed:
                slot = self.slots[k]
                refs[k] = {'buf': base + r, 'off': at * slot.place.item_size}
                if slot.place.form == 'slice': refs[k]['len'] = n
                if slot.length is not None: args[slot.length] = n
        v = copy.deepcopy({'bufs': bufs, 'args': args})     # the values and items may be shared with other candidates
        for k, slot in enumerate(self.slots): slot.put(self, v, refs[k])  # a parent before the places its item holds
        return v

    def boundary(self, rng):
        groups = self.groups()
        values = [t.boundary(rng) for _, t in self.params]
        layouts = combine([self.group_layouts(ks) for ks in groups.values()], rng, cap=48)
        # Items: the item kind's boundary values in turn (from the second: the first is often 0), or random ones.
        items = {kind: kind.boundary(rng) for kind in self.items}
        # An item holding places (a header such as a queue's) is the one item of its buffer and is chosen together with
        # the places it holds: its boundary values are an axis of the product, so every header meets every layout of
        # its buffers (a header's fields are related to them, `len ≤ items.len`). The cap leaves the sampling to `inputs`.
        holders = [kind for kind in self.items if kind.has_place()]
        rotate = lambda kind, r, n: [items[kind][(r + i + 1) % len(items[kind])] for i in range(n)]
        randoms = lambda kind, r, n: [kind.random(rng) for _ in range(n)]
        out = []
        for row in combine(values + [layouts] + [items[kind] for kind in holders], rng, cap=4096 if holders else 192):
            vals, layout, held = row[:len(values)], row[len(values)], dict(zip(holders, row[len(values) + 1:]))
            for fill in (rotate, randoms):
                out.append(self.assemble(vals, groups, layout,
                                         lambda kind, r, n, fill=fill: [held[kind]] * n if kind in held else fill(kind, r, n)))
        return out

    def random(self, rng):
        groups = self.groups()
        return self.assemble([t.random(rng) for _, t in self.params], groups, [self.random_group(ks, rng) for ks in groups.values()],
                             lambda kind, r, n: [kind.random(rng) for _ in range(n)])

    def shrinks(self, v):
        """An argument shrunk; an item shrunk; the last item of a buffer that no place covers dropped; a slice one
        item shorter."""
        args, bufs, out = v['args'], v['bufs'], []
        for k, (_, t) in enumerate(self.params):
            if k not in self.links: out += [{'bufs': bufs, 'args': args[:k] + [s] + args[k + 1:]} for s in t.shrinks(args[k])]
        for r, buf in enumerate(bufs):
            if not isinstance(buf, dict): continue
            kind, items = self.region_kind(v, r), buf['items']
            for i, item in enumerate(items):
                for s in kind.shrinks(item):
                    out.append({'bufs': bufs[:r] + [{'items': items[:i] + [s] + items[i + 1:]}] + bufs[r + 1:], 'args': args})
            ends = [off // s.place.item_size + n for s in self.slots for b, off, n in [self.window(v, s)] if b == r]
            if items and all(end < len(items) for end in ends):
                out.append({'bufs': bufs[:r] + [{'items': items[:-1]}] + bufs[r + 1:], 'args': args})
        for slot in self.slots:
            b, off, n = self.window(v, slot)
            if slot.place.form == 'one' or n == 0: continue
            if slot.length is not None: out.append({'bufs': bufs, 'args': args[:slot.length] + [n - 1] + args[slot.length + 1:]})
            else: out.append(slot.set(self, v, dict(slot.get(self, v), len=n - 1)))
        return out

    def weight(self, v):
        total = sum(t.weight(a) for k, ((_, t), a) in enumerate(zip(self.params, v['args'])) if k not in self.links)
        for r, buf in enumerate(v['bufs']):
            if isinstance(buf, list): total += len(buf) + sum(buf)
            else:
                kind = self.region_kind(v, r)
                total += len(buf['items']) + sum(kind.weight(item) for item in buf['items'])
        return total

    def ints(self): return []
    def renders(self, what): return False

    def flat(self, v):
        out = [len(v['bufs'])]
        for r, buf in enumerate(v['bufs']):
            if isinstance(buf, list): out += [0, len(buf), *buf]
            else:
                kind = self.region_kind(v, r)
                out += [1 + self.items.index(kind), len(buf['items'])] + [a for item in buf['items'] for a in kind.flat(item)]
        out += [a for (_, t), arg in zip(self.params, v['args']) for a in t.flat(arg)]
        if self.nested:
            ptrs = self.pointers(v)
            out += [len(ptrs)] + [a for p in ptrs for a in p]
        return out

    def parse(self, j, wide=False):
        if not isinstance(j, dict) or set(j) != {'bufs', 'args'} or not isinstance(j['bufs'], list):
            raise Mismatch(f'{j!r} is not a memory row {{"bufs":[…],"args":[…]}}')
        if not isinstance(j['args'], list) or len(j['args']) != len(self.params):
            raise Mismatch('the row does not have one value per parameter')
        v = {'bufs': [], 'args': [t.parse(a, wide) for (_, t), a in zip(self.params, j['args'])]}
        for buf in j['bufs']:
            if isinstance(buf, list) and all(type(x) is int and 0 <= x < 256 for x in buf): v['bufs'].append(list(buf))
            elif isinstance(buf, dict) and set(buf) == {'items'} and isinstance(buf['items'], list): v['bufs'].append(buf)
            else: raise Mismatch(f'{buf!r} is not a buffer (bytes, or {{"items":[…]}})')
        # Slots in order, a parent before the places its item holds: a typed buffer is parsed as the items of the
        # first place into it, so the places those items hold are read from parsed values.
        kinds = {}
        for slot in self.slots:
            if slot.length is not None and type(v['args'][slot.length]) is not int:
                raise Mismatch('the item count of a [*]T is an integer')
            b, off, n = self.window(v, slot)
            if type(b) is not int or b >= len(v['bufs']): raise Mismatch(f'{slot.name} points into no buffer')
            size = slot.place.item_size
            if isinstance(v['bufs'][b], dict):
                if kinds.setdefault(b, slot.place.child) != slot.place.child: raise Mismatch(f'buffer {b} holds items of two types')
                if off % size or off // size + n > len(v['bufs'][b]['items']): raise Mismatch(f'{slot.name} is not a window of buffer {b}')
                if 'parsed' not in v['bufs'][b]:
                    v['bufs'][b] = {'items': [slot.place.child.parse(item, wide) for item in v['bufs'][b]['items']], 'parsed': True}
            elif slot.place.child.has_place():
                raise Mismatch(f'{slot.name} holds places: its buffer {b} must be typed items, not bytes')
            # A byte buffer starts 16-byte aligned (both sides): the place must be aligned and inside it.
            elif slot.place.align > 16 or off % slot.place.align or off + n * size > len(v['bufs'][b]):
                raise Mismatch(f'{slot.name} is not an aligned window of buffer {b}')
        for r, buf in enumerate(v['bufs']):
            if isinstance(buf, dict):
                if r not in kinds: raise Mismatch(f'no place points into the typed buffer {r}')
                del buf['parsed']
        return v

    def harness(self, v):
        """The Zig statements that make the buffers (`r<i>`, 16-byte aligned) and the arguments (`args`)."""
        lines = []
        level = lambda r: 0 if isinstance(v['bufs'][r], list) else depth(self.region_kind(v, r))
        # A buffer whose items hold places is made after the buffers they point into.
        for r in sorted(range(len(v['bufs'])), key=level):
            buf = v['bufs'][r]
            if isinstance(buf, list):
                lines += [f'var reg{r} align(16) = [_]u8{{ {", ".join(map(str, buf))} }};', f'const r{r}: common.Buf = &reg{r};']
                continue
            slot = self.region_slot(v, r)
            kind, t = slot.place.child, slot.zig_type(self)
            lines += [f'var reg{r}: [{len(buf["items"])}]{t} align(@max(16, @alignOf({t}))) = .{{ {", ".join(kind.zig(a) for a in buf["items"])} }};',
                      f'const r{r}: common.Buf = std.mem.asBytes(&reg{r});']
        if self.nested:
            # The addresses of the buffers (the forked child has the same): the places stored in them are relocated.
            lines += [f'std.debug.print("A2LBUF {r} {{d}}\\n", .{{@intFromPtr(r{r}.ptr)}});' for r in range(len(v['bufs']))]
        lines.append('const args: Args = .{ ' + ', '.join(t.zig(a) for (_, t), a in zip(self.params, v['args'])) + ' };')
        return lines


class Emit:
    """The Lean functions of the kinds a driver uses: one definition per kind, shared by every use."""
    def __init__(self):
        self.names, self.text = {}, []

    def define(self, key, body):
        if key not in self.names:
            op, t = key[0], key[1]
            self.names[key] = name = f'A2LEval.{op}{len(self.names)}'
            head = {'dec': f'List Nat → Option (({t.lean}) × List Nat)', 'ren': f'({t.lean}) → String',
                    'nan': f'Nat → ({t.lean}) → ({t.lean})'}[op]
            self.text.append(f'def {name} : {head} :=\n  {body}' if body.startswith('fun') else f'def {name} : {head}\n  {body}')
        return self.names[key]


# --- Types: the generated Lean type and the AIR type, walked together ---------------------

DECL = re.compile(r'^(structure|inductive)[ \t]+(\S+)[ \t]+where[ \t]*\n((?:[ \t]+\S.*\n)*)', re.M)
IDENT = r'[A-Za-z_][A-Za-z0-9_]*'


def groups(text):
    """(top-level parenthesized groups of `text`, the rest after them)."""
    out, text = [], text.lstrip()
    while text.startswith('('):
        depth = 0
        for k, ch in enumerate(text):
            depth += (ch == '(') - (ch == ')')
            if depth == 0: break
        else: raise Unsupported('unbalanced parentheses in the generated Lean')
        out.append(text[1:k].strip()); text = text[k + 1:].lstrip()
    return out, text


def unparen(text):
    text = text.strip()
    while text.startswith('('):
        inner, rest = groups(text)
        if rest or len(inner) != 1: break
        text = inner[0]
    return text


def lean_name(name):
    return name[1:-1] if name.startswith('«') and name.endswith('»') else name


def declarations(gen_text):
    """{type name: ('structure', [(field, type text)]) | ('inductive', [(constructor, [argument type text])])}."""
    out = {}
    for kind, name, body in DECL.findall(gen_text):
        items = []
        for line in body.splitlines():
            line = line.strip()
            if line.startswith('deriving'): break
            if kind == 'structure':
                field, sep, text = line.partition(' : ')
                if sep: items.append((field.strip(), text))
            elif line.startswith('|'):
                ctor, _, rest = line[1:].strip().partition(' ')
                items.append((ctor, [arg.partition(' : ')[2] for arg in groups(rest)[0]]))
        out[name] = (kind, items)
    return out


def mangle(prefix, name):
    """The Lean name the translator gives the Zig type `name` (Air2Lean/Emit.lean `mangleName`, without a
    renaming for a clash: a renamed type is not found, or does not line up, and is rejected)."""
    if prefix and name.startswith(prefix): name = name[len(prefix):]
    name = ''.join(c if c.isalnum() or c == '_' else '' if c == ')' else '_' for c in name)
    return name if re.fullmatch(IDENT, name) else f'«{name}»'


class Types:
    """Resolves a Lean type text against an AIR type id. Without an AIR type table only `BitVec n`
    (assumed unsigned) and `Bool` resolve. `memory`: the function is a `Zig.MemM` function, so a
    `Zig.Ptr`/`Zig.Slice` is a place; `prefix`: the translation's name prefix (the Lean names of the
    types of places come from the AIR)."""
    def __init__(self, gen_text, namespace, air_types=None, memory=False, prefix=None):
        self.gen_text, self.decls, self.namespace, self.air = gen_text, declarations(gen_text), namespace, air_types
        self.memory, self.prefix = memory, prefix
        self.open = []                                    # the named types being resolved, outermost first

    def contained(self, child, text):
        if child.has_place(): raise Unsupported(f'{text}: a place in memory inside an optional, union, error union, slice or vector is not covered')
        return child

    def air_lean(self, tid):
        """The Lean text of AIR type `tid`, as the translator writes it (the pointee of a place has no Lean text)."""
        t = self.air[tid] if self.air is not None and type(tid) is int and 0 <= tid < len(self.air) else None
        if not isinstance(t, dict): raise Unsupported('a place without an AIR item type')
        k = t.get('k')
        if k == 'int': return f"BitVec {t.get('bits')}"
        if k == 'float': return f"Zig.F{t.get('bits')}"
        if k in ('bool', 'void'): return {'bool': 'Bool', 'void': 'Unit'}[k]
        if k == 'vector': return f"Zig.Vec ({self.air_lean(t.get('child'))}) {t.get('len')}"
        if k == 'optional': return f"Option ({self.air_lean(t.get('child'))})"
        if k == 'error_union': return f"Except Zig.ErrName ({self.air_lean(t.get('payload'))})"
        if k == 'ptr': return 'Zig.Slice' if t.get('size') == 'slice' else 'Zig.Ptr'
        if k in ('struct', 'enum', 'union') and isinstance(t.get('name'), str):
            if self.prefix is None: raise Unsupported('the translation prefix is unknown (the AIR function name does not end in the Lean one)')
            return mangle(self.prefix, t['name'])
        raise Unsupported(f'a place holding a {k} is not covered')

    def place(self, text, tid):
        if not self.memory: raise Unsupported(f'{text}: a place in memory outside a Zig.MemM function')
        t = self.air_type(tid, 'ptr', text)
        form = t.get('size')
        if form not in ('one', 'slice', 'many') or (form == 'slice') != (text == 'Zig.Slice'): raise Unsupported(f'{text}: a {t.get("size")} pointer is not covered')
        if t.get('sentinel') is not False or t.get('volatile') or t.get('allowzero') or t.get('host_size', 0):
            raise Unsupported(f'{text}: a sentinel-terminated, volatile, allowzero or bit pointer is not covered')
        local = self.air_lean(t.get('child'))
        item = self.air[t['child']]
        size, align = item.get('abi_size'), item.get('abi_align')
        if type(size) is not int or size <= 0 or type(align) is not int or align <= 0: raise Unsupported(f'{text}: an item without an ABI size')
        child = self.resolve(local, t['child'])
        # A `*T` whose item holds places (a struct holding a slice, a `*[]T`) is a place of the frame like any other;
        # the places in the items of a slice or `[*]T` would be one family per item and are not covered.
        if child.has_place() and form != 'one': raise Unsupported(f'{text}: a slice or [*]T of items holding places is not covered')
        # A storage dictionary of its own (`letI : Zig.Enc …`, e.g. an integer with padding bits that the dialect stores
        # extended) is not the instance the driver reads the contents with.
        if re.search(r'letI : Zig\.Enc \((?:' + re.escape(local) + '|' + re.escape(child.lean) + r')\) :=', self.gen_text):
            raise Unsupported(f'{text}: the items of type {local} have a storage encoding of their own')
        return Place(child, form, t.get('const') is True, size, align, t.get('abi_size') if type(t.get('abi_size')) is int else 0)

    def air_type(self, tid, kind, text):
        t = self.air[tid] if self.air is not None and type(tid) is int and 0 <= tid < len(self.air) else None
        if not isinstance(t, dict): raise Unsupported(f'{text}: no AIR type (the AIR type table of the function is needed)')
        if t.get('k') != kind: raise Unsupported(f'{text}: the AIR type is {t.get("k")}, not {kind}')
        return t

    def resolve(self, text, tid):
        text = unparen(text)
        m = re.fullmatch(r'BitVec\s+(\d+)', text)
        if m:
            if self.air is None: return Int(int(m.group(1)), False)
            t = self.air_type(tid, 'int', text)
            if t.get('bits') != int(m.group(1)) or type(t.get('signed')) is not bool: raise Unsupported(f'{text}: the AIR integer differs')
            return Int(t['bits'], t['signed'])
        if text == 'Bool':
            if self.air is not None: self.air_type(tid, 'bool', text)
            return Bool()
        if text == 'Unit':
            self.air_type(tid, 'void', text)
            return Unit()
        if text in ('Zig.Ptr', 'Zig.Slice'): return self.place(text, tid)
        m = re.fullmatch(r'Zig\.F(16|32|64|80|128)', text)
        if m:
            if self.air_type(tid, 'float', text).get('bits') != int(m.group(1)): raise Unsupported(f'{text}: the AIR float differs')
            return Float(int(m.group(1)))
        head, _, rest = text.partition(' ')
        if head == 'Zig.Vec':
            lanes, count = groups(rest)
            t = self.air_type(tid, 'vector', text)
            if len(lanes) != 1 or not count.isdigit() or t.get('len') != int(count): raise Unsupported(f'{text}: the AIR vector differs')
            return Vec(self.contained(self.resolve(lanes[0], t.get('child')), text), int(count))
        if head == 'Option':
            child = self.contained(self.resolve(rest, self.air_type(tid, 'optional', text).get('child')), text)
            if child.renders('null'): raise Unsupported(f'{text}: `null` would be ambiguous in the rendered value')
            return Opt(child)
        if head == 'Except' and rest.startswith('Zig.ErrName '):
            t = self.air_type(tid, 'error_union', text)
            errors = self.air_type(t.get('error'), 'error_set', text).get('errors')
            if not isinstance(errors, list) or not all(isinstance(e, str) for e in errors):
                raise Unsupported(f'{text}: the error set is not a list of names')
            payload = self.contained(self.resolve(rest[len('Zig.ErrName '):], t.get('payload')), text)
            if payload.renders('err'): raise Unsupported(f'{text}: `{{"err":…}}` would be ambiguous in the rendered value')
            return ErrUnion(tuple(errors), payload)
        if head == 'Array':
            t = self.air_type(tid, 'ptr', text)
            if t.get('size') != 'slice' or t.get('const') is not True or t.get('sentinel') is not False:
                raise Unsupported(f'{text}: not a read-only slice without sentinel')
            return Slice(self.contained(self.resolve(rest, t.get('child')), text))
        if text in self.decls:
            # A type that contains itself (through a slice) has no finite description here.
            if text in self.open: raise Unsupported(f'{text}: a recursive type is not covered')
            self.open.append(text)
            try: return self.named(text, tid)
            finally: self.open.pop()
        raise Unsupported(f'unsupported type {text} (supported: {SUPPORTED})')

    def named(self, name, tid):
        form, items = self.decls[name]
        lean = f'{self.namespace}.{name}'
        if self.air is None: raise Unsupported(f'{name}: no AIR type (the AIR type table of the function is needed)')
        t = self.air[tid] if type(tid) is int and 0 <= tid < len(self.air) and isinstance(self.air[tid], dict) else {}
        fields = t.get('fields') if isinstance(t.get('fields'), list) else []
        if not all(isinstance(f, dict) and isinstance(f.get('name'), str) for f in fields): fields = None
        mismatch = Unsupported(f'{name}: the Lean {form} does not line up with the AIR {t.get("k")} (an extern or packed union, '
                               'a tuple or an untagged union has no value form here)')
        if fields is None: raise mismatch
        if t.get('k') == 'struct':
            if form != 'structure' or [lean_name(f) for f, _ in items] != [f['name'] for f in fields]: raise mismatch
            offsets = tuple(f.get('offset') for f in fields)
            return Struct(lean, tuple((f['name'], field, self.resolve(text, f.get('ty'))) for f, (field, text) in zip(fields, items)),
                          offsets if all(type(o) is int and o >= 0 for o in offsets) else ())
        if t.get('k') == 'enum':
            tag = self.resolve_tag(t.get('tag'), name)
            try: named = tuple((f['name'], tag.parse(int(f['value']))) for f in fields)
            except (KeyError, TypeError, ValueError, Mismatch): raise mismatch from None
            for helper in ('ofInt?', 'toBits'):
                if not re.search(rf'^def {re.escape(name)}\.{re.escape(helper)}\s', self.gen_text, re.M): raise mismatch
            if t.get('exhaustive') is True:
                if form != 'inductive' or [(lean_name(c), a) for c, a in items] != [(f['name'], []) for f in fields]: raise mismatch
            elif t.get('exhaustive') is not False or form != 'structure' or items != [('bits', f'BitVec {tag.bits}')]: raise mismatch
            return Enum(lean, tag, named, t['exhaustive'])
        if t.get('k') == 'union':
            if form != 'inductive' or t.get('layout') != 'auto' or type(t.get('tag')) is not int: raise mismatch
            self.air_type(t['tag'], 'enum', name)
            ctors = [(c, a) for c, a in items if not c.startswith('undef_')]
            if [lean_name(c) for c, _ in ctors] != [f['name'] for f in fields]: raise mismatch
            out = []
            for f, (ctor, args) in zip(fields, ctors):
                if len(args) > 1: raise mismatch
                payload = self.contained(self.resolve(args[0], f.get('ty')) if args else self.resolve('Unit', f.get('ty')), name)
                if isinstance(payload, Unit) and args: raise mismatch
                out.append((f['name'], payload))
            return Union(lean, tuple(out), tuple(c for c, _ in ctors), tuple(c for c, _ in items if c.startswith('undef_')))
        raise mismatch

    def resolve_tag(self, tid, name):
        t = self.air_type(tid, 'int', name)
        if type(t.get('bits')) is not int or type(t.get('signed')) is not bool: raise Unsupported(f'{name}: malformed tag type')
        return Int(t['bits'], t['signed'])


@dataclass(frozen=True)
class Signature:
    function: str           # the Lean name as declared (may be «quoted»)
    params: tuple           # ((name, kind), ...)
    ret: Kind
    memory: bool            # a `Zig.MemM` function: run from `start`
    typed: bool             # resolved against the AIR type table (else integers are assumed unsigned)
    frame: object = None    # a function over places: its input is one `Frame`
    start: str = 'mem0 .fresh'  # the start memory

    @property
    def types(self): return [self.frame] if self.frame else [t for _, t in self.params]

    @property
    def wide(self):
        """The harness's `quote_wide`: integers are rendered as strings when the result has one of 64 bits or more."""
        return any(i.bits >= 64 for i in self.ret.ints())

    def parse_args(self, raw):
        """The values of a JSON argument row (a memory row `{"bufs":…,"args":…}` for a function over places), or Mismatch."""
        if self.frame:
            if isinstance(raw, list) and len(raw) == 1: raw = raw[0]
            return [self.frame.parse(raw)]
        if not isinstance(raw, list) or len(raw) != len(self.params): raise Mismatch('the row does not have one value per parameter')
        return [t.parse(v) for (_, t), v in zip(self.params, raw)]

    def raw(self, row):
        """The JSON input of a row: the argument list, or the memory row."""
        return row[0] if self.frame else list(row)


def namespace_of(gen_text):
    m = re.search(r'^namespace\s+(\S+)', gen_text, re.M)
    if not m: raise Unsupported('no namespace in Gen.lean')
    return m.group(1)


def slots_of(kind, param, path, lean, name):
    """The places in a value of `kind` (a place, or a struct holding places)."""
    if isinstance(kind, Place): return [Slot(param, path, lean, name, kind)]
    if not isinstance(kind, Struct): return []
    return [s for k, (zig, field, t) in enumerate(kind.fields) if t.has_place()
            for s in slots_of(t, param, path + ((k, zig),), f'{lean}.{field}', f'{name}_{lean_name(field)}')]


def frame_of(function, params, lengths):
    """The Frame of a function whose parameters hold places, else None. `lengths`: {`[*]T` parameter: the parameter
    holding its item count}."""
    names = [n for n, _ in params]
    lengths = dict(lengths or {})
    slots = []

    def add(slot):
        if not re.fullmatch(IDENT, slot.name) or ((slot.path or slot.parent is not None) and slot.name in names + [s.name for s in slots]):
            raise Unsupported(f'{function}: the place {slot.name} has no name of its own for the postcondition')
        if slot.place.form == 'many':
            count = lengths.pop(slot.name, None)
            if slot.path or slot.parent is not None or count not in names:
                raise Unsupported(f'{function}: the [*]T parameter {slot.name} needs its item count (--len {slot.name}=<parameter>)')
            length = names.index(count)
            if not isinstance(params[length][1], Int): raise Unsupported(f'{function}: the item count {count} is not an integer')
            slot = Slot(slot.param, slot.path, slot.lean, slot.name, slot.place, length, slot.parent)
        slots.append(slot)
        # The places its item holds (`p0_items` for the field `items` of the item of `p0`; `p0_at` for a `*[]T`).
        parent, child = len(slots) - 1, slot.place.child
        if child.has_place(): pointer_offsets(child)      # its stored places must be relocatable: rejected here, not mid-search
        held =[Slot(slot.param, (), '', f'{slot.name}_at', child)] if isinstance(child, Place) else slots_of(child, slot.param, (), '', slot.name)
        for s in held: add(Slot(s.param, s.path, s.lean, s.name, s.place, None, parent))

    for k, (name, t) in enumerate(params):
        for slot in slots_of(t, k, (), name, name): add(slot)
    if lengths: raise Unsupported(f'{function}: --len names no [*]T parameter ({", ".join(lengths)})')
    return Frame(tuple(params), tuple(slots)) if slots else None


def translation_prefix(zig_name, function):
    """The leading part of the AIR name `zig_name` that the Lean name `function` drops, or None: `shapes.` of
    `shapes.mirror`, `queue.` of `queue.Ring.push` (the Lean `Ring_push`). The rest is the declaration's path in its
    module (`Ring.push`)."""
    if not isinstance(zig_name, str): return None
    return next((zig_name[:k + 1] for k, c in enumerate(zig_name) if c == '.' and mangle(zig_name[:k + 1], zig_name) == lean_name(function)), None)


def signature(gen_text, function, air=None, lengths=None):
    """The Signature of `def function (p : T) … : Zig.Result T := do` (or `Zig.MemM`), else Unsupported.

    `air` is the function's exported AIR document (its `params`, `ret` and `types`); `lengths` names the
    item count of each `[*]T` parameter."""
    m = re.search(rf'^def\s+(«?{re.escape(function)}»?)[ \t]+(.*?):=\s*do\s*$', gen_text, re.M)
    if not m: raise Unsupported(f'{function} is not a generated function (missing, or not a `do` definition)')
    binders, rest = groups(m.group(2))
    if not rest.startswith(':'): raise Unsupported(f'{function} takes an environment or instance argument ({rest.split(":")[0].strip()})')
    monad, _, ret_text = rest[1:].strip().partition(' ')
    if monad not in ('Zig.Result', 'Zig.MemM'):
        raise Unsupported(f'{function} is a {monad} function; the goal search covers sequential Zig.Result and Zig.MemM functions')
    memory = monad == 'Zig.MemM'
    mem0 = re.search(r'^def mem0 (.*)$', gen_text, re.M)
    if memory and not mem0: raise Unsupported(f'{function} uses memory and Gen.lean has no mem0')
    # A program that reads the oracle of arbitrary words: this run answers 0 to every query.
    start = 'mem0 .fresh' + (' #[]' if mem0 and '(arbitrary : ' in mem0.group(1) else '')
    typed = isinstance(air, dict) and isinstance(air.get('types'), list) and isinstance(air.get('params'), list)
    if typed and len(air['params']) != len(binders): raise Unsupported(f'{function}: the AIR parameters do not line up with the generated ones')
    # The translation's prefix: the leading part of the AIR name that the Lean name drops (`shapes.` of `shapes.mirror`,
    # `queue.` of `queue.Ring.push`, which is `Ring_push`).
    prefix = translation_prefix(air.get('name') if typed else None, function)
    types = Types(gen_text, namespace_of(gen_text), air['types'] if typed else None, memory, prefix)
    params = []
    for k, binder in enumerate(binders):
        name, sep, text = binder.partition(' : ')
        if not sep or not re.fullmatch(IDENT, name.strip()): raise Unsupported(f'{function}: unreadable parameter ({binder})')
        params.append((name.strip(), types.resolve(text, air['params'][k] if typed else None)))
    ret = types.resolve(ret_text, air.get('ret') if typed else None)
    out = Signature(m.group(1), tuple(params), ret, memory, typed, frame_of(function, params, lengths), start)
    out.ret.renderer(Emit(), out.wide)                    # a result that cannot be rendered is unsupported here, not later
    return out


# --- Candidate inputs ---------------------------------------------------------------------


def row_key(types, row):
    """Rows are ordered smallest first: by the size of the values (each kind's `weight`), then by the row encoding."""
    return sum(t.weight(v) for t, v in zip(types, row)), [a for t, v in zip(types, row) for a in t.flat(v)]


def shrinks(types, row):
    """The rows one shrink step below `row` (one argument replaced by one of its kind's `shrinks`), smallest first."""
    key, out = row_key(types, row), {}
    for k, t in enumerate(types):
        for s in t.shrinks(row[k]):
            smaller = tuple(row[:k]) + (s,) + tuple(row[k + 1:])
            if row_key(types, smaller) < key: out.setdefault(tuple(row_key(types, smaller)[1]), smaller)
    return sorted(out.values(), key=lambda r: row_key(types, r))


def inputs(types, max_inputs, seed, randoms=256):
    """(rows of values, exhaustive?). Rows are ordered smallest first (`row_key`)."""
    total = 1
    for t in types: total = None if total is None or t.size() is None else total * t.size()
    order = lambda rows: sorted(rows, key=lambda row: row_key(types, row))
    if any(t.size() == 0 for t in types): return [], True  # a parameter type without values: there is no input at all
    if total is not None and total <= max_inputs:
        return order(itertools.product(*[list(t.values()) for t in types])), True
    rng = random.Random(seed)
    rows = {}
    def add(row): rows.setdefault(tuple(row_key(types, row)[1]), tuple(row))
    cross = [t.boundary(rng) for t in types]
    size = 1
    for c in cross: size *= len(c)
    if size <= max_inputs:
        for row in itertools.product(*cross): add(row)
    else:
        for _ in range(4 * max_inputs):                   # bounded: the boundary lists may repeat values
            if len(rows) >= max_inputs // 2: break
            add(tuple(rng.choice(c) for c in cross))
    for _ in range(min(randoms, max_inputs - len(rows))):
        add(tuple(t.random(rng) for t in types))
    return order(rows.values())[:max_inputs], False


# --- Driver -------------------------------------------------------------------------------

PRELUDE = '''
def A2LEval.many {α : Type} (dec : List Nat → Option (α × List Nat)) : Nat → List Nat → Option (Array α × List Nat)
  | 0, l => some (#[], l)
  | n + 1, l => do
    let (v, l) ← dec l
    let (vs, l) ← A2LEval.many dec n l
    pure (#[v] ++ vs, l)

-- The renderings of tests/diff/Diff.lean (`hexDigitChar`, `natToHex`, `softF80Host`, `renderedNaN`, `floatStr`,
-- `byteStr`): a line here is the line the differential test writes (tests/roadmap/counterexamples checks they agree).
def A2LEval.hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (d + '0'.toNat) else Char.ofNat (d - 10 + 'a'.toNat)

def A2LEval.natToHex (n digits : Nat) : String :=
  let rec go (n k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go (n / 16) k (A2LEval.hexDigitChar (n % 16) :: acc)
  String.ofList (go n digits [])

def A2LEval.softF80Host : Bool :=
  System.Platform.target.startsWith "arm64" || System.Platform.target.startsWith "aarch64"

def A2LEval.renderedNaN {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : Bool :=
  match fmt with
  | .f80 =>
    if A2LEval.softF80Host then
      let n := v.bits.toNat
      (n >>> 64) % 2 ^ 15 == 2 ^ 15 - 1 && n % 2 ^ 64 != 2 ^ 63
    else v.isNaN
  | _ => v.isNaN

def A2LEval.floatStr {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : String :=
  if A2LEval.renderedNaN v then "\\"nan\\"" else "\\"0x" ++ A2LEval.natToHex v.bits.toNat (fmt.width / 4) ++ "\\""

def A2LEval.byteStr (b : Zig.Byte) : String :=
  match b with
  | .ptrFrag .. => "pp"
  | _ =>
    let (d, x) := b.defBits.getD (0, 0)
    let nib (v : BitVec 8) (k : Nat) := (v.toNat >>> k) % 16
    let digit (k : Nat) := if nib d k = 15 then A2LEval.natToHex (nib x k) 1 else "?"
    if [0, 15].contains (nib d 4) && [0, 15].contains (nib d 0) then digit 4 ++ digit 0
    else "(" ++ A2LEval.natToHex d.toNat 2 ++ ":" ++ A2LEval.natToHex x.toNat 2 ++ ")"

/-- NaN variant `i` of `x`: `x` itself when it is no NaN or `i = 0`; 1 and 2 the quiet NaN of each sign, 3 a
signalling NaN, 4 the negative NaN with every payload bit set. -/
def A2LEval.nanVar {fmt : Zig.FloatFmt} (i : Nat) (x : Zig.Float fmt) : Zig.Float fmt :=
  if i == 0 || !x.isNaN then x else
  let integer := match fmt with | .f80 => 2 ^ fmt.fracBits | _ => 0
  let exp := (2 ^ fmt.expBits - 1) * 2 ^ (fmt.width - 1 - fmt.expBits) + integer
  let sign := 2 ^ (fmt.width - 1)
  let bits := match i with
    | 1 => exp + 2 ^ (fmt.fracBits - 1)
    | 2 => sign + exp + 2 ^ (fmt.fracBits - 1)
    | 3 => exp + 1
    | _ => sign + exp + (2 ^ fmt.fracBits - 1)
  ⟨BitVec.ofNat fmt.width bits⟩
'''

# The places of a function over memory: the input buffers are blocks `A2LEval.G`, `A2LEval.G + 1`, … after the
# globals of `mem0 .fresh`, as tests/diff/Diff.lean's `memOf` makes them.
MEMORY = '''
def A2LEval.runMem {α : Type} (m : Zig.Mem) (act : Zig.MemM α) : Option (α × Zig.Mem) :=
  match (act.run m).run with
  | some (.ok o) => some o
  | _ => none

def A2LEval.exec (m : Zig.Mem) (act : Zig.MemM Unit) : Option Zig.Mem := (A2LEval.runMem m act).map (·.2)

def A2LEval.peek {α : Type} (m : Zig.Mem) (act : Zig.MemM α) : Option α := (A2LEval.runMem m act).map (·.1)

def A2LEval.items {α : Type} [Zig.Enc α] (p : Zig.Ptr) : Nat → Zig.MemM (List α)
  | 0 => pure []
  | n + 1 => do
    let v ← Zig.load α 1 p
    let vs ← A2LEval.items (p.add (Zig.Enc.size α)) n
    pure (v :: vs)

def A2LEval.storeAll {α : Type} [Zig.Enc α] (p : Zig.Ptr) : List α → Zig.MemM Unit
  | [] => pure ()
  | v :: vs => do
    Zig.store 1 p v
    A2LEval.storeAll (p.add (Zig.Enc.size α)) vs

def A2LEval.bytesBuf (bs : List Nat) : Zig.MemM Unit := do
  let p ← Zig.alloc .stack bs.length 16
  Zig.storeBytes p 1 (bs.toArray.map fun b => Zig.Byte.int (BitVec.ofNat 8 b))

def A2LEval.itemsBuf {α : Type} [Zig.Enc α] (vs : List α) : Zig.MemM Unit := do
  let p ← Zig.alloc .stack (vs.length * Zig.Enc.size α) (max 16 (Zig.Enc.align α))
  A2LEval.storeAll p vs

def A2LEval.bufsDec : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0, l => some ([], l)
  | k + 1, n :: l => (A2LEval.bufsDec k (l.drop n)).map fun (bs, rest) => (l.take n :: bs, rest)
  | _, [] => none

/-- `m` with blocks `g`, `g + 1`, … holding the bytes `bufs` (the native program's buffers after the call). -/
def A2LEval.withBufs (m : Zig.Mem) (g : Nat) : List (List Nat) → Zig.Mem
  | [] => m
  | bs :: rest => A2LEval.withBufs { m with blocks := m.blocks.modify g fun b =>
      { b with bytes := bs.toArray.map fun x => Zig.Byte.int (BitVec.ofNat 8 x) } } (g + 1) rest

def A2LEval.bufsStr (m : Zig.Mem) (g n : Nat) : String :=
  ",".intercalate ((List.range n).map fun k =>
    "\\"" ++ String.join (((m.blocks[g + k]?).map fun b => b.bytes.toList.map A2LEval.byteStr).getD []) ++ "\\"")
'''

# The places stored in the buffers (a `*T` whose item holds places): `(buffer, byte offset)` of each pointer word.
# The observation names the place each points to (`[buffer, offset]`, `null` outside the buffers or undefined), and
# a recorded native outcome stores its relocated places back as pointers.
NESTED = '''
def A2LEval.positions : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, l => some ([], l)
  | k + 1, r :: o :: l => (A2LEval.positions k l).map fun (ps, l) => ((r, o) :: ps, l)
  | _, _ => none

def A2LEval.at (r o : Nat) : Zig.Ptr := ⟨some (A2LEval.G + r), (o : Int)⟩

def A2LEval.ptrsStr (m : Zig.Mem) (n : Nat) (ps : List (Nat × Nat)) : String :=
  ",".intercalate (ps.map fun (r, o) =>
    match A2LEval.peek m (Zig.load Zig.Ptr 1 (A2LEval.at r o)) with
    | some ⟨some b, off⟩ =>
      if A2LEval.G ≤ b ∧ b < A2LEval.G + n ∧ 0 ≤ off then s!"[{b - A2LEval.G},{off}]" else "null"
    | _ => "null")

def A2LEval.patch (m : Zig.Mem) : List ((Nat × Nat) × (Nat × Nat)) → Option Zig.Mem
  | [] => some m
  | ((r, o), (b, t)) :: rest => do
    let m ← A2LEval.exec m (Zig.store 1 (A2LEval.at r o) (A2LEval.at b t))
    A2LEval.patch m rest
'''


def tup(items):
    return items[0] if len(items) == 1 else '(' + ', '.join(items) + ')'


def driver(namespace, sig, rows, *, spec=None, pre=None, print_all=False, max_violations=1, given=None):
    """The Lean text that evaluates `sig` on `rows`.

    `given`: per row a recorded outcome, `('ok', value)` (`('ok', value, buffer bytes)` for a function over
    places) or `('error', Zig.Error constructor)`. Then the function is not called: `r` (and the contents of
    the places after the call) is that outcome, so the postcondition is decided on what another run (the
    native program) returned."""
    emit, frame = Emit(), sig.frame
    decoders = [t.decoder(emit) for _, t in sig.params]
    render = sig.ret.renderer(emit, sig.wide)
    renan = sig.ret.renan(emit)
    result = f'Except Zig.Error ({sig.ret.lean})'
    flat = lambda row: [a for t, v in zip(sig.types, row) for a in t.flat(v)]
    def outcome(o):
        if o[0] != 'ok': return [1 + ERRORS.index(o[1])]
        out = [0] + sig.ret.flat(o[1])
        if frame is not None: out += [len(o[2])] + [a for b in o[2] for a in (len(b), *b)]
        if frame is not None and frame.nested: out += [len(o[3])] + [a for t in o[3] for a in t]
        return out
    data = ';'.join(','.join(map(str, [i, *flat(row), *(outcome(given[i]) if given is not None else [])])) for i, row in enumerate(rows))
    lets = ''.join(f'      let some ({n}, l) := {dec} l | throw (IO.userError "malformed row")\n' for (n, _), dec in zip(sig.params, decoders))
    call = ' '.join([f'{namespace}.{sig.function}', *(n for n, _ in sig.params)])
    errors = f"([{', '.join(f'Zig.Error.{e}' for e in ERRORS)}] : List Zig.Error)"
    holds = lambda prop: f'decide ({prop})' if prop else 'true'

    def decide(pad, binds, obs, nans=False):
        """Decide the postcondition on `r`; with a NaN in the result (or, `nans`, in the contents of a place), on each
        NaN variant (they must agree)."""
        variant = f'r.map ({renan} j)' if renan else 'r'
        return (f'{pad}let dec := fun (j : Nat) => (let r := {variant}; {binds}{holds(spec)})\n'
                f'{pad}let d0 := dec 0\n'
                f'{pad}if (match r with | .error .unspecified => true | _ => false) || '
                f'!((List.range\' 1 {NAN_VARIANTS - 1 if renan or nans else 0}).all fun j => dec j == d0) then\n'
                f'{pad}  unspec := unspec + 1\n'
                f'{pad}  IO.println s!"U\\t{{i}}\\tunspecified"\n'
                f'{pad}else if !d0 then\n'
                f'{pad}  bad := bad + 1\n'
                f'{pad}  IO.println s!"V\\t{{i}}\\t{{{obs}}}"\n')

    if frame is None:
        if given is not None:
            lets += '      let some (given, _) := A2LEval.outcome l | throw (IO.userError "malformed row")\n'
            run = 'some given'
        elif sig.memory:
            run = f'((({call}).run ({namespace}.{sig.start})).run).map (·.map (·.1))'
        else:
            run = f'({call}).run'
        recorded = '' if given is None else f'''
def A2LEval.outcome : List Nat → Option (({result}) × List Nat)
  | 0 :: l => ({sig.ret.decoder(emit)} l).map fun (v, l) => (.ok v, l)
  | k :: l => ({errors}[k - 1]?).map fun e => (.error e, l)
  | [] => none
'''
        body = f'''{lets}      if !({holds(pre)}) then
        skipped := skipped + 1
      else
        checked := checked + 1
        match (({run}) : Option ({result})) with
        | none =>
          none_ := none_ + 1
          IO.println s!"N\\t{{i}}"
        | some r =>
          if {str(print_all).lower()} then IO.println s!"O\\t{{i}}\\t{{A2LEval.obs r}}"
{decide('          ', '', 'A2LEval.obs r')}'''
        head, checks = '', ''
    else:
        # The buffers, then the arguments; the contents of every place before and after the call.
        head = MEMORY + f'\ndef A2LEval.M0 : Zig.Mem := {namespace}.{sig.start}\n\ndef A2LEval.G : Nat := A2LEval.M0.blocks.size\n'
        if frame.nested:
            head += NESTED
            lets += ('      let np :: l := l | throw (IO.userError "malformed row")\n'
                     '      let some (ps, l) := A2LEval.positions np l | throw (IO.userError "malformed row")\n')
        ptrs = ' ps' if frame.nested else ''
        ps_binder = ' (ps : List (Nat × Nat))' if frame.nested else ''
        ps_render = ' ++ ",\\"ptrs\\":[" ++ A2LEval.ptrsStr m n ps ++ "]"' if frame.nested else ''
        arms = ''.join(f'  | {k + 1} :: n :: l => (A2LEval.many {kind.decoder(emit)} n l).map fun (vs, l) => '
                       f'(A2LEval.itemsBuf (α := {kind.lean}) vs.toList, l)\n' for k, kind in enumerate(frame.items))
        loads = [s.load_action(frame, sig.params) for s in frame.slots]
        contents = lambda m: tup([f'A2LEval.peek {m} ({load})' for load in loads])
        before = ''.join(f'let {s.name} := c{k}; ' for k, s in enumerate(frame.slots))
        # The model holds a NaN stored in memory with its bits undefined: the contents are varied like the result.
        after = ''.join(f'let {s.name} := {s.place.vary(emit, f"c{k}")}; ' for k, s in enumerate(frame.slots)) + \
            ''.join(f"let {s.name}' := {s.place.vary(emit, f'f{k}')}; " for k, s in enumerate(frame.slots))
        nans = any(s.place.child.floats() for s in frame.slots)
        if given is not None and frame.nested:
            lets += ('      let some (given, gbufs, gptrs, _) := A2LEval.outcome l | throw (IO.userError "malformed row")\n'
                     '      let some mg := A2LEval.patch (A2LEval.withBufs m0 A2LEval.G gbufs) (ps.zip gptrs)\n'
                     '        | throw (IO.userError "cannot store the native places")\n')
            run = 'some (given.map fun v => (v, mg))'
        elif given is not None:
            lets += '      let some (given, gbufs, _) := A2LEval.outcome l | throw (IO.userError "malformed row")\n'
            run = 'some (given.map fun v => (v, A2LEval.withBufs m0 A2LEval.G gbufs))'
        else:
            run = f'(({call}).run m0).run'
        recorded = f'''
def A2LEval.buf : List Nat → Option (Zig.MemM Unit × List Nat)
  | 0 :: n :: l => some (A2LEval.bytesBuf (l.take n), l.drop n)
{arms}  | _ => none

def A2LEval.bufs : Nat → List Nat → Option (Zig.MemM Unit × List Nat)
  | 0, l => some (pure (), l)
  | k + 1, l => do
    let (a, l) ← A2LEval.buf l
    let (b, l) ← A2LEval.bufs k l
    pure (a *> b, l)

def A2LEval.obsMem (r : {result}) (m : Zig.Mem) (n : Nat){ps_binder} : String :=
  match r with
  | .ok v => "{{\\"ok\\":" ++ {render} v ++ ",\\"bufs\\":[" ++ A2LEval.bufsStr m A2LEval.G n ++ "]"{ps_render} ++ "}}"
  | .error e => "{{\\"fail\\":\\"" ++ reprStr e ++ "\\"}}"
'''
        if given is not None:
            # A recorded native outcome: its value, the bytes of its buffers and (`nested`) where the places stored in
            # them point, `[buffer, offset]` per pointer word.
            ptrs_t, ptrs_dec, ptrs_v, ptrs_e = ((' × List (Nat × Nat)', '    let np :: l := l | none\n    let (ts, l) ← A2LEval.positions np l\n', ', ts', ', []')
                                                if frame.nested else ('', '', '', ''))
            recorded += f'''
def A2LEval.outcome : List Nat → Option (({result}) × List (List Nat){ptrs_t} × List Nat)
  | 0 :: l => do
    let (v, l) ← {sig.ret.decoder(emit)} l
    let nb :: l := l | none
    let (bs, l) ← A2LEval.bufsDec nb l
{ptrs_dec}    pure (.ok v, bs{ptrs_v}, l)
  | k :: l => ({errors}[k - 1]?).map fun e => (.error e, []{ptrs_e}, l)
  | [] => none
'''
        body = f'''      let nb :: l := l | throw (IO.userError "malformed row")
      let some (build, l) := A2LEval.bufs nb l | throw (IO.userError "malformed row")
      let some m0 := A2LEval.exec A2LEval.M0 build | throw (IO.userError "cannot make the input buffers")
{lets}      match {contents('m0')} with
      | {tup([f'some c{k}' for k in range(len(loads))])} =>
        if !(({before}{holds(pre)})) then
          skipped := skipped + 1
        else
          checked := checked + 1
          match (({run}) : Option (Except Zig.Error (({sig.ret.lean}) × Zig.Mem))) with
          | none =>
            none_ := none_ + 1
            IO.println s!"N\\t{{i}}"
          | some o =>
            let r : {result} := o.map (·.1)
            let m1 := match o with | .ok (_, m) => m | .error _ => m0
            if {str(print_all).lower()} then IO.println s!"O\\t{{i}}\\t{{A2LEval.obsMem r m1 nb{ptrs}}}"
            match {contents('m1')} with
            | {tup([f'some f{k}' for k in range(len(loads))])} =>
{decide('              ', after, 'A2LEval.obsMem r m1 nb' + ptrs, nans)}            | _ =>
              unspec := unspec + 1
              IO.println s!"U\\t{{i}}\\tcontents"
      | _ =>
        checked := checked + 1
        unspec := unspec + 1
        IO.println s!"U\\t{{i}}\\tinput"
'''
        # The items are `item_size` bytes apart in the row and in the native buffers: the model's encoding must agree.
        checks = ''.join(f'  if Zig.Enc.size ({kind.lean}) != {size} then throw (IO.userError "Zig.Enc.size ({kind.lean}) is not the ABI size {size}")\n'
                         for kind, size in {s.place.child: s.place.item_size for s in frame.slots}.items())
    return PRELUDE + head + '\n\n'.join(emit.text) + f'''

def A2LEval.obs (r : {result}) : String :=
  match r with
  | .ok v => "{{\\"ok\\":" ++ {render} v ++ "}}"
  | .error e => "{{\\"fail\\":\\"" ++ reprStr e ++ "\\"}}"
{recorded}
def A2LEval.rows : List (List Nat) :=
  ("{data}".splitOn ";").filterMap fun row =>
    if row.isEmpty then none else some (row.splitOn "," |>.map String.toNat!)

open {namespace} in
def A2LEval.main : IO UInt32 := do
{checks}  let mut checked := 0
  let mut skipped := 0
  let mut none_ := 0
  let mut bad := 0
  let mut unspec := 0
  for row in A2LEval.rows do
    match row with
    | i :: l =>
{body}    | [] => throw (IO.userError "malformed row")
    if bad >= {max_violations} then break
  IO.println s!"S\\t{{checked}}\\t{{skipped}}\\t{{none_}}\\t{{bad}}\\t{{unspec}}"
  return 0

def main : IO UInt32 := A2LEval.main
'''


def run(root, gen_path, text, *, timeout, runner=('lake', 'env', 'lean', '--run')):
    """Run Gen.lean + driver. Returns dict(status=ok|timeout|error, lines, detail)."""
    with tempfile.TemporaryDirectory(prefix='air2lean-eval-') as temp:
        path = Path(temp)/'Eval.lean'
        path.write_text(Path(gen_path).read_text() + text)
        # Own session: `lake` forks `lean`, and a timeout must end the whole group, not orphan the evaluator.
        try:
            proc = subprocess.Popen([*runner, str(path)], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                    start_new_session=True)
        except OSError as error:
            return dict(status='error', lines=[], detail=str(error))
        try:
            stdout, stderr = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try: os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError): pass  # gone, or only zombies (macOS EPERM); communicate() reaps
            proc.communicate()
            return dict(status='timeout', lines=[], detail='lean evaluation timed out')
    if proc.returncode != 0:
        return dict(status='error', lines=[], detail=(stdout + stderr)[-2000:])
    return dict(status='ok', lines=[l.split('\t') for l in stdout.splitlines() if l[:2] in ('O\t', 'V\t', 'N\t', 'S\t')], detail='')


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def obs_kind(line):
    """Diff-report Kind of a legacy observation line."""
    d = json.loads(line)
    if 'ok' in d: return 'value'
    if d.get('diverge'): return 'bounded_no_result'
    e = d.get('fail', '').removeprefix('Zig.Error.')
    return e if e in ('illegal', 'unspecified', 'deadlock') else 'model_panic'
