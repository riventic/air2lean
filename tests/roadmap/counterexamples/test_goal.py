#!/usr/bin/env python3
"""P08 Lean goal-failure counterexamples and Zig-free sequential replay.

Unit tests mock the Lean process. The end-to-end class translates a seeded loop (correct and
off-by-one AIR from loopsum.py) with the built `air2lean`, evaluates it with `lake env lean --run`
and needs no Zig; it is skipped when `.lake/build/bin/air2lean` is absent.
"""
import contextlib
import io
import itertools
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
import unittest
import unittest.mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import importlib.util
import loopsum

ROOT = loopsum.ROOT
SPEC = importlib.util.spec_from_file_location('air2lean_counterexample', ROOT/'scripts/counterexample.py')
CX = importlib.util.module_from_spec(SPEC); SPEC.loader.exec_module(CX)
EVAL = CX.EVAL
AIR2LEAN = ROOT/'.lake/build/bin/air2lean'

FAKE_GEN = '''import ZigLean
namespace Fake
def flip (p0 : Bool) : Zig.Result (Bool) := do
  pure (!p0)
end Fake
'''
SPEC_TEXT = 'r = .ok (!p0)'


def fake_runner(*lines, sleep=0, code=0, given=None):
    """A stand-in Lean process. `given`: the lines for a driver that decides the postcondition on a recorded
    (native) outcome instead of calling the function."""
    model, recorded = chr(10).join(lines), chr(10).join(given if given is not None else lines)
    body = (f'import sys,time;time.sleep({sleep});text=open(sys.argv[1]).read() if len(sys.argv) > 1 else "";'
            f'print({recorded!r} if "some given" in text else {model!r});sys.exit({code})')
    return (sys.executable, '-c', body)


# Every value kind, by hand: the generated declarations and the AIR type table they are resolved against.
KINDS_GEN = '''import ZigLean
namespace K
structure P where
  x : BitVec 8
  «at» : Option (BitVec 16)
  deriving Repr, Inhabited, DecidableEq

inductive C where
  | lo
  | hi
  deriving Repr, Inhabited, DecidableEq

def C.toBits : C → BitVec 8
  | .lo => (-(1 : BitVec 8))
  | .hi => (5 : BitVec 8)

def C.ofInt? (v : Int) : Option C :=
  if v = -1 then Option.some .lo else if v = 5 then Option.some .hi else Option.none

structure N where
  bits : BitVec 8
  deriving Repr, Inhabited, DecidableEq

def N.toBits (e : N) : BitVec 8 := e.bits

def N.ofInt? (v : Int) : Option N :=
  if 0 ≤ v ∧ v ≤ 255 then Option.some ⟨BitVec.ofInt 8 v⟩ else Option.none

inductive U where
  | one (v : P)
  | none_
  | undef_one (v : P) (written : List String)
  deriving Repr, Inhabited, DecidableEq

structure Raw where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ []

def f (p0 : P) (p1 : C) (p2 : Array (U)) (p3 : N) : Zig.MemM (Except Zig.ErrName (Option (P))) := do
  pure (.ok none)

def g (p0 : Zig.Slice) : Zig.MemM (Unit) := do
  pure ()

def h (p0 : Raw) : Zig.Result (Zig.F32) := do
  pure default

def c [Zig.Os.HasEnv] (p0 : Bool) : Zig.ConcM Tgt (Unit) := do
  pure ()

def w (p0 : Bool) : Zig.Result (BitVec 64) := do
  pure 0

def s (p0 : Array (BitVec 8)) : Zig.Result (Array (BitVec 8)) := do
  pure p0

structure W where
  buf : Zig.Slice
  n : BitVec 8
  deriving Repr, Inhabited, DecidableEq

def pl (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : W) (p3 : Zig.Ptr) (p4 : BitVec 64) : Zig.MemM (Zig.Vec (Zig.F32) 2) := do
  pure default

def op (p0 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  pure ()

def nq (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Slice) : Zig.MemM (Unit) := do
  pure ()

def ns (p0 : Zig.Slice) : Zig.MemM (Unit) := do
  pure ()

def pr (p0 : Zig.Ptr) : Zig.Result (Unit) := do
  pure ()
end K
'''
KINDS_TYPES = [
    dict(k='int', signed=False, bits=8, abi_size=1, abi_align=1),                           # 0
    dict(k='int', signed=True, bits=16),                                                    # 1
    dict(k='optional', child=1),                                                            # 2
    dict(k='struct', name='k.P', layout='auto', fields=[dict(name='x', ty=0), dict(name='at', ty=2)], abi_size=4, abi_align=2),  # 3
    dict(k='int', signed=True, bits=8),                                                     # 4
    dict(k='enum', name='k.C', tag=4, exhaustive=True, fields=[dict(name='lo', value='-1'), dict(name='hi', value='5')]),  # 5
    dict(k='enum', name='k.N', tag=0, exhaustive=False, fields=[dict(name='zero', value='0')]),           # 6
    dict(k='void'),                                                                         # 7
    dict(k='enum', name='tag', tag=0, exhaustive=True, fields=[dict(name='one', value='0'), dict(name='none_', value='1')]),  # 8
    dict(k='union', name='k.U', layout='auto', tag=8, fields=[dict(name='one', ty=3), dict(name='none_', ty=7)]),  # 9
    dict(k='ptr', size='slice', const=True, child=9, sentinel=False),                       # 10
    dict(k='optional', child=3),                                                            # 11
    dict(k='error_set', errors=['Bad', 'Worse']),                                           # 12
    dict(k='error_union', error=12, payload=11),                                            # 13
    dict(k='ptr', size='slice', const=False, child=0, sentinel=False, abi_size=16, abi_align=8),   # 14
    dict(k='union', name='k.Raw', layout='extern', fields=[dict(name='int', ty=0)]),        # 15
    dict(k='float', bits=32),                                                               # 16
    dict(k='bool'),                                                                         # 17
    dict(k='int', signed=False, bits=64),                                                   # 18
    dict(k='ptr', size='slice', const=True, child=0, sentinel=False),                       # 19
    dict(k='ptr', size='one', const=False, child=3, sentinel=False, abi_size=8, abi_align=8),   # 20
    dict(k='struct', name='k.W', layout='auto', fields=[dict(name='buf', ty=14, offset=0), dict(name='n', ty=0, offset=16)],
         abi_size=24, abi_align=8),                                                         # 21
    dict(k='ptr', size='many', const=False, child=0, sentinel=False),                       # 22
    dict(k='vector', len=2, child=16),                                                      # 23
    dict(k='optional', child=20),                                                           # 24
    dict(k='ptr', size='one', const=True, child=20, sentinel=False, abi_size=8),            # 25 (a pointer to a pointer)
    dict(k='ptr', size='one', const=False, child=21, sentinel=False, abi_size=8),           # 26 (a pointer to a struct holding a slice)
    dict(k='ptr', size='slice', const=False, child=21, sentinel=False, abi_size=16),        # 27 (a slice of them)
]


def kinds_air(params, ret, name=None):
    return dict(params=params, ret=ret, types=KINDS_TYPES, **({'name': name} if name else {}))


PLACES_AIR = kinds_air([20, 14, 21, 22, 18], 23, 'k.pl')


def places(lengths=(('p3', 'p4'),)):
    return EVAL.signature(KINDS_GEN, 'pl', PLACES_AIR, dict(lengths) if lengths is not None else None)


def held():
    """`nq (p0 : *W) (p1 : *const *P) (p2 : []u8)` (W holds a slice) and one input frame of it."""
    sig = EVAL.signature(KINDS_GEN, 'nq', kinds_air([26, 25, 14], 7, 'k.nq'))
    v = sig.parse_args({'bufs': [{'items': [{'buf': {'buf': 1, 'off': 1, 'len': 2}, 'n': 3}]}, {'items': [7, 8, 9]},
                                 {'items': [{'buf': 3, 'off': 0}]}, {'items': [{'x': 1, 'at': None}]}],
                        'args': [{'buf': 0, 'off': 0}, {'buf': 2, 'off': 0}, {'buf': 1, 'off': 0, 'len': 3}]})[0]
    return sig, v


class Kinds(unittest.TestCase):
    """The type model of scripts/lean-eval.py, without Lean: resolution, the value codecs and the diagnostics."""

    def setUp(self):
        self.sig = EVAL.signature(KINDS_GEN, 'f', kinds_air([3, 5, 10, 6], 13))
        self.p, self.c, self.us, self.n = self.sig.types

    def test_one_resolution_for_every_kind_and_nesting(self):
        sig = self.sig
        self.assertEqual([t.lean for t in sig.types], ['K.P', 'K.C', 'Array (K.U)', 'K.N'])
        self.assertEqual(sig.ret.lean, 'Except Zig.ErrName (Option (K.P))')
        self.assertTrue(sig.memory and sig.typed and not sig.wide)
        self.assertEqual(self.p.fields[1][:2], ('at', '«at»'))                      # the Zig name and the Lean name
        self.assertEqual(self.p.fields[1][2], EVAL.Opt(EVAL.Int(16, True)))         # signedness comes from the AIR
        self.assertEqual((self.c.named, self.c.exhaustive, self.n.exhaustive), ((('lo', -1), ('hi', 5)), True, False))
        self.assertEqual(self.us.child.undef, ('undef_one',))
        self.assertTrue(EVAL.signature(KINDS_GEN, 'w', kinds_air([17], 18)).wide)   # a 64-bit result is quoted, as the harness does

    def test_unsupported_types_are_rejected_with_the_reason(self):
        for function, air, reason in [
                ('op', kinds_air([24], 7, 'k.op'), 'inside an optional'),                    # ?*T
                ('pr', kinds_air([20], 7), 'outside a Zig.MemM function'),
                ('ns', kinds_air([27], 7, 'k.ns'), 'a slice or [*]T of items holding places'),   # []W, W holding a slice
                ('g', kinds_air([22], 7), 'a many pointer is not covered'),                 # the Lean and the AIR form differ
                ('pl', kinds_air([20, 14, 21, 22, 18], 23), 'translation prefix is unknown'),   # a named item type needs it
                ('h', kinds_air([15], 16), 'does not line up with the AIR union'),
                ('c', kinds_air([17], 7), 'environment or instance argument'),
                ('s', kinds_air([19], 19), 'a slice result is a place in memory'),
                ('f', None, 'no AIR type'),                                          # a named type is never guessed
                ('f', kinds_air([3, 5, 10], 13), 'parameters do not line up'),
                ('f', kinds_air([3, 6, 10, 6], 13), 'does not line up with the AIR enum'),   # exhaustive form, non-exhaustive AIR
                ('f', kinds_air([3, 5, 14, 6], 13), 'not a read-only slice'),
                ('f', kinds_air([0, 5, 10, 6], 13), 'does not line up with the AIR int'),
                ('missing', None, 'not a generated function')]:
            with self.subTest(function=function, reason=reason):
                with self.assertRaises(EVAL.Unsupported) as caught: EVAL.signature(KINDS_GEN, function, air)
                self.assertIn(reason, str(caught.exception))
        twice = [dict(k='optional', child=2), *KINDS_TYPES[1:]]                      # ??i16: `null` is ambiguous
        gen = KINDS_GEN.replace('def w (p0 : Bool)', 'def w (p0 : Option (Option (BitVec 16)))')
        with self.assertRaises(EVAL.Unsupported) as caught: EVAL.signature(gen, 'w', dict(params=[0], ret=18, types=twice))
        self.assertIn('ambiguous', str(caught.exception))
        # A type that contains itself through a slice is rejected with the reason (never a RecursionError).
        tree = ('import ZigLean\nnamespace T\nstructure Node where\n  v : BitVec 8\n  kids : Array (Node)\n\n'
                'def depth (p0 : Node) : Zig.Result (BitVec 8) := do\n  pure 0\nend T\n')
        node = [dict(k='int', signed=False, bits=8), dict(k='ptr', size='slice', const=True, child=2, sentinel=False),
                dict(k='struct', name='t.Node', layout='auto', fields=[dict(name='v', ty=0), dict(name='kids', ty=1)])]
        with self.assertRaises(EVAL.Unsupported) as caught: EVAL.signature(tree, 'depth', dict(params=[2], ret=0, types=node))
        self.assertIn('recursive type', str(caught.exception))
        # Without an AIR type table only the scalar kinds resolve, integers as unsigned.
        legacy = EVAL.signature(FAKE_GEN.replace('Bool', 'BitVec 8'), 'flip')
        self.assertEqual((legacy.types, legacy.ret, legacy.typed), ([EVAL.Int(8, False)], EVAL.Int(8, False), False))

    def test_values_rows_literals_and_native_results_follow_the_kind(self):
        point = {'x': 7, 'at': -2}
        args = self.sig.parse_args([point, 5, [{'one': {'x': 1, 'at': None}}, {'none_': None}], 9])
        self.assertEqual(args[0], point)
        self.assertEqual([t.flat(v) for t, v in zip(self.sig.types, args)],
                         [[7, 1, 65534], [5], [2, 0, 1, 0, 1], [9]])                 # struct fields, tag, length + items, tag bits
        self.assertEqual(self.c.flat(-1), [255])
        self.assertEqual([t.zig(v) for t, v in zip(self.sig.types, args)],
                         ['.{ .@"x" = 7, .@"at" = -2 }', '.@"hi"',
                          '&.{ .{ .@"one" = .{ .@"x" = 1, .@"at" = null } }, .{ .@"none_" = {} } }', '@enumFromInt(9)'])
        ret = self.sig.ret
        self.assertEqual([ret.flat(ret.parse(j)) for j in ({'err': 'Worse'}, None, point)], [[2], [0, 0], [0, 1, 7, 1, 65534]])
        self.assertEqual(ret.zig({'err': 'Bad'}), 'error.@"Bad"')
        for kind, bad in [(self.p, {'x': 7}), (self.p, {'at': 1, 'x': 7}), (self.p, {'x': 256, 'at': None}), (self.c, 0), (self.c, '5'),
                          (self.us, {'one': None}), (self.us, [{'two': None}]), (ret, {'err': 'Other'}), (self.n, 256), (EVAL.Bool(), 2)]:
            with self.subTest(bad=bad):
                with self.assertRaises(EVAL.Mismatch): kind.parse(bad)
        with self.assertRaises(EVAL.Mismatch): self.sig.parse_args([point])           # one value per parameter
        self.assertEqual(EVAL.Int(64, False).parse('18446744073709551615', wide=True), 2 ** 64 - 1)
        # A signed integer is read in its own range only: 200 is no i8 (it is not silently the i8 -56).
        i8 = EVAL.Int(8, True)
        self.assertEqual([i8.parse(v) for v in (-128, -1, 127)], [-128, -1, 127])
        for bad in (128, 200, 255, -129):
            with self.subTest(i8=bad):
                with self.assertRaises(EVAL.Mismatch): i8.parse(bad)
        with self.assertRaises(EVAL.Mismatch): self.sig.parse_args([{'x': 7, 'at': 40000}, 5, [], 9])   # the i16 field `at`
        with self.assertRaises(EVAL.Unsupported): self.p.extern()                      # no C-ABI spelling: `pub fn` only
        self.assertEqual((EVAL.Int(8, True).extern(), EVAL.Bool().extern()), ('i8', 'bool'))

    def test_domains_are_exhaustive_only_when_finite(self):
        self.assertEqual((self.c.size(), list(self.c.values())), (2, [-1, 5]))
        self.assertEqual(self.n.size(), 256)
        self.assertEqual((self.p.size(), self.us.size(), self.sig.ret.size()), (256 * 65537, None, 2 + 1 + 256 * 65537))
        rows, exhaustive = EVAL.inputs([self.c, EVAL.Opt(EVAL.Bool())], 100, 0)
        self.assertTrue(exhaustive); self.assertEqual(len(rows), 6); self.assertEqual(rows[0], (-1, None))
        rows, exhaustive = EVAL.inputs(self.sig.types, 200, 3)
        self.assertFalse(exhaustive); self.assertLessEqual(len(rows), 200)
        self.assertEqual(EVAL.inputs(self.sig.types, 200, 3), (rows, False))           # seeded, deterministic
        self.assertEqual(rows, sorted(rows, key=lambda row: EVAL.row_key(self.sig.types, row)))   # smallest first
        self.assertIn([], [row[2] for row in rows])                                    # the empty slice is a boundary value
        for row in rows: self.sig.parse_args(list(row))                                # every candidate is a value of its kind
        # A type without values (`enum {}`) under a sampled domain: no IndexError, and no value of it is invented.
        never = EVAL.Enum('K.Never', u8 := EVAL.Int(8, False), (), True)
        maybe, items = EVAL.Opt(never), EVAL.Slice(u8)
        either = EVAL.Union('K.E', (('no', never), ('yes', u8)), ('no', 'yes'), ())
        rows, exhaustive = EVAL.inputs([maybe, either, EVAL.ErrUnion(('Bad',), never), items], 64, 1)
        self.assertFalse(exhaustive); self.assertTrue(rows)
        self.assertEqual({(row[0], next(iter(row[1])), json.dumps(row[2])) for row in rows}, {(None, 'yes', '{"err": "Bad"}')})
        self.assertEqual(EVAL.inputs([never, items], 64, 1), ([], True))               # no input at all: nothing left to try
        # A struct of many fields: the boundary values of every field are candidates, also those of the last one.
        six = EVAL.Struct('K.Six', tuple((f'f{k}', f'f{k}', u8) for k in range(6)))
        candidates = six.boundary(random.Random(0))
        for name, _, t in six.fields:
            self.assertLessEqual(set(t.boundary(None)), {v[name] for v in candidates}, name)

    def test_the_driver_has_one_decoder_and_renderer_per_kind(self):
        rows = [tuple(self.sig.parse_args([{'x': 7, 'at': -2}, 5, [{'none_': None}], 9]))]
        text = EVAL.driver('K', self.sig, rows, spec='r = r', given=[('ok', {'err': 'Bad'})])
        self.assertIn('"0,7,1,65534,5,1,1,9,0,1"', text)                              # index, the arguments, then the given outcome
        self.assertEqual(text.count('Option ((K.P) × List Nat)'), 1)                   # P is a parameter, a union payload and the result
        self.assertIn('K.C.ofInt? (Zig.val true (BitVec.ofNat 8 a))', text)
        emit = EVAL.Emit(); self.us.child.renderer(emit, False)
        self.assertIn('| K.U.undef_one .. => "{\\"undefined_payload\\":null}"', emit.text[-1])   # no Zig value: never equals a native result
        self.assertIn('some given', text); self.assertNotIn('K.f p0', text)            # the function is not called
        called = EVAL.driver('K', self.sig, rows)
        self.assertIn('(((K.f p0 p1 p2 p3).run (K.mem0 .fresh)).run).map (·.map (·.1))', called)
        # A program that reads the oracle of arbitrary words takes them in `mem0`.
        gen = KINDS_GEN.replace('(σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ []',
                                '(σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ [] with arbitrary }')
        words = EVAL.signature(gen, 'f', kinds_air([3, 5, 10, 6], 13))
        self.assertIn('.run (K.mem0 .fresh (Array.ofFn fun k', EVAL.driver('K', words, rows))

    def test_shrinking_reaches_a_locally_minimal_violation(self):
        def search(types, row, violates, **kw):
            def evaluate(candidates):
                hit = next((k for k, c in enumerate(candidates) if violates(*c)), None)
                return dict(status='ok', lines=[] if hit is None else [['V', str(hit), f'line {candidates[hit]}']])
            return CX.minimize(kw.get('evaluate', evaluate), types, row, 'first')
        u8, i8 = EVAL.Int(8, False), EVAL.Int(8, True)
        row, line, info = search([u8], (255,), lambda x: x >= 100)
        self.assertEqual((row, line, info['status']), ((100,), 'line (100,)', 'locally_minimal'))
        self.assertLess(info['rounds'], 16)                                            # powers of two, not one step per round
        self.assertEqual(search([i8], (-77,), lambda x: x <= -3)[0], (-3,))            # toward zero from either side
        self.assertEqual(search([self.p], ({'x': 90, 'at': 300},), lambda p: p['at'] is not None)[0], ({'x': 0, 'at': 0},))
        self.assertEqual(search([self.us, u8], ([{'none_': None}, {'one': {'x': 9, 'at': None}}, {'none_': None}], 4),
                                lambda us, n: any('one' in u and u['one']['x'] >= 3 for u in us))[0], ([{'one': {'x': 3, 'at': None}}], 0))
        self.assertEqual(search([self.sig.ret], ({'x': 5, 'at': 1},), lambda r: r is not None)[0], ({'x': 0, 'at': None},))
        row, line, info = search([u8], (255,), lambda x: True)
        self.assertEqual((row, info['status'], info['rounds']), ((0,), 'locally_minimal', 1))
        # An evaluation that fails stops the shrinking: the violation reached so far stands.
        row, line, info = search([u8], (255,), None, evaluate=lambda candidates: dict(status='timeout', lines=[]))
        self.assertEqual((row, line, info['status'], info['rounds_with_progress']), ((255,), 'first', 'stopped_timeout', 0))
        row, line, info = search([u8], (255,), None, evaluate=lambda candidates: dict(status='ok', lines=[['V', '99', 'x']]))
        self.assertEqual((row, info['status']), ((255,), 'stopped_error'))

    def test_floats_are_their_bits_in_every_width(self):
        ones = {16: '0x3c00', 32: '0x3f800000', 64: '0x3ff0000000000000', 80: '0x3fff8000000000000000',
                128: '0x3fff0000000000000000000000000000'}
        nans = {16: '0x7e00', 32: '0x7fc00000', 64: '0x7ff8000000000000', 80: '0x7fffc000000000000000',
                128: '0x7fff8000000000000000000000000000'}
        for bits, one in ones.items():
            with self.subTest(bits=bits):
                f = EVAL.Float(bits)
                edge = f.boundary(None)
                self.assertIn(one, edge); self.assertIn('0x' + '8' + '0' * (bits // 4 - 1), edge)     # 1 and -0
                self.assertEqual(f.hex(f.nan()), nans[bits])
                self.assertEqual((f.flat(f.parse('nan')), f.flat(f.parse(one))), ([f.nan()], [int(one, 16)]))
                self.assertEqual(f.zig(one), f'@bitCast(@as(u{bits}, {hex(int(one, 16))}))')
                self.assertEqual((f.lean, f.extern()), (f'Zig.F{bits}', f'f{bits}'))
                for bad in (1.0, '0x1', one.upper(), None):
                    with self.assertRaises(EVAL.Mismatch): f.parse(bad)
                # Toward +0: the sign goes first, and nothing shrinks below +0.
                self.assertEqual(f.shrinks(f.hex(0)), [])
                self.assertEqual(f.shrinks(edge[1])[0], f.hex(0))
                self.assertTrue(all(f.weight(s) < f.weight(one) for s in f.shrinks(one)))
        # A signature with floats and a vector of them, resolved against the AIR.
        sig = EVAL.signature(KINDS_GEN, 'pl', PLACES_AIR, {'p3': 'p4'})
        self.assertEqual(sig.ret, EVAL.Vec(EVAL.Float(32), 2))
        self.assertTrue(sig.ret.floats())

    def test_vectors_are_their_lanes(self):
        v = EVAL.Vec(EVAL.Int(8, True), 3)
        self.assertEqual((v.lean, v.size(), v.parse([-1, 0, 127]), v.flat([-1, 0, 127])), ('Zig.Vec (BitVec 8) 3', 2 ** 24, [-1, 0, 127], [255, 0, 127]))
        self.assertEqual(v.zig([-1, 0, 1]), '.{ -1, 0, 1 }')
        for bad in ([1, 2], [1, 2, 3, 4], 5, [1, 2, 128]):
            with self.assertRaises(EVAL.Mismatch): v.parse(bad)
        self.assertIn([0, 0, 0], v.boundary(random.Random(0)))
        self.assertIn([0, 0, 0], v.shrinks([0, 0, 1]))
        emit = EVAL.Emit()
        self.assertIn('if h : vs.size = 3 then pure (⟨⟨vs, h⟩⟩, l) else none', emit.text[-1] if v.decoder(emit) else '')
        lanes = EVAL.Vec(EVAL.Float(16), 2)
        self.assertEqual(lanes.renan(emit), 'A2LEval.nan' + str(len(emit.names) - 1))
        self.assertIsNone(v.renan(emit))                                              # no float: nothing to vary

    def test_places_resolve_into_one_frame(self):
        sig = places()
        frame = sig.frame
        self.assertEqual(sig.types, [frame])
        self.assertEqual([(s.name, s.lean, s.place.form, s.length) for s in frame.slots],
                         [('p0', 'p0', 'one', None), ('p1', 'p1', 'slice', None), ('p2_buf', 'p2.buf', 'slice', None), ('p3', 'p3', 'many', 4)])
        self.assertEqual(frame.items, (self.p, EVAL.Int(8, False)))                   # the item type P, then u8
        self.assertEqual((frame.slots[0].place.item_size, frame.slots[1].place.item_size), (4, 1))
        self.assertEqual(frame.slots[2].zig_type(frame), 'std.meta.Child(common.FieldType(common.FieldType(Args, 2), 0))')
        for lengths, reason in [(None, 'needs its item count'), ({'p3': 'p9'}, 'needs its item count'), ({'p3': 'p0'}, 'is not an integer'),
                                ({'p3': 'p4', 'p1': 'p4'}, 'names no [*]T parameter')]:
            with self.subTest(lengths=lengths):
                with self.assertRaises(EVAL.Unsupported) as caught: places(lengths)
                self.assertIn(reason, str(caught.exception))
        # An item type with a storage encoding of its own is not read with the plain instance.
        dialect = KINDS_GEN + 'def x := (letI : Zig.Enc (BitVec 8) := Zig.intEncExt .little false 8; 0)\n'
        with self.assertRaises(EVAL.Unsupported) as caught: EVAL.signature(dialect, 'pl', PLACES_AIR, {'p3': 'p4'})
        self.assertIn('storage encoding of their own', str(caught.exception))

    def row(self):
        """p0 alone in buffer 0; p1, p2.buf and p3 overlap in buffer 1."""
        return {'bufs': [{'items': [{'x': 1, 'at': None}]}, {'items': [1, 2, 3]}],
                'args': [{'buf': 0, 'off': 0}, {'buf': 1, 'off': 0, 'len': 2}, {'buf': {'buf': 1, 'off': 1, 'len': 2}, 'n': 5},
                         {'buf': 1, 'off': 2}, 1]}

    def test_a_frame_is_a_memory_row(self):
        sig, raw = places(), self.row()
        (value,) = sig.parse_args(raw)
        self.assertEqual(sig.parse_args([raw]), [value])
        self.assertEqual(sig.raw((value,)), value)
        # Buffers (tag: 1 + item type, items), then the arguments (a place: buffer, byte offset, items of a slice).
        self.assertEqual(sig.frame.flat(value), [2, 1, 1, 1, 0, 2, 3, 1, 2, 3, 0, 0, 1, 0, 2, 1, 1, 2, 5, 1, 2, 1])
        self.assertEqual(sig.frame.region_bytes(value), [4, 3])
        self.assertEqual(sig.frame.window(value, sig.frame.slots[3]), (1, 2, 1))       # a [*]T: its count is p4
        # The differential test's rows: buffers of bytes, places at any offset.
        rowed = sig.parse_args({'bufs': [[1, 2, 3, 4], [9]], 'args': [{'buf': 0, 'off': 0}, {'buf': 1, 'off': 0, 'len': 1},
                                                                       {'buf': {'buf': 1, 'off': 0, 'len': 0}, 'n': 0}, {'buf': 0, 'off': 3}, 1]})[0]
        self.assertEqual(sig.frame.flat(rowed)[:9], [2, 0, 4, 1, 2, 3, 4, 0, 1])
        for bad in [dict(raw, bufs=raw['bufs'][:1]),                                    # a place into no buffer
                    dict(raw, args=raw['args'][:1] + [{'buf': 0, 'off': 0, 'len': 1}] + raw['args'][2:]),   # two item types in buffer 0
                    dict(raw, args=raw['args'][:1] + [{'buf': 1, 'off': 0, 'len': 4}] + raw['args'][2:]),   # past the end
                    dict(raw, args=[{'buf': 0, 'off': 2}] + raw['args'][1:]),           # not at an item
                    dict(raw, bufs=raw['bufs'] + [{'items': []}]),                      # a typed buffer no place points into
                    dict(raw, bufs=[[256]] + raw['bufs'][1:]), {'args': raw['args']}, [raw, raw],
                    dict(raw, bufs=[[1, 2, 3, 4], [9, 9, 9]], args=[{'buf': 0, 'off': 1}] + raw['args'][1:]),   # bytes: misaligned P
                    dict(raw, bufs=[[1, 2, 3, 4], [9, 9, 9]], args=[{'buf': 0, 'off': 2}] + raw['args'][1:])]:   # bytes: P past the end
            with self.subTest(bad=bad):
                with self.assertRaises(EVAL.Mismatch): sig.parse_args(bad)

    def test_frame_candidates_alias_and_stay_valid(self):
        sig = places()
        rows, exhaustive = EVAL.inputs(sig.types, 400, 2)
        self.assertFalse(exhaustive); self.assertGreater(len(rows), 100)
        self.assertEqual(EVAL.inputs(sig.types, 400, 2), (rows, False))                 # seeded, deterministic
        frame, shared = sig.frame, set()
        for (v,) in rows:
            self.assertEqual(sig.parse_args(json.loads(json.dumps(v))), [v])           # every candidate is a memory row of the function
            u8 = [frame.window(v, s) for s in frame.slots[1:]]
            shared |= {(a[1] == b[1] and a[2] == b[2], a[1] < b[1] + b[2] and b[1] < a[1] + a[2])
                       for a, b in itertools.combinations(u8, 2) if a[0] == b[0] and a[2] and b[2]}
            self.assertNotEqual(frame.window(v, frame.slots[0])[0], u8[0][0])         # P and u8 items never share a buffer
        self.assertEqual(shared, {(True, True), (False, True), (False, False)})       # equal, overlapping and adjacent windows
        # Shrinking: an item, a slice, a [*]T count (with its parameter) or an uncovered last item; each a valid row.
        v = sig.parse_args(self.row())[0]
        below = frame.shrinks(v)
        self.assertTrue(below)
        for s in below: sig.parse_args(json.loads(json.dumps(s)))
        self.assertIn(dict(v, args=v['args'][:4] + [0]), below)                       # p3 one item shorter: p4 follows
        longer = dict(v, bufs=[v['bufs'][0], {'items': [1, 2, 3, 4]}])
        self.assertIn(v, frame.shrinks(longer))                                       # the item after every place goes

    def test_places_held_in_memory(self):
        """A `*T` whose item holds places (a struct holding a slice, a `*const *P`): the places its item holds are
        slots of the frame, chosen with their own item type, read through the item, and relocated on the native side."""
        sig, v = held()
        frame = sig.frame
        self.assertTrue(frame.nested)
        self.assertEqual([(s.name, s.lean, s.parent, s.place.form) for s in frame.slots],
                         [('p0', 'p0', None, 'one'), ('p0_buf', '.buf', 0, 'slice'), ('p1', 'p1', None, 'one'),
                          ('p1_at', '', 2, 'one'), ('p2', 'p2', None, 'slice')])
        self.assertEqual(EVAL.depth(frame.slots[0].place.child), 1)
        self.assertEqual(EVAL.pointer_offsets(frame.slots[0].place.child), [0])        # W: its slice's pointer word
        # A holder whose stored places cannot be relocated (no field offsets, a 32-bit pointer) is rejected at once.
        for t21 in [dict(KINDS_TYPES[21], fields=[dict(name='buf', ty=14), dict(name='n', ty=0)]), None]:
            types = list(KINDS_TYPES)
            if t21: types[21] = t21
            else: types[14] = dict(KINDS_TYPES[14], abi_size=8)
            with self.subTest(types=t21):
                with self.assertRaises(EVAL.Unsupported):
                    EVAL.signature(KINDS_GEN, 'nq', dict(params=[26, 25, 14], ret=7, types=types, name='k.nq'))
        rows, _ = EVAL.inputs(sig.types, 300, 5)
        shared = set()
        for (row,) in rows:
            self.assertEqual(sig.parse_args(json.loads(json.dumps(row))), [row])       # every candidate is a memory row
            w, buf, p2 = (frame.window(row, frame.slots[k]) for k in (0, 1, 4))
            self.assertEqual(len(row['bufs'][w[0]]['items']), 1)                       # an item holding places: alone in its buffer
            shared.add(buf[0] == p2[0])
            self.assertEqual([r for r, _ in frame.pointers(row)], [w[0], frame.window(row, frame.slots[2])[0]])
        self.assertEqual(shared, {True, False})                                       # p0.buf and p2 (both u8) may share a buffer
        self.assertEqual(frame.window(v, frame.slots[1]), (1, 1, 2))
        self.assertEqual(frame.pointers(v), [(0, 0), (2, 0)])
        self.assertEqual(frame.flat(v)[-5:], [2, 0, 0, 2, 0])                         # the stored places, after the arguments
        self.assertIn(dict(v, bufs=[{'items': [{'buf': {'buf': 1, 'off': 1, 'len': 1}, 'n': 3}]}] + v['bufs'][1:]), frame.shrinks(v))
        for bad in [{'bufs': [[0] * 24, [7]], 'args': [{'buf': 0, 'off': 0}, {'buf': 0, 'off': 0}, {'buf': 1, 'off': 0, 'len': 1}]},  # bytes
                    {'bufs': [{'items': [{'buf': {'buf': 5, 'off': 0, 'len': 0}, 'n': 0}]}, {'items': [{'buf': 2, 'off': 0}]},
                              {'items': [{'x': 1, 'at': None}]}], 'args': [{'buf': 0, 'off': 0}, {'buf': 1, 'off': 0}, {'buf': 0, 'off': 0, 'len': 0}]}]:
            with self.subTest(bad=bad):
                with self.assertRaises(EVAL.Mismatch): sig.parse_args(bad)
        # The harness makes a buffer after those its items point into, and reports where each buffer is.
        temp = tempfile.TemporaryDirectory(); self.addCleanup(temp.cleanup)
        pub = Path(temp.name)/'pub.zig'; pub.write_text('pub fn nq() void {}\n')
        text = CX.harness_text(CX.native_request(pub.parent, pub, 'nq'), sig, [v])
        self.assertLess(text.index('var reg1:'), text.index('var reg0:'))
        self.assertLess(text.index('var reg3:'), text.index('var reg2:'))
        self.assertIn('.{ .{ .@"buf" = @ptrCast(@alignCast(r1[1..3])), .@"n" = 3 } }', text)
        self.assertIn('std.debug.print("A2LBUF 3 {d}\\n", .{@intFromPtr(r3.ptr)});', text)
        self.assertIn('std.meta.Child(common.FieldType(std.meta.Child(common.FieldType(Args, 0)), 0))', text)   # p0.buf's item type
        # The driver reads a held place through its holder's item, before and after the call.
        driver = EVAL.driver('K', sig, [(v,)], spec="p0_buf' = p0_buf")
        for part in ['(Zig.load (K.W) 1 p0 >>= fun h1 => List.toArray <$> A2LEval.items (α := BitVec 8) h1.buf.ptr h1.buf.len.toNat)',
                     '(Zig.load (Zig.Ptr) 1 p1 >>= fun h3 => Zig.load (K.P) 1 h3)', 'A2LEval.positions np l',
                     'A2LEval.obsMem r m1 nb ps', 'A2LEval.ptrsStr m n ps']:
            self.assertIn(part, driver)
        given = EVAL.driver('K', sig, [(v,)], spec='True', given=[('ok', None, [[0] * 24, [7, 8, 9], [0] * 8, [1, 0, 0, 0]], [[1, 1], [3, 0]])])
        self.assertIn('A2LEval.patch (A2LEval.withBufs m0 A2LEval.G gbufs) (ps.zip gptrs)', given)
        self.assertIn(',2,1,1,3,0"', given)

    def test_native_places_are_relocated(self):
        sig, v = held()
        bases = [0x1000, 0x2000, 0x3000, 0x4000]
        word = lambda a: list(a.to_bytes(8, 'little'))
        raw = [word(0x2001) + [2] + [0] * 7 + [3] + [0] * 7, [7, 8, 9], word(0x4000), [1, 0, 0, 0]]
        self.assertEqual(CX.relocate(sig.frame, v, raw, bases), [[1, 1], [3, 0]])
        self.assertEqual(CX.relocate(sig.frame, v, [word(0x2003)] + raw[1:2] + [word(0x9000)] + raw[3:], bases), [[1, 3], None])  # one past the end; outside
        native = json.dumps({'ok': None, 'bufs': [bytes(b).hex() for b in raw]})
        pp = 'pp' * 8
        model = {'ok': None, 'bufs': [pp + '02' + '00' * 7 + '03' + '00' * 7, '070809', pp, '01000000'], 'ptrs': [[1, 1], [3, 0]]}
        self.assertTrue(CX.nested_matches(sig.frame, v, native, json.dumps(model), bases))
        for other in [dict(model, ptrs=[[1, 2], [3, 0]]),                              # the model's place points elsewhere
                      dict(model, bufs=model['bufs'][:1] + ['070909'] + model['bufs'][2:]),   # a byte differs
                      dict(model, ptrs=[[1, 1]])]:                                    # one stored place fewer
            with self.subTest(model=other):
                self.assertFalse(CX.nested_matches(sig.frame, v, native, json.dumps(other), bases))
        # A word outside the buffers on both sides is compared as bytes: a model pointer never equals the native bytes.
        outside = json.dumps({'ok': None, 'bufs': [bytes(b).hex() for b in raw[:2] + [word(0x9000)] + raw[3:]]})
        self.assertFalse(CX.nested_matches(sig.frame, v, outside, json.dumps(dict(model, ptrs=[[1, 1], None])), bases))

    def test_many_pointers_with_one_count_share_it(self):
        u8 = EVAL.Int(8, False)
        many = EVAL.Place(u8, 'many', False, 1, 1)
        params = (('a', many), ('b', many), ('n', EVAL.Int(64, False)))
        frame = EVAL.Frame(params, (EVAL.Slot(0, (), 'a', 'a', many, 2), EVAL.Slot(1, (), 'b', 'b', many, 2)))
        rows, _ = EVAL.inputs([frame], 300, 3)
        for (v,) in rows:
            self.assertEqual(frame.parse(json.loads(json.dumps(v))), v)               # both windows fit their buffers

    def test_nan_contents_of_a_place_are_varied(self):
        f32 = EVAL.Place(EVAL.Float(32), 'slice', False, 4, 4)
        frame = EVAL.Frame((('p0', f32),), (EVAL.Slot(0, (), 'p0', 'p0', f32),))
        sig = EVAL.Signature('g', (('p0', f32),), EVAL.Unit(), True, True, frame)
        v = frame.parse({'bufs': [{'items': ['nan']}], 'args': [{'buf': 0, 'off': 0, 'len': 1}]})
        text = EVAL.driver('K', sig, [(v,)], spec="p0' = p0")
        self.assertRegex(text, r"let p0 := \(A2LEval\.nan\d+ j c0\); let p0' := \(A2LEval\.nan\d+ j f0\);")
        self.assertIn("(List.range' 1 4).all", text)

    def test_harness_makes_the_buffers_and_the_driver_reads_the_contents(self):
        sig = places()
        (v,) = sig.parse_args(self.row())
        temp = tempfile.TemporaryDirectory(); self.addCleanup(temp.cleanup)
        pub = Path(temp.name)/'pub.zig'; pub.write_text('pub fn pl() void {}\n')
        text = CX.harness_text(CX.native_request(pub.parent, pub, 'pl'), sig, [v])
        self.assertIn('var reg0: [1]std.meta.Child(common.FieldType(Args, 0)) align(@max(16, @alignOf(std.meta.Child(common.FieldType(Args, 0))))) '
                      '= .{ .{ .@"x" = 1, .@"at" = null } };', text)
        self.assertIn('const r1: common.Buf = std.mem.asBytes(&reg1);', text)
        self.assertIn('const args: Args = .{ @ptrCast(@alignCast(&r0[0])), @ptrCast(@alignCast(r1[0..2])), '
                      '.{ .@"buf" = @ptrCast(@alignCast(r1[1..3])), .@"n" = 5 }, @ptrCast(@alignCast(r1[2..].ptr)), 1 };', text)
        self.assertIn('common.forkCallBufs(Args, args, target.pl, false, &.{ r0, r1 })', text)
        rowed = sig.parse_args({'bufs': [[1, 2, 3, 4]], 'args': [{'buf': 0, 'off': 0}, {'buf': 0, 'off': 0, 'len': 0},
                                                                 {'buf': {'buf': 0, 'off': 0, 'len': 0}, 'n': 0}, {'buf': 0, 'off': 0}, 0]})
        self.assertIn('var reg0 align(16) = [_]u8{ 1, 2, 3, 4 };', CX.harness_text(CX.native_request(pub.parent, pub, 'pl'), sig, rowed))
        text = EVAL.driver('K', sig, [(v,)], spec="p0' = p0 ∧ p1'.size = p2_buf.size", pre='p3.size = 1')
        for part in ['def A2LEval.M0 : Zig.Mem := K.mem0 .fresh', 'def A2LEval.G : Nat := A2LEval.M0.blocks.size', 'if Zig.Enc.size (K.P) != 4 then throw',
                     'A2LEval.peek m0 (Zig.load (K.P) 1 p0)', 'A2LEval.peek m1 (List.toArray <$> A2LEval.items (α := BitVec 8) p2.buf.ptr p2.buf.len.toNat)',
                     'A2LEval.items (α := BitVec 8) p3 p4.toNat', "let p2_buf := c2; let p3 := c3; let p0' := f0;",
                     '(let p0 := c0; let p1 := c1; let p2_buf := c2; let p3 := c3; decide (p3.size = 1))',
                     'r.map (A2LEval.nan', "(List.range' 1 4).all", 'IO.println s!"U\\t{i}\\tcontents"']:
            self.assertIn(part, text)
        given = EVAL.driver('K', sig, [(v,)], spec='True', given=[('ok', ['0x00000000', 'nan'], [[0, 0, 0, 0], [7, 7, 7]])])
        self.assertIn('A2LEval.withBufs m0 A2LEval.G gbufs', given); self.assertNotIn('K.pl p0', given)
        self.assertIn(',0,0,' + str(EVAL.Float(32).nan()) + ',2,4,0,0,0,0,3,7,7,7"', given)

    def test_renderings_are_those_of_the_differential_test(self):
        """The driver's float, byte and hex renderings are tests/diff/Diff.lean's, so its lines are the rows' lines."""
        diff = (ROOT/'tests/diff/Diff.lean').read_text()
        def body(text, name):
            m = re.search(rf'^def {re.escape(name)}\b.*?(?=\n\n|\n/--|\n--|\n#)', text, re.M | re.S)
            self.assertIsNotNone(m, name)
            return re.sub(r'A2LEval\.', '', m.group(0))
        for name in ('hexDigitChar', 'natToHex', 'softF80Host', 'renderedNaN', 'floatStr', 'byteStr'):
            with self.subTest(name=name):
                self.assertEqual(body(EVAL.PRELUDE, 'A2LEval.' + name), body(diff, name))


class Mocked(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(); self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.gen = self.root/'Gen.lean'; self.gen.write_text(FAKE_GEN)

    def goal(self, runner, **kw):
        return CX.goal_bundle(self.root, 'fake', 'flip', SPEC_TEXT, gen=self.gen, runner=runner, replay=False, **kw)

    def test_signature_and_unsupported_shapes(self):
        sig = EVAL.signature(FAKE_GEN, 'flip')
        self.assertEqual((sig.params, sig.ret, sig.memory), ((('p0', EVAL.Bool()),), EVAL.Bool(), False))
        with self.assertRaises(EVAL.Unsupported):
            EVAL.signature('namespace G\ndef mem0 (σ : Zig.Placement) : Zig.Mem := m\ndef g (p0 : Zig.Ptr) : Zig.MemM (Unit) := do\n', 'g')
        data = CX.goal_bundle(self.root, 'fake', 'missing', SPEC_TEXT, gen=self.gen, replay=False)
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'unsupported'))
        self.assertIn('not a generated function', data['source']['detail'])            # the reason is reported, never a guess
        kinds = self.root/'Kinds.lean'; kinds.write_text(KINDS_GEN)
        data = CX.goal_bundle(self.root, 'k', 'g', 'True', gen=kinds, replay=False)
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'unsupported'))
        self.assertIn('Zig.Slice', data['source']['detail'])

    def test_exhausted_complete_domain_is_clean_and_bounded_search_is_unsolved(self):
        data = self.goal(fake_runner('S\t2\t0\t0\t0\t0'))
        self.assertEqual((data['classification'], data['reason']), ('no_failure', 'exhaustive_domain_no_violation'))
        self.assertTrue(data['source']['exhaustive_domain'])
        big = self.root/'Big.lean'
        big.write_text(FAKE_GEN.replace('Bool', 'BitVec 32').replace('!p0', 'p0'))
        data = CX.goal_bundle(self.root, 'fake', 'flip', 'r = .ok p0', gen=big, runner=fake_runner('S\t4096\t0\t0\t0\t0'), replay=False)
        self.assertEqual((data['classification'], data['reason'], data['is_program_bug_evidence']), ('unsolved', 'search_exhausted', False))

    def test_limits_are_unsolved_never_program_bugs(self):
        for runner, kw, expected in [(fake_runner(sleep=30), dict(timeout=1), ('unsolved', 'timeout')),
                                     (fake_runner('N\t0', 'S\t1\t0\t1\t0\t0'), {}, ('unsolved', 'bounded_no_result')),
                                     (fake_runner('S\t0\t2\t0\t0\t0'), {}, ('unsolved', 'no_input_satisfies_precondition')),
                                     (fake_runner('boom', code=1), {}, ('setup_failure', 'lean_error'))]:
            with self.subTest(expected=expected):
                data = self.goal(runner, **kw)
                self.assertEqual((data['classification'], data['reason']), expected)
                self.assertFalse(data['is_program_bug_evidence'])

    def test_timeout_survives_eperm_from_the_group_kill(self):
        # macOS answers EPERM to killpg for a group that only zombies are left in.
        real = os.killpg
        def eperm(pid, sig):
            real(pid, sig)
            raise PermissionError(1, 'Operation not permitted')
        with unittest.mock.patch.object(os, 'killpg', side_effect=eperm):
            out = EVAL.run(self.root, self.gen, '', timeout=1, runner=('sh', '-c', 'sleep 60'))
        self.assertEqual(out['status'], 'timeout')

    def test_timeout_kills_the_whole_process_group(self):
        pidfile = self.root/'child.pid'
        runner = ('sh', '-c', f'sleep 60 & echo $! > {pidfile}; wait')   # like `lake` forking `lean`
        out = EVAL.run(self.root, self.gen, '', timeout=2, runner=runner)
        self.assertEqual(out['status'], 'timeout')
        pid = int(pidfile.read_text())
        for _ in range(50):
            try: os.kill(pid, 0)
            except ProcessLookupError: break
            time.sleep(0.1)
        else:
            os.kill(pid, 9); self.fail('the evaluator child survived the timeout')

    def test_unreplayed_violation_is_only_a_candidate(self):
        data = self.goal(fake_runner('V\t1\t{"ok":1}', 'S\t2\t0\t0\t1\t0'))
        self.assertEqual((data['classification'], data['reason']), ('candidate', 'failure_not_replayed'))
        self.assertFalse(data['is_program_bug_evidence'])
        self.assertEqual((data['input'], data['contract']['id'], data['replay']['kind']), ([True], 'postcondition', 'lean_sequential'))

    def test_replay_that_does_not_reproduce_is_unsolved(self):
        request = CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":1}', gen=self.gen, spec=SPEC_TEXT)
        for lines, status in [(('O\t0\t{"ok":0}',), 'not_reproduced'),            # spec now holds / other value
                              (('O\t0\t{"ok":1}', 'V\t0\t{"ok":1}'), 'verified')]:
            self.assertEqual(CX.lean_confirm(self.root, request, 30, fake_runner(*lines))['status'], status)
        self.gen.write_text(FAKE_GEN + '-- edited\n')
        self.assertEqual(CX.lean_confirm(self.root, request, 30, fake_runner())['status'], 'error')  # stale source

    def test_driver_reads_inputs_as_unsigned_values(self):
        u8, u32 = EVAL.Int(8, False), EVAL.Int(32, False)
        rows, exhaustive = EVAL.inputs([u8], 4096, 0)
        self.assertTrue(exhaustive); self.assertEqual(len(rows), 256); self.assertEqual(rows[0], (0,))
        rows, exhaustive = EVAL.inputs([u32, u32], 100, 7)
        self.assertFalse(exhaustive); self.assertLessEqual(len(rows), 100)
        self.assertEqual(EVAL.inputs([u32, u32], 100, 7), (rows, False))  # seeded, deterministic
        self.assertEqual((EVAL.Int(8, True).of_bits(255), EVAL.Int(8, True).flat(-1)), (-1, [255]))

    def test_a_sampled_violation_is_shrunk_and_an_exhaustive_one_is_the_smallest(self):
        big = self.root/'Big.lean'
        big.write_text(FAKE_GEN.replace('Bool', 'BitVec 32').replace('!p0', 'p0'))
        # A sampled domain: the violation goes through the shrinking (`Kinds` drives it; here row 0 has nothing below it).
        data = CX.goal_bundle(self.root, 'fake', 'flip', 'r = .ok p0', gen=big, runner=fake_runner('V\t0\t{"ok":1}', 'S\t1\t0\t0\t1\t0'),
                              replay=False, max_inputs=64)
        self.assertEqual((data['classification'], data['input'], data['input_index']), ('candidate', [0], 0))
        self.assertEqual(data['source']['minimization'], dict(status='locally_minimal', rounds=0, rounds_with_progress=0))
        data = self.goal(fake_runner('V\t1\t{"ok":1}', 'S\t2\t0\t0\t1\t0'))
        self.assertEqual(data['source']['minimization'], dict(status='smallest_of_domain', rounds=0))


FAKE_ZIG = '''#!{python}
import pathlib, sys
args = sys.argv[1:]
if args[0] == 'version': print('0.16.0'); sys.exit(0)
if {build_fails}: print('error: boom', file=sys.stderr); sys.exit(1)
out = pathlib.Path(next(a for a in args if a.startswith('-femit-bin='))[len('-femit-bin='):])
out.write_text(pathlib.Path(__file__).with_name('fake-harness.py').read_text()); out.chmod(0o755)
'''
FAKE_HARNESS = '''#!{python}
import pathlib
line = pathlib.Path({line_file!r}).read_text()
target = pathlib.Path('tests/diff/out/zig/target'); target.mkdir(parents=True, exist_ok=True)
(target/'flip.jsonl').write_text(line + '\\n')
'''
NATIVE_SRC = 'export fn flip(a: bool) bool {\n    return !a;\n}\n'


class NativeReplay(unittest.TestCase):
    """The Zig-side replay with a fake `zig`: request shapes, comparison rules and failure mapping."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(); self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root/'tests/diff').mkdir(parents=True); (self.root/'tests/diff/common.zig').write_text('')
        self.gen = self.root/'Gen.lean'; self.gen.write_text(FAKE_GEN)
        self.src = self.root/'flip.zig'; self.src.write_text(NATIVE_SRC)

    def zig(self, line='{"ok":0}', build_fails=False):
        """A fake stock zig whose harness prints `line`; it replaces the previous fake."""
        path = self.root/'fake-zig'
        path.write_text(FAKE_ZIG.format(python=sys.executable, build_fails=build_fails)); path.chmod(0o755)
        (self.root/'fake-line').write_text(line)
        (self.root/'fake-harness.py').write_text(FAKE_HARNESS.format(python=sys.executable, line_file=str(self.root/'fake-line')))
        return str(path)

    def request(self, **kw):
        return CX.native_request(self.root, kw.pop('source', self.src), 'flip')

    def test_request_shapes(self):
        request, sig = self.request(), EVAL.signature(FAKE_GEN, 'flip')
        self.assertEqual((request['decl'], request['function']), ('export', 'flip'))
        text = CX.harness_text(request, sig, [True])
        self.assertIn('extern fn flip(p0: bool) bool;', text)
        self.assertIn('const Args = std.meta.ArgsTuple(@TypeOf(flip));\nconst args: Args = .{ true };', text)
        self.assertIn('common.forkCall(Args, args, flip, false)', text)
        pub = self.root/'pub.zig'; pub.write_text('pub fn flip(a: bool) bool { return !a; }\n')
        self.assertNotIn('extern fn', CX.harness_text(self.request(source=pub), sig, [True]))
        for text in ('fn flip(a: bool) bool { return !a; }\n', 'pub fn flip(a: bool) bool {}\nexport fn flip(a: bool) bool {}\n'):
            (self.root/'bad.zig').write_text(text)
            with self.assertRaises(EVAL.Unsupported): self.request(source=self.root/'bad.zig')   # private or ambiguous
        for raw in ([3], []):                                                         # wrong value kind, wrong arity
            with self.assertRaises(EVAL.Unsupported): CX.lean_request(self.root, 'fake', 'flip', raw, '{"ok":0}', gen=self.gen)

    def test_values_of_every_kind_are_zig_literals_typed_by_the_function(self):
        sig = EVAL.signature(KINDS_GEN, 'f', kinds_air([3, 5, 10, 6], 13))
        args = sig.parse_args([{'x': 7, 'at': None}, -1, [], 9])
        pub = self.root/'pub.zig'; pub.write_text('pub fn f() void {}\n')
        text = CX.harness_text(CX.native_request(self.root, pub, 'f'), sig, args)
        self.assertIn('const Args = std.meta.ArgsTuple(@TypeOf(target.f));\n'
                      'const args: Args = .{ .{ .@"x" = 7, .@"at" = null }, .@"lo", &.{  }, @enumFromInt(9) };', text)
        exported = self.root/'exp.zig'; exported.write_text('export fn f() void {}\n')
        with self.assertRaises(EVAL.Unsupported) as caught: CX.harness_text(CX.native_request(self.root, exported, 'f'), sig, args)
        self.assertIn('declare the function `pub`', str(caught.exception))             # a struct has no C-ABI spelling here

    def test_the_postcondition_is_decided_on_the_native_outcome(self):
        """The differential outcome agrees, but only a native outcome that itself violates the postcondition reproduces."""
        request = CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":0}', gen=self.gen, spec=SPEC_TEXT)
        info = CX.with_native(self.root, CX.lean_block(request), self.src, 'flip')
        model = ('O\t0\t{"ok":0}', 'V\t0\t{"ok":0}')
        for given, status, post in [(('O\t0\t{"ok":0}', 'V\t0\t{"ok":0}'), 'verified', 'violated'),
                                    (('O\t0\t{"ok":0}',), 'not_reproduced', 'holds'),
                                    ((), 'error', 'error')]:
            with self.subTest(post=post):
                outcome = CX.confirm(self.root, info, 30, self.zig('{"ok":0}'), fake_runner(*model, given=given))
                self.assertEqual((outcome['status'], outcome['zig_native']['postcondition']['status']), (status, post))
        # A native result that is no value of the result type, or a failure without a model outcome, decides nothing.
        for line, detail in [('{"ok":7}', 'no value of the result type'), ('{"fail":"unknown"}', 'no outcome of the model'),
                             ('{"ok":0,"bufs":[]}', 'no outcome of the model')]:
            post = CX.native_postcondition(self.root, request, line, 30, fake_runner(*model))
            self.assertEqual(post['status'], 'undecided'); self.assertIn(detail, post['detail'])
        # A native panic is the model's error constructor of its kind.
        driver = self.root/'driver.txt'
        capture = (sys.executable, '-c', f'import sys,shutil;shutil.copy(sys.argv[1], {str(driver)!r});print("O\\t0\\t{{}}\\nV\\t0\\t{{}}")')
        self.assertEqual(CX.native_postcondition(self.root, request, '{"fail":"integerOverflow"}', 30, capture)['status'], 'violated')
        self.assertIn(f'"0,1,{1 + EVAL.ERRORS.index("overflow")}"', driver.read_text())
        # Without a stated postcondition the differential outcome alone decides, as before.
        plain = CX.with_native(self.root, CX.lean_block(CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":0}', gen=self.gen)),
                               self.src, 'flip')
        outcome = CX.confirm(self.root, plain, 30, self.zig('{"ok":0}'), fake_runner('O\t0\t{"ok":0}'))
        self.assertEqual(outcome['status'], 'verified'); self.assertNotIn('postcondition', outcome['zig_native'])

    def test_comparison_follows_the_differential_rules(self):
        for native, model, same in [('{"ok":3}', '{"ok":3}', True), ('{"ok":"3"}', '{"ok":3}', True), ('{"ok":3}', '{"ok":4}', False),
                                    ('{"fail":"integerOverflow"}', '{"fail":"Zig.Error.overflow"}', True),
                                    ('{"fail":"integerOverflow"}', '{"fail":"Zig.Error.outOfBounds"}', False),
                                    ('{"fail":"unknown"}', '{"fail":"Zig.Error.overflow"}', False), ('{"ok":3}', 'not json', False)]:
            self.assertEqual(CX.native_matches(native, model), same, (native, model))

    def test_native_outcome_decides_the_replay(self):
        request = CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":0}', gen=self.gen, spec=SPEC_TEXT)
        info = CX.with_native(self.root, CX.lean_block(request), self.src, 'flip')
        lean = fake_runner('O\t0\t{"ok":0}', 'V\t0\t{"ok":0}')
        for zig, status, native in [(dict(line='{"ok":0}'), 'verified', 'verified'),
                                    (dict(line='{"ok":1}'), 'not_reproduced', 'not_reproduced'),   # native disagrees: not a program bug
                                    (dict(build_fails=True), 'error', 'error'),
                                    (None, 'error', 'unavailable')]:
            with self.subTest(native=native):
                outcome = CX.confirm(self.root, info, 30, self.zig(**zig) if zig else '/nonexistent/zig', lean)
                self.assertEqual((outcome['status'], outcome['zig_native']['status']), (status, native))
        # A Lean replay that does not reproduce never reaches the native program.
        outcome = CX.confirm(self.root, info, 30, self.zig(), fake_runner('O\t0\t{"ok":1}'))
        self.assertEqual((outcome['status'], outcome['zig_native']['status']), ('not_reproduced', 'not_run'))
        self.src.write_text(NATIVE_SRC + '// edited\n')
        self.assertEqual(CX.confirm(self.root, info, 30, self.zig(), lean)['zig_native']['status'], 'error')   # stale Zig source

    def test_disagreeing_native_run_leaves_the_violation_unsolved(self):
        for line, expected in [('{"ok":0}', ('counterexample', 'replayed_failure')), ('{"ok":1}', ('unsolved', 'replay_not_reproduced')),
                               ('', ('setup_failure', 'replay_error'))]:
            with self.subTest(line=line):
                request = CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":0}', gen=self.gen, spec=SPEC_TEXT)
                info = CX.with_native(self.root, CX.lean_block(request), self.src, 'flip')
                info.update(CX.confirm(self.root, info, 30, self.zig(line, build_fails=line == ''),
                                       fake_runner('O\t0\t{"ok":0}', 'V\t0\t{"ok":0}')))
                judgement = CX.verdict(goal='violated', replay=info['status'])
                self.assertEqual(judgement[:2], expected)

    def test_unsupported_zig_source_is_an_input_error(self):
        request = CX.lean_request(self.root, 'fake', 'flip', [True], '{"ok":0}', gen=self.gen, spec=SPEC_TEXT)
        with self.assertRaises(CX.Invalid):
            CX.with_native(self.root, CX.lean_block(request), self.root/'missing.zig', 'flip')


@unittest.skipUnless(AIR2LEAN.is_file(), 'needs `lake build air2lean ZigLean`')
class SeededLoop(unittest.TestCase):
    SPEC = 'r = .ok (BitVec.ofNat 32 (p0.toNat * (p0.toNat - 1) / 2))'
    PRE = 'p0.toNat < 1000'

    @classmethod
    def translate(cls, buggy):
        directory = Path(cls.temp.name)/('bad' if buggy else 'good')
        air = loopsum.write(directory/'air', buggy)
        result = subprocess.run([str(AIR2LEAN), str(air), '-o', str(directory/'Gen.lean'), '--namespace', 'Loops', '--prefix', 'loops.'],
                                capture_output=True, text=True, cwd=ROOT)
        assert result.returncode == 0, result.stderr
        return directory

    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.good, cls.bad = cls.translate(False), cls.translate(True)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def search(self, variant, out=None, **kw):
        return CX.goal_bundle(ROOT, 'loops', 'sumUpTo', self.SPEC, self.PRE, gen=variant/'Gen.lean', air_dir=variant/'air',
                              max_inputs=512, timeout=600, **kw)

    def test_correct_loop_has_no_counterexample(self):
        data = self.search(self.good)
        self.assertNotEqual(data['classification'], 'counterexample')
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'search_exhausted'))  # 2^32 inputs: bounded only
        self.assertFalse(data['is_program_bug_evidence'])
        self.assertGreater(data['source']['checked'], 0)

    def test_off_by_one_loop_yields_a_replayed_counterexample_and_a_source_span(self):
        data = self.search(self.bad)
        self.assertEqual((data['classification'], data['reason']), ('counterexample', 'replayed_failure'))
        self.assertEqual((data['input'], data['replay']['status'], data['contract']['id']), ([1], 'verified', 'postcondition'))
        self.assertEqual(data['observed']['line'], '{"ok":"1"}'.replace('"1"', '1'))
        self.assertTrue(data['is_program_bug_evidence'] and not data['qualified'])
        loc = data['location']
        self.assertEqual((loc['function'], loc['localization'], loc['source_map']), ('loops.sumUpTo', 'function_only', 'exact_statement'))
        self.assertEqual(loc['functions'][0]['source_span'], dict(file='loops.zig', module='root', line=loopsum.DECL_LINE, column=None))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/'bundle.json'; path.write_text(json.dumps(data))
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(CX.replay_bundle(ROOT, path, None, 600), 0)
            self.assertIn('status=verified', out.getvalue())
            # An edit to the generated Lean makes the bundle stale, never a silent pass.
            edited = self.bad/'Gen.lean'; original = edited.read_text()
            try:
                edited.write_text(original + '\n-- edited\n')
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(CX.replay_bundle(ROOT, path, None, 600), 3)
            finally:
                edited.write_text(original)

    def test_committed_example_replays_sequentially_without_zig(self):
        """A differential-style row of the committed basic.scale is confirmed by Lean evaluation alone."""
        for args, line, status in [([3, 4], '{"ok":12}', 'verified'),
                                   ([4294967295, 2], '{"fail":"Zig.Error.overflow"}', 'verified'),
                                   ([3, 4], '{"ok":13}', 'not_reproduced')]:
            request = CX.lean_request(ROOT, 'basic', 'scale', args, line)
            self.assertEqual(CX.lean_confirm(ROOT, request, 600)['status'], status, (args, line))
        with self.assertRaises(EVAL.Unsupported): CX.lean_request(ROOT, 'slices', 'reverse', [[1, 2]], '{"ok":null}')  # a slice it writes: memory

    def test_committed_rows_of_other_value_kinds_replay_and_decide_a_postcondition(self):
        """Rows in the differential input format of committed examples: the kinds come from the golden AIR."""
        rect = {'rect': {'w': 3, 'h': 4}}
        for example, function, args, line, spec, violated in [
                ('basic', 'sum', [[1, 2]], '{"ok":"3"}', 'r = .ok (p0.foldl (· + ·.setWidth 64) 0)', False),          # slice
                ('variants', 'area', [rect], '{"ok":"12"}', 'r = .ok 12#64', False),                                  # union of a struct
                ('variants', 'area', [rect], '{"ok":"12"}', 'r = .ok 13#64', True),
                ('variants', 'next', [2], '{"ok":1}', 'r = .ok p0', True),                                          # enum
                ('variants', 'isUrgent', [-1], '{"ok":0}', 'r = .ok (p0 == Prio.high)', False),                       # signed tag values
                ('variants', 'severity', [7], '{"ok":2}', 'r = .ok 2#8', False),                                      # non-exhaustive enum
                ('options', 'find', [[5, 6], 6], '{"ok":"1"}', 'r = .ok (some 1#64)', False),                         # optional result
                ('options', 'find', [[5, 6], 7], '{"ok":null}', 'r.toBool = true ∧ r ≠ .ok none', True),
                ('errors', 'parseDigit', [47], '{"ok":{"err":"NotDigit"}}', 'r = .ok (.error "NotDigit")', False),    # error union
                ('basic', 'weightedTardiness', [{'duration': 5, 'due': 3, 'weight': 2}, 10], None, 'r.toBool = true', False)]:  # struct
            with self.subTest(function=function, spec=spec):
                if line is None:
                    line = CX.lean_evaluate(ROOT, CX.lean_request(ROOT, example, function, args, ''), 600)['observed']['line']
                request = CX.lean_request(ROOT, example, function, args, line, spec=spec)
                request['expected']['violation'] = violated
                self.assertEqual(request['signedness'], 'air')
                outcome = CX.lean_confirm(ROOT, request, 600)
                self.assertEqual((outcome['status'], outcome['violated']), ('verified', violated), outcome)

    def test_cli_headline_and_bundle_file(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)/'goal.json'
            result = subprocess.run([sys.executable, '-B', str(ROOT/'scripts/counterexample.py'), 'goal-search', '--example', 'loops',
                                     '--function', 'sumUpTo', '--spec', self.SPEC, '--pre', self.PRE, '--gen', str(self.bad/'Gen.lean'),
                                     '--air-dir', str(self.bad/'air'), '--max-inputs', '256', '--output', str(out)],
                                    capture_output=True, text=True, cwd=ROOT, timeout=900)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('classification=counterexample', result.stdout)
            self.assertEqual(json.loads(out.read_text())['input'], [1])


ZIG_AIR, ZIG_NATIVE = os.environ.get('AIR2LEAN_ZIG_AIR'), os.environ.get('AIR2LEAN_ZIG_NATIVE')
FIXTURE = HERE/'native'
ADVANCE_SPEC = ('r = .ok (match p0.len with | none => .error "Zero" | some n => if n = 0 then .error "Zero" else '
                'if p0.at.x.toNat + n.toNat > 255 then .error "TooBig" else .ok { p0 with «at» := { p0.at with x := p0.at.x + n } })')
# Per value kind: the function with the seeded bug (its twin is `<name>Ok`), the contract of native/shapes.zig as
# a postcondition, the smallest violating input, and whether the twin's domain is small enough to be exhausted.
SHAPES = {
    'mirror': ('r = .ok { x := p0.y, y := p0.x }', [{'x': 0, 'y': 1}], False),                                   # struct
    'half': ('r = .ok (if p0.toNat % 2 = 1 then none else some (p0 / 2))', [1], True),                            # optional result
    'orSeven': ('r = .ok (p0.getD 7)', [None], True),                                                             # optional parameter
    'pred': ('r = .ok (if p0 = 0 then .error "Zero" else if p0.toNat > 100 then .error "TooBig" else .ok (p0 - 1))', [101], True),
    'next': ('r = .ok (match p0 with | .red => .green | .green => .blue | .blue => .red)', [2], True),            # enum
    'above': ('r = .ok (BitVec.ofInt 16 ((Level.toBits p0).toInt + 1))', [5], True),                              # signed tag values
    'count': ('r = .ok (BitVec.ofNat 32 (p0.toList.filter (· == p1)).length)', [[0], 0], False),                  # slice
    'extent': ('r = .ok (match p0 with | .circle c => BitVec.ofNat 16 (3 * c.toNat) '
               '| .rect q => BitVec.ofNat 16 (q.x.toNat + q.y.toNat) | _ => 0)', [{'rect': {'x': 0, 'y': 1}}], False),   # tagged union
    'advance': (ADVANCE_SPEC, [{'at': {'x': 0, 'y': 0}, 'len': 1, 'tint': 1}], False),                            # nested, memory monad
    'magnitude': ('r = .ok ⟨p0.bits &&& 0x7fffffff⟩', ['0x80000000'], False),                                     # float
    'maxLanes': ('r = .ok ⟨Vector.zipWith (fun x y => if x < y then y else x) p0.lanes p1.lanes⟩',               # vector
                 [[0, 0, 0, 1], [0, 0, 0, 0]], False),
    # Places in memory: the input is a memory row, the postcondition reads the contents before (`p`) and after (`p'`).
    'swap': ("r = .ok () ∧ p0' = p1 ∧ p1' = p0",                                                                   # pointers, aliased
             {'bufs': [{'items': [1]}], 'args': [{'buf': 0, 'off': 0}, {'buf': 0, 'off': 0}]}, False),
    'fill': ("r = .ok () ∧ p0' = Array.replicate p0.size p1",                                                     # a written slice
             {'bufs': [{'items': [1]}], 'args': [{'buf': 0, 'off': 0, 'len': 1}, 0]}, False),
    'double': ("r = .ok () ∧ p0' = p0.map (· * 2)", {'bufs': [{'items': [1]}], 'args': [{'buf': 0, 'off': 0}, 1]}, False),   # [*]T
    'clear': ("r = .ok () ∧ p0_data' = p0_data.mapIdx (fun i x => if i < p0.used.toNat then 0 else x)",           # a struct holding a slice
              {'bufs': [{'items': [1]}], 'args': [{'data': {'buf': 0, 'off': 0, 'len': 1}, 'used': 1}]}, False),
}
# The precondition or the item counts a shape needs.
SHAPE_ARGS = {'magnitude': dict(pre='p0.isNaN = false'), 'double': dict(lengths={'p0': 'p1'}),
              'clear': dict(pre='p0.used.toNat ≤ p0_data.size')}


def export_and_translate(source, out, namespace):
    """Export the Zig file `source` with the patched compiler into `out/air/<version>` and translate it to
    `out/Gen.lean` (prefix: the file's name); the AIR directory."""
    subprocess.run(['bash', str(FIXTURE/'export.sh'), ZIG_AIR, str(out/'air'), str(source)], check=True, capture_output=True,
                   text=True, timeout=600)
    (air,) = (out/'air').iterdir()
    result = subprocess.run([str(AIR2LEAN), str(air), '-o', str(out/'Gen.lean'), '--namespace', namespace,
                             '--prefix', Path(source).stem + '.'], capture_output=True, text=True, cwd=ROOT)
    assert result.returncode == 0, result.stderr
    return air


@unittest.skipUnless(ZIG_AIR and ZIG_NATIVE and AIR2LEAN.is_file(), 'needs AIR2LEAN_ZIG_AIR, AIR2LEAN_ZIG_NATIVE and a built air2lean')
class Shapes(unittest.TestCase):
    """native/shapes.zig end to end: exported by the patched compiler, translated, searched, minimized, and
    replayed by the generated Lean and by the native program, which must itself violate the postcondition."""

    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(); cls.dir = Path(cls.temp.name)
        cls.air = export_and_translate(FIXTURE/'shapes.zig', cls.dir, 'Shapes')

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def search(self, function, spec, source=FIXTURE/'shapes.zig', **kw):
        return CX.goal_bundle(ROOT, 'shapes', function, spec, gen=self.dir/'Gen.lean', air_dir=self.air, max_inputs=512, timeout=600,
                              zig_source=source, zig=ZIG_NATIVE, **kw)

    def test_each_seeded_bug_yields_a_minimal_counterexample_that_the_native_program_reproduces(self):
        for function, (spec, smallest, _) in SHAPES.items():
            with self.subTest(function=function):
                extra = SHAPE_ARGS.get(function, {})
                data = self.search(function, spec, **extra)
                self.assertEqual((data['classification'], data['reason'], data['contract']['id']),
                                 ('counterexample', 'replayed_failure', 'postcondition'), data['replay'])
                self.assertEqual(data['input'], smallest)
                self.assertIn(data['source']['minimization']['status'], ('locally_minimal', 'smallest_of_domain'))
                native = data['replay']['zig_native']
                self.assertEqual((data['replay']['status'], native['status'], native['postcondition']['status']),
                                 ('verified', 'verified', 'violated'))
                self.assertEqual(native['observed']['line'], data['observed']['line'])    # the same value, rendered by both sides
                self.assertTrue(data['is_program_bug_evidence'])
                # Minimal: no input one shrink step below the reported one violates the postcondition.
                sig = CX.read_signature(self.dir/'Gen.lean', function, self.air/f'shapes.{function}.json', extra.get('lengths'))[1]
                below = EVAL.shrinks(sig.types, tuple(sig.parse_args(smallest)))
                if below:
                    out = EVAL.run(ROOT, self.dir/'Gen.lean', EVAL.driver('Shapes', sig, below, spec=spec, pre=extra.get('pre')), timeout=600)
                    self.assertEqual((out['status'], [l for l in out['lines'] if l[0] == 'V']), ('ok', []))

    def test_no_correct_twin_is_reported(self):
        for function, (spec, _, finite) in SHAPES.items():
            with self.subTest(function=function):
                data = self.search(function + 'Ok', spec, **SHAPE_ARGS.get(function, {}))
                expected = ('no_failure', 'exhaustive_domain_no_violation') if finite else ('unsolved', 'search_exhausted')
                self.assertEqual((data['classification'], data['reason']), expected, data['source'])
                self.assertFalse(data['is_program_bug_evidence'])
                self.assertGreater(data['source']['checked'], 0)

    def test_stored_bundle_replays_both_sides_and_the_native_postcondition(self):
        out = self.dir/'advance.json'
        argv = [sys.executable, '-B', str(ROOT/'scripts/counterexample.py')]
        result = subprocess.run([*argv, 'goal-search', '--example', 'shapes', '--function', 'advance', '--spec', ADVANCE_SPEC,
                                 '--gen', str(self.dir/'Gen.lean'), '--air-dir', str(self.air), '--max-inputs', '512', '--timeout', '600',
                                 '--zig-source', str(FIXTURE/'shapes.zig'), '--native-zig', ZIG_NATIVE, '--output', str(out)],
                                capture_output=True, text=True, cwd=ROOT, timeout=900)
        self.assertEqual(result.returncode, 0, result.stderr); self.assertIn('classification=counterexample', result.stdout)
        replay = lambda path: subprocess.run([*argv, 'replay', '--bundle', str(path), '--timeout', '600', '--native-zig', ZIG_NATIVE],
                                             capture_output=True, text=True, cwd=ROOT, timeout=900)
        result = replay(out)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('zig_native=verified', result.stdout); self.assertIn('native_postcondition=violated', result.stdout)
        # The AIR type table is part of the request: a changed one is stale, never re-read as other types.
        data = json.loads(out.read_text())
        data['replay']['request']['air_sha256'] = '0' * 64
        (self.dir/'stale.json').write_text(json.dumps(data))
        self.assertEqual(replay(self.dir/'stale.json').returncode, 3)

    def test_native_program_without_the_bug_never_confirms_the_violation(self):
        fixed = self.dir/'fixed'; fixed.mkdir()
        (fixed/'shapes.zig').write_text((FIXTURE/'shapes.zig').read_text().replace('.{ .x = p.y, .y = p.y }', '.{ .x = p.y, .y = p.x }', 1))
        data = self.search('mirror', SHAPES['mirror'][0], source=fixed/'shapes.zig')
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'replay_not_reproduced'))
        self.assertEqual(data['replay']['zig_native']['status'], 'not_reproduced')
        self.assertFalse(data['is_program_bug_evidence'])

    def test_a_pointer_result_is_rejected_with_the_reason(self):
        data = self.search('first', 'True')
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'unsupported'))
        self.assertIn('a pointer or slice result is a place in memory', data['source']['detail'])

    def test_a_nan_result_is_never_a_counterexample(self):
        """`magnitude` of a NaN is a NaN; which one the model leaves open. A postcondition on its bits decides nothing."""
        data = self.search('magnitude', 'r = .ok ⟨p0.bits &&& 0x7fffffff⟩', pre='p0.isNaN = true')
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'unspecified_result'), data['source'])
        self.assertGreater(data['source']['unspecified'], 0)
        self.assertFalse(data['is_program_bug_evidence'])
        # One that does not depend on which NaN it is decides every input.
        data = self.search('magnitude', 'r.map Zig.Float.isNaN = .ok true', pre='p0.isNaN = true')
        self.assertEqual((data['classification'], data['reason'], data['source']['unspecified']), ('unsolved', 'search_exhausted', 0))


# The queue contract `Zig.QueueImpl` (ZigLean/Sep/Iface/Queue.lean) of tests/roadmap/queue-adt, stated over the
# contents of the queue `p0` (its header) and of its buffer `p0_items`, before and after the call: the ring's
# representation `QueueAdt.ring` (QueueAdt/Ring.lean; `window` of QueueAdt/Window.lean) and the shifting array's.
RING = dict(
    pre='p0.head.toNat ≤ p0_items.size - 1 ∧ p0.len.toNat ≤ p0_items.size',
    ok="p0_items'.size = p0_items.size ∧ p0'.head.toNat ≤ p0_items'.size - 1 ∧ p0'.len.toNat ≤ p0_items'.size",
    xs='((p0_items.toList ++ p0_items.toList).drop p0.head.toNat).take p0.len.toNat',
    xs2="((p0_items'.toList ++ p0_items'.toList).drop p0'.head.toNat).take p0'.len.toNat")
SHIFT = dict(pre='p0.len.toNat ≤ p0_items.size', ok="p0_items'.size = p0_items.size ∧ p0'.len.toNat ≤ p0_items'.size",
             xs='p0_items.toList.take p0.len.toNat', xs2="p0_items'.toList.take p0'.len.toNat")
# `QueueImpl.Pushed` and `QueueImpl.Popped`.
PUSHED = ('(r = .ok (.ok ()) ∧ p0.len.toNat < p0_items.size ∧ {ok} ∧ {xs2} = {xs} ++ [p1]) ∨ '
          '(r = .ok (.error "Full") ∧ p0.len.toNat = p0_items.size ∧ {ok} ∧ {xs2} = {xs})')
POPPED = '(r = .ok none ∧ {xs} = [] ∧ {ok} ∧ {xs2} = []) ∨ (r.toOption.join.isSome ∧ {xs} = r.toOption.join.toList ++ {xs2} ∧ {ok})'
# The client `pushAll` pushes every item when the queue has room for all of them (QueueAdt/Clients.lean).
PUSH_ALL = 'r = .ok (BitVec.ofNat 64 p1.size)'
ROOM = RING['pre'] + ' ∧ p0.len.toNat + p1.size ≤ p0_items.size'
# The Zig counterparts of the seeded mutants of tests/roadmap/queue-adt/mutants.sh whose proof fails because the
# program is wrong: (Zig text, its replacement, the operation, its contract and representation).
QUEUE_MUTANTS = {
    'ring-push-no-wrap': ('else q.len - room;', 'else q.len;', 'Ring_push', PUSHED, RING),
    'ring-pop-no-wrap': ('q.head = if (next == q.items.len) 0 else next;', 'q.head = next;', 'Ring_pop', POPPED, RING),
    'shift-pop-no-move': ('while (i < q.len) : (i += 1) q.items[i - 1] = q.items[i];', 'while (i < q.len) : (i += 1) {}',
                          'Shift_pop', POPPED, SHIFT),
}
QUEUE = ROOT/'tests/roadmap/queue-adt/queue.zig'


@unittest.skipUnless(ZIG_AIR and ZIG_NATIVE and AIR2LEAN.is_file(), 'needs AIR2LEAN_ZIG_AIR, AIR2LEAN_ZIG_NATIVE and a built air2lean')
class Queue(unittest.TestCase):
    """A failed queue check gives a reproducible case: the queue of tests/roadmap/queue-adt (every operation takes a
    pointer to a header holding its buffer slice) with the bug of a proof mutant yields a minimal counterexample to
    the queue contract that the native program reproduces; the correct queue yields none."""

    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(); cls.dir = Path(cls.temp.name)
        cls.built = {}
        for name, (old, new, *_) in [('queue', ('', '')), *QUEUE_MUTANTS.items()]:
            src = cls.dir/name/'queue.zig'; src.parent.mkdir()
            text = QUEUE.read_text()
            assert not old or text.count(old) == 1, (name, old)
            src.write_text(text.replace(old, new) if old else text)
            cls.built[name] = (src, export_and_translate(src, src.parent, 'QueueAdt'))

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def search(self, name, function, spec, pre):
        src, air = self.built[name]
        return CX.goal_bundle(ROOT, 'queue', function, spec, pre=pre, gen=src.parent/'Gen.lean', air_dir=air, max_inputs=4096,
                              timeout=900, zig_source=src, zig=ZIG_NATIVE)

    def test_each_wrong_queue_yields_a_minimal_counterexample_that_the_native_program_reproduces(self):
        for name, (_, _, function, contract, rep) in QUEUE_MUTANTS.items():
            with self.subTest(mutant=name):
                data = self.search(name, function, contract.format(**rep), rep['pre'])
                self.assertEqual((data['classification'], data['reason'], (data['contract'] or {}).get('id')),
                                 ('counterexample', 'replayed_failure', 'postcondition'), (data['source'], data['replay']))
                self.assertIn(data['source']['minimization']['status'], ('locally_minimal', 'smallest_of_domain'))
                native = data['replay']['zig_native']
                self.assertEqual((data['replay']['status'], native['status'], native['postcondition']['status']),
                                 ('verified', 'verified', 'violated'))
                self.assertEqual(native['request']['path'], function.replace('_', '.'))
                self.assertTrue(data['is_program_bug_evidence'])
                # The input is a queue: a header alone in its buffer, holding a window of another buffer.
                frame = data['input']
                header = frame['bufs'][frame['args'][0]['buf']]['items']
                self.assertEqual(len(header), 1)
                self.assertNotEqual(header[0]['items']['buf'], frame['args'][0]['buf'])

    def test_the_correct_queue_has_none(self):
        for function, contract, rep in [('Ring_push', PUSHED, RING), ('Ring_pop', POPPED, RING), ('Shift_pop', POPPED, SHIFT)]:
            with self.subTest(function=function):
                data = self.search('queue', function, contract.format(**rep), rep['pre'])
                self.assertEqual((data['classification'], data['reason']), ('unsolved', 'search_exhausted'), data['source'])
                self.assertGreater(data['source']['checked'], 0)
                self.assertFalse(data['is_program_bug_evidence'])

    def test_a_client_statement_without_its_premise_has_a_counterexample(self):
        """The mutant `pushall-capacity-premise-dropped`: without room for every item, `pushAll` does not push them all."""
        data = self.search('queue', 'pushAll', PUSH_ALL, RING['pre'])
        self.assertEqual((data['classification'], data['replay']['zig_native']['postcondition']['status']),
                         ('counterexample', 'violated'), data['replay'])
        data = self.search('queue', 'pushAll', PUSH_ALL, ROOM)
        self.assertEqual((data['classification'], data['reason']), ('unsolved', 'search_exhausted'), data['source'])


if __name__ == '__main__':
    unittest.main()
