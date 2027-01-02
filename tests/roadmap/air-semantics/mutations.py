#!/usr/bin/env python3
"""Mutants of the AIR interpreter's arms (V01) and of the trusted Canon rewrites (V02); Q02,
docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/mutations.py [--list] [--only NAME]... [--jobs N]

Needs `lake build Air2Lean.Main Proofs.<Ex>.AirCert` (the committed certificates) first.

Each mutant is one well-typed change of a source file of the translator, applied in a check tree
(scripts/check-tree.py; one tree per worker), never in the checkout. The mutated module must
still build there (else the mutant is invalid and the run aborts). Then the group's fixture, run
on the mutated module, must complete and fail every check the mutant names (`kills`).

- `sem`: an arm of `Air2Lean/Sem.lean` (an operation of `evalPure`, `evalMem` or `execInst`, or a
  table or helper an arm reads: `arithFn`, `divFn`, `bitFn`, `cmpFn`, `panicOf?`, the operand,
  cell and frame helpers). `SemArms.lean` states the meaning of each instruction kind on concrete
  inputs. Where the mutant has a `cert`, `Air2Lean.SemView` must still build. A `view_proof`
  edit supplies the proof of the unchanged view theorem for the mutant's operation. The committed
  certificate `Proofs/<Ex>/AirCert.lean` must fail in the named theorems and nowhere outside the
  certificate (scripts/lean_mutant.py `reject`): the generated code of that function no longer
  agrees with the interpreter. Where the view theorem itself is false for the mutant, `view` names
  the declarations of `SemView.lean` that must fail (`reject`); every certificate imports that
  module, so none is left to run. `local` names those of `SemLocals.lean` in the same way: the
  certificates take a step through a pointer from its equations, not from `Sem.lean`.
- `canon`: the condition of one rewrite of `Air2Lean/Air/Canon.lean` that has no preservation
  theorem (every rewrite but `renumber`). `CanonRewrites.lean` holds, per rewrite, a raw function
  on which that condition decides the result.
- `drop`: the fold of an item pointer and its `load` in `Air2Lean/SemDrop.lean` (V02): the rewrite
  itself (`foldOp`), or a condition of its obligation (`pairOk`, `foldOk`, `okBody`, `isDebug`)
  dropped. The mutated module must not build: the simulation fails in the declarations the mutant
  names (`proof`).
- `cert`: the report line of `Air2Lean/CanonCertificate.lean` that a fired rewrite goes on
  (`boundRel`, `ubDropBound`, `trueChecksBound`). `CanonLines.lean` holds a raw function per line.
- `cast`, `bool`: the instructions that a theorem covers, one class too many: the casts of
  `Air2Lean/SemItem.lean` that may move (`ptrCast`), the types of `Air2Lean/CanonBoolOps.lean` whose
  `bit_and` is renamed (`boolTy`). As for `drop`, the module's own proof fails.
- `view`: a hypothesis of the view theorem of `Air2Lean/SemView.lean` (`execFunc_view`) weakened.
  The mutated module must not build: its own proof needs the hypothesis, and fails in the
  declarations the mutant names (`proof`; scripts/lean_mutant.py `reject`). `ViewGlobals.lean`
  is the counterexample that makes it necessary.
- `reads`: a condition of `Mem.ReadsWf`, the hypothesis of the congruence of a run up to its
  thread's reads (`Air2Lean/SemReads.lean`), weakened to a triviality; as for `view`, the module's
  own proof fails. `ReadCongr.lean` is the counterexample per condition.

A mutant that passes a check, or fails it for another reason, aborts the run: a survivor is a
finding. Every fixture passes on the unmutated sources (the control, run first).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import lean_mutant  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = 'tests/roadmap/air-semantics/mutations.py'
VIEW = 'Air2Lean/SemView.lean'
# The equations of a step through a pointer, for the certificates.
LOCALS = 'Air2Lean/SemLocals.lean'
# The program semantics of the concurrent functions: its simp set holds the equations of the atomic arms.
CONC = 'Air2Lean/SemConc.lean'
SCHED = 'Air2Lean/SemSched.lean'
READS = 'Air2Lean/SemReads.lean'
LINES = 'tests/roadmap/air-semantics/CanonLines.lean'
# group -> (the mutated source, its fixture)
GROUPS = {
    'sem': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
    'canon': ('Air2Lean/Air/Canon.lean', 'tests/roadmap/air-semantics/CanonRewrites.lean'),
    'cert': ('Air2Lean/CanonCertificate.lean', LINES),
    'drop': ('Air2Lean/SemDrop.lean', LINES),
    'cast': ('Air2Lean/SemItem.lean', LINES),
    'bool': ('Air2Lean/CanonBoolOps.lean', LINES),
    'view': (VIEW, 'tests/roadmap/air-semantics/ViewGlobals.lean'),
    'reads': (READS, 'tests/roadmap/air-semantics/ReadCongr.lean'),
}
# The modules a run compiles in a tree: restored from the tree's own outputs after each mutant.
COMPILED = list(dict.fromkeys([source for source, _ in GROUPS.values()] + [VIEW, CONC, SCHED]))
TREES = ROOT / '.lake/check-tree'


def one(old, new, kills, cert=None, proof=(), view_proof=(), view=(), local=()):
    assert not (cert and (view or local)), 'a certificate needs the theorem that the mutant breaks'
    return dict(edits=[(old, new)], kills=kills.split(), cert=cert, proof=list(proof), view_proof=view_proof,
                view=list(view), local=list(local))


def both(edits, kills, cert=None):
    """Several edits: an arm of `callValue` and a proof about it changed alike, or a rewrite's parts."""
    return dict(one(*edits[0], kills, cert), edits=list(edits))


def arith(op, mode, new, kills, cert=None):
    """The arm of `arithFn` for `op` in `mode`, replaced by `new`."""
    old = {'checked': f'Zig.{op} s a b', 'unchecked': f'Zig.{op} s a b (safe := false)',
           'wrap': f'pure (Zig.{op}Wrap a b)', 'sat': f'pure (Zig.{op}Sat s a b)'}[mode]
    return one(f'  | .{op}, .{mode} => {old}\n', f'  | .{op}, .{mode} => {new}\n', kills, cert)


def table(arm, old, new, kills, cert=None):
    """The arm `arm` of a one-line table (`divFn`, `bitFn`, `cmpFn`: `old` tells them apart)."""
    return one(f'  | .{arm} => {old}\n', f'  | .{arm} => {new}\n', kills, cert)


def panic(member, old, new, kills, cert=None):
    name = member if member == 'debug.defaultPanic' else f"debug.FullPanic((function 'defaultPanic')).{member}"
    return one(f'  | "{name}" => some .{old}\n', f'  | "{name}" => some .{new}\n', kills, cert)


def guarded(arm, guard, kills):
    """The type guard of a one-line arm of `evalPure` dropped."""
    return one(f'  | .{arm} a => if {guard} then do', f'  | .{arm} a => if true then do', kills)


def read_use(arm, kind):
    """A cast of a read-only copy may be used by the operation ARM (`readUse`)."""
    first = '  | .store x y | .setUnionTag x y'
    return one(first, f'  | {arm} => true\n{first}', f'copy.class.{kind}')


def reg_use(arm, free, kind):
    """The two-operand operation ARM of `regUse`'s bit operations takes any local (FREE: its pattern)."""
    first = '  | .divFloat x y | .shift _ x y'
    line = f'{first} | .withOverflow _ x y | .shlWithOverflow x y =>'
    return one(line, f'  | {free} => true\n' + line.replace(f' | {arm}', ''), f'reg.class.use.{kind}')


def clear_not(arm, kind):
    """The constants ARM count as naming every local (`clearOf`)."""
    line = '  | .float .. | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => true\n'
    return one(line, line.replace(f' | {arm}', '') + f'  | {arm} => false\n',
               f'copy.class.beside.{kind} reg.class.beside.{kind}')


# The payload branch of `try` and `try_ptr`, and one that runs the error body.
TRY_PAYLOAD = '    | .errOk x => execBody c rest (env.set i.id i.ty x)\n'
TRY_ERROR = '    | .errOk _ => execBody c errBody.toList env\n'
# The payload arm of an error union constant after its error arm: an operand's, and an aggregate's part.
ERR_CONST = '  | .errUnionErr t n => if errUnionIn f t n then pure (.errErr n) else stuck\n'
ERR_CONST_ANY = '  | .errUnionErr _ n => if true then pure (.errErr n) else stuck\n'
OK_CONST = '  | .errUnionOk t v => if isErrorUnion f t then do pure (.errOk (← {} f v)) else stuck\n'
# The `@memmove`/`@memcpy` choice of the bulk-copy arm.
MOVE_OR_COPY = ('if move then do Zig.checkCopyLen n (sn.getD n); Zig.memmove size da sa dp sp n\n'
                '      else Zig.memcpy size da sa dp sp n (sn.getD n)')


# name -> edits of Sem.lean (each anchor occurs once), the SemArms checks that must fail, and for
# some the committed certificate theorems that must fail too. The names are the designated
# mutants of assurance/mutation-map.json (V01).
# The null tests of an optional operand (`is_non_null`, `is_null`).
IS_SOME = 'pure (.bool (← (← operand f env a).optIsSome (ptrOpt f ((operandTy env a).getD 0)))) else stuck'
IS_NULL = 'pure (.bool (!(← (← operand f env a).optIsSome (ptrOpt f ((operandTy env a).getD 0))))) else stuck'

SEM = {
    # Integer arithmetic: each arm of `arithFn` (operation x overflow mode) and `intBin`.
    'arith-add-checked-wraps': arith('add', 'checked', 'pure (Zig.addWrap a b)', 'arith.add.checked.overflow',
                                     ('Pointers', ['addTo_step', 'delay_step'])),
    'arith-add-unchecked-panics': arith('add', 'unchecked', 'Zig.add s a b', 'arith.add.unchecked.overflow'),
    'arith-add-wrap-saturates': arith('add', 'wrap', 'pure (Zig.addSat s a b)', 'arith.add.wrap'),
    'arith-add-sat-wraps': arith('add', 'sat', 'pure (Zig.addWrap a b)', 'arith.add.sat',
                                 ('Basic', ['clampAdd_step'])),
    'arith-sub-checked-wraps': arith('sub', 'checked', 'pure (Zig.subWrap a b)', 'arith.sub.checked.overflow'),
    'arith-sub-unchecked-panics': arith('sub', 'unchecked', 'Zig.sub s a b', 'arith.sub.unchecked.overflow'),
    'arith-sub-wrap-saturates': arith('sub', 'wrap', 'pure (Zig.subSat s a b)', 'arith.sub.wrap'),
    'arith-sub-sat-wraps': arith('sub', 'sat', 'pure (Zig.subWrap a b)', 'arith.sub.sat'),
    'arith-mul-checked-wraps': arith('mul', 'checked', 'pure (Zig.mulWrap a b)', 'arith.mul.checked.overflow',
                                     ('Basic', ['scale_step'])),
    'arith-mul-unchecked-panics': arith('mul', 'unchecked', 'Zig.mul s a b', 'arith.mul.unchecked.overflow'),
    'arith-mul-wrap-saturates': arith('mul', 'wrap', 'pure (Zig.mulSat s a b)', 'arith.mul.wrap'),
    'arith-mul-sat-wraps': arith('mul', 'sat', 'pure (Zig.mulWrap a b)', 'arith.mul.sat'),
    'intbin-operands-swapped': one('    let r ← k s w x y\n', '    let r ← k s w y x\n',
                                   'arith.sub.checked arith.sub.wrap div.trunc div.rem',
                                   ('Basic', ['absDiff_step', 'tardiness_step'])),
    'intbin-signedness-flipped': one('    let r ← k s w x y\n', '    let r ← k (!s) w x y\n',
                                     'arith.add.signed arith.add.signed.overflow div.trunc.unsigned '
                                     'minmax.max.signed'),
    # Division and remainder: each arm of `divFn`; `min`/`max`.
    'div-trunc-floors': table('divTrunc', 'Zig.divTrunc s a b', 'Zig.divFloor s a b', 'div.trunc.neg'),
    'div-floor-truncates': table('divFloor', 'Zig.divFloor s a b', 'Zig.divTrunc s a b', 'div.floor.neg'),
    'div-exact-truncates': table('divExact', 'Zig.divExact s a b', 'Zig.divTrunc s a b', 'div.exact.remainder'),
    'div-rem-as-mod': table('rem', 'Zig.rem s a b', 'Zig.mod s a b', 'div.rem.neg', ('Vectors', ['sRem_step'])),
    'div-mod-as-rem': table('mod', 'Zig.mod s a b', 'Zig.rem s a b', 'div.mod.neg', ('Vectors', ['sMod_step'])),
    'div-ceil-floors': table('divCeil', 'Zig.divCeil s a b', 'Zig.divFloor s a b', 'div.ceil div.ceil.neg'),
    'minmax-swapped': one('pure (if isMax then Zig.max s x y else Zig.min s x y)',
                          'pure (if isMax then Zig.min s x y else Zig.max s x y)', 'minmax.max minmax.min'),
    # Bit and boolean operations.
    'bit-and-as-or': table('and', 'a &&& b', 'a ||| b', 'bit.and'),
    'bit-or-as-xor': table('or', 'a ||| b', 'a ^^^ b', 'bit.or'),
    'bit-xor-as-or': table('xor', 'a ^^^ b', 'a ||| b', 'bit.xor'),
    'bit-bool-and-as-or': one('| .and => x && y | .or', '| .and => x || y | .or', 'bit.and.bool'),
    'bit-bool-or-as-and': one('| .or => x || y | .xor', '| .or => x && y | .xor', 'bit.or.bool'),
    'bit-bool-xor-as-or': one('| .xor => x ^^ y))', '| .xor => x || y))', 'bit.xor.bool'),
    'not-bool-identity': one('    | .bool => do pure (.bool (!(← (← operand f env a).asBool)))',
                             '    | .bool => do pure (.bool (← (← operand f env a).asBool))', 'not.bool'),
    'not-int-identity': one('pure (.int s w (~~~(← (← operand f env a).asInt w)))',
                            'pure (.int s w (← (← operand f env a).asInt w))', 'not.int'),
    'bool-and-as-or': one('    pure (.bool (x && y))\n', '    pure (.bool (x || y))\n', 'bool.and'),
    'bool-or-as-and': one('    pure (.bool (x || y))\n', '    pure (.bool (x && y))\n', 'bool.or'),
    # Shifts, bit counts, bit permutations, integer `@abs` and the overflow builtins: each arm of
    # `shiftFn`, `countFn`, `permuteFn` and `overflowFn`, the count (`Value.withCount`) and the pair.
    'shift-shl-count-unchecked': table('shl', 'Zig.shlChk a b', 'pure (Zig.shl a b)', 'shift.shl.count'),
    'shift-shr-count-unchecked': table('shr', 'Zig.shrChk s a b', 'pure (Zig.shr s a b)',
                                       'shift.shr.count vec.shift.count'),
    'shift-shr-logical': table('shr', 'Zig.shrChk s a b', 'Zig.shrChk false a b', 'shift.shr.signed'),
    'shift-shl-sat-truncates': table('shlSat', 'pure (Zig.shlSat s a b)', 'Zig.shlChk a b',
                                     'shift.shlSat.clamp shift.shlSat.signed shift.shlSat.count'),
    'shift-shl-sat-unsigned': table('shlSat', 'pure (Zig.shlSat s a b)', 'pure (Zig.shlSat false a b)',
                                    'shift.shlSat.signed'),
    'shift-shl-exact-truncates': table('shlExact', 'Zig.shlExact s a b', 'Zig.shlChk a b',
                                       'shift.shlExact.lost shift.shlExact.sign'),
    'shift-shl-exact-unsigned': table('shlExact', 'Zig.shlExact s a b', 'Zig.shlExact false a b',
                                      'shift.shlExact.sign shift.shlExact.signed'),
    'shift-shr-exact-truncates': table('shrExact', 'Zig.shrExact s a b', 'Zig.shrChk s a b', 'shift.shrExact.lost'),
    'shift-shr-exact-unsigned': table('shrExact', 'Zig.shrExact s a b', 'Zig.shrExact false a b',
                                      'shift.shrExact.signed'),
    'shift-count-negative': one('  | .int s _ b => if s && b.msb then stuck else k b\n',
                                '  | .int _ _ b => k b\n', 'shift.count.negative'),
    'shift-count-unsigned-only': one('  | .int s _ b => if s && b.msb then stuck else k b\n',
                                     '  | .int s _ b => if s then stuck else k b\n', 'shift.count.signed'),
    'count-clz-as-ctz': table('clz', 'Zig.clz m a', 'Zig.ctz m a', 'count.clz count.clz.odd vec.count.clz'),
    'count-ctz-as-clz': table('ctz', 'Zig.ctz m a', 'Zig.clz m a', 'count.ctz'),
    'count-pop-as-clz': table('popcount', 'Zig.popcount m a', 'Zig.clz m a', 'count.pop count.pop.signed'),
    'permute-byte-swap-as-bits': table('byteSwap', 'if w % 8 = 0 then pure (Zig.byteSwap a) else stuck',
                                       'if w % 8 = 0 then pure (Zig.bitReverse a) else stuck',
                                       'permute.byteSwap permute.byteSwap.16'),
    'permute-byte-swap-any-width': table('byteSwap', 'if w % 8 = 0 then pure (Zig.byteSwap a) else stuck',
                                         'pure (Zig.byteSwap a)', 'permute.byteSwap.bits'),
    'permute-bit-reverse-identity': table('bitReverse', 'pure (Zig.bitReverse a)', 'pure a',
                                          'permute.bitReverse permute.bitReverse.signed vec.permute.bitReverse'),
    'abs-int-identity': one('(.int s\' w (Zig.absInt s (← (← operand f env a).asInt w)))',
                            '(.int s\' w (Zig.absInt (s && !s) (← (← operand f env a).asInt w)))',
                            'abs.int vec.abs'),
    'abs-int-operand-sign-lost': one('(.int s\' w (Zig.absInt s (← (← operand f env a).asInt w)))',
                                     '(.int s\' w (Zig.absInt (s || !s) (← (← operand f env a).asInt w)))',
                                     'abs.int.unsigned'),
    'overflow-add-unsigned': table('add', 'Zig.addWithOverflow s a b', 'Zig.addWithOverflow false a b',
                                   'overflow.add.signed overflow.add.signed.fits'),
    'overflow-sub-unsigned': table('sub', 'Zig.subWithOverflow s a b', 'Zig.subWithOverflow false a b',
                                   'overflow.sub.signed'),
    'overflow-sub-swapped': table('sub', 'Zig.subWithOverflow s a b', 'Zig.subWithOverflow s b a',
                                  'overflow.sub overflow.sub.wraps'),
    'overflow-mul-unsigned': table('mul', 'Zig.mulWithOverflow s a b', 'Zig.mulWithOverflow false a b',
                                   'vec.overflow.mul.signed'),
    'overflow-shl-unsigned': one('b.withCount (Zig.shlWithOverflow s x)', 'b.withCount (Zig.shlWithOverflow false x)',
                                 'overflow.shl.sign'),
    'overflow-pair-swapped': one('    pure (.ofList [p.1, p.2])\n', '    pure (.ofList [p.2, p.1])\n',
                                 'overflow.add overflow.flag overflow.shl'),
    'overflow-lanes-swapped': one('(.ofList [.ofList (rs.map (·.1)), .ofList (rs.map (·.2))])',
                                  '(.ofList [.ofList (rs.map (·.2)), .ofList (rs.map (·.1))])',
                                  'vec.overflow.add vec.overflow.shl'),
    'overflow-flag-any-width': one('      | some (s, w), some (false, 1) => some (none, s, w)\n',
                                   '      | some (s, w), some _ => some (none, s, w)\n', 'overflow.type.flag.width'),
    'overflow-lengths-unchecked': one('if n = m then some (some n, s, w) else none', 'some (some n, s, w)',
                                      'overflow.type.length'),
    # What takes a local's address (`regUse`).
    'reg-use-shift': reg_use('.shift _ x y', '.shift ..', 'shift'),
    'reg-use-overflow': reg_use('.withOverflow _ x y', '.withOverflow ..', 'overflow'),
    'reg-use-shl-overflow': one('| .shlWithOverflow x y => clearOf a x && clearOf a y\n',
                                '=> clearOf a x && clearOf a y\n  | .shlWithOverflow .. => true\n',
                                'reg.class.use.shl.overflow'),
    'reg-use-count': one('  | .countBits _ x | .permuteBits _ x => clearOf a x\n',
                         '  | .countBits .. => true\n  | .permuteBits _ x => clearOf a x\n', 'reg.class.use.count'),
    'reg-use-permute': one('  | .countBits _ x | .permuteBits _ x => clearOf a x\n',
                           '  | .countBits _ x => clearOf a x\n  | .permuteBits .. => true\n', 'reg.class.use.permute'),
    # Comparisons: each arm of `cmpFn`, the `bool` arms and the pointer arms of `evalMem`.
    'cmp-lt-as-le': table('lt', 'Zig.lt s a b', 'Zig.le s a b', 'cmp.lt.equal', ('Basic', ['sum_loop7_body'])),
    'cmp-le-as-lt': table('le', 'Zig.le s a b', 'Zig.lt s a b', 'cmp.le.equal'),
    'cmp-gt-as-ge': table('gt', 'Zig.gt s a b', 'Zig.ge s a b', 'cmp.gt.equal'),
    'cmp-ge-as-gt': table('ge', 'Zig.ge s a b', 'Zig.gt s a b', 'cmp.ge.equal'),
    'cmp-eq-as-ne': table('eq', 'a == b', 'a != b', 'cmp.eq.equal cmp.eq.less',
                          ('Recursion', ['fact_step', 'isEven_step'])),
    'cmp-ne-as-eq': table('ne', 'a != b', 'a == b', 'cmp.ne.equal cmp.ne.less'),
    'cmp-bool-eq-as-ne': one('      | .eq => do pure (.bool (x == (← (← operand f env b).asBool)))',
                             '      | .eq => do pure (.bool (x != (← (← operand f env b).asBool)))',
                             'cmp.bool.eq cmp.bool.eq.differ'),
    'cmp-bool-ne-as-eq': one('      | .ne => do pure (.bool (x != (← (← operand f env b).asBool)))',
                             '      | .ne => do pure (.bool (x == (← (← operand f env b).asBool)))',
                             'cmp.bool.ne cmp.bool.ne.same'),
    'cmp-ptr-eq-as-ne': one('      | .eq => do pure (.bool (← Zig.ptrEqAddr p q))',
                            '      | .eq => do pure (.bool (!(← Zig.ptrEqAddr p q)))',
                            'cmp.ptr.eq.same cmp.ptr.eq.differ', ('Pointers', ['same_step'])),
    'cmp-ptr-ne-as-eq': one('      | .ne => do pure (.bool (!(← Zig.ptrEqAddr p q)))',
                            '      | .ne => do pure (.bool (← Zig.ptrEqAddr p q))',
                            'cmp.ptr.ne.same cmp.ptr.ne.differ'),
    'cmp-ptr-lt-as-le': one('      | .lt => do pure (.bool (← Zig.ptrLt p q))',
                            '      | .lt => do pure (.bool (← Zig.ptrLe p q))', 'cmp.ptr.lt.equal'),
    'cmp-ptr-le-as-lt': one('      | .le => do pure (.bool (← Zig.ptrLe p q))',
                            '      | .le => do pure (.bool (← Zig.ptrLt p q))', 'cmp.ptr.le.equal'),
    'cmp-ptr-gt-operands-swapped': one('      | .gt => do pure (.bool (← Zig.ptrLt q p))',
                                       '      | .gt => do pure (.bool (← Zig.ptrLt p q))',
                                       'cmp.ptr.gt.less cmp.ptr.gt.greater'),
    'cmp-ptr-ge-operands-swapped': one('      | .ge => do pure (.bool (← Zig.ptrLe q p))',
                                       '      | .ge => do pure (.bool (← Zig.ptrLe p q))',
                                       'cmp.ptr.ge.less cmp.ptr.ge.greater'),
    # Casts.
    'intcast-unchecked': one('pure (.int s₂ m (← Zig.intCast s₁ s₂ m x safe))', 'pure (.int s₂ m (Zig.trunc m x))',
                             'cast.int.overflow cast.int.unsafe.overflow cast.int.negative',
                             ('Basic', ['scale_step'])),
    'intcast-always-safe': one('pure (.int s₂ m (← Zig.intCast s₁ s₂ m x safe))',
                               'pure (.int s₂ m (← Zig.intCast s₁ s₂ m x true))', 'cast.int.unsafe.overflow'),
    'intcast-signedness-swapped': one('pure (.int s₂ m (← Zig.intCast s₁ s₂ m x safe))',
                                      'pure (.int s₂ m (← Zig.intCast s₂ s₁ m x safe))',
                                      'cast.int.negative.widen'),
    'trunc-result-signedness': one('      | .int _ _ x => pure (.int s₂ m (Zig.trunc m x))',
                                   '      | .int _ _ x => pure (.int (!s₂) m (Zig.trunc m x))',
                                   'cast.trunc cast.trunc.signed'),
    'bitcast-result-signedness': one('    | some (s, w), _ => do pure (.int s w (← (← operand f env a).bitsOf w))',
                                     '    | some (s, w), _ => do pure (.int (!s) w (← (← operand f env a).bitsOf w))',
                                     'cast.bitcast cast.bitcast.unsigned enum.bitcast.to.int'),
    # Enums: a value is its tag (`enumTag?`, `enumCast`, `Value.named`, `enumEnc`).
    'enum-cast-unchecked': one('(if (if exhaustive then fields.any (·.2 == v) else Zig.val s (litBV w v) == v) then',
                               '(if true then',
                               'enum.from.int.unnamed enum.from.int.unsafe enum.from.int.open.range '
                               'enum.bitcast.unnamed'),
    'enum-cast-exhaustive-as-open': one('(if (if exhaustive then fields.any (·.2 == v) else',
                                        '(if (if false then fields.any (·.2 == v) else',
                                        'enum.from.int.unnamed enum.from.int.unsafe'),
    'enum-cast-always-safe': one('      some (.int s w (litBV w v)) else none) safe', '      some (.int s w (litBV w v)) else none) true',
                                 'enum.from.int.unsafe enum.bitcast.unnamed.unsafe'),
    'enum-intcast-by-bits': one('      | .int s₁ _ x => enumCast f i.ty safe (Zig.val s₁ x)',
                                '      | .int s₁ _ x => enumCast f i.ty safe (Zig.val true x)',
                                'enum.from.int.value'),
    'enum-bitcast-source-signedness': one(
        '    | none, some (s, w) => do enumCast f i.ty safe (Zig.val s (← (← operand f env a).asInt w))',
        '    | none, some (s, w) => do enumCast f i.ty safe (Zig.val false (← (← operand f env a).asInt w))',
        'enum.bitcast.from.int'),
    'enum-arg-unnamed': one('  | .enum _ _ exhaustive fields, w@(.int ..) => !exhaustive || w.named fields',
                            '  | .enum _ _ exhaustive fields, w@(.int ..) => true',
                            'enum.arg.unnamed'),
    'enum-arg-tag-unchecked': one('    | some ty@(.enum _ tag _ _), w => f.types[tag]?.any (valOk · w) && valOk ty w',
                                  '    | some ty@(.enum _ tag _ _), w => valOk ty w',
                                  'enum.arg.tag.type'),
    'enum-named-negated': one('      pure (.bool (v.named fields))', '      pure (.bool (!v.named fields))',
                              'enum.named enum.named.not enum.named.exhaustive'),
    'enum-mem-unnamed-loads': one('    if !exhaustive || (Value.int s w x).named fields then pure (.int s w x)',
                                  '    if true then pure (.int s w x)',
                                  'enum.mem.unnamed'),
    'enum-const-unsigned': one('    | some (s, w) => pure (.int s w (litBV w n))\n    | none => stuck',
                               '    | some (_, w) => pure (.int false w (litBV w n))\n    | none => stuck',
                               'enum.const'),
    'enum-const-agg-stuck': one('  | v@(.enumTag ..) => constVal f v\n', '  | .enumTag .. => stuck\n', 'enum.const.agg'),
    'ptr-bitcast-untyped': one('    if f.ptrTy i.ty || f.volatileTy i.ty then\n      match castAlign?',
                               '    if true then\n      match castAlign?',
                               'cast.bitcast cast.bitcast.unsigned'),
    # Pointers and addresses (`addrOf`, `ptrOfAddr`, `alignTo`, `usizeOf?`).
    'addr-of-offset-only': one('  | .w64 => do pure (.int false 64 (BitVec.ofInt 64 (← Zig.ptrAddr p)))',
                               '  | .w64 => do pure (.int false 64 (BitVec.ofInt 64 p.off))',
                               'addr.of.ptr addr.of.ptr.dangling'),
    'addr-of-w32-unchecked': one('  | .w32 => do pure (.int false 32 (← Zig.ptrAddrOf .w32 p))',
                                 '  | .w32 => do pure (.int false 32 (BitVec.ofInt 32 (← Zig.ptrAddr p)))',
                                 'addr.of.ptr.w32.wide'),
    'usize-any-width': one('    if w = 64 ∧ f.dialect.ptrBytes = 8 then some .w64',
                           '    if f.dialect.ptrBytes = 8 then some .w64', 'addr.of.ptr.width'),
    'ptr-from-int-unchecked': one('  Zig.checkAddr align true n\n', '  pure ()\n',
                                  'addr.to.ptr.null addr.to.ptr.misaligned'),
    'ptr-from-int-nullable': one('  Zig.checkAddr align true n\n', '  Zig.checkAddr align false n\n',
                                 'addr.to.ptr.null'),
    'ptr-from-int-no-provenance': one('  pure (.ptr (← Zig.ptrFromAddr n))', '  pure (.ptr ⟨none, n⟩)',
                                      'addr.to.ptr addr.round.trip'),
    'ptr-from-int-of-constant': one('        | none, some w => do', '        | _, some w => do',
                                    'addr.to.ptr.const'),
    'align-cast-unchecked': one('  if a < b then Zig.checkAlign b q', '  if b < a then Zig.checkAlign b q',
                                'addr.align.cast.misaligned'),
    'align-cast-always': one('  if a < b then Zig.checkAlign b q', '  if true then Zig.checkAlign b q',
                             'addr.align.cast.looser'),
    # Floats (`Value.float`, the float arms and their `Zig.Float` selections).
    'float-add-as-sub': one('  | .add => pure (Zig.Float.add a b)', '  | .add => pure (Zig.Float.sub a b)', 'float.add'),
    'float-mul-as-add': one('else Zig.Float.mul a b)\n', 'else Zig.Float.add a b)\n', 'float.mul'),
    'float-arith-as-int': one('    | some fmt => floatBin f env fmt a b (floatArith f op)',
                              '    | some _ => stuck', 'float.add float.sub float.mul'),
    'float-max-unguarded': one('  if isMax then Zig.Float.maxChk a b else Zig.Float.minChk a b',
                               '  pure (if isMax then Zig.Float.max a b else Zig.Float.min a b)',
                               'float.max.zeros vec.float.max.zeros vec.float.reduce.max.zeros'),
    'float-div-as-mul': one('    | some fmt => floatBin f env fmt a b (floatDivide f)',
                            '    | some fmt => floatBin f env fmt a b fun x y => pure (Zig.Float.mul x y)',
                            'float.div float.div.zero'),
    'float-muladd-unfused': one('    else chk (floatRt f) a b c\n',
                                '    else pure (Zig.Float.add (Zig.Float.mul a b) c)\n', 'float.muladd'),
    'float-muladd-f16-via-f32': one('  match f.dialect.mulAddRoutes? fmt.width with',
                                    '  match { f.dialect with version := .v0_16_0 }.mulAddRoutes? fmt.width with',
                                    'float.muladd.f16.f64'),
    # The routes (`Dialect.severalRoutes`, `Dialect.mulAddRoutes?`): the helper alone.
    'float-muladd-first-route': one('  | some (first, others) => Zig.Float.fmaRoutes (route first) (others.map route) a b c',
                                    '  | some (first, _) => route first a b c',
                                    'float.muladd.f16.either float.routes.muladd.f64 float.routes.muladd.f80 '
                                    'float.routes.muladd.f16'),
    'float-one-route': one('  f.dialect.severalRoutes op fmt.width\n', '  false\n',
                           'float.routes.mul.f128 float.routes.div.f128 float.routes.div.exact.f128 '
                           'float.routes.unrecorded float.routes.rem.f80 float.routes.mod.f80 '
                           'float.routes.floor.f80 float.routes.ceil.f80 float.routes.conv.f80 '
                           'float.routes.conv.f128 float.routes.sqrt.f128'),
    'float-every-op-several-routes': one('  f.dialect.severalRoutes op fmt.width\n', '  true\n',
                                         'float.rt.mul.f128 float.rt.div.f128.flush float.routes.rem.f80.self '
                                         'float.routes.conv.f80.self float.sqrt.f128.legacy'),
    'float-neg-identity': one('    | some fmt => do pure (.float fmt (Zig.Float.neg (← (← operand f env a).asFloat fmt)))',
                              '    | some fmt => do pure (.float fmt (← (← operand f env a).asFloat fmt))',
                              'float.neg float.neg.nan'),
    'float-abs-identity': one('    | some fmt => do pure (.float fmt (Zig.Float.abs (← (← operand f env a).asFloat fmt)))',
                              '    | some fmt => do pure (.float fmt (← (← operand f env a).asFloat fmt))',
                              'float.abs'),
    'float-sqrt-legacy-ignored': one('    if f.dialect.version.compilerRt == .legacy then legacy .f128',
                                     '    if false then legacy .f128',
                                     'float.sqrt.f128.legacy'),
    'float-floor-as-ceil': one('else Zig.Float.floorChk x\n', 'else Zig.Float.ceilChk x\n',
                               'float.floor'),
    'float-conv-unguarded': one('else Zig.Float.convChk fmt₂ x\n', 'else pure (Zig.Float.conv fmt₂ x)\n',
                                'float.conv.f80.pseudo'),
    'float-from-int-unsigned': one('      | .int s _ x => pure (.float fmt (Zig.Float.ofInt fmt s x))',
                                   '      | .int _ _ x => pure (.float fmt (Zig.Float.ofInt fmt false x))',
                                   'float.from.int.signed'),
    'int-from-float-unsafe': one('(Zig.Float.toInt s n safe x)', '(Zig.Float.toInt s n false x)',
                                 'float.to.int.overflow'),
    'float-cmp-lt-as-le': one('  | .lt => Zig.Float.lt a b', '  | .lt => Zig.Float.le a b',
                              'float.cmp.lt.equal'),
    'float-cmp-ne-ordered': one('  | .ne => Zig.Float.ne a b', '  | .ne => Zig.Float.lt a b || Zig.Float.gt a b',
                                'float.cmp.nan.ne'),
    'float-bitcast-nan-bits': one('do pure ((← Zig.Float.toBits? x).cast h)', 'do pure (x.bits.cast h)',
                                  'float.bitcast.nan'),
    'float-soft-f80-dropped': one('  if f.dialect.floatRules == .aarch64 then\n    Zig.Float.softF80Chk',
                                  '  if false then\n    Zig.Float.softF80Chk', 'float.f80.unnormal.aarch64'),
    'float-enc-capped': one('  if layoutOf f t == some (e.size, e.align) then some (encVia e (.float fmt)',
                            '  if true then some (encVia e (.float fmt)', 'float.mem.capped'),
    'float-const-zero': one('    | some fmt => pure (.float fmt (Zig.Float.ofBits (BitVec.ofNat fmt.width bits)))',
                            '    | some fmt => pure (.float fmt (Zig.Float.ofBits 0))', 'float.const float.const.opt'),
    'float-arg-any-format': one('  | .float n, .float fmt _ => floatFmt? n == some fmt',
                                '  | .float _, .float _ _ => true', 'float.arg.format'),
    # The division family on floats.
    'float-div-trunc-as-floor': one('  | .divTrunc => rounded Zig.Float.trunc', '  | .divTrunc => rounded Zig.Float.floor',
                                    'float.div.trunc.negative float.div.trunc.zero.sign'),
    'float-div-ceil-as-trunc': one('  | .divCeil => rounded Zig.Float.ceil', '  | .divCeil => rounded Zig.Float.trunc', 'float.div.ceil'),
    'float-div-exact-unchecked': one('    else Zig.Float.divExactChk a b (floatQuot f a b)',
                                     '    else pure (floatQuot f a b)',
                                     'float.div.exact.inexact float.div.exact.by.zero'),
    'float-div-exact-checked-as-unchecked': one('    else Zig.Float.divExactTrunc a b (floatQuot f a b)',
                                                '    else Zig.Float.divExactChk a b (floatQuot f a b)',
                                                'float.div.exact.checked.nan vec.float.div.exact.checked.nan'),
    'float-div-exact-checked-as-trunc': one('    else Zig.Float.divExactTrunc a b (floatQuot f a b)',
                                            '    else rounded Zig.Float.trunc',
                                            'float.div.exact.checked.inexact vec.float.div.exact.checked.inexact'),
    'float-div-trunc-as-exact': one('  | .divTrunc => rounded Zig.Float.trunc',
                                    '  | .divTrunc => Zig.Float.divExactTrunc a b (floatQuot f a b)',
                                    'float.div.trunc float.div.trunc.ceil.check.inexact'),
    'float-rem-unguarded': one('else Zig.Float.remChk a b\n', 'else pure (Zig.Float.rem a b)\n',
                               'float.rem.f80.unnormal'),
    'float-mod-self-as-llvm': one('if f.dialect.floatModLowering? == some .addOnce then', 'if false then',
                                  'float.mod.self'),
    'float-mod-as-rem': one('else Zig.Float.modChk a b\n', 'else Zig.Float.remChk a b\n',
                            'float.mod float.mod.f32'),
    # `--float-semantics compiler-rt` (`Dialect.floatSemantics`).
    'float-rt-ignored': one('def floatRt (f : Func) : Bool := f.dialect.floatSemantics == .compilerRt',
                            'def floatRt (f : Func) : Bool := false',
                            'float.rt.div.f128.flush float.rt.div.floor.f128.flush float.rt.trunc.f80.pseudo '
                            'float.rt.floor.f80.pseudo.legacy float.rt.mul.f128 float.rt.muladd.f128'),
    'float-rt-div-legacy-flush-dropped': one('    else if f.dialect.version.compilerRt == .legacy then Zig.Float.divRt a b',
                                             '    else if false then Zig.Float.divRt a b',
                                             'float.rt.div.f128.flush float.rt.div.floor.f128.flush'),
    'float-rt-round-any-version': one('  let rt (v : ZigVersion.CompilerRt) := floatRt f && fmt == .f80 && f.dialect.version.compilerRt == v',
                                      '  let rt (_ : ZigVersion.CompilerRt) := floatRt f && fmt == .f80',
                                      'float.rt.trunc.f80.pseudo.016'),
    'float-rt-muladd-ieee': one('    if !rt then Zig.Float.fmaChk a b c', '    if true then Zig.Float.fmaChk a b c',
                                'float.rt.muladd.f128'),
    # Optionals and error unions.
    'opt-nonnull-negated': one(IS_SOME.removesuffix(' else stuck'), IS_NULL.removesuffix(' else stuck'),
                               'opt.nonnull.some opt.nonnull.none'),
    'opt-null-not-negated': one(IS_NULL.removesuffix(' else stuck'), IS_SOME.removesuffix(' else stuck'),
                                'opt.null.some opt.null.none'),
    # The tests take an optional pointer or slice for one with a flag: they do not observe its address.
    'opt-null-undef-observed': dict(
        one(IS_SOME, '', 'opt.ptr.undef.null opt.ptr.undef.nonnull opt.slice.undef.null'),
        edits=[(arm, arm.replace('(ptrOpt f ((operandTy env a).getD 0))', 'false'))
                                       for arm in (IS_SOME.removesuffix(' else stuck'), IS_NULL.removesuffix(' else stuck'))]),
    'opt-payload-identity': one('      (← operand f env a).optGet else ',
                                '      pure (← operand f env a) else ', 'opt.payload'),
    'opt-wrap-untyped': guarded('wrapOptional', 'optTy f i.ty', 'opt.wrap.type'),
    'err-iserr-negated': one('pure (.bool (← (← operand f env a).errIsErr))\n',
                             'pure (.bool (!(← (← operand f env a).errIsErr)))\n',
                             'err.iserr.ok err.iserr.err'),
    'err-isnonerr-not-negated': one('pure (.bool (!(← (← operand f env a).errIsErr)))\n',
                                    'pure (.bool (← (← operand f env a).errIsErr))\n',
                                    'err.isnonerr.ok err.isnonerr.err', ('Errors', ['digitOrZero_step'])),
    'err-payload-as-code': one('      (← operand f env a).errGet else ',
                               '      (← operand f env a).errGetErr else ', 'err.payload'),
    'err-code-as-payload': one('      (← operand f env a).errGetErr else ',
                               '      (← operand f env a).errGet else ', 'err.code'),
    'err-wrap-payload-untyped': guarded('wrapErrPayload', 'isErrorUnion f i.ty', 'err.wrap.type'),
    'err-wrap-as-payload': one('then do (← operand f env a).errWrap else stuck',
                               'then do pure (.errOk (← operand f env a)) else stuck', 'err.wrap.err'),
    'const-error-unchecked': one(ERR_CONST + OK_CONST.format('constAgg').replace(' f v', ' f.noBody v'),
                                 ERR_CONST_ANY + OK_CONST.format('constAgg').replace(' f v', ' f.noBody v'),
                                 'const.errunion.unknown'),
    'const-agg-error-unchecked': one(ERR_CONST + OK_CONST.format('constAgg'),
                                     ERR_CONST_ANY + OK_CONST.format('constAgg'), 'mem.err.agg.const.unknown'),
    # Memory: loads and stores of blocks and register locals, fields, items.
    # Omitting the store preserves the read-only view by purity. An offset load still
    # reads in the same global block (InGlobals.add). Keep the view theorem checked so
    # the certificates have to reject the changed results themselves.
    'store-dropped': one('      storeAs f env q a v\n      pure .void', '      pure .void',
                         'mem.block mem.block.last.store mem.field.b', ('Pointers', ['swap_step']),
                         view_proof=[('memFree_bind (memFree_storeAs hg hq _ _ _ _) fun _ _ => memFree_pure trivial',
                                      'memFree_pure trivial')]),
    'store-undef-keeps-bytes': one('    | .int s w => storeUndefInt f s w p align', '    | .int _ _ => pure ()',
                                   'mem.block.store.undef'),
    'load-address-off-by-one': one('      loadAs f i.ty q a\n  -- Through a bit-pointer',
                                   '      loadAs f i.ty (q.add 1) a\n  -- Through a bit-pointer',
                                   'mem.block mem.field.a', ('Pointers', ['addTo_step']),
                                   view_proof=[('memFree_loadAs hg hq _ _', 'memFree_loadAs hg (hq.add 1) _ _')]),
    'field-offset-zero': one('    | some off => do pure (.ptr (← projectTo f ((operandTy env base).getD 0) i.ty q (·.add off)))',
                             '    | some _ => do pure (.ptr (← projectTo f ((operandTy env base).getD 0) i.ty q (·.add 0)))',
                             'mem.field.a mem.field.b', local=['evalMem_fieldPtr']),
    'ptr-add-sub-swapped': one('  else if sub then (·.elemSub size k) else (·.elem size k)',
                               '  else if sub then (·.elem size k) else (·.elemSub size k)', 'mem.ptr.add mem.ptr.sub'),
    'ptr-add-item-size-one': one('do pure (.ptr (← projectTo f t i.ty q (itemPtr f t sub size k)))',
                                 'do pure (.ptr (← projectTo f t i.ty q (itemPtr f t sub 1 k)))', 'mem.ptr.add.wide'),
    'elem-ptr-item-size-one': one('    | some (size, _), true => do pure (.ptr (← projectTo f t i.ty base (itemPtr f t false size k)))',
                                  '    | some (_, _), true => do pure (.ptr (← projectTo f t i.ty base (itemPtr f t false 1 k)))',
                                  'mem.elem.ptr.wide'),
    'elem-ptr-slice-bounds-dropped': one('      checkSliceIndex f t s.len k\n      pure s.ptr', '      pure s.ptr',
                                         'mem.elem.ptr.slice.bounds'),
    'elem-ptr-array-bounds-dropped': one('      checkCount f t k\n      pure q', '      pure q',
                                         'mem.elem.ptr.array.bounds'),
    'elem-val-item-size-one': one('    | some (size, align) => do\n      checkCount f ((operandTy env p).getD 0) k\n'
                                  '      loadAs f i.ty (itemPtr f ((operandTy env p).getD 0) false size k q) align',
                                  '    | some (_, align) => do\n      checkCount f ((operandTy env p).getD 0) k\n'
                                  '      loadAs f i.ty (itemPtr f ((operandTy env p).getD 0) false 1 k q) align', 'mem.elem.val.wide'),
    'elem-val-array-bounds-dropped': one('      checkCount f ((operandTy env p).getD 0) k\n', '',
                                         'mem.elem.val.array.bounds mem.elem.val.sentinel.bounds'),
    'array-sentinel-not-an-item': one(
        'if sentinel then Zig.checkSentinelIndex (BitVec.ofNat 64 n) k else Zig.checkIndex (BitVec.ofNat 64 n) k',
        'if sentinel then Zig.checkIndex (BitVec.ofNat 64 n) k else Zig.checkSentinelIndex (BitVec.ofNat 64 n) k',
        'mem.elem.val.sentinel mem.elem.val.array.bounds'),
    'slice-elem-bounds-dropped': one('      checkSliceIndex f ((operandTy env sv).getD 0) s.len k\n'
                                     '      loadAs f i.ty (s.ptr.elem size k) align',
                                     '      loadAs f i.ty (s.ptr.elem size k) align', 'mem.slice.elem.len'),
    'slice-sentinel-not-an-item': one('  if f.sentinelTy t then Zig.checkSentinelIndex len k else Zig.checkIndex len k',
                                      '  Zig.checkIndex len k',
                                      'slice.sentinel.elem slice.sentinel.elem.ptr name.tag.sentinel'),
    'slice-sentinel-always-an-item': one(
        '  if f.sentinelTy t then Zig.checkSentinelIndex len k else Zig.checkIndex len k',
        '  Zig.checkSentinelIndex len k', 'mem.slice.elem.len slice.sentinel.cast.bounds'),
    'slice-len-untyped': one('    if intTy? f i.ty == some (false, 64) then do', '    if true then do',
                             'mem.slice.len.type'),
    'slice-ptr-untyped': one('    if f.ptrTy i.ty && (!(operandTy env sv).any f.nullable || f.nullable i.ty) then do\n',
                             '    if !(operandTy env sv).any f.nullable || f.nullable i.ty then do\n',
                             'mem.slice.ptr.type'),
    'slice-ptr-allowzero-as-plain': one(
        '    if f.ptrTy i.ty && (!(operandTy env sv).any f.nullable || f.nullable i.ty) then do\n',
        '    if f.ptrTy i.ty then do\n', 'null.slice.ptr.plain'),
    'slice-view-ignored': one('    match c.view k with\n', '    match (none : Option (Array Value)) with\n',
                              'mem.slice.view'),
    'cell-undefined-reads-void': one('match (c.getD .undef).part f.dialect.ptrBytes path with', 'match (c.getD .void).part f.dialect.ptrBytes path with',
                                     'mem.cell.undefined mem.cell.store.undef'),
    'cell-store-undef-stores-void': one('  | .undef _ => pure none\n  | v => some <$> operand f env v',
                                        '  | .undef _ => pure (some .void)\n  | v => some <$> operand f env v',
                                        'mem.cell.store.undef'),
    'cell-read-untyped': one('    if valOk (tyOf f t) w then pure w\n', '    if true then pure w\n',
                             'mem.cell.type'),
    # A register local by its fields (`cellPtr`): the class, the part read and the part written.
    # (`notUse_inst` states the same test.)
    'cell-path-escape-unseen': both([('(partStep u f a t i && onlyUses u f n i.id i.ty)', 'partStep u f a t i'),
                                     ('= true then onlyUses u f n id ty else false)', '= true then true else false)')],
                                    'reg.class.path.escapes reg.class.path.stored'),
    'copy-path-reads-first': one('| some c => do pure (.ref c (← StateT.lift (copyPart f t idx v)))',
                                 '| some c => do pure (.ref c (← StateT.lift (copyPart f t 0 v)))', 'copy.path.second'),
    'cell-path-field-type-unchecked': one('.filter fun c => pointee? f rt == some c', '.filter fun _ => true',
                                          'reg.class.path.type'),
    'cell-path-offset-unchecked': one('decide (b ≤ a) && off % b == 0', 'decide (b ≤ a)',
                                      'reg.class.path.align.offset'),
    'cell-path-reads-whole': one('((v.items?).bind (·[k]?)).bind (Value.part ptrBytes path)', '((v.items?).bind (·[0]?)).bind (Value.part ptrBytes path)',
                                 'mem.path.b mem.path.c'),
    'cell-path-writes-first': one('.ofList (vs.set k u)', '.ofList (vs.set 0 u)', 'mem.path.b path.whole'),
    'cell-path-partial-stuck': one('if w.undefBits f.noBody (f.types.size + 1) t then throw .unspecified else stuck', 'stuck',
                                   'path.unset path.unset.field path.undef.field ret.load.path.undefined'),
    # A part without bits, to which Sema emits no store (`Value.withUnits`): the part itself, then one inside another.
    'cell-unit-unset': one('.undef => (unitVal? f (n + 1) t).getD .undef', '.undef => .undef',
                           'unit.field.load.cell unit.field.ret.cell unit.deep.load.cell unit.deep.ret.cell'),
    'cell-unit-unspecified': one('|| (layoutOf f t).any fun (size, _) => size != 0', '|| true',
                                 'unit.packed.load.cell unit.packed.ret.cell'),
    'cell-unit-top-only': one('(List.zipWith (Value.withUnits f n) cs.toList vs)', '(List.zipWith (fun _ v => v) cs.toList vs)',
                              'unit.field.load.cell unit.deep.load.cell'),
    'alloc-all-register': one('    if regAlloc c.func i.id i.ty then do', '    if true then do',
                              'mem.block mem.field.a mem.frame.two'),
    'alloc-block-size-zero': one('    let p ← BodyMonad.mem (Zig.allocStack size align)',
                                 '    let p ← BodyMonad.mem (Zig.allocStack 0 align)', 'mem.block mem.field.c'),
    # A read-only copy: one weakened condition of its class per use kind, then its value.
    'copy-always-block': one('  if copyAlloc f i.id i.ty then some .refNew else', '  if false then some .refNew else',
                             'copy.value'),
    'copy-stores-any-number': one('  cntBody (givesCopy a) l == 1 &&', '  cntBody (givesCopy a) l != 0 &&',
                                  'copy.class.second.store'),
    'copy-store-not-needed': one('  cntBody (givesCopy a) l == 1 &&', '  cntBody (givesCopy a) l <= 1 &&',
                                 'copy.class.no.store'),
    'copy-store-constant': one('  | .store (.inst b) (.inst y) => b == a && y != a\n',
                               '  | .store (.inst b) y => b == a && clearOf a y\n', 'copy.class.store.constant'),
    'copy-store-itself': one('  | .store (.inst b) (.inst y) => b == a && y != a\n',
                             '  | .store (.inst b) (.inst _) => b == a\n', 'copy.class.store.itself'),
    'copy-uses-any': one(' && cntBody (notCopy f a pt) l == 0 &&', ' &&',
                         'copy.class.cast.address copy.class.pass.itself copy.class.return.itself'),
    'copy-cast-uses-any': one(' && cntBody (castUsed f a) l == 0', '',
                              'copy.class.pass copy.class.return copy.class.compare copy.block.compare'),
    'copy-load-itself': one('  | .load p => clearOf a p\n', '  | .load _ => true\n', 'copy.class.load.itself'),
    'copy-cast-mutable': one('    | .ptr _ true c, some d => c == d\n', '    | .ptr _ _ c, some d => c == d\n',
                             'copy.class.cast.mutable copy.block.struct'),
    'copy-cast-not-plain': one('  f.plainPtr t && alignedAt f pt t 0 &&', '  alignedAt f pt t 0 &&',
                               'copy.class.cast.volatile copy.class.cast.bits'),
    'copy-cast-align-any': one('decide (b ≤ a) && off % b == 0', 'off % b == 0',
                               'copy.class.cast.align copy.block.align reg.class.path.align.base'),
    'copy-alloc-not-plain': one('  f.plainPtr pt &&\n', '', 'copy.class.volatile'),
    'copy-cast-pointee-any': one('    | .ptr _ true c, some d => c == d\n', '    | .ptr _ true _, some _ => true\n',
                                 'copy.class.cast.pointee'),
    'copy-use-pass': read_use('.call ..', 'pass'),
    'copy-use-return': read_use('.ret _', 'return'),
    'copy-use-compare': read_use('.cmp ..', 'compare'),
    'copy-use-cast': read_use('.bitcast ..', 'cast'),
    'copy-use-item-pointer': read_use('.elemPtr ..', 'elemPtr'),
    'copy-use-item': read_use('.ptrElemVal ..', 'ptrElemVal'),
    'copy-use-field-pointer': read_use('.fieldPtr ..', 'fieldPtr'),
    'copy-use-wrap': read_use('.wrapOptional _', 'wrapOptional'),
    'copy-use-branch-value': read_use('.br ..', 'block.result copy.class.loop.result'),
    # Of a read-only copy (`readUse`). A register local may be an output (`regUse`; asm_mutations.py's `LOCALS`).
    'copy-use-asm-in': one('(outs.toList ++ ins.toList).all fun o => o.ref.all (clearOf b)',
                           'outs.toList.all fun o => o.ref.all (clearOf b)', 'copy.class.asm.in'),
    'copy-use-asm-out': one('(outs.toList ++ ins.toList).all fun o => o.ref.all (clearOf b)',
                            'ins.toList.all fun o => o.ref.all (clearOf b)', 'copy.class.asm.out'),
    # Of both: a block that names other values only.
    'copy-asm-is-use': both([
        ('(outs.toList ++ ins.toList).all fun o => o.ref.all (clearOf b)', '(outs.toList ++ ins.toList).all fun o => o.ref.isNone'),
        ('(placeUse a)) && ins.toList.all fun o => o.ref.all (clearOf a)', '(placeUse a)) && ins.toList.all fun o => o.ref.isNone')],
        'copy.class.asm.others reg.class.by.asm.in'),
    'copy-nav-is-use': one('  | .runtimeNavPtr _ | .retAddr => true\n',
                           '  | .retAddr => true\n  | .runtimeNavPtr _ => false\n', 'copy.class.nav'),
    'copy-ret-addr-is-use': one('  | .runtimeNavPtr _ | .retAddr => true\n',
                                '  | .runtimeNavPtr _ => true\n  | .retAddr => false\n', 'copy.class.retAddr'),
    # A constant that names the local in a part is a use of it, and no other constant is (`clearOf`).
    'clear-union-part': one('  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => clearOf a v\n',
                            '  | .optSome _ v | .errUnionOk _ v => clearOf a v\n  | .unionVal .. => true\n',
                            'copy.class.constant.tagged copy.class.constant.agg.deep reg.class.in.tagged'),
    'clear-aggregate-part': one('  | .agg _ ⟨elems⟩ => clearOfs a elems\n', '  | .agg _ _ => true\n',
                                'copy.class.constant.agg.first copy.class.constant.agg.last reg.class.in.agg.first'),
    'clear-aggregate-use': one('  | .agg _ ⟨elems⟩ => clearOfs a elems\n', '  | .agg _ _ => false\n',
                               'copy.class.beside.agg reg.class.beside.agg reg.agg.elsewhere copy.agg.elsewhere '
                               'mem.cell.agg.const'),
    'clear-aggregate-first': one('  | v :: vs => clearOf a v && clearOfs a vs\n', '  | v :: _ => clearOf a v\n',
                                 'copy.class.constant.agg.last reg.class.in.agg.last'),
    'clear-aggregate-rest': one('  | v :: vs => clearOf a v && clearOfs a vs\n', '  | _ :: vs => clearOfs a vs\n',
                                'copy.class.constant.agg.first reg.class.in.agg.first'),
    'clear-slice-pointer': one('  | .sliceConst _ p n => clearOf a p && clearOf a n\n',
                               '  | .sliceConst _ _ n => clearOf a n\n',
                               'copy.class.constant.slice.ptr reg.class.in.slice.ptr'),
    'clear-slice-length': one('  | .sliceConst _ p n => clearOf a p && clearOf a n\n',
                              '  | .sliceConst _ p _ => clearOf a p\n',
                              'copy.class.constant.slice.len reg.class.in.slice.len'),
    'clear-not-enum': clear_not('.enumTag ..', 'enum'),
    'clear-not-global': clear_not('.ptrConst ..', 'global'),
    'clear-not-ptr-null': clear_not('.ptrNull _', 'ptr.null'),
    'clear-not-ptr-other': clear_not('.ptrOther ..', 'ptr.other'),
    'clear-not-ptr-int': clear_not('.ptrInt ..', 'ptr.int'),
    'copy-use-ret-load': one('  | .retLoad x => clearOf b x\n', '', 'copy.class.retLoad'),
    'copy-use-stored': one('  | .store x y | .setUnionTag x y',
                           '  | .store x _ => clearOf b x\n  | .setUnionTag x y', 'copy.class.store.of'),
    'copy-use-stored-through': one('  | .store x y | .setUnionTag x y',
                                   '  | .store _ y => clearOf b y\n  | .setUnionTag x y',
                                   'copy.class.store.through copy.class.store.const'),
    'copy-use-atomic-load': one('  | .atomicLoad p _ => clearOf a p\n', '  | .atomicLoad .. => true\n',
                                'copy.class.atomicLoad reg.class.use.atomicLoad'),
    'copy-use-aggregate': one('  | .aggregateInit elems => elems.toList.all (clearOf a ·)\n',
                              '  | .aggregateInit _ => true\n', 'copy.class.aggregate reg.class.use.aggregate'),
    # `regUse` has a row for every operation: one that forgets an operand.
    'reg-use-bulk-any': one('.slice x y | .memset x y | .memcpy _ x y | .fastBin _ x y =>\n    clearOf a x && clearOf a y\n',
                            '.slice x y | .memcpy _ x y | .fastBin _ x y =>\n    clearOf a x && clearOf a y\n  | .memset .. => true\n',
                            'reg.class.use.memset'),
    # The pointer to the length of a copied slice (`lenPart?`): which ones the class has, then its value.
    'copy-len-block': one('(copyStep f a t i || sliceStep f a t i)', '(copyStep f a t i)',
                          # Read whole or by its length, the local is then a register with the same value.
                          'copy.class.len.value copy.class.len.value.32 copy.items'),
    'reg-len-in-class': one('def regUses : Uses := ⟨regUse, false, false⟩', 'def regUses : Uses := ⟨regUse, true, false⟩', 'reg.class.items'),
    # A register local read through a const pointer or the pointer to its length (`readStep`), and a `packed` one.
    'reg-const-block': one('    (!copyAlloc f a t && onlyUses valueUses f (f.types.size + 1) a t)\n', '    false\n',
                           'reg.const reg.const.path reg.len reg.class.const reg.class.len'),
    'reg-const-writes': both([('readStep f a t i && onlyUses u.reads f n i.id i.ty)', 'readStep f a t i && onlyUses u f n i.id i.ty)'),
                              ('= true then !onlyUses u.reads f n id ty\n', '= true then !onlyUses u f n id ty\n')],
                             'reg.class.const.path.stored reg.class.const.use.store.through reg.class.const.use.asm.out '
                             'reg.class.const.use.retLoad reg.class.len.stored'),
    'reg-const-escapes': both([('readStep f a t i && onlyUses u.reads f n i.id i.ty)', 'readStep f a t i)'),
                               ('= true then !onlyUses u.reads f n id ty\n', '= true then false\n')],
                              'reg.class.const.path.passed reg.class.const.use.pass reg.class.const.use.compare '
                              'reg.class.len.passed'),
    'reg-const-any-cast': one('(copyCast a i.op && f.plainPtr t && copyPtr f t i.ty) ||', '(copyCast a i.op && f.plainPtr t) ||',
                              'reg.class.const.mutable reg.class.const.volatile reg.class.const.pointee '
                              'reg.class.const.bits reg.class.const.align reg.class.const.address'),
    'reg-len-any-type': one('(slicePartOf a i.op == some true && (lenPart? f t i.ty).isSome)', '(slicePartOf a i.op == some true)',
                            'reg.class.len.narrow'),
    'cell-len-one': one('then some (lenVal ptrBytes s.len) else none', 'then some (lenVal ptrBytes 1) else none', 'reg.len reg.len.32'),
    'cell-len-width': one('then some (lenVal ptrBytes s.len) else none', 'then some (.int false 64 s.len) else none', 'reg.len.32'),
    'reg-packed-block': one('  | some (.struct _ _ fields) => some (fields.map (·.2))\n  | some (.tuple fields) => some fields\n',
                            '  | some (.struct _ layout fields) => if layout == "packed" then none else some (fields.map (·.2))\n'
                            '  | some (.tuple fields) => some fields\n', 'reg.packed reg.class.packed'),
    'reg-packed-offset-unchecked': one('(packedFieldOffset? f t idx rt).any (alignedAt f t rt) && (extHostSize?', '(extHostSize?',
                                       'reg.class.packed.offset'),
    # A local that `undefined` is stored to has its bytes (`valueUse`); the fields of a `packed` one only as a value.
    'reg-value-undef': one('  | .store p (.undef _) => clearOf a p\n', '', 'reg.class.packed.undef reg.class.packed.undef.field'),
    'reg-packed-in-place': one('(cellStep f a t i && (u.read || !toPacked f t))', '(cellStep f a t i)',
        'reg.class.packed.undef reg.class.packed.undef.field'),
    'reg-packed-padded': one(' && (extHostSize? f.dialect f.layouts rt).isNone\n', '\n', 'reg.class.packed.padded'),
    'copy-len-item-pointer': one('if b == a then some len else none', 'if b == a then some true else none',
                                 'copy.class.len.items.length'),
    'copy-len-width-any': one('filter fun c => intTy? f c == some (false, 8 * f.dialect.ptrBytes)', 'filter fun _ => true',
                              'copy.class.len.narrow copy.class.len.wide.32 copy.class.len.signed'),
    'copy-len-offset-unchecked': one('alignedAt f t rt f.dialect.ptrBytes', 'alignedAt f t rt 0',
                                     'copy.class.len.align.offset'),
    'copy-len-of-any': one('(fun s => f.sliceTy s && (ptrAlignOf f s).isSome)', '(fun _ => true)', 'copy.class.len.struct'),
    'copy-len-reads-one': one('then pure (.int false 32 (s.len.setWidth 32))', 'then pure (.int false 32 1)', 'copy.len.32'),
    # The pointer to its item pointer (`itemsPart?`): which ones the class has, then its value.
    'copy-items-offset-unchecked': one('if f.ptrTy t && f.ptrTy rt && alignedAt f t rt 0 then', 'if f.ptrTy t && f.ptrTy rt then',
                                       'copy.class.len.items.stricter'),
    'copy-items-any-pointee': one('pointee? f c == pointee? f s &&', 'true &&', 'copy.class.len.items.other'),
    'copy-items-any-align': one('ptrAlignOf f c == ptrAlignOf f s &&', 'true &&', 'copy.class.len.items.align'),
    'copy-items-any-null': one(' && f.nullable c == f.nullable s\n', '\n', 'copy.class.len.items.zero'),
    'copy-items-any-type': one('f.sliceTy s && f.ptrTy c &&', 'f.sliceTy s &&', 'copy.class.len.items.volatile'),
    'copy-items-null': one('    | .slice s => pure (.ptr s.ptr)\n', '    | .slice _ => pure (.ptr ⟨none, 0⟩)\n', 'copy.items copy.items.32'),
    # The pointer to a field of a copied union or `packed` struct (`copyField?`): which ones, then the value.
    'copy-field-block': one('(copyStep f a t i || sliceStep f a t i)', '(sliceStep f a t i)',
                            'copy.field.union copy.field.extern copy.field.packed.union'),
    'reg-field-in-class': one('!toPacked f t)) || (u.copy &&', '!toPacked f t)) || copyStep f a t i || (u.copy &&',
                              'reg.class.field.union'),
    'copy-field-type-any': one('.filter (pointee? f rt == some ·)', '.filter fun _ => true', 'copy.class.field.type'),
    'copy-field-offset-unchecked': one('(fieldPtrOffset? f t idx rt).any (alignedAt f t rt)', '(fieldPtrOffset? f t idx rt).isSome',
                                       'copy.class.field.align.base copy.class.field.align.offset'),
    'copy-field-bits-little-only': one(
        'if hostOk && off == bit &&', 'if !f.dialect.bigEndian && hostOk && off == bit &&',
        'copy.field.packed.bits.big copy.field.packed.nested.big'),
    'copy-field-errors': one('  match (fieldVal f t idx v).run with\n  | some (.ok w) => pure w\n  | _ => stuck\n',
                             '  fieldVal f t idx v\n', 'copy.field.inactive copy.field.undef'),
    # A field pointer of an `undefined` pointer.
    'undef-field-any-base': one('if q.isUndef && (ptrAlignOf f rt).isSome', 'if (ptrAlignOf f rt).isSome', 'undef.field.base'),
    'undef-field-any-type': one('if q.isUndef && (ptrAlignOf f rt).isSome', 'if q.isUndef', 'undef.field.type'),
    'undef-field-stuck': one('if q.isUndef && (ptrAlignOf f rt).isSome', 'if false', 'undef.field.payload undef.field.nested'),
    'copy-load-untyped': one('      | .ref t v => liftR (if t = i.ty then pure v else stuck)\n',
                             '      | .ref _ v => pure v\n', 'copy.load.type'),
    'copy-store-untyped': one("    if t == t' && valOk (tyOf f t) w then pure (.ref t w) else stuck\n",
                              "    if t == t || t == t' then pure (.ref t w) else stuck\n", 'copy.store.type'),
    # A load from the copy reads the place (of the pointer 0) that its value came from again.
    'copy-reads-place-again': one(
        '      | .ref t v => liftR (if t = i.ty then pure v else stuck)\n',
        '      | .ref _ _ => liftMem (evalMem c.func env { i with op := .load (.inst 0) })\n',
        'copy.place copy.loop'),
    'frame-not-freed': one('\n    slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)\n', '\n', 'mem.frame.freed'),
    'slots-top-level-only': one('    | .condBr _ t e => allocsBody t.toList ++ allocsBody e.toList\n',
                                '    | .condBr _ _ e => allocsBody e.toList\n',
                                'flow.entry.block.nested flow.entry.block.charged'),
    # Control flow.
    'arg-index-ignored': one('    match c.args[index]? with', '    match c.args[0]? with', 'flow.arg.second'),
    'br-value-dropped': one('  | .br t v => do pure (.br t (← liftR (operand c.func env v)))',
                            '  | .br t _ => do pure (.br t .void)', 'flow.block flow.block.outer'),
    'cond-branches-swapped': one('asBool) then execBody c th.toList env\n    else execBody c el.toList env',
                                 'asBool) then execBody c el.toList env\n    else execBody c th.toList env',
                                 'flow.cond.then flow.cond.else'),
    'switch-item-negated': one('pure (x == (← (← operand f env it).asInt w))',
                               'pure (x != (← (← operand f env it).asInt w))',
                               'flow.switch.item flow.switch.else', ('Basic', ['classify_step'])),
    'switch-range-exclusive': one('    pure (Zig.le s l x && Zig.le s x h)', '    pure (Zig.le s l x && Zig.lt s x h)',
                                  'flow.switch.range.high'),
    'switch-range-unsigned': one('    pure (Zig.le s l x && Zig.le s x h)',
                                 '    pure (Zig.le false l x && Zig.le false x h)', 'flow.switch.range.signed'),
    'loop-tick-dropped': one('  if c.prog.ticked c.func.name then liftMem Zig.tick\n', '  if false then liftMem Zig.tick\n',
                             'flow.loop.ticks', ('Pointers', ['sumTo_loop6_body'])),
    'loop-tick-always': one('  if c.prog.ticked c.func.name then liftMem Zig.tick\n', '  if true then liftMem Zig.tick\n',
                            'flow.loop.ticks.pure'),
    # The selectors of a `switch` that are no integer, and labeled switches.
    'switch-bool-as-its-item': one('  | .bool a, .bool b => pure (a == b)\n  | .errName', '  | .bool _, .bool b => pure b\n  | .errName',
                                   'flow.switch.bool.false'),
    'switch-error-name-ignored': one('  | .errName a, .errName b => pure (a == b)\n  | x, y => match (operandTy env it)',
                                     '  | .errName _, .errName _ => pure true\n  | x, y => match (operandTy env it)',
                                     'flow.switch.error.second flow.switch.error.else'),
    'switch-packed-bits-ignored': one('    | some d => packedEq d x y\n    | none => stuck\n\n/-- Does the selector',
                                      '    | some d => packedEq d x x\n    | none => stuck\n\n/-- Does the selector',
                                      'packed.switch packed.switch.else'),
    'switch-pointer-by-block': one('        Zig.ptrEqAddr p (← StateT.lift (do (← operand f env it).asPtr))\n',
                                   '        pure (p == (← StateT.lift (do (← operand f env it).asPtr)))\n',
                                   'flow.switch.ptr.first flow.switch.ptr.second flow.dispatch.ptr'),
    'dispatch-keeps-old-selector': one('    modify (·.setCell t (some x))\n    pure (.rep t)',
                                       '    modify (·.setCell t ((← get).cells t <|> some x))\n    pure (.rep t)',
                                       'flow.dispatch.int flow.dispatch.sum flow.dispatch.nested'),
    'dispatch-to-innermost-switch': one('    | none => liftR stuck) (Exit.again id)', '    | none => liftR stuck) (· matches .rep _)',
                                        'flow.dispatch.outer flow.dispatch.in.loop', proof=['execBody_ok']),
    # The proofs of the round hold without its step.
    'dispatch-round-without-step': both([
        ('  Zig.loop (iteration c do\n    match (← get).cells id with', '  Zig.loop (do\n    match (← get).cells id with'),
        ('refine monotone_loopOf _ _ (monotone_iteration (fun _ _ => rfl) ?_)', 'refine monotone_loopOf _ _ ?_'),
        ('refine ok_mono (ok_loop (ok_iteration c (ok_again (ok_bind fun fr => ?_)))) fun',
         'refine ok_mono (ok_loop (ok_again (ok_bind fun fr => ?_))) fun')], 'flow.dispatch.ticks'),
    'arg-depth-fixed': dict(one('  | t :: ts, v :: vs => valOkIn f (f.types.size + 1) t v &&',
                                '  | t :: ts, v :: vs => valOkIn f 3 t v &&', 'agg.arg.depth'),
                            edits=[('  | t :: ts, v :: vs => valOkIn f (f.types.size + 1) t v &&',
                                    '  | t :: ts, v :: vs => valOkIn f 3 t v &&'),
                                   ('args = v :: vs ∧ valOkIn f (f.types.size + 1) t v = true',
                                    'args = v :: vs ∧ valOkIn f 3 t v = true')]),
    'entry-tick-dropped': one('    if prog.entryTicked f.name then BodyMonad.mem Zig.tick\n',
                              '    if false then BodyMonad.mem Zig.tick\n',
                              'flow.entry.tick'),
    # The frame of a recursive memory function (`Program.framed`, P03/STK-01): the generated
    # `pointers.addDown` charges and releases it, so its certificate fails without either step.
    'entry-frame-dropped': one('    if prog.framed f.name then BodyMonad.mem Zig.enterFrame\n',
                               '    if false then BodyMonad.mem Zig.enterFrame\n',
                               'flow.entry.frame.overflow', ('Pointers', ['addDown_step'])),
    'entry-frame-kept': one('    if prog.framed f.name then BodyMonad.mem Zig.leaveFrame\n',
                            '    if false then BodyMonad.mem Zig.leaveFrame\n',
                            'flow.entry.frame.released', ('Pointers', ['addDown_step'])),
    'unreach-as-panic': one('  | .unreach => liftR (throw .illegal)', '  | .unreach => liftR (throw .unreachable)',
                            'flow.unreachable'),
    'trap-as-unreachable': one('  | .trap => liftR (throw .panic)', '  | .trap => liftR (throw .unreachable)', 'flow.trap'),
    'try-payload-runs-error-body': one(
        '    match ← liftR (errUnionOperand c.func env v) with\n' + TRY_PAYLOAD,
        '    match ← liftR (errUnionOperand c.func env v) with\n' + TRY_ERROR,
        'flow.try.payload'),
    'try-ptr-runs-error-body': one(
        '  | .tryPtr _ errBody => do\n    match ← liftMem (evalMem c.func env i) with\n' + TRY_PAYLOAD,
        '  | .tryPtr _ errBody => do\n    match ← liftMem (evalMem c.func env i) with\n' + TRY_ERROR,
        'err.ptr.try.ok'),
    # Calls.
    # The view of a call holds only for arguments that fit the callee's parameters in their order.
    # The arm of an unbound call, with the two lemmas about it that every other proof reads.
    'call-args-reversed': dict(edits=[
        ('    let vs ← liftR (vals.mapM (operand', '    let vs ← liftR (vals.reverse.mapM (operand'),
        ('StateT Frame M Value) =\n      liftR (args.toList.mapM',
         'StateT Frame M Value) =\n      liftR (args.toList.reverse.mapM'),
        ('      | none => liftR (args.toList.mapM', '      | none => liftR (args.toList.reverse.mapM')],
        kills=['call.args'], cert=None, proof=[], view_proof=(), view=['execBody_view']),
    'call-arg-error-set-unchecked': one('.errOk w => valOkIn f n p w\n    | some (.errorUnion s _), .errErr name => errIn f s name\n',
                                        '.errOk w => valOkIn f n p w\n    | some (.errorUnion _ _), .errErr _ => true\n',
                                        'call.arg.error.unknown'),
    'panic-default-as-overflow': panic('debug.defaultPanic', 'panic', 'overflow', 'call.panic.default'),
    'panic-overflow-as-panic': panic('integerOverflow', 'overflow', 'panic', 'call.panic.overflow'),
    'panic-bounds-as-panic': panic('outOfBounds', 'outOfBounds', 'panic', 'call.panic.bounds'),
    'panic-start-as-panic': panic('startGreaterThanEnd', 'outOfBounds', 'panic', 'call.panic.start'),
    'panic-zero-as-panic': panic('divideByZero', 'divByZero', 'panic', 'call.panic.zero',
                                 ('Vectors', ['callee_0'])),
    'panic-unreachable-as-panic': panic('reachedUnreachable', 'unreachable', 'panic', 'call.panic.unreachable'),
    'panic-null-as-illegal': panic('unwrapNull', 'panic', 'illegal', 'call.panic.null'),
    'panic-instance-unclassified': one('panicTable? (panicHandler name)', 'panicTable? name', 'panic.tables.agree'),
    # Aggregates as values: fields, items, `aggregate_init`, constants, argument types.
    'agg-field-next-for-first': one('  | 0, .aggCons v _ => pure v\n', '  | 0, .aggCons _ t => t.field 0\n',
                                    'agg.field.x'),
    'agg-field-struct-guard-dropped': one(
        '  | .structFieldVal a idx => if structTy f ((operandTy env a).getD 0) then do',
        '  | .structFieldVal a idx => if true then do', 'agg.field.array'),
    'agg-init-count-unchecked': one(
        '  | .aggregateInit elems => if initCount? f i.ty == some elems.size then do',
        '  | .aggregateInit elems => if (initCount? f i.ty).isSome then do', 'agg.init.count'),
    'agg-init-sentinel-as-item': one('  | some (.array n _ true) => (sentinelValue? f t).map fun _ => n\n  | _ => aggCount? f t\n',
                                     '  | some (.array _ _ true) => aggCount? f t\n  | _ => aggCount? f t\n',
                                     'agg.init.sentinel.items'),
    'agg-init-reversed': one('      pure (.ofList ((← elems.toList.mapM (operand f env)) ++',
                             '      pure (.ofList ((← elems.toList.reverse.mapM (operand f env)) ++',
                             'agg.init.struct agg.init.array'),
    'agg-item-struct-guard-dropped': one(
        '  | .arrayElemVal a k => if arrayTy f ((operandTy env a).getD 0) then do',
        '  | .arrayElemVal a k => if true then do', 'agg.item.struct'),
    'agg-item-bounds-unchecked': one('  | some vs => Zig.index vs.toArray k\n',
                                     '  | some vs => pure (vs.toArray.getD k.toNat .void)\n',
                                     'agg.item.bounds agg.item.sentinel.bounds'),
    'agg-count-sentinel-dropped': one(
        '  | some (.array len _ sentinel) => some (len + if sentinel then 1 else 0)\n',
        '  | some (.array len _ _) => some len\n', 'agg.const.sentinel'),
    'agg-const-count-unchecked': one(
        '    if aggCount? f t == some elems.length then do pure (.ofList (← constAggs f elems))\n',
        '    if (aggCount? f t).isSome then do pure (.ofList (← constAggs f elems))\n',
        'agg.const.count agg.const.sentinel.count'),
    'agg-arg-field-types-unchecked': one(
        '        (fields.toList.zip (w.items?.getD [])).all fun (ft, x) => valOkIn f n ft.2 x\n',
        '        (fields.toList.zip (w.items?.getD [])).all fun (_, _) => true\n', 'agg.arg.type'),
    'agg-arg-count-unchecked': one('      else w.hasCount fields.size &&\n', '      else w.items?.isSome &&\n',
                                   'agg.arg.count'),
    'agg-arg-item-types-unchecked': one('1 else 0) && (w.items?.getD []).all fun x => valOkIn f n c x\n',
                                        '1 else 0) && (w.items?.getD []).all fun _ => true\n', 'agg.arg.item.type'),
    'agg-cell-count-unchecked': one(
        '  | .struct _ _ fields, w => w.hasCount fields.size && w.noCell\n',
        '  | .struct _ _ _, w => w.noCell\n', 'mem.agg.cell.type'),
    # Aggregates in memory: the dictionaries of `encOf` and the accesses through them.
    'agg-enc-offsets-ignored': one('(parts.zip vs).map fun (part, w) => (part.1, part.2.encode w))',
                                   '(parts.zip vs).map fun (part, w) => (0, part.2.encode w))',
                                   'mem.agg.store.x'),
    'agg-dec-offsets-ignored': one('parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1))',
                                   'parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 bs 0))',
                                   'mem.agg.load'),
    'agg-store-undef-noop': one('  | some e => @Zig.storeUndef Value e align p\n', '  | some _ => pure ()\n',
                                'mem.agg.store.undef'),
    'agg-store-type-unchecked': one(
        '      if valOkIn f.noBody (f.types.size + 1) t w then @Zig.store Value e align p w\n',
        '      if true then @Zig.store Value e align p w\n', 'mem.agg.store.type'),
    'agg-endian-guard-dropped': one('  | some .w32 => !f.dialect.bigEndian\n', '  | some .w32 => true\n',
                                    'bytes.be32.struct'),
    'union-packed-narrow-big-endian': one('          if f.dialect.bigEndian && ds.any (·.bits != w) then none\n',
                                          '          if false then none\n', 'union.packed.field.big.narrow'),
    'agg-item-index-any-width': one('(← operand f env a).item (← indexOperand f env k)\n',
                                    '(← operand f env a).item (← (← operand f env k).asInt 64)\n',
                                    'index.32.array'),
    # The dictionaries at the target's pointer width and byte order, one property and one kind each: the
    # literal bytes of `targetChecks` see a width or an order that another kind has right.
    'mem-ptr-width-ignored': one('  | some .w32 => k (Zig.ptrEnc .w32)\n', '  | some .w32 => k inferInstance\n',
                                 'bytes.32.pointer'),
    'mem-nullable-ptr-width-ignored': one(
        '  | some .w32 => some (encVia (Zig.nullablePtrEncOf .w32) .ptr ptrOf?)\n',
        '  | some .w32 => some (encVia Zig.nullablePtrEnc .ptr ptrOf?)\n',
        'bytes.32.pointer.nullable bytes.32.pointer.nullable.zero'),
    'mem-optional-ptr-width-ignored': one(
        '  | some .w32 => some (encVia (Zig.optPtrEnc .w32) (Value.ofOpt .ptr) (optProj ptrOf?))\n',
        '  | some .w32 => some (encVia (inferInstance : Zig.Enc (Option Zig.Ptr)) (Value.ofOpt .ptr) (optProj ptrOf?))\n',
        'bytes.32.pointer.optional bytes.32.pointer.optional.null'),
    'mem-slice-length-little-endian': one(
        ':= sliceEncBy f Zig.sliceEncOf (Zig.sliceEnc .w32)\n',
        ':= sliceEncBy f (fun _ => Zig.sliceEncOf .little) (Zig.sliceEnc .w32)\n', 'bytes.be.slice'),
    'mem-nullable-slice-length-little-endian': one(
        '  sliceEncBy f Zig.nullableSliceEncAt (Zig.nullableSliceEncOf .w32)\n',
        '  sliceEncBy f (fun _ => Zig.nullableSliceEnc) (Zig.nullableSliceEncOf .w32)\n',
        'bytes.be.slice.nullable bytes.be.slice.nullable.zero'),
    'mem-optional-slice-length-little-endian': one(
        'some (encVia (Zig.optSliceEncOf o) (Value.ofOpt .slice) (optProj sliceOf?))',
        'some (encVia (Zig.optSliceEncOf .little) (Value.ofOpt .slice) (optProj sliceOf?))', 'bytes.be.slice.optional'),
    'mem-slice-length-any-width': one('  f.dialect.ptrBytes == 8 || match v with\n    | .slice s =>',
                                      '  true || match v with\n    | .slice s =>', 'bytes.32.slice.length'),
    'mem-index-sign-bit-63': one('  if f.dialect.ptrBytes == 4 then (k.setWidth 32).signExtend 64 else k\n', '  k\n',
                                 'index.32.c.signed'),
    'mem-int-alignment-cap-ignored': one('  if Zig.intAlign w ≤ 8 then none else f.dialect.intAlignCap\n',
                                         '  if Zig.intAlign w ≤ 8 then none else none\n', 'bytes.be.int.capped'),
    'mem-float-little-endian': one('  Zig.floatEncOf (byteOrder f) fmt (capBelow', '  Zig.floatEncOf .little fmt (capBelow',
                                   'bytes.be.float'),
    'mem-f80-words-ignored': one('(capBelow l.alignCap (Zig.intAlign fmt.width)) l.floatWords\n',
                                 '(capBelow l.alignCap (Zig.intAlign fmt.width)) []\n', 'bytes.be.f80'),
    'mem-packed-little-endian': one('  { order := byteOrder f, cap := intCap f w,', '  { order := .little, cap := intCap f w,',
                                    'bytes.be.packed bytes.be.packed.padded'),
    'mem-packed-padding-last': one('padFirst := packedPadFirst f w size }', 'padFirst := packedPadFirst f w size && false }',
                                   'bytes.be.packed.padded'),
    'mem-vector-little-endian': one('(Zig.Vec.packedEncOf o n w id id', '(Zig.Vec.packedEncOf .little n w id id',
                                    'bytes.be.vector.wide'),
    'opt-dec-some-as-none': one(
        'encVia (Zig.Enc.optionWith e) (fun | none => .optNone | some v => .optSome v) fun\n',
        'encVia (Zig.Enc.optionWith e) (fun | none => .optNone | some _ => .optNone) fun\n', 'mem.opt.some'),
    # `ret_load`: the result through the return pointer (`retLoadTy?`, `retLoadVal`, `regUse`).
    # (A load of no bytes from a live block gives the one value too: only a pointer that no block
    # backs tells the mutant from the arm.)
    'retload-bitless-loaded': one('    | some (size, _) => size != 0\n', '    | some _ => true\n',
                                  'ret.load.bitless.null'),
    'retload-no-layout-loaded': one('    | some (size, _) => size != 0\n    | none => false\n',
                                    '    | some (size, _) => size != 0\n    | none => true\n',
                                    'ret.load.layout'),
    'retload-unit-unnamed-tag': one(
        '        if !exhaustive || (Value.int s 0 0).named fields then some (.int s 0 0) else none\n',
        '        some (.int s 0 0)\n', 'ret.load.bitless.none'),
    'retload-unit-one-item': one('.map fun v => .ofList (List.replicate len v)\n',
                                 '.map fun v => .ofList [v]\n', 'ret.load.bitless.array'),
    'bool-load-extended': one(
        '  | .bool => withBoolEnc f fun e => do pure (.bool (← @Zig.load Bool e align p))\n',
        '  | .bool => do pure (.bool (← Zig.load Bool align p))\n', 'mem.agg.nested.field'),
    'bool-store-extended': one('    | .bool b => withBoolEnc f fun e => @Zig.store Bool e align p b\n',
                               '    | .bool b => Zig.store align p b\n', 'mem.bool.byte.loose'),
    'retload-returns-void': one(
        '  | .retLoad p => do pure (.ret (← retLoadVal c.func env i.id p))',
        '  | .retLoad p => do let _ ← retLoadVal c.func env i.id p; pure (.ret .void)',
        'ret.load.cell ret.load.block ret.load.exit'),
    'retload-cell-at-pointer-type': one(
        '    | .cell k _ path => liftR (cellRead f t ((← get).cells k) path)',
        '    | .cell k _ path => liftR (cellRead f ((operandTy env p).getD t) ((← get).cells k) path)',
        'ret.load.cell ret.load.cell.agg'),
    'retload-memory-stuck': one('    | _ => liftMem (evalMem f env ⟨id, t, .load p⟩)', '    | _ => liftR stuck',
                                'ret.load.block ret.load.fields ret.load.pointee'),
    'retload-takes-address': one('  | .load _ | .retLoad _ => true\n',
                                 '  | .load _ => true\n  | .retLoad _ => false\n', 'ret.load.cell.type'),
    # What takes a local's address (`regUse`, `clearOf`), of the operations on aggregates.
    'cell-field-read-takes-address': one('  | .structFieldVal x _ => clearOf a x\n', '  | .structFieldVal _ _ => false\n',
                                         'mem.cell.field.read'),
    'cell-agg-init-takes-address': one('  | .aggregateInit elems => elems.toList.all (clearOf a ·)\n',
                                       '  | .aggregateInit _ => false\n', 'mem.cell.agg.init'),
    'cell-agg-address-unseen': one('  | .aggregateInit elems => elems.toList.all (clearOf a ·)\n',
                                   '  | .aggregateInit _ => true\n', 'mem.cell.agg.address'),
    # Integers with padding bits in memory: the dialect's rule (`intEnc`) and its three accesses.
    'int-padding-extended-as-loose': one('      | .extended => some (Zig.intEncExt (byteOrder f) s w c)\n',
                                         '      | .extended => some (intEncAt f w c)\n',
                                         'mem.int.padded.store.extended mem.int.padded.load.signed '
                                         'mem.agg.int.extended'),
    'int-padding-loose-as-extended': one('      | .loose => some (intEncAt f w c)\n',
                                         '      | .loose => some (Zig.intEncExt (byteOrder f) s w)\n',
                                         'mem.int.padded.store.loose mem.int.padded.load.loose '
                                         'mem.agg.int.loose'),
    'int-padding-unknown-as-loose': one(
        '      | .unknown => none\n', '      | .unknown => some (intEncAt f w c)\n',
        'mem.int.padded.store.unknown mem.int.padded.store.undef.unknown mem.int.padded.load.unknown '
        'mem.agg.int.unknown'),
    'int-padding-signedness-flipped': one('      | .extended => some (Zig.intEncExt (byteOrder f) s w c)\n',
                                          '      | .extended => some (Zig.intEncExt (byteOrder f) (!s) w c)\n',
                                          'mem.int.padded.store.signed mem.int.padded.load.signed'),
    'int-big-endian-as-little': one('  | .big, none => Zig.BigEndian.encBitVec\n', '  | .big, none => Zig.instEncBitVec\n',
                                    'mem.int.big bytes.be.int bytes.be.enum bytes.be.struct bytes.be.union '
                                    'bytes.be.errunion mem.agg.bigendian'),
    'int-padding-big-endian-as-little': one('      | .extended => some (Zig.intEncExt (byteOrder f) s w c)\n',
                                            '      | .extended => some (Zig.intEncExt .little s w c)\n',
                                            'mem.int.padded.big bytes.be.int.padded'),
    'int-padding-load-plain': one('  | some e => do pure (.int s w (← @Zig.load (BitVec w) e align p))\n',
                                  '  | some _ => do pure (.int s w (← @Zig.load (BitVec w) Zig.instEncBitVec align p))\n',
                                  'mem.int.padded.load.signed'),
    'int-padding-store-plain': one('  | some e => @Zig.store (BitVec w) e align p x\n',
                                   '  | some _ => @Zig.store (BitVec w) Zig.instEncBitVec align p x\n',
                                   'mem.int.padded.store.extended'),
    'int-padding-store-undef-unchecked': one('  | some e => @Zig.storeUndef (BitVec w) e align p\n  | none => StateT.lift stuck\n',
                                             '  | some e => @Zig.storeUndef (BitVec w) e align p\n  | none => @Zig.storeUndef (BitVec w) Zig.instEncBitVec align p\n',
                                             'mem.int.padded.store.undef.unknown'),
    # Packed structs: their bits (`structPacked`, `enumPacked`), `@bitCast`, `==`, constants, and
    # bit-pointer accesses (`bitPtr?`, `packedFieldOffset?`, `Zig.loadBits`, `Zig.storeBits`).
    'packed-fields-at-bit-zero': one('  | d :: ds, o => (d, o) :: packedOffsets ds (o + d.bits)',
                                     '  | d :: ds, o => (d, o) :: packedOffsets ds o',
                                     'packed.bitcast.from.int packed.bitcast.to.int packed.const packed.mem.byte'),
    'packed-enum-unnamed-valid': one('    valid := fun b => !exhaustive || (Value.int s w b).named fields }',
                                     '    valid := fun _ => true }', 'packed.bitcast.enum.unnamed'),
    'packed-bitcast-unchecked': one('    @Zig.Packed.ofBits? Value d₂.bits d₂.inst ((← packedBits? d₁ x).cast h)',
                                    '    pure (@Zig.Packed.ofBits Value d₂.bits d₂.inst ((← packedBits? d₁ x).cast h))',
                                    'packed.bitcast.enum.unnamed'),
    'packed-eq-always': one('  if d.ok x && d.ok y then @Zig.Packed.eq? Value d.bits d.inst x y else stuck',
                            '  if d.ok x && d.ok y then pure true else stuck', 'packed.cmp.ne packed.cmp.eq.differ'),
    'packed-ne-as-eq': one('      | some d, .ne => do pure (.bool (!(← packedEq d x (← operand f env b))))',
                           '      | some d, .ne => do pure (.bool (← packedEq d x (← operand f env b)))',
                           'packed.cmp.ne'),
    'packed-const-zero': one('  | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (litBV d.bits n))',
                             '  | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (litBV d.bits 0))',
                             'packed.const'),
    'packed-arg-no-value': one('      if layout == "packed" then (packedStruct? f t).any (·.ok w) && w.noCell\n',
                               '      if layout == "packed" then false\n', 'packed.field packed.cmp.eq packed.arg.nested'),
    'packed-arg-fields-unchecked': one('      if layout == "packed" then (packedStruct? f t).any (·.ok w) && w.noCell\n',
                                       '      if layout == "packed" then (packedStruct? f t).isSome && w.noCell\n',
                                       'packed.arg.type'),
    'bitptr-load-at-bit-zero': one('=> @BitRule.load r (byteOrder f) Value d.bits d.inst host align off q',
                                   '=> @BitRule.load r (byteOrder f) Value d.bits d.inst host align 0 q',
                                   'packed.bitptr.load packed.bitptr.load.bool place.lane.mid'),
    'bitptr-store-at-bit-zero': one(
        '      if d.ok x then @BitRule.store r (byteOrder f) Value d.bits d.inst host align off q x',
        '      if d.ok x then @BitRule.store r (byteOrder f) Value d.bits d.inst host align 0 q x',
        'packed.bitptr.store place.lane.store'),
    'bitptr-store-undef-whole-host': one('    | .undef _ => r.storeUndef (byteOrder f) d.bits host align off q',
                                         '    | .undef _ => r.storeUndef (byteOrder f) (8 * host) host align 0 q',
                                         'packed.bitptr.store.undef'),
    'bitptr-field-offset-unchecked': one(
        '    if hostOk && off == bit && bit + fd.bits ≤ 8 * host then some 0 else none',
        '    if hostOk && bit + fd.bits ≤ 8 * host then some 0 else none', 'packed.bitptr.offset.mismatch'),
    'packed-byte-field-offset-zero': one('    then some (bit / 8) else none', '    then some 0 else none',
                                         'packed.byteptr'),
    'packed-byte-field-endian-ignored': one('    if f.ptrTy rt && !f.dialect.bigEndian && bit % 8 == 0 &&',
                                            '    if f.ptrTy rt && bit % 8 == 0 &&',
                                            'packed.byteptr.bigendian copy.class.field.byte.big'),
    'bitptr-lane-unknown-accepted': one(
        'else l.hostSize != 0 && l.vectorIndexExported\n', 'else l.hostSize != 0\n', 'packed.bitptr.lane.unknown'),
    'bitptr-base-offset-dropped': one('  let bit := (base.map (·.2)).getD 0 + o\n', '  let bit := o\n',
                                      'packed.bitptr.nested'),
    'bitptr-load-little-endian': one('=> @BitRule.load r (byteOrder f) Value', '=> @BitRule.load r .little Value',
                                     'packed.bitptr.bigendian place.lane.big.mid place.lane.big.high'),
    'bitptr-store-little-endian': one('if d.ok x then @BitRule.store r (byteOrder f) Value',
                                      'if d.ok x then @BitRule.store r .little Value',
                                      'packed.bitptr.bigendian.store place.lane.big.store'),
    'packed-int-field-unsigned': one('    ofBits := fun b => .int s w b }\n  ok := fun\n    | .int s\' w\' _ => s\' == s && w\' == w\n',
                                     '    ofBits := fun b => .int false w b }\n  ok := fun\n    | .int s\' w\' _ => s\' == s && w\' == w\n',
                                     'packed.bitcast.signed'),
    'bitptr-past-host-accepted': one('        if l.bitOffset + d.bits ≤ 8 * l.hostSize then',
                                     '        if l.bitOffset + d.bits ≤ 8 * l.hostSize + 8 then',
                                     'packed.bitptr.past.host place.lane.past'),
    'packed-enc-padding-unchecked': one('    if (f.dialect.intPadding != .unknown || d.bits == 8 * size) && (size,',
                                        '    if (size,', 'packed.mem.padded.unknown'),
    'bitptr-in-memory-no-value': one(
        '  | .ptr .. => if f.plainPtr t || f.placeTy t then\n'
        '      withPtrEnc f (StateT.lift stuck) fun e => do pure',
        '  | .ptr .. => if f.plainPtr t then\n'
        '      withPtrEnc f (StateT.lift stuck) fun e => do pure',
        'packed.bitptr.in.mem'),
    # Bulk memory, slicing and parent pointers; the sentinel of an `aggregate_init`.
    'memcpy-as-memmove': one(MOVE_OR_COPY, 'Zig.memmove size da sa dp sp n',
                             'bulk.memcpy.overlap bulk.memcpy.len bulk.memmove.len'),
    'memmove-as-memcpy': one(MOVE_OR_COPY, 'Zig.memcpy size da sa dp sp n (sn.getD n)',
                             'bulk.memmove.overlap bulk.memmove.overlap.item'),
    'memcpy-src-count-ignored': one('Zig.memcpy size da sa dp sp n (sn.getD n)', 'Zig.memcpy size da sa dp sp n n',
                                    'bulk.memcpy.len'),
    'memmove-src-count-ignored': one('Zig.checkCopyLen n (sn.getD n)', 'Zig.checkCopyLen n n',
                                     'bulk.memmove.len'),
    'memset-value-unchecked': one('if x.all (valOkIn f.noBody (f.types.size + 1) t) then @Zig.memset',
                                  'if true then @Zig.memset', 'bulk.memset.type'),
    'parent-auto-unchecked': one('  | some (some (size, align)) => Zig.checkParent size align r\n',
                                 '  | some (some _) => pure ()\n', 'parent.auto.outside'),
    'parent-offset-ignored': one('let r ← projectTo f ((operandTy env fp).getD 0) i.ty q (·.add (-(off : Int)))',
                                 'let r ← projectTo f ((operandTy env fp).getD 0) i.ty q (·.add (0 * off : Int))', 'parent.auto parent.extern'),
    'slice-field-len-at-ptr': one('(if len then (f.dialect.ptrBytes : Int) else 0)', '(0 : Int)', 'slice.field.len'),
    'array-to-slice-with-sentinel': one('pure (.slice ⟨q, BitVec.ofNat 64 n⟩)', 'pure (.slice ⟨q, BitVec.ofNat 64 (n + 1)⟩)',
                                        'slice.array slice.array.sentinel'),
    'slice-len-past-end': one('      else pure (.slice ⟨q, n⟩)\n', '      else pure (.slice ⟨q, n + 1⟩)\n', 'slice.make.bounds'),
    'agg-init-sentinel-dropped': one('++ (sentinelValue? f i.ty).toList))', '++ []))', 'agg.init.sentinel.value'),
    'agg-init-sentinel-counted': one('  | some (.array n _ true) => (sentinelValue? f t).map fun _ => n\n',
                                     '  | some (.array n _ true) => (sentinelValue? f t).map fun _ => n + 1\n',
                                     'agg.init.sentinel.value agg.init.sentinel.value.items'),
    # Tagged unions (`unionTagOf?`, `unionField`, `unionOffsets?`, `unionEnc`, `set_union_tag`)
    # and field pointers of `extern` and `packed` unions (`unionFieldOffset?`).
    'union-tag-by-index': one('      (tagFields.find? (·.1 == name)).map fun (_, v) => (s, w, v)',
                              '      (tagFields.find? (·.1 == name)).map fun (_, _) => (s, w, (idx : Int))',
                              'union.const.tag union.set.tag.first'),
    'union-field-inactive-payload': one('  | some k => if k == tag then v.field 1 else throw .illegal',
                                        '  | some _ => v.field 1', 'union.field.inactive'),
    'union-init-tag-zero': one('    | some tag => if unionTy f i.ty then do pure (.ofList [tag, ← operand f env a]) else stuck',
                               '    | some _ => if unionTy f i.ty then do pure (.ofList [.int false 8 0, ← operand f env a]) else stuck',
                               'union.init.void'),
    'union-tag-first-always': one('        if ta ≥ pa then (0, Zig.alignUp ts pa, Zig.alignUp (Zig.alignUp ts pa + ps) ta, ta)',
                                  '        if true then (0, Zig.alignUp ts pa, Zig.alignUp (Zig.alignUp ts pa + ps) ta, ta)',
                                  'union.mem.round.trip union.fieldptr union.mem.payload'),
    'union-layout-unchecked': one('      if layoutOf f t == some (size, align) then some (to, po) else none',
                                  '      some (to, po)', 'union.mem.layout union.fieldptr.layout'),
    'union-set-tag-at-payload': one('        | true, some (_, ta) => do storeAs f env (q.add to) (Nat.min a ta) tag; pure .void',
                                    '        | true, some (_, ta) => do storeAs f env q (Nat.min a ta) tag; pure .void',
                                    'union.set.tag'),
    'union-packed-fieldptr-bigendian': one('(!f.dialect.bigEndian || (packable? f u).isSome))\n',
                                           '(!f.dialect.bigEndian || true))\n',
                                           'union.packed.fieldptr.narrow.bigendian'),
    'union-bitptr-any-offset': one('      if b == b\' && idx < fields.size then some 0 else none',
                                   '      if idx < fields.size then some 0 else none', 'packed.bitptr.union.offset'),
    'union-noreturn-in-layout': one('match layoutOf f tag, (inhabitedFields f.types fields).toList.mapM fun ft => layoutOf f ft.2 with',
                                    'match layoutOf f tag, fields.toList.mapM fun ft => layoutOf f ft.2 with',
                                    'union.noreturn.mem union.noreturn.fieldptr union.noreturn.set.tag'),
    # A union without a stored tag (`soleUnion?`): its field fills it, and its tag is the only one.
    'union-sole-size-unchecked': one('if (layoutOf f ft).map (·.1) == some size then', 'if size == size then',
                                     'union.sole.size.fieldptr union.sole.size.set.tag'),
    'union-sole-enc-size-unchecked': one('if e.size == size then', 'if size == size then', 'union.sole.size'),
    'union-sole-any-tag': one('    | some (.ok v) => v == g', '    | some (.ok _) => true', 'union.sole.set.tag.never'),
    # A spin hint: a scheduling point, of the target's own instruction.
    'asm-spin-no-stop': one('liftC (do Zig.yieldC; pure .void)', 'liftC (pure .void)', 'asm.spin.stop'),
    'asm-spin-any-instruction': one('(i.op.asmAllowEntry? f.dialect.arch).any (·.semantics == .spinHint)', 'true',
                                    'asm.spin.arch'),
    'parent-union-any-check': one('  | some t => if parentUnchecked t then (layoutOf f c).map some else none\n  | none => none',
                                  '  | some _ => some none\n  | none => none',
                                  'parent.auto.outside parent.union.outside parent.packed.struct'),
    'plain-eq-null': one('  | .optNone, .optSome _ | .optSome _, .optNone => pure false',
                         '  | .optNone, .optSome _ | .optSome _, .optNone => pure true', 'cmp.opt.null.some cmp.opt.some.null'),
    'plain-eq-errors': one('  | .errName m, .errName n => pure (m == n)', '  | .errName _, .errName _ => pure true',
                           'cmp.err.eq.differ cmp.err.ne cmp.opt.err'),
    # `extern` and `packed` union values: their bytes (`rawField?`, `rawFieldVal`, `rawInit`,
    # `rawEnc`, `packedUnion?`).
    'raw-extern-get-offset-one': one('  | some (size, .ext e _), .bytes bs => @Zig.Raw.get Value e size (Zig.Raw.ofArray size bs)',
                                     '  | some (size, .ext e _), .bytes bs => @Zig.Raw.get Value e size (Zig.Raw.ofArray size (bs.extract 1 bs.size))',
                                     'union.extern.field union.extern.field.byte'),
    'raw-packed-get-little-order': one('    @Zig.PackedU.getOf o w Value d.bits d.inst size (Zig.Raw.ofArray size bs)',
                                       '    @Zig.PackedU.getOf .little w Value d.bits d.inst size (Zig.Raw.ofArray size bs)',
                                       'union.packed.field.big'),
    'raw-extern-init-tail-zeroed': one('ft v then pure (.bytes (@Zig.Raw.init Value e size v).toArray)',
                                       'ft v then pure (.bytes (Zig.Raw.ofArray size (e.encode v ++ Array.replicate size (.int 0))).toArray)',
                                       'union.extern.init.short union.extern.field.undef'),
    'raw-extern-init-unchecked': one('    if valOkIn f.noBody (f.types.size + 1) ft v then pure (.bytes',
                                     '    if true then pure (.bytes', 'union.extern.init.mistyped'),
    'raw-packed-init-little-order': one('if d.ok v then pure (.bytes (@Zig.PackedU.initOf o w Value',
                                        'if d.ok v then pure (.bytes (@Zig.PackedU.initOf .little w Value',
                                        'union.packed.init.big'),
    # A load that defaults a pointer's bytes to 0 (`Emit.lean`'s field write once did so).
    'raw-load-ptr-bytes-zeroed': one('  decode bs := pure (.bytes (Zig.Raw.ofArray size bs).toArray)',
                                     '  decode bs := pure (.bytes (Zig.Raw.ofArray size (bs.map fun b => if b.isPtrFrag then .int 0 else b)).toArray)',
                                     'union.extern.ptr.write.keeps union.extern.ptr.write.hi'),
    'raw-extern-slice-admitted': one('        if sliceFree f.noBody (f.types.size + 1) ft then (itemEnc? f ft)',
                                     '        if true then (itemEnc? f ft)', 'union.extern.slice'),
    'raw-arg-size-unchecked': one('untaggedUnion f t && (layoutOf f t).any (·.1 == bs.size)', 'untaggedUnion f t',
                                  'union.extern.arg.size'),
    'raw-mem-target-bound': one('  if untaggedUnion f t then encOf f.noBody (f.types.size + 1) t\n',
                                '  if false then encOf f.noBody (f.types.size + 1) t\n', 'union.extern.mem.bigendian'),
    'raw-const-stuck': one('    | none => do rawInit f t idx (← constAgg f v)', '    | none => stuck',
                           'union.extern.const union.packed.const'),
    'raw-init-stuck': one('untaggedUnion f i.ty then do rawInit f i.ty idx (← operand f env a)', 'untaggedUnion f i.ty then stuck',
                          'union.extern.init union.packed.init'),
    'raw-field-stuck': one('do\n      rawFieldVal f ((operandTy env a).getD 0) idx (← operand f env a)', 'stuck',
                           'union.extern.field union.packed.field'),
    'packed-union-const-stuck': one('  match packedVal? f t with\n  | some d => pure (@Zig.Packed.ofBits',
                                    '  match packedStruct? f t with\n  | some d => pure (@Zig.Packed.ofBits',
                                    'union.packed.const.bits'),
    'packed-union-eq-stuck': one('    | x => match (operandTy env a).bind (packedVal? f), op with',
                                 '    | x => match (operandTy env a).bind (packedStruct? f), op with',
                                 'union.packed.eq union.packed.eq.undef'),
    'packed-union-bitcast-stuck': one('  if (packedVal? f src).isSome || (packedVal? f dst).isSome ||\n',
                                      '  if (packedStruct? f src).isSome || (packedStruct? f dst).isSome ||\n',
                                      'union.packed.bitcast.to.int union.packed.bitcast.from.int'),
    # Pointer optionals and optionals in memory.
    'opt-cast-align-unchecked': one(
        '    | some a, some b => if a < b then some (.wrap, b) else none\n',
        '    | some a, some b => if a < b then some (.wrap, 0) else none\n',
        'cast.opt.align.misaligned cast.opt.align.of.opt.misaligned'),
    'opt-cast-unwrap-align-unchecked': one('(ptrAlignOf f t).map (NullCast.unwrap, ·)',
                                           '(ptrAlignOf f t).map fun _ => (NullCast.unwrap, 0)',
                                           'cast.opt.unwrap.misaligned'),
    'opt-cast-unwrap-null-address': one('  | .unwrap, q => do pure (.ptr (← StateT.lift (Zig.optPtrUnwrap q)))\n',
                                        '  | .unwrap, q => pure (.ptr (Zig.ptrOfOptional q))\n', 'cast.opt.unwrap.null'),
    'opt-cast-addr-null': one('(BitVec.ofInt 64 (← Zig.optPtrAddr q))',
                              '(BitVec.ofInt 64 (← Zig.optPtrAddr (some (q.getD ⟨none, 1⟩))))', 'cast.opt.addr.null'),
    'opt-cast-addr-w32-wraps': one('pure (.int false 32 (← Zig.optPtrAddrOf .w32 q))',
                                   'pure (.int false 32 (BitVec.ofInt 32 (← Zig.optPtrAddr q)))',
                                   'cast.opt.addr.w32.wide'),
    # With the statement of its equation `optPtrOfAddr_eq`, which the definition's change alone breaks.
    'opt-of-address-misaligned': both([
        ('def optPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr align false n\n',
         'def optPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr (1 + 0 * align) false n\n'),
        ('optPtrOfAddr al n = (do Zig.checkAddr al false n;', 'optPtrOfAddr al n = (do Zig.checkAddr (1 + 0 * al) false n;')],
        'cast.addr.opt.misaligned'),
    'opt-of-address-nonnull': both([
        ('def optPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr align false n\n',
         'def optPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr align true n\n'),
        ('optPtrOfAddr al n = (do Zig.checkAddr al false n;', 'optPtrOfAddr al n = (do Zig.checkAddr al true n;')],
        'cast.addr.opt.null'),
    'slice-cast-align-unchecked': one('  | .slice s => do\n    Zig.checkAlign b s.ptr\n',
                                      '  | .slice s => do\n    Zig.checkAlign (1 + 0 * b) s.ptr\n',
                                      'cast.slice.align.misaligned cast.slice.align.opt.misaligned'),
    'slice-cast-of-opt-align-unchecked': one('  | .optSome (.slice s) => do\n    Zig.checkAlign b s.ptr\n',
                                             '  | .optSome (.slice s) => do\n    Zig.checkAlign (1 + 0 * b) s.ptr\n',
                                             'cast.slice.align.of.opt.misaligned'),
    'slice-cast-opt-unwrapped': one('    pure (if ptrOpt f t then .optSome (.slice s) else .slice s)\n',
                                    '    pure (.slice s)\n', 'cast.slice.align.opt'),
    'slice-cast-of-null': one('if a < b && (ptrOpt f t || !ptrOpt f s) then some b else none',
                              'if a < b then some b else none', 'cast.slice.align.unwrap'),
    # Casts between `bool` and `u1`.
    'cast-bool-inverted': one('pure ((if b then 1#1 else 0#1).cast h)', 'pure ((if b then 0#1 else 1#1).cast h)',
                              'cast.bool.to.int cast.bool.to.int.false'),
    'cast-int-to-bool-inverted': one('(← (← operand f env a).asInt 1) == 1#1', '(← (← operand f env a).asInt 1) == 0#1',
                                     'cast.int.to.bool cast.int.to.bool.false'),
    # The bits of every packable type (`packedOf`) and Zig 0.17's logical `@bitCast`.
    'bits-float-nan-determined': one("if h : fmt' = fmt then Zig.Float.detMask (h ▸ x) else 0",
                                     "if fmt' = fmt then BitVec.allOnes fmt.width else 0",
                                     'bits.float.nan bits.float.eq.nan'),
    'bits-float-as-determined': one("    | .float fmt' _ => fmt' == fmt\n    | _ => false\n  det := false\n",
                                    "    | .float fmt' _ => fmt' == fmt\n    | _ => false\n  det := true\n",
                                    'bits.float.nan bits.float.atomic'),
    'bits-union-as-determined': one('    | .bytes bs => bs.size == size\n    | _ => false\n  det := false\n',
                                    '    | .bytes bs => bs.size == size\n    | _ => false\n  det := true\n',
                                    'bits.union.undef'),
    'packed-enc-nan-defined': one('  encode v := if d.det then (backingEnc', '  encode v := if d.det || true then (backingEnc',
                                  'bits.float.mem.nan'),
    'atomic-bits-undetermined': one('  | .bits d cell arith => d.det && cellOk', '  | .bits d cell arith => cellOk',
                                    'bits.float.atomic'),
    'bound-futex-undetermined': one('      if d.bits != 32 || !d.det then', '      if d.bits != 32 then',
                                    'bound.futexWaitU.float'),
    'bits-sentinel-dropped': one('    | some (.array n c false) | some (.vector n c) =>\n      (packedOf',
                                 '    | some (.array n c _) | some (.vector n c) =>\n      (packedOf',
                                 'bits.cast.sentinel'),
    'bits-cast-any-version': one('f.dialect.bitCast == .logical\n', 'f.dialect.bitCast == f.dialect.bitCast\n',
                                 'cast.be.array.memory'),
    'bits-cast-enum-unsafe': one('      | some (s, _) => do enumCast f i.ty safe (Zig.val s (← packedBits? d₁',
                                 '      | some (s, _) => do enumCast f i.ty (safe && !safe) (Zig.val s (← packedBits? d₁',
                                 'bits.cast.to.enum.unnamed.safe'),
    'bits-cast-width-unchecked': one(' && d₁.bits == d₂.bits then\n        some (d₁, d₂)', ' then\n        some (d₁, d₂)',
                                     'bits.cast.to.enum.width'),
    'opt-cast-null-to-slice': one(
        '    (ptrOpt f t || (f.plainSlice t && !ptrOpt f s)) && b ≤ al && sl == tl\n',
        '    (ptrOpt f t || f.plainSlice t) && b ≤ al && sl == tl\n', 'slice.cast.of.opt'),
    'opt-ptr-null-inverted': one('      StateT.lift (v.optIsSome true)\n',
                                 '      StateT.lift ((!·) <$> v.optIsSome true)\n',
                                 'mem.optptr.isnull mem.optptr.isnull.some mem.optslice.isnull.some'),
    'opt-set-some-unflagged': one('    | some e => @Zig.optSetSome Value e q\n', '    | some _ => pure q\n',
                                  'mem.opt.payload.set'),
    'opt-payload-ptr-offset': one('      else if optTy f o then do pure (.ptr (← same)) else StateT.lift stuck\n',
                                  '      else if optTy f o then do pure (.ptr ((← same).add 1)) else StateT.lift stuck\n',
                                  'mem.opt.payload.ptr'),
    # C and `allowzero` pointers.
    'null-const-plain': one(
        '  | .ptrNull t => if f.nullPtr t then pure (.ptr Zig.Ptr.null) else stuck\n',
        '  | .ptrNull _ => pure (.ptr Zig.Ptr.null)\n',
        'null.const.plain'),
    'null-test-inverted': one(
        '      pure (.bool (← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1))\n',
        '      pure (.bool (!(← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1)))\n',
        'null.is.c null.is.allowzero null.is.pointer'),
    'nonnull-test-inverted': one(
        '      pure (.bool (!(← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1)))\n',
        '      pure (.bool (← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1))\n',
        'null.isnon null.isnon.pointer'),
    'null-unwrap-unchecked': one(
        '      pure (.ptr (← Zig.ptrRequireNonNull (← StateT.lift (ptrOperand f env a)).1))\n',
        '      pure (.ptr (← StateT.lift (ptrOperand f env a)).1)\n',
        'null.unwrap.null'),
    'null-cast-plain-unchecked': one(
        '  | .toPlain, some q => do pure (.ptr (← Zig.ptrRequireNonNull q))\n',
        '  | .toPlain, some q => pure (.ptr q)\n',
        'null.cast.plain.null null.cast.plain.allowzero'),
    'null-cast-opt-some': one(
        '  | .toOpt, some q => do pure (.ofOpt .ptr (← Zig.ptrToOptional q))\n',
        '  | .toOpt, some q => pure (.optSome (.ptr q))\n',
        'null.cast.opt.null'),
    'null-cast-align-unchecked': one(
        '  if a < b then q.forM (Zig.checkAlign b)\n  nullConv c q\n',
        '  if a > b then q.forM (Zig.checkAlign b)\n  nullConv c q\n',
        'null.cast.misaligned'),
    'null-of-address-illegal': one(
        '          if f.nullPtr i.ty then nullPtrOfAddr b n.toNat else ptrOfAddr b n.toNat\n',
        '          ptrOfAddr b n.toNat\n',
        'null.of.address'),
    'null-of-address-misaligned': one(
        'def nullPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr align false n\n',
        'def nullPtrOfAddr (align n : Nat) : MemM Value := do\n  Zig.checkAddr (1 + 0 * align) false n\n',
        'null.of.address.misaligned'),
    'c-add-unsigned': one(
        'else (·.elemSigned size (signedIndex f k))\n', 'else (·.elem size k)\n',
        'null.add.signed null.elem.signed'),
    'c-sub-unsigned': one(
        'if sub then (·.elemSubSigned size (signedIndex f k)) else', 'if sub then (·.elemSub size k) else',
        'null.sub.signed'),
    'null-project-unchecked': one(
        '  if f.nullable t && !f.nullable rt then Zig.ptrProjectNonnull q project else Zig.ptrProject q project\n',
        '  if f.nullable t && f.nullable rt then Zig.ptrProjectNonnull q project else Zig.ptrProject q project\n',
        'null.field null.field.plain'),
    'null-same-addr-unchecked': one(
        '  if f.nullable t && !f.nullable rt then Zig.ptrRequireNonNull q else pure q\n',
        '  if f.nullable t && f.nullable rt then Zig.ptrRequireNonNull q else pure q\n',
        'null.optpayload null.optpayload.plain null.arrayslice null.arrayslice.plain'),
    'null-opt-ne-as-eq': one(
        '      | .ne => do pure (.bool (!(← Zig.optPtrEqAddr p q)))\n',
        '      | .ne => do pure (.bool (← Zig.optPtrEqAddr p q))\n',
        'null.opt.ne.null'),
    'null-storage-plain': one(
        '  | some .w64 => some (encVia Zig.nullablePtrEnc .ptr ptrOf?)\n',
        '  | some .w64 => some (encVia (inferInstance : Zig.Enc Zig.Ptr) .ptr ptrOf?)\n',
        'null.mem.zero'),
    'null-slice-storage-plain': one(
        '  sliceEncBy f Zig.nullableSliceEncAt (Zig.nullableSliceEncOf .w32)\n',
        '  sliceEncBy f Zig.sliceEncOf (Zig.nullableSliceEncOf .w32)\n',
        'null.mem.slice.zero'),
    'null-slice-unchecked': one(
        '      if (operandTy env p).any f.nullable && !f.nullable i.ty then do\n        let _ ← Zig.ptrNonnull q\n',
        '      if (operandTy env p).any f.nullable && f.nullable i.ty then do\n        let _ ← Zig.ptrNonnull q\n',
        'null.slice null.slice.plain'),
    # Errors, error unions and optional errors in memory.
    'err-union-any-error': one('      | some d => Zig.errorUnionEncW b d e\n',
                               '      | some _ => Zig.Enc.errorUnionWithW b e\n', 'mem.err.outside'),
    'err-union-layout-unchecked': one(
        '        layoutOf f t == some ((errUnionEnc b d e).size, (errUnionEnc b d e).align)\n',
        '        (layoutOf f t).isSome\n', 'mem.err.layout'),
    'err-padded-width-admitted': one('  !f.dialect.errIntReprUndefined || b == 8 * Zig.intSize b\n',
                                     '  !f.dialect.errIntReprUndefined || b != 0\n',
                                     'mem.opterr.padded mem.err.void.padded'),
    'err-ptr-is-err-negated': one('pure (.bool (if isErr then err else !err))',
                                  'pure (.bool (if isErr then !err else err))',
                                  'err.ptr.iserr.err err.ptr.iserr.ok err.ptr.isnonerr'),
    'err-ptr-is-err-any-error': one('  | some (b, some d, e) => @Zig.finiteErrIsErrAtW b d Value e a q\n',
                                    '  | some (b, some _, e) => @Zig.errIsErrAtW b Value e a q\n',
                                    'err.ptr.iserr.outside'),
    'err-ptr-code-any-error': one(
        '  | some (b, some d, e) => do pure (.errName (← @Zig.finiteErrCodeAtW b d Value e a q))\n',
        '  | some (b, some _, e) => do pure (.errName (← @Zig.errCodeAtW b Value e a q))\n',
        'err.ptr.code.outside'),
    'err-ptr-payload-set-keeps-code': one('    if set then @Zig.errSetOkW b Value e a q else',
                                          '    if false && set then @Zig.errSetOkW b Value e a q else',
                                          'err.ptr.payload.set'),
    'opt-err-null-inverted': one('  | some (b, d) => Zig.optionalErrorIsSomeW b d a q\n',
                                 '  | some (b, d) => do pure (!(← Zig.optionalErrorIsSomeW b d a q))\n',
                                 'mem.opterr.isnull mem.opterr.isnull.some'),
    'opt-err-set-flagged': one('  if (optErrIn? f o).isSome then same\n', '  if false then same\n',
                               'mem.opterr.set'),
    'cell-error-any-name': one('  | .errorSet names, .errName n => names.all (·.contains n)\n',
                               '  | .errorSet _, .errName _ => true\n', 'mem.errset.cell.type'),
    # Names: a field's and an error's block, a name's length, a name that is not known.
    'tag-name-first-block': one('else tagNameIn (first + 1) fields x', 'else tagNameIn first fields x',
                                'name.tag.later'),
    'tag-name-unnamed-as-empty': one('  | _, [], _ => throw .illegal\n',
                                     '  | first, [], _ => pure (.slice (nameSlice first ""))\n', 'name.tag.unnamed'),
    'name-length-with-sentinel': one('⟨⟨some b, 0⟩, BitVec.ofNat 64 name.utf8ByteSize⟩',
                                     '⟨⟨some b, 0⟩, BitVec.ofNat 64 (name.utf8ByteSize + 1)⟩',
                                     'name.tag.len name.err.len'),
    'error-name-any-error': one('    if e = name then pure (.slice (nameSlice b name)) else errorNameIn errors e',
                                '    if e = name || errors.isEmpty then pure (.slice (nameSlice b name)) '
                                'else errorNameIn errors e', 'name.err.outside'),
    'error-name-without-block': one('  match v, nameTy f t && !f.nameBlocks.errors.isEmpty with\n'
                                    '  | .errName e, true => errorNameIn f.nameBlocks.errors.toList e\n',
                                    '  match v, nameTy f t with\n'
                                    '  | .errName e, true => errorNameIn (f.nameBlocks.errors.toList ++ [(e, 0)]) e\n',
                                    'name.err.unassigned'),
    # Casts of error sets and error unions, and the error numbering.
    'err-cast-unchecked': one('if errSubset f s t || errIn f t n then pure v else throw .illegal',
                              'if errSubset f s t || errIn f t n || true then pure v else throw .illegal',
                              'err.cast.outside err.cast.any.outside'),
    'err-union-cast-any-errors': one('some (.errorSet _) => errSubset f s t\n',
                                     'some (.errorSet _) => errSubset f s t || true\n',
                                     'err.cast.union.other coerce.array.narrow'),
    'coerce-ptr-rights-dropped': one("k == k' && (ro' || !ro) &&", "k == k' && (ro' || !ro || true) &&",
                                     'coerce.tuple.mutable'),
    'coerce-bitptr-any-offset': one('{ ls with ptrAlign := lt.ptrAlign } == lt &&',
                                    '{ ls with ptrAlign := lt.ptrAlign, bitOffset := lt.bitOffset } == lt &&',
                                    'packed.bitptr.cast.offset'),
    # Casts of the bytes up to Zig 0.16 (`reprCast`).
    'repr-cast-other-version': one('(!logicalCast f && s != t && !laneCastTys f s t)',
                                   '(logicalCast f && s != t && !laneCastTys f s t)',
                                   'repr.errors.to.int repr.opt repr.extern repr.logical'),
    'repr-error-little-endian': one('  encVia (Zig.errorCodeEnc b names d o) .errName',
                                    '  encVia (Zig.errorCodeEnc b names d .little) .errName',
                                    'repr.errors.to.int.big'),
    'repr-opt-flag-illegal': one('  encVia (Zig.Enc.optionRepr e) (Value.ofOpt id)',
                                 '  encVia (Zig.Enc.optionWith e) (Value.ofOpt id)', 'repr.opt.flag'),
    'err-code-any-width': one('  | some (false, w) => if w == f.errorSetBits then some w else none\n',
                              '  | some (false, w) => some w\n', 'err.code.width'),
    'err-code-len-exclusive': one('.asInt w).toNat ≤ table.size)))', '.asInt w).toNat < table.size)))',
                                  'err.code.len.last'),
    'err-of-code-undeclared': one('    if errIn f t n then pure (.errName n) else throw .illegal\n  | _, _ => stuck\n',
                                  '    pure (.errName n)\n  | _, _ => stuck\n', 'err.of.code.outside'),
    # Pointers to a lane of a vector, and Sema's placeholder.
    'lane-index-any': one('  | .int _ n => n == k\n  | _ => false', '  | .int _ _ => true\n  | _ => false',
                          'lane.ptr.other'),
    'lane-past-accepted': one('      | some k => if k < n then some (some k) else none',
                              '      | some k => some (some k)', 'lane.ptr.past'),
    'lane-other-vector': one('    if !f.ptrTy t || c != d then none', '    if !f.ptrTy t then none', 'lane.ptr.vector'),
    'lane-runtime-bound-dropped': one('    checkBound f ((operandTy env p).getD 0) k\n    pure (.ptr q)',
                                      '    pure (.ptr q)', 'lane.ptr.runtime.bounds'),
    # The place behind a lane pointer (`place?`), and the rule of its bits (`bitRule`).
    'place-lane-unnormalized': one('if l.isLanePtr then l.laneBitPtr || l.laneStridePtr else',
                                   'if l.isLanePtr then l.isLanePtr else', 'place.lane.raw'),
    'place-volatile-accepted': one('    size == "one" && !l.isVolatile && !l.allowzero &&\n      if l.isLanePtr then l.laneBitPtr',
                                   '    size == "one" && !l.allowzero &&\n      if l.isLanePtr then l.laneBitPtr',
                                   'place.lane.volatile'),
    'place-held-no-encoding': one('else if f.placeTy t then ptrValEnc f', 'else if f.placeTy t then none',
                                  'place.lane.held'),
    'place-cell-first-lane': one('      | some k, some (size, _) => some (.cell c (k * size))',
                                 '      | some _, some (_, _) => some (.cell c 0)', 'lane.load place.cell.load'),
    'place-cell-load-vector-align': one('  | .cell t off => loadAs f t (q.add off) (Nat.gcd align off)',
                                        '  | .cell t off => loadAs f t (q.add off) align', 'place.cell.load'),
    'place-cell-store-vector-align': one('  | .cell _ off => storeAs f env (q.add off) (Nat.gcd align off) v',
                                         '  | .cell _ off => storeAs f env (q.add off) align v', 'place.cell.store'),
    'place-host-padding-dropped': one('    | some size => .padded size\n    | none => .field',
                                      '    | some _ => .field\n    | none => .field', 'place.host.padded'),
    # The address of any pointer, casts to a function's and to a `volatile` pointer, and no access through one.
    'addr-value-pointers-only': one('        if f.ptrTy t || f.placeTy t then\n          match usizeOf? f i.ty with',
                                    '        if f.ptrTy t then\n          match usizeOf? f i.ty with',
                                    'addr.lane addr.volatile addr.volatile.many'),
    'cast-fn-source-aligned': one('    | true, .ptr p => pure (p, (castAlignOf f t).getD 1)',
                                  '    | true, .ptr p => pure (p, ((ptrAlignOf f t).orElse fun _ => some 8).getD 1)',
                                  'cast.fn.to.data.misaligned'),
    'cast-fn-align-unchecked': one('none else castAlignOf f t',
                                   'none else (ptrAlignOf f t).orElse fun _ => (castAlignOf f t).map fun _ => 1',
                                   'cast.fn.aligned.misaligned cast.fn.aligned.s390x.misaligned '
                                   'cast.fn.aligned.mips64.misaligned cast.fn.aligned.int.misaligned'),
    'cast-fn-source-align-dropped': one('    | true, .ptr p => pure (p, (castAlignOf f t).getD 1)',
                                        '    | true, .ptr p => pure (p, (ptrAlignOf f t).getD 1)',
                                        'cast.fn.aligned.fn cast.fn.aligned.to.data'),
    'cast-any-align-unknown': one('none else castAlignOf f t', 'none else some ((castAlignOf f t).getD 1)',
                                  'addr.align.cast.unknown cast.fn.unknown'),
    # An optional pointer to a function: the exported alignment only (none), or one that promises nothing.
    'cast-optfn-align-exported': one('(optPayloadTy? f t).bind (castAlignOf f)', '(optPayloadTy? f t).bind (ptrAlignOf f)',
                                     'cast.optfn cast.optfn.null cast.optfn.int cast.optfn.wrap'),
    'cast-optfn-align-unchecked': one('(optPayloadTy? f t).bind (castAlignOf f)',
                                      '(optPayloadTy? f t).bind fun c => (ptrAlignOf f c).orElse fun _ => (castAlignOf f c).map fun _ => 1',
                                      'cast.optfn.misaligned cast.optfn.int.misaligned cast.optfn.wrap.misaligned '
                                      'cast.optfn.mips64.misaligned cast.optfn.s390x.misaligned'),
    'cast-optfn-align-unknown': one('(optPayloadTy? f t).bind (castAlignOf f)',
                                    '(optPayloadTy? f t).bind fun c => some ((castAlignOf f c).getD 1)',
                                    'cast.optfn.unknown.int'),
    'cast-optfn-unwrap-unchecked': one('(castAlignOf f t).map (NullCast.unwrap, ·)',
                                       '(castAlignOf f t).map fun _ => (NullCast.unwrap, (ptrAlignOf f t).getD 1)',
                                       'cast.optfn.unwrap.misaligned cast.optfn.mips64.unwrap cast.optfn.s390x.unwrap'),
    'volatile-access-covered': one('!(i.op matches .bitcast ..) && (valTy tyOf v).any f.volatileTy',
                                   '!(i.op matches .bitcast ..) && (valTy tyOf v).any (fun _ => false)',
                                   'volatile.load.outside volatile.store.outside volatile.item.outside volatile.add.outside'),
    'cast-volatile-nullable-untested': one('  if f.volatileTy t && src.any f.nullable then none',
                                           '  if false then none', 'cast.volatile.nullable'),
    'volatile-access-as-memory': one(
        '    match f.ptrTy t, ptrAlignOf f t, ← operand f env v with\n    | true, some a, .ptr p => pure (p, a)',
        '    match f.ptrTy t || f.volatileTy t, ptrAlignOf f t, ← operand f env v with\n    | true, some a, .ptr p => pure (p, a)',
        'load.volatile load.volatile.one store.volatile.one'),
    # `noreturn` as a payload in memory.
    'never-opt-flag-byte': one('uninhabitedTy f.types c then some optNeverEnc', 'uninhabitedTy f.types c then some (optEnc neverEnc)',
                               'never.opt never.opt.opt'),
    'never-opt-test-stuck': one('      | none => if optNever f o then do\n', '      | none => if false then do\n',
                                'never.opt.isnull never.opt.isnonnull'),
    'never-err-no-encoding': one('  match errCodes? f s, payloadOrNever f t e with', '  match errCodes? f s, e with',
                                 'never.err never.err.zero'),
    'never-err-pointer-stuck': one('payloadOrNever f u (encOf f.noBody (f.types.size + 1) p) with',
                                   'encOf f.noBody (f.types.size + 1) p with', 'never.err.iserr never.err.code'),
    # The address of a read-only copy in the coverage (`noMemPtr`).
    'nomem-copy-counted': one('    | .alloc => regAlloc f a i.ty || copyAlloc f a i.ty\n    | .bitcast _ (.inst b) | .fieldPtr (.inst b) _ | .sliceFieldPtr _ (.inst b) => noMemPtr',
                              '    | .alloc => regAlloc f a i.ty\n    | .bitcast _ (.inst b) | .fieldPtr (.inst b) _ | .sliceFieldPtr _ (.inst b) => noMemPtr',
                              'copy.nomem.copy'),
    'nomem-any-alloc': one('    | .alloc => regAlloc f a i.ty || copyAlloc f a i.ty\n    | .bitcast _ (.inst b) | .fieldPtr (.inst b) _ | .sliceFieldPtr _ (.inst b) => noMemPtr',
                           '    | .alloc => true\n    | .bitcast _ (.inst b) | .fieldPtr (.inst b) _ | .sliceFieldPtr _ (.inst b) => noMemPtr',
                           'copy.nomem.block'),
    # A store of a lane at a runtime index (`laneAt?`).
    'lane-store-bound-dropped': one('    checkBound f t k\n    match laneAt? f t a k.toNat with',
                                    '    match laneAt? f t a k.toNat with', 'lane.store.runtime.past'),
    'lane-store-little-order': one('(Zig.laneBitOf (byteOrder f) n d.bits k) d, align)',
                                   '(Zig.laneBitOf .little n d.bits k) d, align)', 'lane.store.runtime.big.first'),
    'lane-store-first-cell': one('(.cell c (k * size), Nat.gcd align size)', '(.cell c 0, Nat.gcd align size)',
                                 'lane.store.runtime.cell'),
    'lane-store-any-layout': one('      else if l.packedLanes || l.stridedLanes then\n        (packable? f c).map fun d =>',
                                 '      else if true then\n        (packable? f c).map fun d =>',
                                 'lane.store.runtime.layout'),
    # A NaN constant in memory (`nanIn`, `nanItem?`): its exact bits where the generated code writes them, and
    # none for a NaN that is a value or is stored as one.
    'store-nan-bits-dropped': one('  | v => if undefIn v || exact && nanIn f.noBody v then storeConst f', '  | v => if undefIn v then storeConst f',
                                  'nan.store.le.f32 nan.store.struct.be.f64 nan.store.array.le.f16 '
                                  'nan.store.nested.be.f80 nan.store.lane.le.f64'),
    'store-nan-value-exact': one(
        '    | w => storeEnc f (operandTy env v) p align w\n',
        '    | .float _ x => storeConst f (operandTy env v) p align (.float ((operandTy env v).getD 0) x.bits.toNat)\n'
        '    | w => storeEnc f (operandTy env v) p align w\n',
        'nan.value.store.le.f32 nan.value.store.be.f64 nan.value.store.be.f80 nan.lane.runtime.le.f64'),
    'memset-nan-bits-dropped': one('  match nanItem? f t v with\n', '  match (none : Option (Zig.Enc Value)) with\n',
                                   'nan.memset.le.f32 nan.memset.be.f80'),
    'lane-store-nan-exact': one('storePlace f env pl al q v (exact := false)', 'storePlace f env pl al q v (exact := true)',
                                'nan.lane.runtime.le.f32 nan.lane.runtime.be.f64'),
    # A slicing of an optional many-item pointer.
    'slice-opt-past-end': one('pure (Value.ofOpt (fun q => .slice ⟨q, n⟩) o)', 'pure (Value.ofOpt (fun q => .slice ⟨q, n + 1⟩) o)',
                              'slice.opt.bounds'),
    'slice-opt-untyped': one('    if (optPayloadTy? f i.ty).any f.plainSlice then pure', '    if true then pure',
                             'slice.opt.plain'),
    'placeholder-any-constant': one('  (a matches .int _ 0) &&', '  (a matches .int ..) &&', 'placeholder.one'),
    'placeholder-nullable': one('(a matches .int _ 0) && !f.nullPtr ty', '(a matches .int _ 0)', 'placeholder.nullable'),
    # Vectors: the lanes, the vector arms, vectors in memory and item pointers into them.
    'vec-lanes-reversed': one(
        '      pure (.ofList (← (List.range n).mapM fun k => evalPure f (laneEnv ops k) ⟨i.id, c, op⟩))',
        '      pure (.ofList (← (List.range n).reverse.mapM fun k => evalPure f (laneEnv ops k) ⟨i.id, c, op⟩))',
        'vec.add.wrap vec.cmp.lt'),
    'vec-lanes-length-unchecked': one('  | some (m, c) => if m = n then do pure (c, ← (← operand f env v).lanes n) else stuck',
                                      '  | some (m, c) => if true then do pure (c, ← (← operand f env v).lanes m) else stuck',
                                      'vec.lanes.length'),
    'vec-reduce-add-saturates': one('        | .add => Zig.addWrap x y\n', '        | .add => Zig.addSat s x y\n',
                                    'vec.reduce.add'),
    'vec-reduce-min-unsigned': one('        | .min => Zig.min s x y\n', '        | .min => Zig.min false x y\n',
                                   'vec.reduce.min.signed'),
    'vec-reduce-bool-xor-as-or': one('    | .xor => pure (.bool (x ^^ y))\n', '    | .xor => pure (.bool (x || y))\n',
                                     'vec.reduce.bool.xor'),
    'vec-select-swapped': one('pure (if ← q.asBool then x else y)', 'pure (if ← q.asBool then y else x)',
                              'vec.select'),
    'vec-shuffle-b-as-a': one('  | .b k => match ys[k]? with', '  | .b k => match xs[k]? with', 'vec.shuffle'),
    'vec-shuffle-undef-as-zero': one('  | .undef => stuck\n  | .value v => operand f env v',
                                     '  | .undef => pure (.int false 8 0)\n  | .value v => operand f env v',
                                     'vec.shuffle.undef'),
    'vec-shuffle-mask-size-unchecked': one('      if mask.size = n then do', '      if true then do',
                                           'vec.shuffle.mask'),
    'vec-splat-sentinel-dropped': one('    | some (some s) => do pure (.ofList (List.replicate n v ++ [← constAgg f.noBody s]))\n    | _ => stuck',
                                      '    | some (some s) => do pure (.ofList (List.replicate n v ++ [← constAgg f.noBody s]))\n    | _ => pure (.ofList (List.replicate n v))',
                                      'vec.splat.sentinel'),
    'vec-lane-cast-length-unchecked': one('    if m = n ∧ c = c\' ∧ vecLane f c then do pure (.ofList ((← v.lanes (m + if sentinel then 1 else 0)).take n))',
                                          '    if c = c\' ∧ vecLane f c then do pure (.ofList ((← v.lanes (m + if sentinel then 1 else 0)).take n))',
                                          'vec.bitcast.length'),
    'vec-lane-cast-sentinel-kept': one('.take n))\n    else stuck', '))\n    else stuck', 'vec.fromArray.sentinel'),
    'vec-mem-any-lanes-packed': one('    if w != 0 && vecKnown f l (w == 8 * Zig.intSizeAt (intCap f w) w) then',
                                    '    if w != 0 then', 'vec.mem.nolayout'),
    'vec-byte-lanes-all': one('  if byteLanes f t then checkBound f t k else do checkBound f t k; StateT.lift stuck',
                              '  checkBound f t k', 'vec.item.ptr.bits vec.item.ptr.bool'),
    'vec-byte-lanes-no-float': one('      | some (.int _ w) | some (.float w) =>\n        (f.layouts[v]?.any',
                                   '      | some (.int _ w) =>\n        (f.layouts[v]?.any', 'vec.item.ptr.float'),
    'vec-lane-any-kind': one('  f.types[c]? matches some (.int ..) || f.types[c]? matches some .bool || (floatTy? f c).isSome\n',
                             '  true\n', 'vec.lane.enum vec.lane.ptr'),
    'vec-float-reduce-other-order': one('(xs.foldlM (reduceStep f op) x)', '(xs.reverse.foldlM (reduceStep f op) x)',
                                        'vec.float.reduce.add'),
    'vec-float-reduce-f80-unchecked': one('  | x :: xs => softF80 f (x :: xs) (xs.foldlM (reduceStep f op) x)',
                                          '  | x :: xs => xs.foldlM (reduceStep f op) x',
                                          'vec.float.reduce.f80.aarch64'),
    'vec-float-reduce-one-route': one('    | .mul => pure (.float fmt (← floatArith f .mul x y))',
                                      '    | .mul => pure (.float fmt (Zig.Float.mul x y))',
                                      'vec.float.reduce.routes'),
    'vec-float-reduce-min-as-max': one('    | .min => pure (.float fmt (← floatMinMax false x y))',
                                       '    | .min => pure (.float fmt (← floatMinMax true x y))',
                                       'vec.float.reduce.min'),
    'ptr-int-address-dropped': one('  | .ptrInt t a => if f.ptrTy t then pure (.ptr ⟨none, a⟩) else stuck',
                                   '  | .ptrInt t _ => if f.ptrTy t then pure (.ptr Zig.Ptr.null) else stuck',
                                   'ptr.int.const flow.switch.ptr.first'),
    'vec-byte-lanes-before-bound': one('  if byteLanes f t then checkBound f t k else do checkBound f t k; StateT.lift stuck',
                                       '  if byteLanes f t then checkBound f t k else StateT.lift stuck',
                                       'vec.item.ptr.bits.bounds'),
    # Globals: pointer constants and `runtime_nav_ptr` (the memory at program start: start_mutations.py).
    'global-ptr-offset-dropped': one('    | true, some b => pure (.ptr ⟨some b, off⟩)\n',
                                     '    | true, some b => pure (.ptr ⟨some b, 0⟩)\n', 'global.offset'),
    'global-ptr-type-unchecked': one(
        '  | .ptrConst t g off => match f.ptrTy t || f.placeTy t, (f.globals[g]?).bind Global.block with\n',
        '  | .ptrConst t g off => match true, (f.globals[g]?).bind Global.block with\n', 'global.ptr.type'),
    # A pointer or slice in another constant (`ptrInit`, `sliceInit`), and the types around it.
    'const-ptr-offset-dropped': one('(blockOf g).map fun b => ⟨some b, Int.ofNat off⟩ else none',
                                    '(blockOf g).map fun b => ⟨some b, 0⟩ else none',
                                    'const.slice const.slice.item const.opt.ptr'),
    'const-ptr-type-unchecked': one('  | .ptrConst t g off => if f.ptrTy t || f.placeTy t then (blockOf g)',
                                    '  | .ptrConst t g off => if true then (blockOf g)', 'const.ptr.part.type'),
    'const-ptr-unassigned-block-zero': one('def globalBlock (f : Func) (g : Nat) : Option Nat := (f.globals[g]?).bind Global.block',
                                           'def globalBlock (f : Func) (g : Nat) : Option Nat := (f.globals[g]?).map (·.block.getD 0)',
                                           'const.ptr.part.unassigned'),
    'const-slice-type-unchecked': one('  | .int _ n => if f.sliceTy t then (ptrInit f blockOf p)',
                                      '  | .int _ n => if true then (ptrInit f blockOf p)', 'const.slice.type'),
    'const-slice-length-zero': one('fun q => ⟨q, BitVec.ofInt 64 n⟩ else none', 'fun q => ⟨q, 0⟩ else none',
                                   'const.slice const.opt.slice'),
    'const-opt-type-unchecked': one('  | .optSome t v => if optTy f t then do pure (.optSome (← constAgg f.noBody v)) else stuck',
                                    '  | .optSome t v => if true then do pure (.optSome (← constAgg f.noBody v)) else stuck',
                                    'const.opt.type'),
    # A store of a constant with an `undefined` part (`storeConst`), which only a block holds.
    'const-part-store-by-value': one('  | v => if undefIn v || exact && nanIn f.noBody v then storeConst f',
                                     '  | v => if exact && nanIn f.noBody v then storeConst f',
                                     'store.part.struct store.part.opt.flag store.part.local'),
    'const-part-store-in-register': one('  | .store _ v => clearOf a v && !partUndef v\n',
                                        '  | .store _ v => clearOf a v\n', 'store.part.local store.part.local.undef'),
    # `std.Thread` and `std.Io` in memory (`encOf`, `encFor`).
    'handle-mem-none': one('  else if handleTy f t then encOf f.noBody (f.types.size + 1) t\n',
                           '  else if false then encOf f.noBody (f.types.size + 1) t\n', 'handle.mem.thread handle.mem.io'),
    'handle-mem-thread-wide': one('encVia (Zig.threadEnc w) (fun tid', 'encVia (Zig.threadEnc (let _ := w; .w64)) (fun tid',
                                  'handle.mem.thread.w32'),
    'handle-mem-io-any-width': one('    | some .io => if f.dialect.ptrBytes == 8 then\n', '    | some .io => if true then\n',
                                   'handle.mem.io.w32'),
    # `Io.Group.init`: in memory (`encOf`, `encFor`), as a constant (`groupInit`) and its bytes (`constBytes`).
    'handle-mem-group-none': one('  | some .thread | some .io | some .ioGroup | some (.future _) => true\n',
                                 '  | some .thread | some .io | some (.future _) => true\n',
                                 'handle.mem.group bound.group.local bound.group.copy'),
    'handle-mem-group-as-io': one('(inferInstance : Zig.Enc Zig.IoGroup)', '(inferInstance : Zig.Enc Zig.Io)',
                                  'bound.group.local bound.group.global'),
    'handle-mem-group-any-width': one('    | some .ioGroup => if f.dialect.ptrBytes == 8 then\n', '    | some .ioGroup => if true then\n',
                                      'handle.mem.group.w32'),
    'const-group-parts-unchecked': one('if f.types[t]? == some .ioGroup && n == 0 then', 'if let _ := n; f.types[t]? == some .ioGroup then',
                                       'const.group.parts'),
    'const-group-type-unchecked': one('if f.types[t]? == some .ioGroup && n == 0 then', 'if let _ := (f, t); n == 0 then',
                                      'const.group.type'),
    'const-group-bytes-none': one('    | some .ioGroup, e => if elems.length == 0 then', '    | some .ioGroup, e => if false then',
                                  'bound.group.global const.group.part.undef'),
    'global-unassigned-block-zero': one(
        '  | .ptrConst t g off => match f.ptrTy t || f.placeTy t, (f.globals[g]?).bind Global.block with\n',
        '  | .ptrConst t g off => match f.ptrTy t || f.placeTy t, (f.globals[g]?).map fun gl => gl.block.getD 0 with\n',
        'global.unassigned'),
    'global-nav-plain-accepted': one(
        '  | some gl => if gl.threadlocal && f.plainPtr rt && pointee? f rt == some gl.ty then gl.tlsKey else none\n',
        '  | some gl => if f.plainPtr rt && pointee? f rt == some gl.ty then gl.tlsKey <|> gl.block else none\n',
        'global.tls.plain'),
    # Atomic operations (`evalAtomic`): the orders, the operations, the kinds of pointee, the byte
    # order, the operands.
    'atomic-acquire-relaxed': one('  | .acquire => some .acquire\n', '  | .acquire => some .relaxed\n',
                                  'atomic.order.pass atomic.order.rmw atomic.order.cas.failure'),
    'atomic-release-relaxed': one('  | .release => some .release\n', '  | .release => some .relaxed\n',
                                  'atomic.order.pass atomic.order.rmw atomic.order.cas.success',
                                  ('Atomics', ['mpWriter_step'])),
    'atomic-acqrel-relaxed': one('  | .acqRel => some .acqRel\n', '  | .acqRel => some .relaxed\n',
                                 'atomic.order.rmw.both'),
    'atomic-monotonic-stronger': one('  | .monotonic => some .relaxed\n', '  | .monotonic => some .acqRel\n',
                                     'atomic.order.store.relaxed atomic.order.load.relaxed '
                                     'atomic.order.cas.failure.relaxed', ('Atomics', ['mpWriterRelaxed_step'])),
    'atomic-seqcst-acqrel': one('  | .seqCst => some .seqCst\n', '  | .seqCst => some .acqRel\n',
                                'atomic.order.sc'),
    'atomic-unordered-relaxed': one('  | .unordered => none\n', '  | .unordered => some .relaxed\n',
                                    'atomic.rmw.unordered'),
    'atomic-write-order-unchecked': one('  | .release | .acqRel => true\n', '  | .release | .acqRel => false\n',
                                        'atomic.load.release atomic.cas.fail.release'),
    'atomic-read-order-unchecked': one('  | .acquire | .acqRel => true\n', '  | .acquire | .acqRel => false\n',
                                       'atomic.store.acquire'),
    'atomic-rmw-xchg-as-add': table('xchg', '.xchg', '.add', 'atomic.rmw.xchg'),
    'atomic-rmw-add-as-xor': table('add', '.add', '.xor', 'atomic.rmw.add'),
    'atomic-rmw-sub-as-add': table('sub', '.sub', '.add', 'atomic.rmw.sub'),
    'atomic-rmw-and-as-or': table('and', '.and', '.or', 'atomic.rmw.and'),
    'atomic-rmw-nand-as-and': table('nand', '.nand', '.and', 'atomic.rmw.nand'),
    'atomic-rmw-or-as-xor': table('or', '.or', '.xor', 'atomic.rmw.or'),
    'atomic-rmw-xor-as-or': table('xor', '.xor', '.or', 'atomic.rmw.xor'),
    'atomic-rmw-max-as-min': table('max', '.max', '.min', 'atomic.rmw.max'),
    'atomic-rmw-min-as-max': table('min', '.min', '.max', 'atomic.rmw.min'),
    'atomic-rmw-unsigned': one('Zig.atomicRmwCOf o (rmwOf op) s r a q x', 'Zig.atomicRmwCOf o (rmwOf op) false r a q x',
                               'atomic.rmw.max.signed atomic.rmw.min.signed'),
    'atomic-bool-arith': one('some (.bits boolPacked 1 false)', 'some (.bits boolPacked 1 true)', 'atomic.or.bool'),
    'atomic-enum-arith': one('.map (.bits d · false)', '.map (.bits d · true)', 'atomic.add.enum'),
    'atomic-packed-no-arith': one('.map (.bits d · true)', '.map (.bits d · false)', 'atomic.add.packed'),
    'atomic-ptr-32bit': one('| some (.ptr ..) => if f.dialect.ptrBytes == 8 && f.plainPtr t then some (.ptr false)',
                            '| some (.ptr ..) => if f.plainPtr t then some (.ptr false)', 'atomic.ptr.32bit'),
    'atomic-ptr-nullable': one('| some (.ptr ..) => if f.dialect.ptrBytes == 8 && f.plainPtr t then some (.ptr false)',
                               '| some (.ptr ..) => if f.dialect.ptrBytes == 8 && f.ptrTy t then some (.ptr false)',
                               'atomic.cptr'),
    'atomic-padded-load-unmasked': one('    | .load => f.dialect.masksPadding\n', '    | .load => true\n',
                                       'atomic.padded.load.stage2'),
    'atomic-padded-cas-admitted': one('    | .rmw .max | .rmw .min | .cmpxchg => false\n',
                                      '    | .rmw .max | .rmw .min | .cmpxchg => true\n',
                                      'atomic.padded.max atomic.padded.cas'),
    'atomic-padded-rmw-unmasked': one('f.dialect.masksPadding && (w ≤ 8 || !f.dialect.bigEndian)',
                                      '(w ≤ 8 || !f.dialect.bigEndian)', 'atomic.padded.rmw.stage2'),
    'atomic-padded-rmw-big': one('f.dialect.masksPadding && (w ≤ 8 || !f.dialect.bigEndian)',
                                 'f.dialect.masksPadding', 'atomic.rmw.padded.big'),
    'atomic-packed-max-any-backend': one('    | .rmw .max | .rmw .min => arith && f.dialect.llvmLowered\n',
                                         '    | .rmw .max | .rmw .min => arith\n', 'atomic.max.packed.stage2'),
    'atomic-cell-value-bits': one('.int s w (if f.dialect.bigEndian && 8 < w then cell else w)', '.int s w w',
                                  'atomic.load.padded.big'),
    'atomic-store-zero-extended': one('(if s then x.signExtend cell else x.setWidth cell)', '(x.setWidth cell)',
                                      'atomic.store.padded.big.signed'),
    'atomic-load-little': one('  | some r => Zig.atomicLoadCOf o r a p\n', '  | some r => Zig.atomicLoadCOf .little r a p\n',
                              'atomic.load.big'),
    'atomic-store-little': one('  | some r => Zig.atomicStoreCOf o r a p x\n',
                               '  | some r => Zig.atomicStoreCOf .little r a p x\n', 'atomic.store.big'),
    'atomic-load-bits-little': one('Zig.atomicLoadAsCOf .big Value', 'Zig.atomicLoadAsCOf .little Value',
                                   'atomic.load.packed.big'),
    'atomic-store-bits-little': one('Zig.atomicStoreAsCOf .big', 'Zig.atomicStoreAsCOf .little',
                                    'atomic.store.packed.big'),
    'atomic-rmw-bits-little': one('Zig.atomicRmwAsCOf .big', 'Zig.atomicRmwAsCOf .little', 'atomic.add.packed.big'),
    'atomic-cas-bits-little': one('Zig.cmpxchgAsCOf .big', 'Zig.cmpxchgAsCOf .little', 'atomic.cas.packed.big'),
    'atomic-cas-strong-as-weak': one(
        'if weak then Zig.cmpxchgWeakCOf o s l a p x y else', 'if true then Zig.cmpxchgWeakCOf o s l a p x y else',
        'atomic.cas.strong.spurious'),
    'atomic-cas-orders-swapped': one('← cmpxchgInt o weak s l a q x y', '← cmpxchgInt o weak l s a q x y',
                                     'atomic.order.cas.success atomic.order.cas.failure'),
    'atomic-cas-operands-swapped': one('← cmpxchgInt o weak s l a q x y', '← cmpxchgInt o weak s l a q y x',
                                       'atomic.cas.hit atomic.cas.hit.cell'),
    'atomic-cas-ptr-strong': one('if weak then Zig.cmpxchgWeakPtrC s l a p x y else',
                                 'if false then Zig.cmpxchgWeakPtrC s l a p x y else', 'atomic.ptr.cas.spurious'),
    'atomic-optptr-as-ptr': one('pure (.ofOpt .ptr (← atomicLoadPtr (Option Zig.Ptr) (orderOf? ord) a q))',
                                'pure (.ptr ((← atomicLoadPtr (Option Zig.Ptr) (orderOf? ord) a q).getD .null))',
                                'atomic.optptr.load atomic.optptr.load.null'),
    # Bound concurrent calls (`callValue`, `evalBound`): the spawn, its policy and its target, the joins,
    # the futex waits and the wake, `Io.Group` and `Io.checkCancel`.
    'bound-spawn-policy-available': one('(← Zig.spawnWithPolicyC T.policy t)', '(← Zig.spawnWithPolicyC .available t)',
                                        'bound.spawn.fallible'),
    'bound-spawn-policy-fallible': one('(← Zig.spawnWithPolicyC T.policy t)', '(← Zig.spawnWithPolicyC .fallible t)',
                                       'bound.spawn.available'),
    'bound-join-dropped': one('=> do Zig.joinC (← thread h); pure .void', '=> do let _ ← thread h; pure .void',
                              'bound.spawn.join'),
    'bound-detach-dropped': one('=> do Zig.detachC (← thread h); pure .void', '=> do let _ ← thread h; pure .void',
                                'bound.detach.join'),
    # A task of a group as a thread of its own, which does not enter and leave the group.
    'bound-group-concurrent-as-thread': one('(spawnTarget T (some p) worker (← val capture))',
                                            '(spawnTarget T none worker (← val capture))', 'bound.groupConcurrent.leave'),
    'bound-group-async-as-thread': one('(do spawnTarget T (some p) worker (← operand c.func env capture))',
                                       '(do spawnTarget T none worker (← operand c.func env capture))',
                                       'bound.groupAsync.leave'),
    'bound-futex-cancelable-swapped': one('(fn == .futexWait)', '(fn != .futexWait)',
                                          'bound.futexWait.miss bound.futexWait.hit'),
    'bound-futex-wait-little': one('Zig.futexWaitCOf .big (n := d.bits)', 'Zig.futexWaitCOf .little (n := d.bits)',
                                   'bound.futexWaitU.big'),
    'bound-futex-wait-cancelable-little': one(
        'Zig.futexWaitCancelableCOf .big (n := d.bits)', 'Zig.futexWaitCancelableCOf .little (n := d.bits)',
        'bound.futexWait.big'),
    'bound-futex-any-width': one('      if d.bits != 32 || !d.det then Zig.callRC stuck else do\n', '      if false then Zig.callRC stuck else do\n',
                                 'bound.futexWaitU.width'),
    'bound-futex-wake-none': one('Zig.futexWakeC (← io i) (← ptr p) (← Zig.callRC (do (← operand f env n).asInt 32))',
                                 'Zig.futexWakeC (← io i) (← ptr p) 0', 'bound.futexWake'),
    'bound-group-concurrent-available': one('Zig.groupConcurrentWithPolicyC T.policy', 'Zig.groupConcurrentWithPolicyC .available',
                                            'bound.groupConcurrent.fallible'),
    'bound-group-await-cancels': one(
        '    pure (.ofExcept (fun _ => .void) (← Zig.groupAwaitC (← ptr g) (← io i)))',
        '    do Zig.groupCancelC (← ptr g) (← io i); pure (.errOk .void)', 'bound.groupAwait.no.cancel'),
    'bound-group-cancel-awaits': one('do Zig.groupCancelC (← ptr g) (← io i); pure .void',
                                     'do let _ ← Zig.groupAwaitC (← ptr g) (← io i); pure .void', 'bound.groupCancel'),
    'bound-check-cancel-never': one('do pure (.ofExcept (fun _ => .void) (← Zig.checkCancelC (← io i)))',
                                    'do let _ ← Zig.checkCancelC (← io i); pure (.errOk .void)', 'bound.groupCancel'),
    # The call's monotonicity proof follows the dropped call, so the module builds and the checks decide.
    'bound-group-async-eager-dropped': both([
        ('        let _ ← StateT.lift (c.call name vs)\n        pure .void\n',
         '        let _ := (name, vs)\n        pure .void\n'),
        ('      · exact monotone_bind _ _ _ (hcall _ _) (monotone_const _)', '      · exact monotone_const _')],
        'bound.groupAsync.await bound.groupAsync.eager'),
    'bound-group-async-unregistered': one('      Zig.callMC (Zig.Thread.groupAdd g tid)\n', '      let _ := (g, tid)\n',
                                          'bound.groupAsync.await'),
    'bound-io-model-ignored': one('boundStdFn? name f.ioModel', 'boundStdFn? name .std', 'bound.translated'),
    'valok-thread-any-handle': one('  | .thread, .handle (.thread _) => true\n', '  | .thread, .handle _ => true\n',
                                   'bound.arg.thread.wrong', proof=['valOk_thread']),
    'valok-io-any-handle': one('  | .io, .handle .io => true\n', '  | .io, .handle _ => true\n', 'bound.arg.io.wrong', proof=['valOk_io']),
    'valok-group-any-handle': one('  | .ioGroup, .handle .ioGroup => true\n', '  | .ioGroup, .handle _ => true\n',
                                  'bound.arg.group.wrong'),
    # Registry models: a name that the registry does not have, and a value of another type.
    'model-name-unchecked': one('  if p.isModel name then do modelValue p name (← Models.ext p name args) else StateT.lift stuck\n',
                                '  do modelValue p name (← Models.ext p name args)\n', '', proof=['modelCall_stuck']),
    'model-type-unchecked': one('  match p.callRet? name with\n  | some (f, t) => if valOkIn f (f.types.size + 1) t v then pure v else StateT.lift stuck',
                                '  match p.callRet? name with\n  | some (f, t) => let _ := (f, t); pure v',
                                'model.type'),
    # The words of the oracle: `@returnAddress` and the transcendental functions.
    'retaddr-constant': one('(← Zig.returnAddress)', '0', 'retaddr.words'),
    'retaddr-w32-full-word': one('pure (.int false 32 (← Zig.returnAddressOf .w32))',
                                 'pure (.int false 64 (← Zig.returnAddress))', 'retaddr.w32'),
    'libm-sin-is-cos': one('  | .sin => .sin | .cos => .cos |', '  | .sin => .cos | .cos => .sin |', 'libm.scalar'),
    'libm-always-folds': one('folds := f.dialect.libmFolds }', 'folds := true }', 'libm.no.folds'),
    'libm-lanes-reversed': one('pure (.ofList (ys.map (.float fmt)))', 'pure (.ofList (ys.reverse.map (.float fmt)))',
                               'libm.lanes'),
    'libm-f80-unchecked': one('    StateT.lift (softF80 f [v] (pure ()))\n', '', 'libm.f80.unnormal.aarch64'),
    'os-target-macos-is-linux': one('  | "macos" => some .macos\n', '  | "macos" => some .linux\n',
                                    'os.mmap.macos os.mmap.macos.flags'),
    'os-munmap-skipped': one('BodyMonad.shared (Zig.Os.munmap os s)', 'BodyMonad.shared (let _ := (os, s); pure ())',
                             'os.munmap.use'),
    'os-clock-linux-is-darwin': one('BodyMonad.conc (Zig.Os.Linux.clock_gettime os clock tp)',
                                    'do let _ ← BodyMonad.conc (Zig.Os.Darwin.clock_gettime os clock tp); pure 0',
                                    'os.clock os.clock.number'),
    # A flags operand that is an enum (`clockid_t`): `bits32` without it, and any tag as a value.
    'os-bits-enum-dropped': one('  match (operandTy env v).bind (packable? f) with\n  | some d =>\n    if h : d.bits = 32',
                                '  match (operandTy env v).bind (fun t => if (enumTag? f t).isSome then none else packable? f t) with\n'
                                '  | some d =>\n    if h : d.bits = 32', 'os.clock.enum os.clock.enum.open'),
    'packed-enum-unnamed-operand': one(" && (!exhaustive || v.named fields)", '', 'os.clock.enum.unnamed'),
    'os-env-dropped': one('  osEnv := osEnv\n', '  osEnv := none\n', 'os.clock os.clock.macos'),
}

# name -> the edit of Canon.lean that drops one rewrite's condition, and the CanonRewrites check
# that must fail. The designated mutants of assurance/mutation-map.json (V02), one per rewrite
# that a certificate still lists as trusted.
CANON = {
    # boolOps: an integer `bit_and` of Zig 0.17.1 renamed to `bool_and`.
    'bool-ops-int-and-as-bool': one(
        '    | "bit_and" => if boolTyped i.ty then { i with tag := "bool_and" } else i',
        '    | "bit_and" => if true then { i with tag := "bool_and" } else i', 'boolOps.int.bit_and'),
    # argRanks: an `arg` takes its rank among the args, not the runtime slot of that rank.
    'arg-ranks-rank-as-slot': one(
        '  let rank (p : Nat) : Nat := slots[(ranks.idxOf? p).getD slots.size]!\n  let body := rewriteBody',
        '  let rank (p : Nat) : Nat := (ranks.idxOf? p).getD slots.size\n  let body := rewriteBody', 'argRanks.slot'),
    # Decoding (`decodeRaw`) does not rank: a fired `argRanks` would no longer decode alike, and
    # every unranked snapshot would read source indices as slots.
    'decode-without-ranks': one('RawFunc := return versionTags (← errTraces (← argRanks f))',
                                'RawFunc := return versionTags (← errTraces f)', 'decode.ranks'),
    # Decoding does not resolve the error return trace: a fired `errTraces` would stay trusted.
    'decode-without-traces': one('RawFunc := return versionTags (← errTraces (← argRanks f))',
                                 'RawFunc := return versionTags (← argRanks f)', 'decode.traces'),
    # The canonical function's check accepts what decoding would rank again.
    'decodes-as-itself-any': one('  | .ok g => g.body == f.body && g.errTrace == f.errTrace && g.params == f.params &&\n'
                                 '      g.types.size == f.types.size\n',
                                 '  | .ok _ => true\n', 'decode.self.unranked decode.self.traced'),
    # errTraces: a call whose callee takes the error return trace does not pass it.
    'err-traces-call-without-trace': one('.push { i with args := i.args.push (.inst v), errTrace := none }',
                                         '.push { i with args := i.args, errTrace := none }',
                                         'errTraces.call errTraces.set'),
    # errTraces: a function that sets its own trace goes on with the one it received.
    'err-traces-set-ignored': one('        pure (some (Val.inst p, t))', '        pure (some (Val.inst hidden, t))',
                                  'errTraces.set'),
    # errTraces: a trace that is set after a use of it: the use would read the local before its store.
    'err-traces-set-after-use': one('      if (all.takeWhile (·.id != s.id)).any reads || (all.filter isSet).size != 1 then',
                                    '      if (all.filter isSet).size != 1 then', 'errTraces.set.late'),
    # dropDeadAllocPlaceholders: a placeholder that is read is dropped.
    'alloc-placeholder-read-dropped': one('  if read then return f\n', '  if false then return f\n',
                                          'dropDeadAllocPlaceholders.read'),
    # dropDeadRuntimeLanePtrs: a runtime lane pointer that is read is dropped.
    'lane-ptr-read-dropped': one('(i.ty.bind (f.layouts[·]?)).any (·.runtimeLane) && !read.contains i.id',
                                 '(i.ty.bind (f.layouts[·]?)).any (·.runtimeLane)', 'dropDeadRuntimeLanePtrs.read'),
    # laneElemPtrs: a cast to a lane pointer is an item pointer to another lane.
    'lane-cast-other-lane': one('args := i.args.push .void }', 'args := i.args.push (.int 0 0) }', 'laneElemPtrs.lane'),
    # forwardReadOnlyCopies: a read of a slice item, or of a part of one, becomes a read of the item.
    'copy-folds-slice-item': both([
        ('  | "ptr_slice_len_ptr" => some ("slice_len", none)\n',
         '  | "ptr_slice_len_ptr" => some ("slice_len", none)\n  | "slice_elem_ptr" => some ("slice_elem_val", none)\n'),
        ('    | "bitcast", some (.inst a) => if copyVal.contains a then ptrs := ptrs.insert i.id\n',
         '    | "bitcast", some (.inst a) => if copyVal.contains a then ptrs := ptrs.insert i.id\n'
         '    | "slice_elem_ptr", _ => ptrs := ptrs.insert i.id\n'),
        ('        | some i => i.tag == "bitcast" ||\n',
         '        | some i => i.tag == "bitcast" || i.tag == "slice_elem_ptr" ||\n')],
        'forwardReadOnlyCopies.slice.item forwardReadOnlyCopies.slice.item.field '
        'forwardReadOnlyCopies.slice.stricter.align'),
    # forwardReadOnlyCopies: a copy of a local's address goes, and with it the local's memory block.
    'copy-local-address-forwarded': one('    if holds.isEmpty then break\n', '    if true then break\n',
                                        'forwardReadOnlyCopies.local.address'),
    # forwardReadOnlyCopies: the same for a copied slice whose item pointer is read, and for the address of that item pointer.
    'copy-local-items-forwarded': one('(forwardCopies {} g copyPart?)', '(forwardCopies {} g)',
                                      'forwardReadOnlyCopies.local.items'),
    'copy-local-items-address-forwarded': one('(copyPart? i).isSome then i.args', '(projection? i).isSome then i.args',
                                              'forwardReadOnlyCopies.local.items.address'),
    # forwardReadOnlyCopies: a read that can run before the copy's store is forwarded the value.
    'copy-read-before-store-forwarded': one('              runsAfter pos s.id u.id) then', '              true) then',
                                            'forwardReadOnlyCopies.read.before.store'),
    # forwardReadOnlyCopies: a cast that is no plain view of the copy is forwarded
    # (docs/architecture-audit/2026-12-24-canon-copy-cast.md).
    'copy-stricter-align-forwarded': one('| some a, some b => b ≤ a | _, _ => false\n', '| some _, some _ => true | _, _ => false\n',
                                         'forwardReadOnlyCopies.stricter.align'),
    'copy-bit-pointer-forwarded': one('if plainPtrOf t l then', 'if plainPtrOf t (l.map ({ · with hostSize := 0 })) then',
                                      'forwardReadOnlyCopies.bit.pointer'),
    'copy-allowzero-forwarded': one('if plainPtrOf t l then', 'if plainPtrOf t (l.map ({ · with allowzero := false })) then',
                                    'forwardReadOnlyCopies.allowzero'),
    'copy-c-pointer-forwarded': one('if plainPtrOf t l then',
                                    'if plainPtrOf (t.map fun | .ptr _ c d => .ptr "one" c d | t => t) l then',
                                    'forwardReadOnlyCopies.c.pointer'),
    'copy-volatile-forwarded': one('if plainPtrOf t l then', 'if plainPtrOf t (l.map ({ · with isVolatile := false })) then',
                                   'forwardReadOnlyCopies.volatile.alloc'),
    # An item pointer that is more aligned than the item read loads with becomes that read, and its
    # alignment check is lost (docs/architecture-audit/2026-12-24-narrowed-reads.md, 2): one mutant
    # per pattern (`itemAligned`).
    'item-read-slice-stricter-align': one('if itemAligned f tyOf x && u.tag == "load"', 'if u.tag == "load"',
                                          'itemReads.slice.stricter.align'),
    'item-read-ptr-stricter-align': one('if !lane && itemAligned f tyOf x && u.tag', 'if !lane && u.tag',
                                        'itemReads.ptr.stricter.align'),
    # itemReads: an item pointer with a second use is folded with its first one.
    'item-read-second-use': one('    | #[u] => some u\n    | _ => none\n  -- The non-debug',
                                '    | us => us[0]?\n  -- The non-debug', 'itemReads.second.use'),
    # itemReads: a whole-array load and its item become the read of the item
    # (docs/architecture-audit/2026-12-24-narrowed-reads.md, 1).
    'item-read-folds-whole-array': one(
        '    | _, _, _, _ => pure ()\n  let body := rewriteBody',
        '    | "load", some p, _, some u =>\n'
        '      if u.tag == "array_elem_val" && u.args[0]? == some (.inst x.id) then\n'
        '        if let some i := u.args[1]? then\n'
        '          repl := repl.insert u.id ("ptr_elem_val", p, i); gone := gone.insert x.id\n'
        '    | _, _, _, _ => pure ()\n  let body := rewriteBody',
        'itemReads.whole.local itemReads.whole.checked itemReads.whole.parameter'),
    # dropTrueChecks: `0 <= x` counts as always true for a signed `x`.
    'true-check-signed-dropped': one('        | ("cmp_lte", #[.int t 0, _]) => unsigned (some t)',
                                     '        | ("cmp_lte", #[.int _ 0, _]) => true', 'dropTrueChecks.signed'),
    # dropTrueChecks: a pointer comparison repeats an earlier one whatever lies between them.
    'true-check-ptr-past-call': one('        k\' == k && (k.2.all intVal || (ep.isSome && ep\' == ep))',
                                    '        k\' == k', 'dropTrueChecks.ptr.past.call'),
    # dropTrueChecks: the memory epoch is taken at the check, not at its comparison (the first
    # fail-closed attempt for dup_not_ub, docs/architecture-audit/canon-true-checks.md).
    'true-check-ptr-epoch-at-check': one('      let ep := epochs[c]?', '      let ep := epochs[i.id]?',
                                         'dropTrueChecks.ptr.compared.before.call'),
    # sinkPastChecks: any instruction on a nullable pointer moves past the checks, not only a
    # pointer formation.
    'sink-any-nullable-operand': one('  formation && ((i.args[0]?).bind tyOf).any (nullablePtrTy f.types f.layouts)',
                                     '  ((i.args[0]?).bind tyOf).any (nullablePtrTy f.types f.layouts)',
                                     'sinkPastChecks.load'),
    # sinkPastChecks: a pointer formation moves past a call when a safety check follows it.
    'sink-past-call': one('    let between := (b.extract (p + 1) (p + 1 + q)).takeWhile sinkPassable',
                          '    let between := b.extract (p + 1) (p + 1 + q)', 'sinkPastChecks.call'),
    # sinkPassable: an atomic load counts as an instruction that leaves the memory alone. In a
    # concurrent function the thread stops there (CanonConc.lean, `sync_not_ub`).
    'pass-atomic-load': one('  "slice_elem_ptr", "struct_field_ptr", ',
                            '  "slice_elem_ptr", "atomic_load", "struct_field_ptr", ',
                            'dropTrueChecks.ptr.past.atomic sinkPastChecks.atomic'),
}

# name -> the edit of CanonCertificate.lean that puts a rewrite bound only up to `≼` on the wrong
# report line, and the CanonLines check that must fail.
CERT = {
    # A `≼` binding reported as an equality: the rewrite leaves both lines.
    'ub-bound-as-equal': one('  else if ubDropBound pre post || sinkBound pre post then some .ub',
                             '  else if ubDropBound pre post || sinkBound pre post then some .eq',
                             'lines.itemReads.ub'),
    # A forwarded copy without the check that every kept local keeps its class (`Copies.fwdOk`).
    'copy-bound-unchecked': one('  Copies.fwdOk gone.contains pre && sameFunction', '  sameFunction',
                                'lines.copy.class.trusted'),
    # A pointer whose formation is stuck counts as a `≼` binding.
    'ub-stuck-formation-bound': one(' || formed pre (types[·]?) undefs i', ' || true', 'lines.lanePtr.array.trusted'),
    # A field pointer of a placeholder that is no pointer of `Sem` counts as a `≼` binding.
    'ub-stuck-field-bound': one(' && (Sem.ptrAlignOf f i.ty).isSome', '',
                                'lines.placeholder.field.type.trusted'),
    # 0.17.1's cast to a lane pointer without the binding to its theorem.
    'lane-cast-unbound': one(' || lanesBound pre post', '', 'lines.laneCast.bound'),
    # The pairs are compared with their debug information only: a source line between an item pointer
    # and its `load` keeps `itemReads` trusted.
    'debug-between-unbound': one('  boundRelAsIs pre post <|> do boundRelAsIs (← noDebug? pre) (← noDebug? post)',
                                 '  boundRelAsIs pre post', 'lines.itemReads.spaced.ub'),
    # The debug information goes without the obligation of `Drop.execFunc_noDebug`.
    'debug-drop-unchecked': one('if Drop.noDebugOk debug.contains f then some', 'if true then some',
                                'lines.noDebug.id.trusted'),
    # A function that loses a `0 <= x` and a repeated check is bound by the first theorem only.
    'true-checks-not-composed': one('  else if trueChecksBound pre post ||', '  else if zeroLeBound pre post ||',
                                    'lines.trueChecks.both.bound lines.trueChecks.both.le'),
    # ... without the check that the rest are repetitions: the only check of a comparison may go.
    'true-checks-rest-unchecked': one('  zeroLeBound pre mid && dupBound mid post', '  zeroLeBound pre mid',
                                      'lines.trueChecks.first.trusted'),
    # ... without the obligation of the `0 <= x` drop (`Walk.keeps`).
    'true-checks-zero-unchecked': one('  zeroLeBound pre mid && dupBound mid post', '  dupBound mid post',
                                      'lines.trueChecks.class.trusted'),
}

# name -> the edit of SemItem.lean that widens the class of silent casts, and the declaration whose
# proof it breaks.
CAST = {
    # A `bitcast` to any type (an enum's checks its tag and panics).
    'cast-any-type': one('  | .bitcast _ a => !a.isUndef && f.ptrTy ty\n', '  | .bitcast _ a => !a.isUndef\n', '',
                         proof=['evalMem_ptrCast_silent']),
}

# name -> the edit of CanonBoolOps.lean that widens the renamed types, and the declaration whose
# proof it breaks.
BOOL = {
    # Every vector's `bit_and`, an integer one's too.
    'bool-ops-any-vector': one('  | .vector _ c => (f.types[c]? matches some .bool)\n', '  | .vector _ _ => true\n',
                               '', proof=['evalMem_boolTy']),
}

# name -> the edit of SemDrop.lean that breaks the fold of an item pointer and its `load`, or drops a
# condition of its obligation, and the declarations whose proofs it breaks.
FOLD_OK = '    f.sliceTy t == slice && f.ptrTy tx &&\n'
DROP = {
    # The fold reads item 0 whatever the index is.
    'fold-other-index': one('.ptrElemVal p idx\n  | op => op', '.ptrElemVal p (.int 0 0)\n  | op => op', '',
                            proof=['execInst_fold']),
    # A slice base read as a pointer's item.
    'fold-any-base': one(FOLD_OK, '    f.ptrTy tx &&\n', '', proof=['foldOk_elim']),
    # An item pointer that `Sem` does not load through (a bit-pointer, a `volatile` one).
    'fold-any-pointer-type': one(FOLD_OK, '    f.sliceTy t == slice &&\n', '', proof=['foldOk_elim']),
    # An item pointer with another alignment than the item read loads with.
    'fold-any-alignment': one('      itemPtrAligned f.layouts[t]? f.layouts[tx]? f.layouts[tu]? &&\n', '', '',
                              proof=['foldOk_elim']),
    # A `load` of another size than the pointee.
    'fold-any-size': one('| some (size, _), some (size\', _) => size == size\'', '| some _, some _ => true', '',
                         proof=['foldOk_elim']),
    # A `load` of another pointer than the one before it.
    'fold-any-load': one('    y == i.id && T i.id', '    T i.id', '', proof=['pairOk_elim']),
    # A pointer that something after the pair still reads.
    'fold-read-later': one('pairOk T f i j slice && freeBody i.id (dropBody D F rest) &&', 'pairOk T f i j slice &&',
                           '', proof=['okBody_fuse']),
    # A `load` that goes as debug information: `Drop.execFunc_dropDebug` is an equality for `line` and `dbg`.
    'drop-load-as-debug': one('  | .line _ | .dbg .. => true\n', '  | .line _ | .dbg .. | .load _ => true\n', '',
                              proof=['execBody_drop_next']),
}

# name -> the edit of SemView.lean that weakens a hypothesis of `execFunc_view`, and the
# declarations of SemView.lean whose proofs it breaks. The designated mutants of
# assurance/mutation-map.json (V01; `view-call-slot-unchecked` V02).
VIEWS = {
    # A read-only block (`RoBlock`, of `GlobalsRo`) without the kind condition: a writable global
    # block (`.global`) records the view's loads, so the view's memory is no longer `m₀`
    # (ViewGlobals.lean, `view.global.var.records`); the proof that a load keeps the memory breaks.
    'globals-ro-kind-dropped': one(
        '  ∃ blk, m₀.blocks[b]? = some blk ∧ blk.kind = .constGlobal ∧ BytesIn R blk.bytes\n',
        '  ∃ blk, m₀.blocks[b]? = some blk ∧ BytesIn R blk.bytes\n', '', proof=['memFree_loadBytes']),
    # ... without the pointer-byte condition: a pointer loaded from a `const` block may point into
    # a writable block (ViewGlobals.lean, `view.global.ptr.records`); the proof that loaded bytes
    # point into the blocks breaks.
    'globals-ro-bytes-dropped': one(
        '  ∃ blk, m₀.blocks[b]? = some blk ∧ blk.kind = .constGlobal ∧ BytesIn R blk.bytes\n',
        '  ∃ blk, m₀.blocks[b]? = some blk ∧ blk.kind = .constGlobal\n', '', proof=['memFree_loadBytes']),
    # A call that fits (`ViewCall.fits`) without the test that a slot names the slice parameter that
    # the call passes: the callee's answer is known for another slice (ViewGlobals.lean,
    # `view.call.slot.run`, `view.call.slot.view`); the proof that the slots get the caller's
    # arguments breaks.
    'view-call-slot-unchecked': one(
        '(V k).isSome && (argAt f k).any (·.1 == p.2)', '(V k).isSome', '', proof=['ViewCall.fits_args']),
}

# The hypothesis `Mem.ReadsWf` of `Sem.run_congr` and of a memory caller's certificate, one condition
# weakened to a triviality each: SemReads.lean's proofs of the checks that depend on it break. The
# counterexamples are theorems of ReadCongr.lean. The designated mutants of
# assurance/mutation-map.json (V02).
OWN_CLOCK = '(m.clocks[m.current]!).get m.current'
READ_CONGR = {
    # A running thread without a clock: an access is not counted (`running_needed`).
    'reads-wf-running-dropped': one(
        '  running : m.current < m.clocks.size\n', '  running : m.current ≤ m.current\n', '',
        proof=['_root_.Zig.Mem.ReadsWf.recorded']),
    # An access that has observed accesses the running thread has not made yet (`entries_needed`): the
    # race check of a store.
    'reads-wf-entries-dropped': one(
        '  entries : m.ClockWf\n', '  entries : m.clocks = m.clocks\n', '', proof=['raceAt_none_of']),
    # Another thread that has (`threads_needed`): the race check of the end of a block.
    'reads-wf-threads-dropped': one(
        f'(m.clocks[t]!).get m.current ≤ {OWN_CLOCK}\n  own',
        '(m.clocks[t]!).get m.current ≤ (m.clocks[t]!).get m.current\n  own', '', proof=['freeRaces_of']),
    # An own read that has observed another thread's access which the running thread has not
    # (`own_needed`): a race of a thread with itself.
    'reads-wf-own-dropped': one(
        'e.tid = m.current → VClock.le e.clock (Near.next m) = true\n',
        'e.tid = m.current → VClock.le e.clock e.clock = true\n', '', proof=['raceAt_none_of']),
}

FAMILIES = {'sem': SEM, 'canon': CANON, 'cert': CERT, 'drop': DROP, 'cast': CAST, 'bool': BOOL,
            'view': VIEWS, 'reads': READ_CONGR}
MUTANTS = {name: (group, mutant) for group, mutants in FAMILIES.items() for name, mutant in mutants.items()}
assert len(MUTANTS) == sum(map(len, FAMILIES.values())), 'a mutant name occurs in two groups'


def lean(cwd, *args):
    """`lake env lean ARGS` in the tree CWD: (returncode, stdout and stderr)."""
    done = subprocess.run(['lake', 'env', 'lean', *map(str, args)], cwd=cwd, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800, check=False)
    return done.returncode, done.stdout


def fixture(cwd, path):
    """The fixture PATH in the tree CWD: (returncode, the checks that passed, the checks that failed)."""
    rc, out = lean(cwd, '--run', path)
    summary = re.search(r'^checks: (\d+), failed: (\d+)$', out, re.M)
    passed, failed = (set(re.findall(rf'^check {word} (\S+)$', out, re.M)) for word in ('ok', 'FAILED'))
    if not summary or (int(summary[1]), int(summary[2])) != (len(passed) + len(failed), len(failed)):
        sys.stderr.write(out[-4000:])
        raise SystemExit(f'{path}: the run did not complete')
    return rc, passed, failed


def olean(source):
    return Path('.lake/build/lib/lean') / Path(source).with_suffix('.olean')


def build(tree, name, source):
    """Compile the tree's SOURCE over the tree's build outputs; a failure is an invalid mutant."""
    rc, out = lean(tree, '-o', olean(source), source)
    if rc != 0:
        sys.stderr.write(out[-4000:])
        raise SystemExit(f'{name}: {source} does not build with the mutant (an invalid mutant)')


def control():
    """Every fixture passes on the checkout, and every check a mutant names exists."""
    for group, (_, path) in GROUPS.items():
        rc, passed, failed = fixture(ROOT, path)
        if rc != 0 or failed:
            raise SystemExit(f'{path}: the unmutated source fails {sorted(failed)}')
        named = {check for owner, mutant in MUTANTS.values() if owner == group for check in mutant['kills']}
        if named - passed:
            raise SystemExit(f'{SELF}: no such check in {path}: {sorted(named - passed)}')
        print(f'{path}: {len(passed)} checks pass on the unmutated source')


def create(tree, work):
    """A check tree whose replaced files are the sources the mutants edit (their own text)."""
    replace = []
    for source in COMPILED:
        shutil.copy(ROOT / source, Path(work) / Path(source).name)
        replace += ['--replace', f'{source}={Path(work) / Path(source).name}']
    subprocess.run([sys.executable, '-B', str(ROOT / 'scripts/check-tree.py'), 'create', str(tree), *replace],
                   cwd=ROOT, check=True)
    for source in COMPILED:
        shutil.copy(tree / olean(source), Path(work) / f'{tree.name}-{Path(source).stem}.olean')


def restore(saved, output):
    """Put the SAVED build output back as OUTPUT by replacing the file: an output that no mutant
    rebuilt is still the tree's read-only link into the shared build cache (docs/build-cache.md),
    which cannot be written in place."""
    fresh = output.with_name(output.name + '.restore')
    shutil.copy(saved, fresh)
    os.replace(fresh, output)


def kill(tree, work, name):
    """Apply the mutant NAME in TREE; exits unless each of its checks rejects it."""
    group, mutant = MUTANTS[name]
    source, path = GROUPS[group]
    try:
        text = lean_mutant.edit((ROOT / source).read_text(encoding='utf-8'), mutant['edits'], name)
        (tree / source).write_text(text, encoding='utf-8')
        if mutant['proof']:
            # The mutated module's own proof needs what the mutant dropped.
            rc, out = lean(tree, source)
            lean_mutant.reject(name, rc, out, tree / source, mutant['proof'])
            killers = f'{source} ({", ".join(mutant["proof"])})'
        else:
            build(tree, name, source)
            rc, _, failed = fixture(tree, path)
            missing = sorted(set(mutant['kills']) - failed)
            if rc == 0 or missing:
                raise SystemExit(f'{name}: SURVIVED {path}: no failure of {missing} (failed: {sorted(failed)})')
            killers = f'{len(failed)} checks of {Path(path).name} ({", ".join(mutant["kills"])})'
        for key, module in (('view', VIEW), ('local', LOCALS)):
            if mutant.get(key):
                rc, out = lean(tree, module)
                lean_mutant.reject(name, rc, out, tree / module, mutant[key])
                killers += f'; {module} ({", ".join(mutant[key])})'
        if mutant['cert']:
            example, theorems = mutant['cert']
            cert = f'Proofs/{example}/AirCert.lean'
            if mutant.get('view_proof'):
                view = lean_mutant.edit((ROOT / VIEW).read_text(encoding='utf-8'), mutant['view_proof'], name)
                (tree / VIEW).write_text(view, encoding='utf-8')
            for module in (VIEW, CONC, SCHED):
                build(tree, name, module)
            rc, out = lean(tree, cert)
            lean_mutant.reject(name, rc, out, tree / cert, theorems)
            killers += f'; {cert} ({", ".join(theorems)})'
    finally:
        # The next mutant of this tree starts from the unmutated sources and their outputs.
        for compiled in COMPILED:
            shutil.copy(ROOT / compiled, tree / compiled)
            restore(Path(work) / f'{tree.name}-{Path(compiled).stem}.olean', tree / olean(compiled))
    # This file both defines the mutant and is the CI check that kills it.
    log_kill(SELF, name, SELF)
    print(f'{name}: killed by {killers}', flush=True)


def run(names, jobs):
    control()
    with tempfile.TemporaryDirectory() as work:
        trees = queue.SimpleQueue()
        for index in range(min(jobs, len(names))):
            tree = TREES / f'air-semantics-mutants-{index}'
            create(tree, work)
            trees.put(tree)

        def job(name):
            tree = trees.get()
            try:
                kill(tree, work, name)
            finally:
                trees.put(tree)

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = [pool.submit(job, name) for name in names]
        # A survivor or an invalid mutant fails the run, which reports all of them.
        failures = [str(failure) for failure in (result.exception() for result in results) if failure]
    if failures:
        raise SystemExit('\n'.join(failures))
    print(f'air-semantics mutants: {len(names)} killed')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n', 1)[0])
    parser.add_argument('--list', action='store_true', help='print the mutant names')
    parser.add_argument('--only', action='append', default=[], metavar='NAME')
    parser.add_argument('--jobs', type=int, default=int(os.environ.get('AIR2LEAN_JOBS') or 1),
                        help='check trees used at once (default: AIR2LEAN_JOBS, else 1)')
    args = parser.parse_args(argv)
    unknown = sorted(set(args.only) - set(MUTANTS))
    if unknown or args.jobs < 1:
        parser.error(f'unknown mutants: {unknown}' if unknown else '--jobs needs a positive number')
    if args.list:
        print('\n'.join(MUTANTS))
        return 0
    run(args.only or list(MUTANTS), args.jobs)
    return 0


if __name__ == '__main__':
    sys.exit(main())
