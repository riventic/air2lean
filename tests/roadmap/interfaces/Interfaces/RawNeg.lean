import Interfaces.RawSpec

/-!
# Negative check: a raw call outside the contract's preconditions has no proof (M04)

Each theorem below is a statement of `Interfaces/RawSpec.lean` without one precondition of
`CAllocSpec`, with the same proof. None of them elaborates, and each fails exactly where the
missing precondition is asked for: its `#guard_msgs` pins the whole output of the command, the
open goal the walk leaves (a length that may be 0, a length that is not the grant's) or `fsym`'s
stop at the vtable call it has no rule for (a grant at another alignment) with the goal it leaves
there. A failure for another reason (a renamed lemma, a timeout, another goal, a second error)
changes the output and fails the check. `interfaces/check.sh` runs this file over the fresh
0.17.1 translation and requires a clean run with one guarded statement per theorem. This file is
not part of a build. After a deliberate change of `fsym`'s walk, the expected messages are
Lean's output for this file, reviewed against the obstruction each theorem names.

* `take_zero`: `rawAlloc` of a length that may be 0 (`0 < len`);
* `fit_zero`, `move_zero`: `rawResize`/`rawRemap` to a length that may be 0;
* `give_other_length`: `rawFree` of a slice whose length is not known to be the grant's;
* `give_other_alignment`, `fit_other_alignment`: `rawFree`/`rawResize` at alignment 4 of a grant
  at alignment 1.
-/

namespace Interfaces.RawNeg

open Zig Zig.Full Zig.Full.FAssn Interfaces.Raw Interfaces.RawSpec

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)

/--
error: unsolved goals
case a
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
n : BitVec 64
hfit : I.fits n.toNat 2
h : CAllocSpec (CVTable.env env fns) ctx I
i2 : BitVec 64
right✝³ : 0 ≤ vtp.off
w✝ : BlockId
h✝³ : vtp.block = some w✝
right✝² : 0 ≤ (vtp.add 8).off
right✝¹ : 0 ≤ ((vtp.add 8).add 8).off
right✝ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝² : (vtp.add 8).block = some w✝
h✝¹ : ((vtp.add 8).add 8).block = some w✝
h✝ : (((vtp.add 8).add 8).add 8).block = some w✝
hc : ¬0 < n.toNat
⊢ 0 < n.toNat
-/
#guard_msgs in
theorem take_zero (n : BitVec 64) (hfit : I.fits n.toNat 2)
    (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) (take ⟨ctx, vtp⟩ n)
      (fun r => I.allocPost n.toNat 2 φ r ⋆ vtR vtp fns.toList) := by
  fsym [CAllocSpec.alloc h]

/--
error: unsolved goals
case h2
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
m : Slice
n : BitVec 64
bs : Array Byte
hlen : m.len.toNat = bs.size
hpos : 0 < bs.size
hfit : I.fits n.toNat 2
h : CAllocSpec (CVTable.env env fns) ctx I
A S : Nat
K : BlockKind
q : Frac
b : BlockId
x✝¹ x✝ : m.ptr.block = some b
i3 : BitVec 64
left✝ : 0 ≤ m.ptr.off
right✝⁴ : (A + m.ptr.off.toNat) % 2 ^ 2 = 0
right✝³ : 0 ≤ vtp.off
w✝ : BlockId
h✝⁴ : vtp.block = some w✝
right✝² : 0 ≤ (vtp.add 8).off
right✝¹ : 0 ≤ ((vtp.add 8).add 8).off
right✝ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝³ : m.ptr.block = some b
h✝² : (vtp.add 8).block = some w✝
h✝¹ : ((vtp.add 8).add 8).block = some w✝
h✝ : (((vtp.add 8).add 8).add 8).block = some w✝
hc : ¬0 < n.toNat
⊢ 0 < n.toNat
-/
#guard_msgs in
theorem fit_zero (m : Slice) (n : BitVec 64) (bs : Array Byte) (hlen : m.len.toNat = bs.size)
    (hpos : 0 < bs.size) (hfit : I.fits n.toNat 2)
    (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (fit ⟨ctx, vtp⟩ m n)
      (fun r => I.resizePost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := by
  fsym [CAllocSpec.resize_granted h]

/--
error: unsolved goals
case a
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
m : Slice
n : BitVec 64
bs : Array Byte
hlen : m.len.toNat = bs.size
hpos : 0 < bs.size
hfit : I.fits n.toNat 2
h : CAllocSpec (CVTable.env env fns) ctx I
A S : Nat
K : BlockKind
q : Frac
b : BlockId
x✝¹ x✝ : m.ptr.block = some b
i3 : BitVec 64
left✝ : 0 ≤ m.ptr.off
right✝⁵ : (A + m.ptr.off.toNat) % 2 ^ 2 = 0
right✝⁴ : 0 ≤ vtp.off
w✝ : BlockId
h✝⁵ : vtp.block = some w✝
right✝³ : 0 ≤ (vtp.add 8).off
right✝² : 0 ≤ ((vtp.add 8).add 8).off
right✝¹ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝⁴ : m.ptr.block = some b
h✝³ : (vtp.add 8).block = some w✝
h✝² : ((vtp.add 8).add 8).block = some w✝
h✝¹ : (((vtp.add 8).add 8).add 8).block = some w✝
right✝ : 0 ≤ (vtp.add 16).off
h✝ : (vtp.add 16).block = some w✝
hc : ¬0 < n.toNat
⊢ 0 < n.toNat
-/
#guard_msgs in
theorem move_zero (m : Slice) (n : BitVec 64) (bs : Array Byte) (hlen : m.len.toNat = bs.size)
    (hpos : 0 < bs.size) (hfit : I.fits n.toNat 2)
    (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (move ⟨ctx, vtp⟩ m n)
      (fun r => I.remapPost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := by
  fsym [CAllocSpec.remap h]

/--
error: unsolved goals
case h2
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
m : Slice
bs : Array Byte
hpos : 0 < bs.size
h : CAllocSpec (CVTable.env env fns) ctx I
A S : Nat
K : BlockKind
q : Frac
b : BlockId
x✝¹ x✝ : m.ptr.block = some b
i2 : BitVec 64
left✝ : 0 ≤ m.ptr.off
right✝⁵ : (A + m.ptr.off.toNat) % 2 ^ 2 = 0
right✝⁴ : 0 ≤ vtp.off
w✝ : BlockId
h✝⁵ : vtp.block = some w✝
right✝³ : 0 ≤ (vtp.add 8).off
right✝² : 0 ≤ ((vtp.add 8).add 8).off
right✝¹ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝⁴ : m.ptr.block = some b
h✝³ : (vtp.add 8).block = some w✝
h✝² : ((vtp.add 8).add 8).block = some w✝
h✝¹ : (((vtp.add 8).add 8).add 8).block = some w✝
right✝ : 0 ≤ (vtp.add 24).off
h✝ : (vtp.add 24).block = some w✝
hc : ¬m.len.toNat = bs.size
⊢ m.len.toNat = bs.size
-/
#guard_msgs in
theorem give_other_length (m : Slice) (bs : Array Byte) (hpos : 0 < bs.size)
    (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (give ⟨ctx, vtp⟩ m)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.free' h]

/--
info: fsym: no rule for the command
  extCall (Ext.call3 fns.free ctx m mem_Alignment.«4» i2)
with the precondition
  cpts (vtp.add 24) 8 fns.free ⋆
    bclaim b m.ptr.off.toNat (m.ptr.off.toNat + bs.size) I.tag ⋆
      bshare b q (m.ptr.off.toNat + bs.size) I.tag ⋆
        up (regionIn m.ptr A S K (2 ^ 0) bs) ⋆
          I.tok m.ptr bs.size 0 A S K q φ ⋆
            I.own ⋆ cpts vtp 8 fns.alloc ⋆ cpts (vtp.add 8) 8 fns.resize ⋆ cpts ((vtp.add 8).add 8) 8 fns.remap
---
error: unsolved goals
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
m : Slice
bs : Array Byte
hlen : m.len.toNat = bs.size
hpos : 0 < bs.size
h : CAllocSpec (CVTable.env env fns) ctx I
A S : Nat
K : BlockKind
q : Frac
b : BlockId
x✝¹ x✝ : m.ptr.block = some b
i2 : BitVec 64
left✝ : 0 ≤ m.ptr.off
right✝⁵ : (A + m.ptr.off.toNat) % 2 ^ 0 = 0
right✝⁴ : 0 ≤ vtp.off
w✝ : BlockId
h✝⁵ : vtp.block = some w✝
right✝³ : 0 ≤ (vtp.add 8).off
right✝² : 0 ≤ ((vtp.add 8).add 8).off
right✝¹ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝⁴ : m.ptr.block = some b
h✝³ : (vtp.add 8).block = some w✝
h✝² : ((vtp.add 8).add 8).block = some w✝
h✝¹ : (((vtp.add 8).add 8).add 8).block = some w✝
right✝ : 0 ≤ (vtp.add 24).off
h✝ : (vtp.add 24).block = some w✝
⊢ CTriple
    (cpts (vtp.add 24) 8 fns.free ⋆
      bclaim b m.ptr.off.toNat (m.ptr.off.toNat + bs.size) I.tag ⋆
        bshare b q (m.ptr.off.toNat + bs.size) I.tag ⋆
          up (regionIn m.ptr A S K (2 ^ 0) bs) ⋆
            I.tok m.ptr bs.size 0 A S K q φ ⋆
              I.own ⋆ cpts vtp 8 fns.alloc ⋆ cpts (vtp.add 8) 8 fns.resize ⋆ cpts ((vtp.add 8).add 8) 8 fns.remap)
    (extCall (Ext.call3 fns.free ctx m mem_Alignment.«4» i2) >>= fun _i8 =>
      (do
          let e ←
            (fun x => x.fst) <$> do
                let _i8 ← pure (_i8, default)
                StateT.run
                    (do
                      let __do_lift ← pure giveExit.br3
                      match __do_lift with
                        | giveExit.br3 => pure giveExit.ret
                        | e => pure e)
                    _i8.snd
          match e with
            | giveExit.ret => pure ()
            | x => throw Error.panic) >>=
        pure)
    fun x => I.own ⋆ I.fee φ ⋆ vtR vtp fns.toList
-/
#guard_msgs in
theorem give_other_alignment (m : Slice) (bs : Array Byte) (hlen : m.len.toNat = bs.size)
    (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.granted m.ptr 0 φ bs ⋆ vtR vtp fns.toList)) (give ⟨ctx, vtp⟩ m)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.free' h]

/--
info: fsym: no rule for the command
  extCall (Ext.call1 fns.resize ctx m mem_Alignment.«4» n i3)
with the precondition
  cpts (vtp.add 8) 8 fns.resize ⋆
    bclaim b m.ptr.off.toNat (m.ptr.off.toNat + bs.size) I.tag ⋆
      bshare b q (m.ptr.off.toNat + bs.size) I.tag ⋆
        up (regionIn m.ptr A S K (2 ^ 0) bs) ⋆
          I.tok m.ptr bs.size 0 A S K q φ ⋆
            I.own ⋆
              cpts vtp 8 fns.alloc ⋆ cpts ((vtp.add 8).add 8) 8 fns.remap ⋆ cpts (((vtp.add 8).add 8).add 8) 8 fns.free
---
error: unsolved goals
inst✝ : Ext
ctx vtp : Ptr
fns : VTableFns
I : FAllocInv
φ : Frac
m : Slice
n : BitVec 64
bs : Array Byte
hlen : m.len.toNat = bs.size
hpos : 0 < bs.size
hn : 0 < n.toNat
hfit : I.fits n.toNat 2
h : CAllocSpec (CVTable.env env fns) ctx I
A S : Nat
K : BlockKind
q : Frac
b : BlockId
x✝¹ x✝ : m.ptr.block = some b
i3 : BitVec 64
left✝ : 0 ≤ m.ptr.off
right✝⁴ : (A + m.ptr.off.toNat) % 2 ^ 0 = 0
right✝³ : 0 ≤ vtp.off
w✝ : BlockId
h✝⁴ : vtp.block = some w✝
right✝² : 0 ≤ (vtp.add 8).off
right✝¹ : 0 ≤ ((vtp.add 8).add 8).off
right✝ : 0 ≤ (((vtp.add 8).add 8).add 8).off
h✝³ : m.ptr.block = some b
h✝² : (vtp.add 8).block = some w✝
h✝¹ : ((vtp.add 8).add 8).block = some w✝
h✝ : (((vtp.add 8).add 8).add 8).block = some w✝
⊢ CTriple
    (cpts (vtp.add 8) 8 fns.resize ⋆
      bclaim b m.ptr.off.toNat (m.ptr.off.toNat + bs.size) I.tag ⋆
        bshare b q (m.ptr.off.toNat + bs.size) I.tag ⋆
          up (regionIn m.ptr A S K (2 ^ 0) bs) ⋆
            I.tok m.ptr bs.size 0 A S K q φ ⋆
              I.own ⋆
                cpts vtp 8 fns.alloc ⋆
                  cpts ((vtp.add 8).add 8) 8 fns.remap ⋆ cpts (((vtp.add 8).add 8).add 8) 8 fns.free)
    (extCall (Ext.call1 fns.resize ctx m mem_Alignment.«4» n i3) >>= fun i9 =>
      (do
          let e ←
            (fun x => x.fst) <$> do
                let i9 ← pure (i9, default)
                StateT.run
                    (do
                      let __do_lift ← pure (fitExit.br4 i9.fst)
                      match __do_lift with
                        | fitExit.br4 v4 => pure (fitExit.ret v4)
                        | e => pure e)
                    i9.snd
          match e with
            | fitExit.ret v => pure v
            | x => throw Error.panic) >>=
        pure)
    fun r => I.resizePost m.ptr 0 φ bs n.toNat r ⋆ vtR vtp fns.toList
-/
#guard_msgs in
theorem fit_other_alignment (m : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : m.len.toNat = bs.size) (hpos : 0 < bs.size) (hn : 0 < n.toNat)
    (hfit : I.fits n.toNat 2) (h : CAllocSpec (CVTable.env env fns) ctx I) :
    CTriple (I.own ⋆ (I.granted m.ptr 0 φ bs ⋆ vtR vtp fns.toList)) (fit ⟨ctx, vtp⟩ m n)
      (fun r => I.resizePost m.ptr 0 φ bs n.toNat r ⋆ vtR vtp fns.toList) := by
  fsym [CAllocSpec.resize_granted h]

end Interfaces.RawNeg
