import Interfaces.RawSpec
import ZigLean.Sep.Full.AllocStrict

/-!
# A raw call outside the contract's preconditions has no specification (M04)

Each theorem below refutes a statement of `Interfaces/RawSpec.lean` without one precondition of
`CAllocSpec`: the statement does not hold for every allocator that meets the contract. The witness
is one allocator family, the strict sink (`ZigLean/Sep/Full/AllocStrict.lean`: it meets the
contract, `ext_spec`, and a malformed call to it is `.illegal`), and the program-start memory, in
which the statement's precondition holds (`FAllocInv.sink_start`) and the client's translated code
runs into `.illegal` (the kernel runs it).

* `take_zero`: `rawAlloc` of a length that may be 0 (`0 < len`);
* `fit_zero`, `move_zero`: `rawResize`/`rawRemap` to a length that may be 0;
* `fit_other_length`, `move_other_length`, `give_other_length`: `rawResize`/`rawRemap`/`rawFree`
  of a slice whose length is not known to be the grant's;
* `fit_other_alignment`, `move_other_alignment`, `give_other_alignment`: the same calls at
  alignment 4 of a grant at alignment 1.

`interfaces/check.sh` checks this file over the translations of Zig 0.17.1, 0.16.0, 0.15.2 and
0.14.1.
-/

namespace Interfaces.RawNeg

open Zig Zig.Full Zig.Full.FAssn Interfaces.Raw Interfaces.RawSpec

/-- The environment whose allocator at the sink's vtable is the strict sink. -/
@[reducible] def ext (bad : Nat → Nat → Bool) : Ext where
  call0 f c n a ra := if f = VTableFns.sink.alloc then
    (CVTable.sink.strict bad).alloc c n a.bits.toNat ra else throw .illegal
  call1 f c s a n ra := if f = VTableFns.sink.resize then
    (CVTable.sink.strict bad).resize c s a.bits.toNat n ra else throw .illegal
  call2 f c s a n ra := if f = VTableFns.sink.remap then
    (CVTable.sink.strict bad).remap c s a.bits.toNat n ra else throw .illegal
  call3 f c s a ra := if f = VTableFns.sink.free then
    (CVTable.sink.strict bad).free c s a.bits.toNat ra else throw .illegal

/-- It meets the contract. -/
theorem ext_spec (bad : Nat → Nat → Bool) (ctx : Ptr) :
    CAllocSpec (CVTable.env (@env (ext bad)) VTableFns.sink) ctx (FAllocInv.sink.strict bad) := by
  refine (CAllocSpec.sink ctx).strict.congr ?_ ?_ ?_ ?_ <;> intros <;> rename_i hk <;>
    simp [CVTable.env, env, extCall, Ext.call0, Ext.call1, Ext.call2, Ext.call3, al,
      Nat.mod_eq_of_lt hk]

/-- The allocator value, and the program's buffer: 8 bytes in the block 1. -/
def a : mem_Allocator := ⟨⟨none, 0⟩, ⟨some 0, 0⟩⟩
def bs : Array Byte := .replicate 8 .undef
def buf : Ptr := ⟨some 1, 0⟩

theorem take_zero : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (n : BitVec 64), I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) (take ⟨ctx, vtp⟩ n)
      (fun r => I.allocPost n.toNat 2 φ r ⋆ vtR vtp fns.toList) := fun h =>
  FAllocInv.sink_refute (bs := bs) (k := 0) (bad := fun _ _ => false) Frac.one (by decide)
    (by decide) (by decide) rfl
    (R := (FAllocInv.sink.strict fun _ _ => false).granted buf 0 Frac.one bs ⋆ plain)
    (by simp only [buf]; ac_rfl) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one 0 trivial (ext_spec _ _))

/-- The common step of the calls on the grant `bs` at alignment `2 ^ k`: a run of the client `x`
that is `.illegal` from program start. -/
theorem refute {k : Nat} {bad : Nat → Nat → Bool} {α : Type} {x : ConcM Tgt α} {Q : α → FAssn}
    (hk : k ≤ 3) (hbad : bad bs.size k = false)
    (hr : Witness.illegalNow (x 0 (Mem.ofGlobals Placement.fresh (sinkGlobals bs))) = true) :
    ¬ CTriple ((FAllocInv.sink.strict bad).own ⋆ ((FAllocInv.sink.strict bad).granted buf k Frac.one bs ⋆
      vtR a.vtable VTableFns.sink.toList)) x Q :=
  FAllocInv.sink_refute (bs := bs) Frac.one (by decide) (by decide) hk hbad
    (R := (FAllocInv.sink.strict bad).fee Frac.one ⋆ plain) (by simp only [buf, a]; ac_rfl) hr

theorem fit_zero : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (m : Slice) (n : BitVec 64) (bs : Array Byte), m.len.toNat = bs.size → 0 < bs.size →
    I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (fit ⟨ctx, vtp⟩ m n)
      (fun r => I.resizePost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 2) (bad := fun _ _ => false) (by decide) rfl (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 8⟩ 0 bs (by decide) (by decide)
      trivial (ext_spec _ _))

theorem move_zero : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (m : Slice) (n : BitVec 64) (bs : Array Byte), m.len.toNat = bs.size → 0 < bs.size →
    I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (move ⟨ctx, vtp⟩ m n)
      (fun r => I.remapPost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 2) (bad := fun _ _ => false) (by decide) rfl (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 8⟩ 0 bs (by decide) (by decide)
      trivial (ext_spec _ _))

theorem fit_other_length : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (m : Slice) (n : BitVec 64) (bs : Array Byte), 0 < m.len.toNat → 0 < bs.size → 0 < n.toNat →
    I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (fit ⟨ctx, vtp⟩ m n)
      (fun r => I.resizePost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 2) (bad := fun n _ => n == 4) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 4⟩ 8 bs (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem move_other_length : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (m : Slice) (n : BitVec 64) (bs : Array Byte), 0 < m.len.toNat → 0 < bs.size → 0 < n.toNat →
    I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (move ⟨ctx, vtp⟩ m n)
      (fun r => I.remapPost m.ptr 2 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 2) (bad := fun n _ => n == 4) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 4⟩ 8 bs (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem give_other_length : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (m : Slice) (bs : Array Byte), 0 < m.len.toNat → 0 < bs.size →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (give ⟨ctx, vtp⟩ m)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := fun h =>
  refute (k := 2) (bad := fun n _ => n == 4) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 4⟩ bs (by decide) (by decide)
      (ext_spec _ _))

theorem fit_other_alignment : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
    (φ : Frac) (m : Slice) (n : BitVec 64) (bs : Array Byte), m.len.toNat = bs.size →
    0 < bs.size → 0 < n.toNat → I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 0 φ bs ⋆ vtR vtp fns.toList)) (fit ⟨ctx, vtp⟩ m n)
      (fun r => I.resizePost m.ptr 0 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 0) (bad := fun _ k => k == 2) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 8⟩ 8 bs (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem move_other_alignment : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
    (φ : Frac) (m : Slice) (n : BitVec 64) (bs : Array Byte), m.len.toNat = bs.size →
    0 < bs.size → 0 < n.toNat → I.fits n.toNat 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 0 φ bs ⋆ vtR vtp fns.toList)) (move ⟨ctx, vtp⟩ m n)
      (fun r => I.remapPost m.ptr 0 φ bs n.toNat r ⋆ vtR vtp fns.toList) := fun h =>
  refute (k := 0) (bad := fun _ k => k == 2) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 8⟩ 8 bs (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem give_other_alignment : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
    (φ : Frac) (m : Slice) (bs : Array Byte), m.len.toNat = bs.size → 0 < bs.size →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted m.ptr 0 φ bs ⋆ vtR vtp fns.toList)) (give ⟨ctx, vtp⟩ m)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := fun h =>
  refute (k := 0) (bad := fun _ k => k == 2) (by decide) (by decide) (by decide +kernel)
    (@h (ext _) a.ptr a.vtable VTableFns.sink _ Frac.one ⟨buf, 8⟩ bs (by decide) (by decide)
      (ext_spec _ _))

end Interfaces.RawNeg
