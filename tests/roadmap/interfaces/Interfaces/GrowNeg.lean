import Interfaces.GrowOld
import ZigLean.Mem.WidthLemmas
import ZigLean.Sep.Iface.AllocStrict
import ZigLean.Sep.Alloc.SentinelBuf

/-!
# Growth of a sentinel slice itself has no specification on Zig 0.15.2 and 0.14.1 (M04)

The std of Zig 0.15.2 and 0.14.1 hands the allocator `mem.sliceAsBytes(old_mem)` in `realloc`,
`remap` and `resize` of a `[:0]T`: `len * sz` bytes of the grant of `(len + 1) * sz` bytes that
`allocSentinel` made (`docs/upstream/realloc-empty-sentinel-leak.md`, "Related"; natively the
size-checking `std.testing.allocator` reports it). Each theorem below refutes the statement that
`Interfaces/GrowSpec.lean` proves over the Zig 0.17.1 translation: it does not hold for every
allocator that meets `CAllocSpec`. The witness is the strict sink (`ZigLean/Sep/Iface/AllocStrict.lean`),
which meets the contract and refuses a memory of `len * sz` bytes, from the program-start memory,
in which the statement's precondition holds.

So on these versions the supported pattern is the client that reallocates the absorbed
`len + 1`-item buffer (`Interfaces/SentinelSpec.lean`, `WideSpec.lean`). `interfaces/check.sh`
checks this file over the translations of Zig 0.15.2 and 0.14.1, which it names `Interfaces.GrowOld`; Zig 0.16.0 rejects the calls at
compile time, and over 0.17.1 `GrowSpec` proves the statements.
-/

namespace Interfaces.GrowNeg

open Zig Zig.FAssn Zig.SentinelBuf Interfaces.Grow

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

/-- The environment's allocator entries (`GrowSpec.env`). -/
def env [Ext] : AllocEnv Tgt where
  alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
  resize := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  remap := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  free := fun f a => Ext.call3 f a.1 a.2.1 (al a.2.2.1) a.2.2.2

/-- The strict sink that refuses a memory of `sz` bytes. -/
abbrev strict (sz : Nat) : CVTable Tgt := CVTable.sink.strict fun n _ => n == sz

/-- Its invariant. -/
abbrev J (sz : Nat) : FAllocInv := FAllocInv.sink.strict fun n _ => n == sz

/-- The environment whose allocator at the sink's vtable is `strict sz`. -/
@[reducible] def ext (sz : Nat) : Ext where
  call0 f c n a ra := if f = VTableFns.sink.alloc then
    (strict sz).alloc c n a.bits.toNat ra else throw .illegal
  call1 f c s a n ra := if f = VTableFns.sink.resize then
    (strict sz).resize c s a.bits.toNat n ra else throw .illegal
  call2 f c s a n ra := if f = VTableFns.sink.remap then
    (strict sz).remap c s a.bits.toNat n ra else throw .illegal
  call3 f c s a ra := if f = VTableFns.sink.free then
    (strict sz).free c s a.bits.toNat ra else throw .illegal

/-- It meets the contract. -/
theorem ext_spec (sz : Nat) (ctx : Ptr) :
    CAllocSpec (CVTable.env (@env (ext sz)) VTableFns.sink) ctx (J sz) := by
  refine (CAllocSpec.sink ctx).strict.congr ?_ ?_ ?_ ?_ <;> intros <;> rename_i hk <;>
    simp [CVTable.env, env, extCall, Ext.call0, Ext.call1, Ext.call2, Ext.call3, al,
      Nat.mod_eq_of_lt hk]

/-- The allocator value, and a sentinel buffer of one item of `sz` bytes in the block 1. -/
def a : mem_Allocator := ⟨⟨none, 0⟩, ⟨some 0, 0⟩⟩
def bs (sz : Nat) : Array Byte := .replicate (2 * sz) .undef
def s : Slice := ⟨⟨some 1, 0⟩, 1⟩

/-- The precondition of `append` and `resize` (with the fee), and of `move` and `fit`. -/
theorem refute {sz k : Nat} {α : Type} {x : ConcM Tgt α} {Q : α → FAssn}
    (h1 : 0 < (bs sz).size) (h2 : (bs sz).size ≤ 2 ^ 32) (hk : k ≤ 3)
    (hbad : ((bs sz).size == sz) = false)
    (hr : Witness.illegalNow (x 0 (Mem.ofGlobals Placement.fresh (sinkGlobals (bs sz)))) = true) :
    ¬ CTriple ((J sz).own ⋆ ((J sz).granted s.ptr k Frac.one (bs sz) ⋆ ((J sz).fee Frac.one ⋆
        vtR a.vtable VTableFns.sink.toList)) ⋆ plain) x Q ∧
      ¬ CTriple ((J sz).own ⋆ ((J sz).granted s.ptr k Frac.one (bs sz) ⋆
        vtR a.vtable VTableFns.sink.toList) ⋆ plain) x Q :=
  ⟨FAllocInv.sink_refute (bs := bs sz) (k := k) Frac.one h1 h2 hk hbad (R := emp)
      (Zig.sep_emp_eq _).symm hr,
    FAllocInv.sink_refute (bs := bs sz) (k := k) Frac.one h1 h2 hk hbad (R := (J sz).fee Frac.one)
      (by simp only [s, a]; ac_rfl) hr⟩

/-! ## `u8` -/

theorem append8 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (c : BitVec 8) (bs : Array Byte), s.len.toNat + 1 = bs.size →
    s.len.toNat + 2 < 2 ^ 64 → 0 < s.len.toNat → I.fits (s.len.toNat + 2) 0 →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u8_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (Enc.encode (0 : BitVec 8)) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 1) (k := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1
    (@h (ext 1) a.ptr a.vtable VTableFns.sink _ Frac.one s 0 (bs 1) (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem resize8 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), s.len.toNat + 1 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 → I.fits (n.toNat + 1) 0 →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u8_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (Enc.encode (0 : BitVec 8)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 1) (k := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1
    (@h (ext 1) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 1) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

theorem move8 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), s.len.toNat + 1 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 → I.fits (n.toNat + 1) 0 →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_u8_move ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (moved I φ 0 1 (Enc.encode (0 : BitVec 8)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 1) (k := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2
    (@h (ext 1) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 1) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

theorem fit8 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), s.len.toNat + 1 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 → I.fits (n.toNat + 1) 0 →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_u8_fit ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (fitted I φ 0 1 (Enc.encode (0 : BitVec 8)) s.ptr bs s.len.toNat n.toNat
        r ⋆ vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 1) (k := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2
    (@h (ext 1) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 1) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

/-! ## `u32` -/

theorem append32 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (c : BitVec 32) (bs : Array Byte), (s.len.toNat + 1) * 4 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → I.fits ((s.len.toNat + 2) * 4) 2 →
    CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u32_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 2 4 (Enc.encode (0 : BitVec 32)) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 4) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1
    (@h (ext 4) a.ptr a.vtable VTableFns.sink _ Frac.one s 0 (bs 4) (by decide) (by decide)
      (by decide) trivial (ext_spec _ _))

theorem resize32 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), (s.len.toNat + 1) * 4 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 →
    I.fits ((n.toNat + 1) * 4) 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u32_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 2 4 (Enc.encode (0 : BitVec 32)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 4) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1
    (@h (ext 4) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 4) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

theorem move32 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), (s.len.toNat + 1) * 4 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 →
    I.fits ((n.toNat + 1) * 4) 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_u32_move ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (moved I φ 2 4 (Enc.encode (0 : BitVec 32)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 4) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2
    (@h (ext 4) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 4) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

theorem fit32 : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
    (s : Slice) (n : BitVec 64) (bs : Array Byte), (s.len.toNat + 1) * 4 = bs.size →
    bs.size < 2 ^ 64 → 0 < s.len.toNat → n.toNat + 1 < 2 ^ 64 →
    I.fits ((n.toNat + 1) * 4) 2 → CAllocSpec (CVTable.env env fns) ctx I →
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_u32_fit ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (fitted I φ 2 4 (Enc.encode (0 : BitVec 32)) s.ptr bs s.len.toNat n.toNat
        r ⋆ vtR vtp fns.toList) ⋆ plain) := fun h =>
  (refute (sz := 4) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2
    (@h (ext 4) a.ptr a.vtable VTableFns.sink _ Frac.one s 2 (bs 4) (by decide) (by decide)
      (by decide) (by decide) trivial (ext_spec _ _))

end Interfaces.GrowNeg
