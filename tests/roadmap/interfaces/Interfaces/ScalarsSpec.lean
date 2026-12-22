import Interfaces.Scalars
import ZigLean.Mem.WidthLemmas
import ZigLean.Sep.Full.SentinelBuf
import ZigLean.Sep.Full.Region
import ZigLean.Sep.Full.WitnessStart
import ZigLean.ReprCast
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Slice

/-!
# Sentinel buffers of the remaining scalar item kinds, for every allocator (M04)

`tests/roadmap/interfaces/scalars.zig` keeps a `[:z]T` through a caller-supplied
`std.mem.Allocator` for the scalar item kinds whose encoding differs from those of
`Interfaces/WideSpec.lean` (unsigned integers), `Interfaces/KindsSpec.lean` (`u8`, `?*u8`, `f32`),
`Interfaces/KindsIntSpec.lean` (signed integers, exhaustive enums) and the `KindsPad` specs
(integers with padding bits):

* `Ext80`: `[:1]f80`, a float with padding (`sz = 16`, `k = 4`: 10 bytes hold the value);
* `Pack`: `[:.{ .a = 1, .b = -1 }]P`, `P` a `packed struct(u32)` with a signed field (`sz = 4`,
  `k = 2`: stored as its backing integer);
* `Open`: `[:@enumFromInt(9)]N`, `N` a non-exhaustive `enum(u16)` and a sentinel that is none of
  its named values (`sz = 2`, `k = 1`).

They are instances of the generic statements and theorems of `ZigLean/Sep/Full/SentinelBuf.lean`,
exactly as `KindsSpec`'s: each supplies the walk of its own copy of the generated code (`fsym`),
from the contract `CAllocSpec` of the environment's allocator alone. They are `CTriple`s (partial
correctness, no panic). For `P` and `N` the walk leaves one goal that `fsym` does not close: that
the stored sentinel decodes to itself (engine ledger row `packed-open-enum-lawful-enc`).
-/

namespace Interfaces.ScalarsSpec

open Zig Zig.Full Zig.Full.FAssn Zig.Full.SentinelBuf Interfaces.Scalars

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`), `Ext.call1` (`remap`) and
`Ext.call2` (`free`); `e`'s `resize`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `Ext80`: `[:1]f80`, 16 bytes at alignment `2 ^ 4` -/

/-- The sentinel of `Ext80`. -/
abbrev oneF80 : Zig.F80 := Zig.Float.ofBits (0x3fff8000000000000000 : BitVec 80)

/-- `a.free(s)` of a `[]f80`: the grant goes back. -/
theorem freeExt80_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_28d2432bbbc6 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_28d2432bbbc6
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]f80`: `n * 16` bytes. -/
theorem reallocExt80_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_49eb03f5a3c3 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 4 φ s.ptr bs n (n.toNat * 16) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_49eb03f5a3c3 mem_Allocator_reallocAdvanced__anon_450c54463002
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeExt80_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(f80, n, z)`) for every allocator. -/
theorem makeExt80_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_scalars_Ext80_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 4 16 (Enc.encode oneF80) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an item for every allocator. -/
theorem appendExt80_grant (s : Slice) (c : Zig.F80) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 16) 4)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Ext80_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 4 16 (Enc.encode oneF80) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocExt80_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** for every allocator. -/
theorem resizeExt80_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Ext80_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 4 16 (Enc.encode oneF80) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocExt80_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of the sentinel slice) for every allocator. -/
theorem releaseExt80_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (Buf_scalars_Ext80_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.free' h]

/-! ## `Pack`: `[:.{ .a = 1, .b = -1 }]P`, 4 bytes at alignment `2 ^ 2` -/

/-- The sentinel of `Pack`. -/
abbrev packZ : P := { a := 1, b := -1 }

/-- `a.free(s)` of a `[]P`: the grant goes back. -/
theorem freePack_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_da32a549ae7d ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_da32a549ae7d
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]P`: `n * 4` bytes. -/
theorem reallocPack_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_38beeadc48b3 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 2 φ s.ptr bs n (n.toNat * 4) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_38beeadc48b3 mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freePack_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(P, n, z)`) for every allocator. -/
theorem makePack_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_scalars_Pack_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 2 4 (Enc.encode packZ) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h] <;>
    exact Zig.Witness.result_eq _ (by decide +kernel)

/-- **`append`** of an item for every allocator. -/
theorem appendPack_grant (s : Slice) (c : P) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 4) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Pack_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 2 4 (Enc.encode packZ) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocPack_spec ctx vtp fns I e φ (h := h)] <;>
      exact Zig.Witness.result_eq _ (by decide +kernel))

/-- **`resize`** for every allocator. -/
theorem resizePack_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Pack_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 2 4 (Enc.encode packZ) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocPack_spec ctx vtp fns I e φ (h := h)] <;>
      exact Zig.Witness.result_eq _ (by decide +kernel))

/-- **`release`** (`free` of the sentinel slice) for every allocator. -/
theorem releasePack_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (Buf_scalars_Pack_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.free' h]

/-! ## `Open`: `[:@enumFromInt(9)]N`, 2 bytes at alignment `2 ^ 1` -/

/-- The sentinel of `Open`. -/
abbrev openZ : N := ⟨9⟩

/-- `a.free(s)` of a `[]N`: the grant goes back. -/
theorem freeOpen_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 2 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_48a64dfad6e0 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_48a64dfad6e0
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]N`: `n * 2` bytes. -/
theorem reallocOpen_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 2 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_4c9ead001301 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 1 φ s.ptr bs n (n.toNat * 2) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_4c9ead001301 mem_Allocator_reallocAdvanced__anon_ea5d41924525
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeOpen_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(N, n, z)`) for every allocator. -/
theorem makeOpen_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_scalars_Open_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 1 2 (Enc.encode openZ) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h] <;>
    exact Zig.Witness.result_eq _ (by decide +kernel)

/-- **`append`** of an item for every allocator. -/
theorem appendOpen_grant (s : Slice) (c : N) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 2 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 2) 1)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Open_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 1 2 (Enc.encode openZ) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocOpen_spec ctx vtp fns I e φ (h := h)] <;>
      exact Zig.Witness.result_eq _ (by decide +kernel))

/-- **`resize`** for every allocator. -/
theorem resizeOpen_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 2 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_scalars_Open_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 1 2 (Enc.encode openZ) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocOpen_spec ctx vtp fns I e φ (h := h)] <;>
      exact Zig.Witness.result_eq _ (by decide +kernel))

/-- **`release`** (`free` of the sentinel slice) for every allocator. -/
theorem releaseOpen_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 2 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ vtR vtp fns.toList))
      (Buf_scalars_Open_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.free' h]

end Interfaces.ScalarsSpec
