import Interfaces.Kinds
import ZigLean.Mem.WidthLemmas
import ZigLean.Sep.Full.SentinelBuf
import ZigLean.Sep.Full.Region
import ZigLean.ReprCast
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Slice

/-!
# Sentinel buffers of integer-like items without padding bits and of `bool`, for every allocator (M04)

`tests/roadmap/interfaces/kinds.zig` also keeps a `[:z]T` for the integer-like item types whose
every bit is a value bit and that `Interfaces/SentinelSpec.lean` (`u8`) and
`Interfaces/WideSpec.lean` (`u16`, `u32`, `u64`) do not cover, each at its natural alignment
(the signed and enum items with a sentinel other than the zero bytes):

* signed integers of every byte width: `S8` (`[:-1]i8`), `S16` (`[:minInt]i16`),
  `S32` (`[:minInt]i32`), `S64` (`[:maxInt]i64`), `S128` (`[:-1]i128`, alignment 16);
* `U128` (`[:0]u128`, alignment 16);
* `Enum` (`[:.end]E`, an exhaustive `enum(u8)`, whose decoding rejects an unnamed tag).

Every one has the same encoding on Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1, so one statement holds
on every version's translation (`interfaces/check.sh`). `Bool` (`[:false]bool`), one value bit in
a byte, has not: Zig 0.17.1 stores the byte (`store i8`, the registered `Enc Bool`), the older
versions bit 0 alone (`store i1`, `Zig.boolEncLoose`). Its statement takes the encoding that the
translation names (`boolEnc`, `--name-bool-enc`), so it too is one text; `check.sh` checks that
it fails over the other encoding. An integer with padding bits (`u7`, `u24`, `i48`) is also
stored differently by 0.17.1 (extended, `Zig.intEncExt`) and the older versions (padding
unspecified): its statements are one per encoding (`Interfaces/KindsPadExtSpec.lean`,
`Interfaces/KindsPadLooseSpec.lean`).

Each kind is an instance of the generic statements and theorems of
`ZigLean/Sep/Full/SentinelBuf.lean` (`made`, `appended`, `resized`; `append_grant`,
`resize_grant`), as `KindsSpec` is: each supplies the walk of its own copy of the generated code
(`fsym`) and the size of its encoding. Every call through the allocator reaches the environment
(`Ext`, premise EXT-05), so the theorems assume only the contract `CAllocSpec` of the
environment's allocator and hold for every allocator that meets it. They are `CTriple`s (partial
correctness, no panic).
-/

namespace Interfaces.KindsIntSpec

open Zig Zig.Full Zig.Full.FAssn Zig.Full.SentinelBuf Interfaces.Kinds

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

/-! ## `S8`: `[:-1]i8`, 1 byte at alignment `2 ^ 0` -/

/-- `a.free(s)` of a `[]i8`: the grant goes back. -/
theorem freeS8_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_fcd8d69c9aac ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_fcd8d69c9aac
  fsym [free_undef h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i8`. -/
theorem reallocS8_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) (hfit : I.fits n.toNat 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_030d00bc5ec1 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_realloc__anon_030d00bc5ec1 mem_Allocator_reallocAdvanced__anon_ae504a75f4f5
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, Norm.mulWithOverflow_one,
    freeS8_spec ctx vtp fns I e φ (h := h), free_undef h]

/-- **`make`** (`allocSentinel(i8, n, -1)`) for every allocator. -/
theorem makeS8_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64) (hfit : I.fits (n.toNat + 1) 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_i8_1__1_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 0 1 (Enc.encode (-1 : BitVec 8)) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- **`append`** to a `[:-1]i8` for every allocator. -/
theorem appendS8_grant (s : Slice) (c : BitVec 8) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 2 < 2 ^ 64)
    (hfit : I.fits (s.len.toNat + 2) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i8_1__1_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (Enc.encode (-1 : BitVec 8)) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) (by omega) (by
    fsym [reallocS8_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:-1]i8` for every allocator. -/
theorem resizeS8_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 1 < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i8_1__1_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (Enc.encode (-1 : BitVec 8)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) (by omega) (by
    fsym [reallocS8_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:-1]i8`) for every allocator. -/
theorem releaseS8_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat + 1 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i8_1__1_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i8_1__1_release mem_Allocator_free__anon_cdb54049ab07
  fsym [free_undef h]

/-! ## `S16`: `[:minInt]i16`, 2 bytes at alignment `2 ^ 1` -/

/-- `a.free(s)` of a `[]i16`: the grant goes back. -/
theorem freeS16_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 2 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_9db5f86be5f2 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_9db5f86be5f2
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i16`: `n * 2` bytes. -/
theorem reallocS16_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 2 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_a050deda60a2 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 1 φ s.ptr bs n (n.toNat * 2) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_a050deda60a2 mem_Allocator_reallocAdvanced__anon_2fa18b5dd269
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeS16_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(i16, n, minInt(i16))`) for every allocator. -/
theorem makeS16_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_i16_2__32768_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 1 2 (Enc.encode (-32768 : BitVec 16)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an `i16` for every allocator. -/
theorem appendS16_grant (s : Slice) (c : BitVec 16) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 2 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 2) 1)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i16_2__32768_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 1 2 (Enc.encode (-32768 : BitVec 16)) (Enc.encode c) s.ptr
        bs s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocS16_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:minInt]i16` for every allocator. -/
theorem resizeS16_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 2 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 2) 1) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i16_2__32768_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 1 2 (Enc.encode (-32768 : BitVec 16)) s.ptr bs s.len.toNat n
        r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocS16_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:minInt]i16`) for every allocator. -/
theorem releaseS16_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 2 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 1 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i16_2__32768_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i16_2__32768_release mem_Allocator_free__anon_66e3414a9b2b
  fsym [CAllocSpec.free' h]

/-! ## `S32`: `[:minInt]i32`, 4 bytes at alignment `2 ^ 2` -/

/-- `a.free(s)` of a `[]i32`: the grant goes back. -/
theorem freeS32_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_e343becfd75a ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_e343becfd75a
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i32`: `n * 4` bytes. -/
theorem reallocS32_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_4df5eb566d50 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 2 φ s.ptr bs n (n.toNat * 4) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_4df5eb566d50 mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeS32_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(i32, n, minInt(i32))`) for every allocator. -/
theorem makeS32_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_i32_4__2147483648_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 2 4 (Enc.encode (-2147483648 : BitVec 32)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an `i32` for every allocator. -/
theorem appendS32_grant (s : Slice) (c : BitVec 32) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 4) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i32_4__2147483648_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 2 4 (Enc.encode (-2147483648 : BitVec 32)) (Enc.encode c)
        s.ptr bs s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocS32_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:minInt]i32` for every allocator. -/
theorem resizeS32_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i32_4__2147483648_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 2 4 (Enc.encode (-2147483648 : BitVec 32)) s.ptr bs
        s.len.toNat n r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocS32_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:minInt]i32`) for every allocator. -/
theorem releaseS32_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i32_4__2147483648_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i32_4__2147483648_release mem_Allocator_free__anon_2ddfa828071b
  fsym [CAllocSpec.free' h]

/-! ## `S64`: `[:maxInt]i64`, 8 bytes at alignment `2 ^ 3` -/

/-- `a.free(s)` of a `[]i64`: the grant goes back. -/
theorem freeS64_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 8 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_9170b95486c6 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_9170b95486c6
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i64`: `n * 8` bytes. -/
theorem reallocS64_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 8 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_c3de44ad626f ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 3 φ s.ptr bs n (n.toNat * 8) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_c3de44ad626f mem_Allocator_reallocAdvanced__anon_5e9267942072
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeS64_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(i64, n, maxInt(i64))`) for every allocator. -/
theorem makeS64_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_i64_8_9223372036854775807_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 3 8 (Enc.encode (9223372036854775807 : BitVec 64)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an `i64` for every allocator. -/
theorem appendS64_grant (s : Slice) (c : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 8 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 8) 3)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i64_8_9223372036854775807_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 3 8 (Enc.encode (9223372036854775807 : BitVec 64))
        (Enc.encode c) s.ptr bs s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocS64_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:maxInt]i64` for every allocator. -/
theorem resizeS64_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 8 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i64_8_9223372036854775807_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 3 8 (Enc.encode (9223372036854775807 : BitVec 64)) s.ptr bs
        s.len.toNat n r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocS64_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:maxInt]i64`) for every allocator. -/
theorem releaseS64_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 8 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i64_8_9223372036854775807_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i64_8_9223372036854775807_release mem_Allocator_free__anon_7a37d5e062a6
  fsym [CAllocSpec.free' h]

/-! ## `S128`: `[:-1]i128`, 16 bytes at alignment `2 ^ 4` -/

/-- `a.free(s)` of a `[]i128`: the grant goes back. -/
theorem freeS128_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_470e9043a15f ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_470e9043a15f
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i128`: `n * 16` bytes. -/
theorem reallocS128_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_dbf165fdbc9e ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 4 φ s.ptr bs n (n.toNat * 16) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_dbf165fdbc9e mem_Allocator_reallocAdvanced__anon_734f5ab190d6
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeS128_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(i128, n, -1)`) for every allocator. -/
theorem makeS128_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_i128_16__1_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 4 16 (Enc.encode (-1 : BitVec 128)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an `i128` for every allocator. -/
theorem appendS128_grant (s : Slice) (c : BitVec 128) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 16) 4)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i128_16__1_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 4 16 (Enc.encode (-1 : BitVec 128)) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocS128_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:-1]i128` for every allocator. -/
theorem resizeS128_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i128_16__1_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 4 16 (Enc.encode (-1 : BitVec 128)) s.ptr bs s.len.toNat n
        r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocS128_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:-1]i128`) for every allocator. -/
theorem releaseS128_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i128_16__1_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i128_16__1_release mem_Allocator_free__anon_d0b1b8e98e08
  fsym [CAllocSpec.free' h]

/-! ## `U128`: `[:0]u128`, 16 bytes at alignment `2 ^ 4` -/

/-- `a.free(s)` of a `[]u128`: the grant goes back. -/
theorem freeU128_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_ad43369655ff ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_ad43369655ff
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]u128`: `n * 16` bytes. -/
theorem reallocU128_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_7d7a796977d4 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 4 φ s.ptr bs n (n.toNat * 16) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_7d7a796977d4 mem_Allocator_reallocAdvanced__anon_0443de9e7f45
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeU128_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(u128, n, 0)`) for every allocator. -/
theorem makeU128_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_u128_16_0_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 4 16 (Enc.encode (0 : BitVec 128)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of a `u128` for every allocator. -/
theorem appendU128_grant (s : Slice) (c : BitVec 128) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 16) 4)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u128_16_0_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 4 16 (Enc.encode (0 : BitVec 128)) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocU128_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:0]u128` for every allocator. -/
theorem resizeU128_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 16 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 16) 4) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u128_16_0_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 4 16 (Enc.encode (0 : BitVec 128)) s.ptr bs s.len.toNat n
        r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocU128_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:0]u128`) for every allocator. -/
theorem releaseU128_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 16 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 4 φ bs ⋆ vtR vtp fns.toList))
      (Buf_u128_16_0_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_u128_16_0_release mem_Allocator_free__anon_9d3957f3cea1
  fsym [CAllocSpec.free' h]

/-! ## `Enum`: `[:.end]E`, an exhaustive `enum(u8)`, 1 byte at alignment `2 ^ 0`

`fsym` derives `E`'s `LawfulEnc` from its tag (`LawfulEnc.ofTag`, `lawfulEncOf?`): no instance
here. -/

/-- `a.free(s)` of a `[]E`: the grant goes back. -/
theorem freeEnum_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_e6c80aa8026a ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_e6c80aa8026a
  fsym [free_undef h]

/-- `a.realloc(s, n)` of a nonempty granted `[]E`. -/
theorem reallocEnum_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) (hfit : I.fits n.toNat 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_d5c4b65dc169 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_realloc__anon_d5c4b65dc169 mem_Allocator_reallocAdvanced__anon_a5efb66bea65
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, Norm.mulWithOverflow_one,
    freeEnum_spec ctx vtp fns I e φ (h := h), free_undef h]

/-- **`make`** (`allocSentinel(E, n, .end)`) for every allocator. -/
theorem makeEnum_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_kinds_E_1__end_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 0 1 (Enc.encode E.«end») n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- **`append`** to a `[:.end]E` for every allocator. -/
theorem appendEnum_grant (s : Slice) (c : E) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 2 < 2 ^ 64)
    (hfit : I.fits (s.len.toNat + 2) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_kinds_E_1__end_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (Enc.encode E.«end») (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) (by omega) (by
    fsym [reallocEnum_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:.end]E` for every allocator. -/
theorem resizeEnum_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 1 < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_kinds_E_1__end_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (Enc.encode E.«end») s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) (by omega) (by
    fsym [reallocEnum_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:.end]E`) for every allocator. -/
theorem releaseEnum_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat + 1 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (Buf_kinds_E_1__end_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_kinds_E_1__end_release mem_Allocator_free__anon_66c26d72bb76
  fsym [free_undef h]

/-! ## `Bool`: `[:false]bool`, 1 byte at alignment `2 ^ 0` -/

/-- The bytes of `b` as the translation stores a `bool`. -/
abbrev stored (b : Bool) : Array Byte := @Enc.encode Bool boolEnc b

/-- `a.free(s)` of a `[]bool`: the grant goes back. -/
theorem freeBool_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_3755d367f2bc ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_3755d367f2bc
  fsym [free_undef h]

/-- `a.realloc(s, n)` of a nonempty granted `[]bool`. -/
theorem reallocBool_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) (hfit : I.fits n.toNat 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_70ee111124c9 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_realloc__anon_70ee111124c9 mem_Allocator_reallocAdvanced__anon_f958147233af
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, Norm.mulWithOverflow_one,
    freeBool_spec ctx vtp fns I e φ (h := h), free_undef h]

/-- **`make`** (`allocSentinel(bool, n, false)`) for every allocator. -/
theorem makeBool_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_bool_1_false_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 0 1 (stored false) n r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- **`append`** to a `[:false]bool` for every allocator. -/
theorem appendBool_grant (s : Slice) (c : Bool) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 2 < 2 ^ 64)
    (hfit : I.fits (s.len.toNat + 2) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_bool_1_false_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (stored false) (stored c) s.ptr bs s.len.toNat r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) (by omega) (by
    fsym [reallocBool_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:false]bool` for every allocator. -/
theorem resizeBool_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 1 < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_bool_1_false_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (stored false) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) (by omega) (by
    fsym [reallocBool_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:false]bool`) for every allocator. -/
theorem releaseBool_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat + 1 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (Buf_bool_1_false_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_bool_1_false_release mem_Allocator_free__anon_feae2fbd6468
  fsym [free_undef h]

end Interfaces.KindsIntSpec
