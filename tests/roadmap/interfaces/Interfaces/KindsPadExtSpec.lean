import Interfaces.Kinds
import ZigLean.Mem.WidthLemmas
import ZigLean.Sep.Full.SentinelBuf
import ZigLean.Sep.Full.Region
import ZigLean.ReprCast
import ZigLean.EndianLemmas
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Slice

/-!
# Sentinel buffers of integers with padding bits, stored extended (M04, Zig 0.17.1)

`tests/roadmap/interfaces/kinds.zig` keeps a `[:z]T` for three integers with padding bits, each
at its natural alignment, with a sentinel whose top value bit is set:

* `U7` (`[:maxInt]u7`, 1 byte at alignment `2 ^ 0`);
* `U24` (`[:maxInt]u24`, 4 bytes at alignment `2 ^ 2`);
* `I48` (`[:-1]i48`, 8 bytes at alignment `2 ^ 3`);

and for `Bool` (`[:false]bool`, 1 byte at alignment `2 ^ 0`), one value bit in a byte: Zig 0.17.1
stores the byte (`store i8`, the registered `Enc Bool`), the older versions bit 0 alone
(`store i1`, `Zig.boolEncLoose`).

An integer's padding is stored as the backend does it (`Dialect.intPadding`,
`docs/architecture-audit/enc-exactness.md`). Zig 0.17.1 (LLVM) stores the whole ABI integer,
zero- or sign-extended, and a load is poison unless the padding is that extension: the
translation's loads and stores take `Zig.intEncExt` (`IntPadding.extended`). Every byte of a
sentinel item is then defined: `u24`'s `0xffffff` is `ff ff ff 00`, `i48`'s `-1` is eight `ff`
bytes, `u7`'s `0x7f` is `7f`. Zig 0.16.0 and older leave the padding unspecified
(`IntPadding.loose`): `Interfaces/KindsPadLooseSpec.lean` states the same theorems over that
encoding. So the statement is one per encoding, and its sentinel is `Enc.encode z` of the
version's encoding; the generic statements and theorems of `ZigLean/Sep/Full/SentinelBuf.lean`
(`made`, `appended`, `resized`; `append_grant`, `resize_grant`) take those bytes as they are.
`interfaces/check.sh` elaborates this file on the 0.17.1 translation (axioms printed) and checks
that it fails on the older ones, whose bytes differ; `check.sh --native VERSION` compares the
sentinel bytes with a native run (`native/padded.zig`, `expected/`).

Each kind supplies the walk of its own copy of the generated code (`fsym`) and the size of its
encoding (`intEncExt_lawful`, an instance). Every call through the allocator reaches the
environment (`Ext`, premise EXT-05), so the theorems assume only the contract `CAllocSpec` of the
environment's allocator. They are `CTriple`s (partial correctness, no panic).
-/

namespace Interfaces.KindsPadExtSpec

open Zig Zig.Full Zig.Full.FAssn Zig.Full.SentinelBuf Interfaces.Kinds

/-- The bytes of `v` as Zig 0.17.1 stores a `uN`/`iN` with padding bits: the extension. -/
abbrev ext (signed : Bool) {n : Nat} (v : BitVec n) : Array Byte :=
  (Zig.intEncExt .little signed n).encode v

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

/-! ## `U7`: `[:maxInt]u7`, 1 byte at alignment `2 ^ 0` -/

/-- `a.free(s)` of a `[]u7`: the grant goes back. -/
theorem freeU7_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_4356578e8ef5 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_4356578e8ef5
  fsym [free_undef h]

/-- `a.realloc(s, n)` of a nonempty granted `[]u7`. -/
theorem reallocU7_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) (hfit : I.fits n.toNat 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_ea72cd375cd9 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_realloc__anon_ea72cd375cd9 mem_Allocator_reallocAdvanced__anon_f6df9f9552d0
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, Norm.mulWithOverflow_one,
    freeU7_spec ctx vtp fns I e φ (h := h), free_undef h]

/-- **`make`** (`allocSentinel(u7, n, maxInt(u7))`) for every allocator. -/
theorem makeU7_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64) (hfit : I.fits (n.toNat + 1) 0)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_u7_1_127_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 0 1 (ext false (127 : BitVec 7)) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- **`append`** to a `[:maxInt]u7` for every allocator. -/
theorem appendU7_grant (s : Slice) (c : BitVec 7) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 2 < 2 ^ 64)
    (hfit : I.fits (s.len.toNat + 2) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u7_1_127_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (ext false (127 : BitVec 7)) (ext false c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) (by omega) (by
    fsym [reallocU7_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:maxInt]u7` for every allocator. -/
theorem resizeU7_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 1 < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u7_1_127_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (ext false (127 : BitVec 7)) s.ptr bs s.len.toNat n r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) (by omega) (by
    fsym [reallocU7_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:maxInt]u7`) for every allocator. -/
theorem releaseU7_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat + 1 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ vtR vtp fns.toList))
      (Buf_u7_1_127_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_u7_1_127_release mem_Allocator_free__anon_79fa222c6d4f
  fsym [free_undef h]

/-! ## `U24`: `[:maxInt]u24`, 4 bytes at alignment `2 ^ 2` -/

/-- `a.free(s)` of a `[]u24`: the grant goes back. -/
theorem freeU24_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_2e5dc35cf367 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_2e5dc35cf367
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]u24`: `n * 4` bytes. -/
theorem reallocU24_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_bb94af15299a ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 2 φ s.ptr bs n (n.toNat * 4) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_bb94af15299a mem_Allocator_reallocAdvanced__anon_44dffe82e527
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeU24_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(u24, n, maxInt(u24))`) for every allocator. -/
theorem makeU24_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (Buf_u24_4_16777215_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 2 4 (ext false (16777215 : BitVec 24)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of a `u24` for every allocator. -/
theorem appendU24_grant (s : Slice) (c : BitVec 24) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 4) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u24_4_16777215_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 2 4 (ext false (16777215 : BitVec 24)) (ext false c)
        s.ptr bs s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocU24_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:maxInt]u24` for every allocator. -/
theorem resizeU24_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 4 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 4) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_u24_4_16777215_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 2 4 (ext false (16777215 : BitVec 24)) s.ptr bs
        s.len.toNat n r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocU24_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:maxInt]u24`) for every allocator. -/
theorem releaseU24_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 4 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (Buf_u24_4_16777215_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_u24_4_16777215_release mem_Allocator_free__anon_234da70d82c3
  fsym [CAllocSpec.free' h]

/-! ## `I48`: `[:-1]i48`, 8 bytes at alignment `2 ^ 3` -/

/-- `a.free(s)` of a `[]i48`: the grant goes back. -/
theorem freeI48_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat * 8 = bs.size)
    (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_6dcd890982ea ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_6dcd890982ea
  fsym [CAllocSpec.free' h]

/-- `a.realloc(s, n)` of a nonempty granted `[]i48`: `n * 8` bytes. -/
theorem reallocI48_spec (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat * 8 = bs.size) (hs : bs.size < 2 ^ 64) (hpos : 0 < bs.size)
    (hfit : I.fits (n.toNat * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_6b9ac43c6455 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 3 φ s.ptr bs n (n.toNat * 8) r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  unfold mem_Allocator_realloc__anon_6b9ac43c6455 mem_Allocator_reallocAdvanced__anon_de801945ea38
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, freeI48_spec ctx vtp fns I e φ (h := h),
    CAllocSpec.free' h]

/-- **`make`** (`allocSentinel(i48, n, -1)`) for every allocator. -/
theorem makeI48_spec (n : BitVec 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (Buf_i48_8__1_make ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (made I φ 3 8 (ext true (-1 : BitVec 48)) n r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

/-- **`append`** of an `i48` for every allocator. -/
theorem appendI48_grant (s : Slice) (c : BitVec 48) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 8 = bs.size) (hs : bs.size < 2 ^ 64)
    (hfit : I.fits ((s.len.toNat + 2) * 8) 3)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i48_8__1_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 3 8 (ext true (-1 : BitVec 48)) (ext true c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) hlen (by
    fsym [reallocI48_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:-1]i48` for every allocator. -/
theorem resizeI48_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : (s.len.toNat + 1) * 8 = bs.size) (hs : bs.size < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits ((n.toNat + 1) * 8) 3) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_i48_8__1_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 3 8 (ext true (-1 : BitVec 48)) s.ptr bs s.len.toNat n
        r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  resize_grant (by fsym_arith) hlen (by
    fsym [reallocI48_spec ctx vtp fns I e φ (h := h)])

/-- **`release`** (`free` of a `[:-1]i48`) for every allocator. -/
theorem releaseI48_spec (s : Slice) (bs : Array Byte) (hlen : (s.len.toNat + 1) * 8 = bs.size)
    (hs : bs.size < 2 ^ 64) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 3 φ bs ⋆ vtR vtp fns.toList))
      (Buf_i48_8__1_release ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold Buf_i48_8__1_release mem_Allocator_free__anon_4e49f828ac1f
  fsym [CAllocSpec.free' h]

/-! ## `Bool`: `[:false]bool`, 1 byte at alignment `2 ^ 0`

Zig 0.17.1 stores a `bool` as `store i8` of its zero extension: the registered `Enc Bool`
(`BoolEnc.std`), `false` is the byte `00`. -/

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
      (fun r => I.own ⋆ (made I φ 0 1 (Enc.encode false) n r ⋆ vtR vtp fns.toList) ⋆
        plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- **`append`** to a `[:false]bool` for every allocator. -/
theorem appendBool_grant (s : Slice) (c : Bool) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 2 < 2 ^ 64)
    (hfit : I.fits (s.len.toNat + 2) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_bool_1_false_append ⟨ctx, vtp⟩ s c)
      (fun r => I.own ⋆ (appended I φ 0 1 (Enc.encode false) (Enc.encode c) s.ptr bs
        s.len.toNat r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  append_grant (by fsym_arith) (by fsym_arith) (by omega) (by
    fsym [reallocBool_spec ctx vtp fns I e φ (h := h)])

/-- **`resize`** of a `[:false]bool` for every allocator. -/
theorem resizeBool_grant (s : Slice) (n : BitVec 64) (bs : Array Byte)
    (hlen : s.len.toNat + 1 = bs.size) (hs : s.len.toNat + 1 < 2 ^ 64) (hn : n.toNat + 1 < 2 ^ 64)
    (hfit : I.fits (n.toNat + 1) 0) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 0 φ bs ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) ⋆ plain)
      (Buf_bool_1_false_resize ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (resized I φ 0 1 (Enc.encode false) s.ptr bs s.len.toNat n r ⋆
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

end Interfaces.KindsPadExtSpec
