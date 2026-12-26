import BigEndian.HeapWord.V0_14_1.X64.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Iface.Dispatch

/-!
# `heapWord` for every allocator (M01, T03)

`heap_word.zig`'s `heapWord` over the translated `std.mem.Allocator` wrappers
(`--allocator-model translated`; the vtable's entries are the environment's, premise EXT-05): it
allocates a word, stores it atomically, reads two of its bytes and frees it. The theorem assumes
only the allocator contract `CAllocSpec` of the environment's allocator, with any invariant `I`,
fee `φ` and placement.

* `heapWord_spec`: the word's lowest and highest byte, in little-endian order, or
  `error.OutOfMemory`; on both paths the allocator has all its memory back (its state `I.own` and
  the fee are all that is left).

The generated code is walked by `fsym`; the atomic store at the granted bytes is
`FTTriple.regionAtomicStore0` (`ZigLean/Sep/Atomic/AtomicBytes.lean`). The theorem is about the
x86_64 translation: a concurrent claim needs a target whose memory-model adequacy is qualified
(premise ORD-06), which s390x-linux and mips64-linux are not (README.md). The model of all three
targets is compared with the native runs through `heap_word_run.zig`.

Written for 0.17.1; the other versions' modules are this one renamed (`check.sh`,
`scripts/fixtures.py instance`).
-/

namespace BigEndian.HeapWord.V0_14_1.X64

open Zig Zig.FAssn Heap

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`) and `Ext.call1` (`free`); `e`'s
`resize` and `remap`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    free := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

set_option maxRecDepth 20000 in
/-- `create(u32)`: a grant of 4 bytes, or `error.OutOfMemory`. -/
theorem create_spec (hfit : I.fits (4 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (mem_Allocator_create__anon_8f6a81b88324 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 2 4 φ r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

set_option maxRecDepth 20000 in
/-- `destroy` of the word: its grant, whatever bytes it holds, goes back for its fee. -/
theorem destroy_spec (p : Ptr) (bs : Array Byte) (hbs : bs.size = 4)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_7fa4accb9a56 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_destroy__anon_7fa4accb9a56
  fsym [CAllocSpec.free' h]

/-- The byte 0 (as the high byte) and the byte 3 of the word `x` in memory, little endian. -/
def outerBytes (x : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 8).setWidth 32 <<< 24 ||| (x.extractLsb' 24 8).setWidth 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`heapWord` for every allocator**: the word's outer bytes, or `error.OutOfMemory`; the
word's grant is back on every path. -/
theorem heapWord_spec (x : BitVec 32) (hfit : I.fits (4 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (heapWord ⟨ctx, vtp⟩ x)
      (fun r => ⟪r = .error "OutOfMemory" ∨ r = .ok (outerBytes x)⟫ ⋆
        (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) := by
  fsym [create_spec ctx vtp fns I e φ hfit h, destroy_spec ctx vtp fns I e φ (h := h)]
  -- the two bytes read are the stored word's
  have e11 : i11 = (x.extractLsb' 0 8).setWidth 32 :=
    BitVec.eq_of_toNat_eq (by rw [‹i11.toNat = _›, BitVec.toNat_setWidth]; omega)
  have e14 : i14 = (x.extractLsb' 24 8).setWidth 32 :=
    BitVec.eq_of_toNat_eq (by rw [‹i14.toNat = _›, BitVec.toNat_setWidth]; omega)
  subst e11 e14
  exact .inr rfl

end BigEndian.HeapWord.V0_14_1.X64
