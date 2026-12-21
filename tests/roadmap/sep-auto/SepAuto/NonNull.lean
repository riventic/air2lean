import ZigLean.Sep.Full.AutoAll

/-!
# Null tests of a new block's pointer (ledger #alloc-addr-nonzero)

The model places a block only at a nonzero address (`Mem.placeOk`, `Mem.allocAddr_pos`,
`Mem.globalPlace_pos`), and the allocation rules and the globals at program start say so
(`0 < A` next to `A % align = 0`). A null test of the pointer (`ptrToOptional`, the `?*T`
coercion that strfns.c's `memset(buf, …)` makes of its stack buffer, tests/roadmap/c-libc) is
then decided by `fsym` (`FTotalTriple.ptrToOptional_of` with `AddrOf` from the block's bytes).
A pointer into a block whose address has no such fact still leaves the side goal.
-/

namespace SepAuto.NonNull

open Zig Zig.Full Zig.Full.FAssn

/-- A stack block, then its pointer as `?*T` (strfns.c's `char buf[16]` passed to `memset`): the
null test is decided by the allocation's `0 < A`. -/
theorem allocStack_ptrToOptional : FTriple plain
    (do let p ← Zig.allocStack 16 1; Zig.ptrToOptional p)
    (fun x => FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId => FAssn.ex fun p : Ptr =>
      ⟪x = some p ∧ p.block = some b ∧ p.off = 0⟫ ⋆
        ((up (bytesAt p A 16 .stack (Array.replicate 16 .undef)) ⋆ bext b 16 .stack) ⋆ plain)) := by
  fsym

/-- `CLibc.entry`'s first commands (tests/roadmap/c-libc/CLibc/Gen.lean): the buffer, its
undefined store and the `?*anyopaque` coercion for `memset`, walked with no residual goal (the
post inferred, as in `SepAuto.Infer`). -/
theorem allocStack_storeUndef_ptrToOptional : ∃ Q, FTriple plain
    (do let p ← Zig.allocStack 16 1
        Zig.storeUndef (Vector (BitVec 8) 16) 1 p
        Zig.ptrToOptional p) Q := by
  apply Exists.intro
  fsym

/-- The same for a heap block (`alloc .heap`). -/
theorem alloc_ptrToOptional : FTriple emp
    (do let p ← Zig.alloc .heap 8 8; Zig.ptrToOptional p)
    (fun x => FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId => FAssn.ex fun p : Ptr =>
      ⟪x = some p ∧ p.block = some b ∧ p.off = 0⟫ ⋆
        (up (bytesAt p A 8 .heap (Array.replicate 8 .undef)) ⋆ bext b 8 .heap)) := by
  fsym

/-- A global at program start (a string literal's block): `gblock`'s `0 < A`. -/
theorem gblock_ptrToOptional (bs : Array Byte) (hbs : 0 < bs.size) :
    FTotalTriple (gblock 0 bs 1 .constGlobal) (Zig.ptrToOptional ⟨some 0, 0⟩)
      (fun x => ⟪x = some ⟨some 0, 0⟩⟫ ⋆ gblock 0 bs 1 .constGlobal) := by
  unfold gblock gext
  fsym

/-! ## Rejected attempts -/

set_option linter.unusedVariables false

/-- No fact about the block's address: the bytes give the address (`AddrOf.bytesAt`), but the
null test stays a side goal (`A` may be 0 for all `fsym` knows), so the walk fails instead of
deciding it. -/
example (q : Ptr) (b : BlockId) (A : Nat) (bs : Array Byte) (hqb : q.block = some b)
    (h0 : q.off = 0) (hbs : bs.size = 4) : True := by
  fail_if_success
    have : FTotalTriple (up (bytesAt q A 4 .heap bs)) (Zig.ptrToOptional q)
        (fun x => ⟪x = some q⟫ ⋆ up (bytesAt q A 4 .heap bs)) := by
      fsym
  trivial

/-- The same pointer with the fact `0 < A`: decided. -/
example (q : Ptr) (b : BlockId) (A : Nat) (bs : Array Byte) (hqb : q.block = some b)
    (h0 : q.off = 0) (hbs : bs.size = 4) (hA : 0 < A) :
    FTotalTriple (up (bytesAt q A 4 .heap bs)) (Zig.ptrToOptional q)
      (fun x => ⟪x = some q⟫ ⋆ up (bytesAt q A 4 .heap bs)) := by
  fsym

end SepAuto.NonNull
