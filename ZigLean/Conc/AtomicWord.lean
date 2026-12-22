import ZigLean.Conc.Call
import ZigLean.Mem.Unordered

/-!
# `unordered` loads and stores in a concurrent function (C10, premise ORD-08)

The sync ops that `Emit.lean` writes for `@atomicLoad(.., .unordered)` and
`@atomicStore(.., .unordered)`, in every allocator mode and for every atomic pointee: an oracle
choice (`pickC`) followed by the `MemM` op at that choice (`ZigLean/Mem/Unordered.lean`), as for
the integer ops of `ZigLean/Conc/Call.lean`. `…C` is on an integer, `…AsC` on an enum, a `bool` or
a packed struct with `n` bits, `…EncC` on a pointer (`Zig.Ptr`, `Option Zig.Ptr`).
-/

namespace Zig

variable {Tgt σ : Type}

def atomicLoadUnorderedC {n : Nat} (align : Nat) (p : Ptr) : CM Tgt σ (BitVec n) := do
  let c ← pickC (unorderedCount (intSize n) align p)
  callMC (atomicLoadUnorderedAt c align p)

def atomicLoadUnorderedAsC (α : Type) {n : Nat} [Packed α n] (align : Nat) (p : Ptr) : CM Tgt σ α := do
  let c ← pickC (unorderedCount (intSize n) align p)
  callMC (atomicLoadUnorderedAsAt α c align p)

def atomicLoadUnorderedEncC (α : Type) [Enc α] (align : Nat) (p : Ptr) : CM Tgt σ α := do
  let c ← pickC (unorderedCount 8 align p)
  callMC (atomicLoadUnorderedEncAt α c align p)

def atomicStoreUnorderedC {n : Nat} (align : Nat) (p : Ptr) (v : BitVec n) : CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount (intSize n) align p)
  callMC (atomicStoreUnorderedAt c align p v)

def atomicStoreUnorderedAsC {α : Type} {n : Nat} [Packed α n] (align : Nat) (p : Ptr) (v : α) :
    CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount (intSize n) align p)
  callMC (atomicStoreUnorderedAsAt c align p v)

def atomicStoreUnorderedEncC {α : Type} [Enc α] (align : Nat) (p : Ptr) (v : α) :
    CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount 8 align p)
  callMC (atomicStoreUnorderedEncAt c align p v)

end Zig
