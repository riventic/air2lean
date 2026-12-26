import ZigLean.Sep.Fsym.AutoAll

/-!
# Pointers told apart by their terms (`docs/proof-automation.md`, "Rule selection")

Each rule of a load or a store looks for its atom among all atoms of the state. An atom at another literal
distance from the same pointer, or at a pointer whose block no fact ties to the command's, is passed over
without the arithmetic solver (`ptrsApart`, ledger #union-payload-load-first): a load of an item costs the
rules that do not fit little, although the union payload rule, the byte rules and the field rules at offset 0
come before the item rule. Pointers that only the facts identify are still found.
-/

namespace SepAuto.PtrApart

open Zig Zig.FAssn

/-- `n` rounds that load items of two arrays next to another owned object. -/
def rounds (v w : Ptr) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    let a ← Zig.load (BitVec 32) 4 (v.elem 4 (3 : BitVec 64))
    let b ← Zig.load (BitVec 32) 4 (v.elem 4 (5 : BitVec 64))
    let c ← Zig.load (BitVec 32) 4 (w.elem 4 (9 : BitVec 64))
    if a ^^^ b = c then pure () else rounds v w n

/-- The cost of a load does not depend on arithmetic about the other objects' pointers. -/
theorem other_objects (v w s : Ptr) (x : Vector (BitVec 32) 8) (y : Vector (BitVec 32) 16)
    (bs : List (BitVec 8)) :
    FTotalTriple (up (pts v 4 x) ⋆ up (pts w 16 y) ⋆ up (arr s bs)) (rounds v w 10)
      (fun _ => up (pts v 4 x) ⋆ up (pts w 16 y) ⋆ up (arr s bs)) := by
  fsym

variable {p q : Ptr} {b : BlockId} {x y : BitVec 32}

/-- One block by two facts, and the offsets equal: the same cell. -/
theorem same_by_facts (hp : p.block = some b) (hq : q.block = some b) (h : q.off = p.off + 4) :
    FTotalTriple (up (pts (p.add 4) 4 x)) (Zig.load (BitVec 32) 4 q)
      (fun v => ⟪v = x⟫ ⋆ up (pts (p.add 4) 4 x)) := by
  fsym

/-- Pointers that are no locals: the fields of a slice, next to a local's object. -/
theorem slice_pointers (s t : Slice) (h : t.ptr = s.ptr) :
    FTotalTriple (up (pts p 4 y) ⋆ up (pts s.ptr 4 x)) (Zig.load (BitVec 32) 4 t.ptr)
      (fun v => ⟪v = x⟫ ⋆ (up (pts p 4 y) ⋆ up (pts s.ptr 4 x))) := by
  fsym

set_option linter.unusedVariables false in
/-- Rejected: the same offset, and no fact about the blocks. -/
example (h : q.off = p.off) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 4 x)) (Zig.load (BitVec 32) 4 q) (fun _ => up (pts p 4 x)) := by
      fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: another literal distance from the pointer. -/
example : True := by
  fail_if_success
    have : FTotalTriple (up (pts (p.add 4) 4 x)) (Zig.load (BitVec 32) 4 (p.elem 4 (2 : BitVec 64)))
        (fun _ => up (pts (p.add 4) 4 x)) := by fsym; done
  trivial

end SepAuto.PtrApart
