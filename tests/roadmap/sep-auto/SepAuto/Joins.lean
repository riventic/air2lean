import ZigLean.Sep.Fsym.AutoAll

/-!
# `fsym` at the end of a branch: the paths join (`docs/proof-automation.md` §Joins of paths)

The rest of a program after a conditional is walked once, from one state, where the paths agree up to
the values in it (ledger #join-state-from-paths).
-/

namespace SepAuto.Joins

open Zig Zig.FAssn Zig.Auto

/-- `n` conditionals in sequence, each branch ending in the same state. -/
def writes (p : Ptr) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then
      let v ← Zig.load (BitVec 64) 8 p
      Zig.store (α := BitVec 64) 8 p v
    writes p b n

set_option trace.fsym.total true

theorem writes_1 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 1) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_2 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 2) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_4 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 4) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_8 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 8) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_16 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 16) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

end SepAuto.Joins
