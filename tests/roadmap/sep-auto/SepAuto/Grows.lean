import ZigLean.Sep.Fsym.Auto
namespace SepAuto.Joins
open Zig Zig.FAssn Zig.Auto
/-- `n` conditionals in sequence, each of which may grow one region by a call: the path of the call has it in two pieces. -/
def grows (t : MemM Unit) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then t
    grows t b n
variable (W : Nat → FAssn) (p : Ptr) (A S : Nat) (K : BlockKind) (t : MemM Unit) (b : Nat → Bool) (a : Array Byte)
    (ht : ∀ a, FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) t (fun _ => FAssn.ex fun x : Array Byte =>
      ⟪x.size = 8⟫ ⋆ (W (a.size + 8) ⋆ (up (regionIn p A S K 1 a) ⋆ up (regionIn (p.add a.size) A S K 1 x)))))
include ht
set_option trace.fsym.join true
set_option trace.fsym.total true
theorem grows_2 : FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) (grows t b 2)
      (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte => ⟪a.size = n⟫ ⋆ (W n ⋆ up (regionIn p A S K 1 a))) := by
  repeat unfold grows
  fsym [ht]
theorem grows_4 : FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) (grows t b 4)
      (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte => ⟪a.size = n⟫ ⋆ (W n ⋆ up (regionIn p A S K 1 a))) := by
  repeat unfold grows
  fsym [ht]
theorem grows_8 : FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) (grows t b 8)
      (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte => ⟪a.size = n⟫ ⋆ (W n ⋆ up (regionIn p A S K 1 a))) := by
  repeat unfold grows
  fsym [ht]
omit ht
/-- A block in a block, `n` times: one path leaves both at once, the other works in the outer one first. The two end the
inner block apart and the outer one alike. -/
def leaves (p : Ptr) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    match ← ((do
      match ← ((if b n then pure none else (do Zig.store (α := BitVec 64) 8 p 1; pure (some true))) : MemM (Option Bool)) with
      | some _ => (do Zig.store (α := BitVec 64) 8 p 2; pure (some ()))
      | none => pure (some ())) : MemM (Option Unit)) with
    | some _ => leaves p b n
    | none => throw .illegal
theorem leaves_4 (v : BitVec 64) : FTotalTriple (up (pts p 8 v)) (leaves p b 4) (fun _ => FAssn.ex fun w : BitVec 64 => up (pts p 8 w)) := by
  repeat unfold leaves
  fsym
theorem leaves_8 (v : BitVec 64) : FTotalTriple (up (pts p 8 v)) (leaves p b 8) (fun _ => FAssn.ex fun w : BitVec 64 => up (pts p 8 w)) := by
  repeat unfold leaves
  fsym
end SepAuto.Joins
