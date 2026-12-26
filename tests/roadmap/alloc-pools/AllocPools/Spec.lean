import AllocPools.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# The two slot pools against the allocator contract

Each entry is one walk from an exact state of the generated invariant (`Inv.lean`): the slots that were cut and the
free ones. `cells` and `lines` are the contract in any state (`FTTotalTriple.slot_any`). No allocator is assumed.
-/

namespace AllocPools

open Zig Zig.FAssn Gen

section Entries

variable (ctx : Ptr) (N : BumpBuf) (m : BitVec 64)

set_option maxHeartbeats 1600000 in
/-- **`Cells`**: slots of 24 bytes at the alignment 8, whose word counts the slots that were never cut. -/
theorem cells {Tgt : Type} : CAllocSpec (CVTable.ofRaw cellsVt : CVTable Tgt) ctx (Cells.inv ctx N m) :=
  .ofRaw
    (fun _ _ _ _ _ _ _ => (FTTotalTriple.slot_any (Q' := fun _ _ => (Cells.inv ctx N m).allocPost _ _ _)
      (fun _ fs => by cases fs <;> fsym) fun _ _ _ _ h => h).toPartial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (FTTotalTriple.slot_any
      (Q' := fun _ _ => (Cells.inv ctx N m).rresizePost _ _ _ _ _ _ _ _ _ _ _)
      (fun _ _ => by fsym) fun _ _ _ _ h => h).toPartial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => (FTTotalTriple.slot_any (Q' := fun _ _ => (Cells.inv ctx N m).remapPost _ _ _ _ _)
      (fun _ _ => by fsym) fun _ _ _ _ h => h).toPartial)
    (fun s _ _ φ _ _ _ _ => (FTTotalTriple.slot_any
      (Q' := fun _ _ _ => ((Cells.inv ctx N m).own ⋆ (Cells.inv ctx N m).fee φ) ⋆ (Cells.inv ctx N m).freed s.ptr)
      (fun _ _ => by exact .eupd (EUpd.frameL slotInvAt.granted_back) (by fsym)) fun _ _ _ _ h => h).toPartial)

set_option maxHeartbeats 1600000 in
/-- **`Lines`**: slots of 64 bytes at the alignment 64, whose word counts the slots that were cut. -/
theorem lines {Tgt : Type} : CAllocSpec (CVTable.ofRaw linesVt : CVTable Tgt) ctx (Lines.inv ctx N m) :=
  .ofRaw
    (fun _ _ _ _ _ _ _ => (FTTotalTriple.slot_any (Q' := fun _ _ => (Lines.inv ctx N m).allocPost _ _ _)
      (fun _ fs => by cases fs <;> fsym) fun _ _ _ _ h => h).toPartial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (FTTotalTriple.slot_any
      (Q' := fun _ _ => (Lines.inv ctx N m).rresizePost _ _ _ _ _ _ _ _ _ _ _)
      (fun _ _ => by fsym) fun _ _ _ _ h => h).toPartial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => (FTTotalTriple.slot_any (Q' := fun _ _ => (Lines.inv ctx N m).remapPost _ _ _ _ _)
      (fun _ _ => by fsym) fun _ _ _ _ h => h).toPartial)
    (fun s _ _ φ _ _ _ _ => (FTTotalTriple.slot_any
      (Q' := fun _ _ _ => ((Lines.inv ctx N m).own ⋆ (Lines.inv ctx N m).fee φ) ⋆ (Lines.inv ctx N m).freed s.ptr)
      (fun _ _ => by exact .eupd (EUpd.frameL slotInvAt.granted_back) (by fsym)) fun _ _ _ _ h => h).toPartial)

end Entries

end AllocPools
