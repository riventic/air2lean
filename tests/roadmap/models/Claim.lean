import ZigLean.External
import ZigLean.Mem.Lemmas
import ZigLean.Mem.Thread
import ZigLean.Os.Errno

/-! The claim of a declared footprint (`Zig.External.claim`, premise EXT-04) refuses a block that the
calling thread may not access. A model need not record or check its own accesses (`poke` has the
evidence), and the race check does not see these conflicts: a free and a libc call's change of `errno`
record nothing, and no entry on an `errno` cell races (`raceCheck`). -/
namespace ClaimTest
open Zig Zig.External

/-- Writes the first byte of its parameter's block, without an access check and without an entry. -/
def poke (p : Ptr) : MemM Unit := fun m =>
  match p.block with
  | none => pure ((), m)
  | some b => match m.blocks[b]? with
    | some blk => pure ((), m.write b blk 0 #[.int 7])
    | none => pure ((), m)

def contract : Contract Ptr Unit where
  pre := fun _ _ => True
  post := fun _ _ _ _ => True
  frame := fun p before after => ∀ b, some b ≠ p.block → after.blocks[b]? = before.blocks[b]?
  access := fun _ _ _ => False
  failure := fun _ _ _ => False
  divergence := fun _ _ => False

/-- The registry evidence of `poke` with the footprint `{"reads": [], "writes": [0]}`. -/
theorem evidence : contract.Holds .total [] .tracked poke ∧
    contract.Respects { reads := fun _ => [], writes := fun p => [Region.block p] } := by
  refine ⟨fun p m _ => ?_, fun _ _ _ h => h.elim, fun p m m' _ h b hb => h b fun e => hb (by
    simp [e, Region.block])⟩
  have hp : poke p m = some (.ok ((), m)) ∨ ∃ b blk, p.block = some b ∧
      poke p m = some (.ok ((), m.write b blk 0 #[.int 7])) := by
    unfold poke
    split
    · exact .inl rfl
    · rename_i b hb
      split
      · exact .inr ⟨b, _, hb, rfl⟩
      · exact .inl rfl
  show match poke p m with | _ => _
  rcases hp with e | ⟨b, blk, hb, e⟩ <;> rw [e]
  · exact ⟨trivial, fun _ _ => rfl, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩
  · refine ⟨trivial, fun b' hne => ?_, ⟨#[], by simp [Mem.write], by simp⟩, fun h => nomatch h⟩
    have : b ≠ b' := fun e => hne (e ▸ hb.symm)
    simp only [Mem.write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne this]

/-- The generated call in a concurrent program. -/
def call (p : Ptr) : MemM Unit := claim p .write *> poke p

/-- The claim without the check (batches 34 and 35 before this file). -/
def bareClaim (p : Ptr) : MemM Unit := fun m =>
  match p.block with
  | none => pure ((), m)
  | some b => match m.blocks[b]? with
    | some blk => (recordAccessIn b blk 0 blk.bytes.size .write).run m
    | none => pure ((), m)

/-- Two threads, neither synchronized with the other: `x` in thread 1, then `y` in thread 2. -/
def par (x y : MemM Unit) : MemM Unit := do
  discard Thread.fork
  discard Thread.fork
  modify ({ · with current := 1 }); x
  modify ({ · with current := 2 }); y

def p : Ptr := ⟨some 0, 0⟩
def mem (K : BlockKind) (live : Bool := true) (n : Nat := 4) : Mem :=
  { blocks := #[⟨Array.replicate n (.int 0), 4, K, live, 4096⟩], os := { errno := #[(1, 0)] } }

def ok (r : Option (Except Error (Unit × Mem))) : Bool := match r with | some (.ok _) => true | _ => false
def illegal (r : Option (Except Error (Unit × Mem))) : Bool :=
  match r with | some (.error .illegal) => true | _ => false

/-- Thread 1 stores to its own `errno`. -/
def own : MemM Unit := storeBytes p 1 #[.int 9]
/-- A libc call of thread 1 changes its `errno`. -/
def libc : MemM Unit := modify Mem.changeErrno

/-! ## The gap: races and uses after a free that the unchecked claim lets pass -/

theorem errno_store_race : ok (par own (bareClaim p *> poke p) (mem (.errno 1))) = true := by decide +kernel
theorem errno_libc_race : ok (par libc (bareClaim p *> poke p) (mem (.errno 1))) = true := by decide +kernel
theorem free_race : ok (par (free p) (bareClaim p *> poke p) (mem .heap)) = true := by decide +kernel

/-! ## Refused -/

theorem errno_store : illegal (par own (call p) (mem (.errno 1))) = true := by decide +kernel
theorem errno_libc : illegal (par libc (call p) (mem (.errno 1))) = true := by decide +kernel
theorem errno_read : illegal (par libc (claim p .read) (mem (.errno 1))) = true := by decide +kernel
theorem freed : illegal (par (free p) (call p) (mem .heap)) = true := by decide +kernel
theorem dead : illegal (call p (mem .heap false)) = true := by decide +kernel

/-! ## Admitted -/

theorem errno_own : ok (par (call p) (pure ()) (mem (.errno 1))) = true := by decide +kernel
theorem heap : ok (par (pure ()) (call p) (mem .heap)) = true := by decide +kernel
/-- A mapping whose first bytes ended, and a block without bytes. -/
theorem mapped : ok (claim p .write (mem (.mapped 2))) = true := by decide +kernel
theorem empty : ok (claim p .write (mem .heap true 0)) = true := by decide +kernel

end ClaimTest
