import ZigLean.Sep.Full.AutoAll

/-!
# Stack room in both stack modes (`docs/sep-full-state.md` §Stack room)

`fsym` walks the stack blocks and frames of a program from `room κ k` by the rules of `Full/Room`:
at a variable position `κ` (no budget, or a thread's budget at some depth) and in every logic `L`
that pushes there (`L.Pushes κ`: partial, or total under a budget). A call takes the room that is
left, at the position of the call. Rejected (mutations): room below the charge, a callee's need
above the room left, a total push at a position that may have no budget, a free that is not of the
top block, a frame left open.
-/

namespace SepAuto.Room

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- A local whose address escapes: written, read back, freed. Its need is `8 + 8`. -/
def local8 (v : BitVec 64) : MemM (BitVec 64) := do
  let p ← Zig.allocStack 8 8
  Zig.store 8 p v
  let x ← Zig.load (BitVec 64) 8 p
  Zig.free p
  pure x

/-- **One statement for both modes and both logics.** -/
theorem local8_room (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (hk : 16 ≤ k)
    (v : BitVec 64) :
    L.T (room κ k) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ k) := by
  unfold local8
  fsym

/-- The walks of the two logics by themselves. -/
theorem local8_partial (κ : StackPos) (v : BitVec 64) :
    FTriple (room κ 16) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ 16) := by
  unfold local8
  fsym

theorem local8_total (κ : StackPos) [κ.Budgeted] (k : Nat) (hk : 16 ≤ k) (v : BitVec 64) :
    FTotalTriple (room κ k) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ k) := by
  unfold local8
  fsym

/-- **In a thread**: the same walk as a thread step. -/
theorem local8_thread (κ : StackPos) (k : Nat) (hk : 16 ≤ k) (v : BitVec 64) :
    FTTriple (room κ k) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ k) := by
  unfold local8
  fsym

/-- **As a step on a thread's part of a protocol**: the part holds the position without `cur t`,
the form that `WP.liftMem_fownedCurS` takes. -/
theorem local8_part (κ : StackPos) (t : ThreadId) (hκ : κ.On t) (h : κ.Fits 16) (v : BitVec 64) :
    FTTriple ((emp ⋆ κ.part) ⋆ cur t) (local8 v) (fun x => (⟪x = v⟫ ⋆ κ.part) ⋆ cur t) :=
  FTTriple.of_room_part hκ h ((local8_thread κ 16 (Nat.le_refl _) v).conseq
    (fun _ h => by rwa [Full.emp_sep_eq] at h) fun _ _ h => h)

/-- **In the plain mode**, from the one statement. -/
theorem local8_plain (v : BitVec 64) :
    FTriple (emp ⋆ plain) (local8 v) (fun x => ⟪x = v⟫ ⋆ plain) :=
  FTriple.of_room_plain (k := 16) ((local8_room .partial .noBudget 16 (Nat.le_refl _) v).pre
    fun _ h => by rwa [Full.emp_sep_eq] at h)

/-- **Under a budget**, from the one statement. -/
theorem local8_budget (t S D : Nat) (h : D + 16 ≤ S) (v : BitVec 64) :
    FTotalTriple (emp ⋆ (cur t ⋆ sp t S D)) (local8 v)
      (fun x => ⟪x = v⟫ ⋆ (cur t ⋆ sp t S D)) :=
  FLogic.of_room (L := .total) (κ := .budget t S D) h
    ((local8_total (.budget t S D) 16 (Nat.le_refl _) v).pre
      fun _ h => by rwa [Full.emp_sep_eq] at h)

/-- A call inside a frame and next to a live block: the callee takes the room left (`40 - 16 - 8`)
at its own position. -/
def outer (v : BitVec 32) (w : BitVec 64) : MemM (BitVec 64) := do
  Zig.enterFrame
  let p ← Zig.allocStack 4 4
  Zig.store 4 p v
  let x ← local8 w
  Zig.free p
  Zig.leaveFrame
  pure x

attribute [local irreducible] local8

theorem outer_room (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (hk : 40 ≤ k)
    (v : BitVec 32) (w : BitVec 64) :
    L.T (room κ k) (outer v w) (fun x => ⟪x = w⟫ ⋆ room κ k) := by
  unfold outer
  fsym [local8_room]

/-- A callee with a declared need `n`: the caller adds its own block's charge. -/
theorem call_room (L : FLogic) (κ : StackPos) [L.Pushes κ] (n : Nat) (c : MemM Unit)
    (hc : ∀ (L : FLogic) κ [L.Pushes κ] k, n ≤ k → L.T (room κ k) c (fun _ => room κ k)) :
    L.T (room κ (8 + n)) (do let p ← Zig.allocStack 4 4; c; Zig.free p)
      (fun _ => room κ (8 + n)) := by
  fsym [hc]

/-- Two callees one after the other: the needs do not add up. -/
theorem two_room (L : FLogic) (κ : StackPos) [L.Pushes κ] (k n : Nat) (hk : Max.max n 16 ≤ k)
    (c : MemM Unit)
    (hc : ∀ (L : FLogic) κ [L.Pushes κ] k, n ≤ k → L.T (room κ k) c (fun _ => room κ k))
    (w : BitVec 64) :
    L.T (room κ k) (do c; local8 w) (fun x => ⟪x = w⟫ ⋆ room κ k) := by
  fsym [local8_room, hc]

/-! ## Mutations: rejected -/

unseal local8

set_option linter.unusedVariables false in
/-- The charge `8 + 8` does not fit in 15 bytes. -/
example (L : FLogic) (κ : StackPos) [L.Pushes κ] (v : BitVec 64) : True := by
  fail_if_success
    have : L.T (room κ 15) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ 15) := by unfold local8; fsym
  trivial

set_option linter.unusedVariables false in
/-- A position that may have no budget: no total push. -/
example (κ : StackPos) (v : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple (room κ 16) (local8 v) (fun x => ⟪x = v⟫ ⋆ room κ 16) := by
      unfold local8; fsym
  trivial

set_option linter.unusedVariables false in
/-- The room left at the call (`39 - 16 - 8`) is below the callee's need. -/
example (L : FLogic) (κ : StackPos) [L.Pushes κ] (v : BitVec 32) (w : BitVec 64) : True := by
  fail_if_success
    have : L.T (room κ 39) (outer v w) (fun x => ⟪x = w⟫ ⋆ room κ 39) := by
      unfold outer; fsym [local8_room]
  trivial

/-- The first local freed first: not the top of the stack. -/
def wrongOrder : MemM Unit := do
  let p ← Zig.allocStack 4 4
  let q ← Zig.allocStack 4 4
  Zig.free p
  Zig.free q

set_option linter.unusedVariables false in
/-- Freeing below the top does not give the room back. -/
example (L : FLogic) (κ : StackPos) [L.Pushes κ] : True := by
  fail_if_success
    have : L.T (room κ 16) wrongOrder (fun _ => room κ 16) := by unfold wrongOrder; fsym
  trivial

/-- A frame entered and not left. -/
def openFrame : MemM Unit := Zig.enterFrame

set_option linter.unusedVariables false in
/-- A frame left open keeps its charge. -/
example (L : FLogic) (κ : StackPos) [L.Pushes κ] : True := by
  fail_if_success
    have : L.T (room κ frameBase) openFrame (fun _ => room κ frameBase) := by
      unfold openFrame; fsym
  trivial

end SepAuto.Room
