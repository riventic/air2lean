import ZigLean.External.Width
import ZigLean.Sep.Mem.Ops

/-!
# The models of `takencalls.zig`

Each at every pointer width (docs/external-models.md §Pointer width). All but `note` are functions of their
arguments that read and change no memory; `note` stores its second argument through its first. So the result or
the memory depends on every argument, and a certificate notices a changed one.
-/

namespace TakenModel
open Zig Zig.External

/-- A call returns `g` of its arguments and leaves the memory as it is. -/
def pureContract {Args Result : Type} (g : Args → Result) : Contract Args Result where
  pre := fun _ _ => True
  post := fun a before r after => r = g a ∧ after = before
  frame := fun _ before after => after = before
  access := fun _ _ _ => False
  failure := fun _ _ _ => False
  divergence := fun _ _ => False

theorem pureEvidence {Args Result : Type} (g : Args → Result) :
    (pureContract g).Holds .total [] .preserves (fun a => pure (g a)) :=
  fun _ _ _ => ⟨⟨rfl, rfl⟩, rfl, ⟨#[], by simp, by simp⟩, fun _ => rfl⟩

def scaleOf (a : BitVec 32 × Bool) : BitVec 32 := if a.2 then a.1 * 3 else a.1 + 1
def scale (_ : PtrWidth) (a : BitVec 32 × Bool) : MemM (BitVec 32) := pure (scaleOf a)
def scaleContract (_ : PtrWidth) := pureContract scaleOf
theorem scaleEvidence (w : PtrWidth) : (scaleContract w).Holds .total [] .preserves (scale w) := pureEvidence _

def halfOf (x : F64) : F64 := x
def half (_ : PtrWidth) (x : F64) : MemM F64 := pure (halfOf x)
def halfContract (_ : PtrWidth) := pureContract halfOf
theorem halfEvidence (w : PtrWidth) : (halfContract w).Holds .total [] .preserves (half w) := pureEvidence _

def spanOf (w : PtrWidth) (a : Ptr × BitVec w.bits) : BitVec w.bits := if a.1.block.isSome then a.2 + 1 else a.2
def span (w : PtrWidth) (a : Ptr × BitVec w.bits) : MemM (BitVec w.bits) := pure (spanOf w a)
def spanContract (w : PtrWidth) := pureContract (spanOf w)
theorem spanEvidence (w : PtrWidth) : (spanContract w).Holds .total [] .preserves (span w) := pureEvidence _

/-- The delta, sign-extended, is stored to the context. -/
def note (_ : PtrWidth) (a : Ptr × BitVec 16) : MemM Unit := store 4 a.1 (a.2.signExtend 32)

/-- A call that returns has done exactly that store: no other block changes, and its one access is a write to the
context's block. It fails with `.illegal` alone. -/
def noteContract (_ : PtrWidth) : Contract (Ptr × BitVec 16) Unit where
  pre := fun _ _ => True
  post := fun a before _ after => (store 4 a.1 (a.2.signExtend 32)).run before = pure ((), after)
  frame := fun a before after => ∀ b, some b ≠ a.1.block → after.blocks[b]? = before.blocks[b]?
  access := fun a _ e => some e.block = a.1.block ∧ e.kind = .write
  failure := fun _ _ e => e = .illegal
  divergence := fun _ _ => False

/-- A store fails with `.illegal`, or it is the checked write. -/
theorem store_cases (p : Ptr) (v : BitVec 32) (m : Mem) :
    (store 4 p v).run m = throw .illegal ∨ ∃ b blk o, m.access p (Enc.encode v).size 4 = pure (b, blk, o) ∧
      (store 4 p v).run m = pure ((), (m.recordAt b o (Enc.encode v).size .write).write b blk o (Enc.encode v)) := by
  unfold store
  rcases access_cases m p (Enc.encode v).size 4 with h | ⟨b, blk, o, h⟩
  · left; simp [storeBytes, Mem.accessW, h, zig_unfold]
  by_cases hK : blk.kind = .constGlobal
  · left; simp [storeBytes, Mem.accessW, h, hK, zig_unfold]
  cases hr : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o (Enc.encode v).size .write with
  | none => exact .inr ⟨b, blk, o, h, storeBytes_run h hK hr⟩
  | some e =>
    left
    have he : e = .illegal := by
      unfold raceCheck at hr
      split at hr
      · cases hr
      · obtain ⟨entry, _, hentry⟩ := Array.exists_of_findSome?_eq_some hr
        simp only [racePair] at hentry
        split at hentry <;> (try split at hentry) <;> simp_all
    subst he
    simp [storeBytes, recordAccess, Mem.accessW, h, hK, hr, zig_unfold]

theorem noteEvidence (w : PtrWidth) : (noteContract w).Holds .total [.illegal] .tracked (note w) := by
  intro ⟨p, d⟩ m _
  rw [show note w (p, d) m = (store 4 p (d.signExtend 32)).run m from rfl]
  rcases store_cases p (d.signExtend 32) m with h | ⟨b, blk, o, hacc, h⟩
  · rw [h]; exact ⟨by simp, rfl⟩
  rw [h]
  have hb := (access_eq hacc).1
  refine ⟨h, fun c hne => ?_, ⟨#[_], rfl, fun e he => ?_⟩, fun h => nomatch h⟩
  · have : b ≠ c := fun e => hne (e ▸ hb.symm)
    simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne this]
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨hb.symm, rfl⟩

def tickOf (_ : Unit) : BitVec 64 := 41
def tick (_ : PtrWidth) (a : Unit) : MemM (BitVec 64) := pure (tickOf a)
def tickContract (_ : PtrWidth) := pureContract tickOf
theorem tickEvidence (w : PtrWidth) : (tickContract w).Holds .total [] .preserves (tick w) := pureEvidence _

end TakenModel
