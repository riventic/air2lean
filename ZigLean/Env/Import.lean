import ZigLean.Env.Bytes
import ZigLean.External.Width

/-!
# Host imports: functions that the host of a wasm module supplies (E03)

A wasm module calls functions that its host binds when it instantiates the module. `importCall`
models the family of imports that take scalars and one byte range and return nothing: the call
reads the bytes through the checked memory model, records one `Event.called` and asks the installed
host (`Ops.call`) whether it returns. If it does not, the host has ended the activation: the run
stops with `Error.trap`, and nothing is said about the memory after it.

The model writes no program memory and does not call back into the program. Whether a given import
behaves so is a premise of its own, per import (`ZigLean/Env/Boxhub.lean`, ENV-04).
-/
namespace Zig.Env

/-- The host's answer to the call `c` (does it return?), and the host after it. -/
def Host.afterCall (host : Host) (c : ImportCall) : Bool × Host :=
  ((host.ops.call host.env c).1,
    { host with env := (host.ops.call host.env c).2, log := host.log ++ [.called c] })

@[simp] theorem Host.afterCall_ops (H : Host) (c : ImportCall) : (H.afterCall c).2.ops = H.ops := rfl

theorem Host.afterCall_log (H : Host) (c : ImportCall) :
    (H.afterCall c).2.log = H.log ++ [.called c] := rfl

namespace Import
open Zig Linux

/-- Every byte has a value. -/
def Defined (bs : Array Byte) : Prop := (byteValues? bs.toList).isSome = true

/-- The values of defined bytes. -/
def values (bs : Array Byte) : List UInt8 := (byteValues? bs.toList).getD []

/-- The host after a call of the import `name` that read `bytes`. -/
def after (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) : Host :=
  (H.afterCall ⟨name, args, values bytes⟩).2

/-- Does the host return from that call? -/
def returns (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) : Bool :=
  (H.ops.call H.env ⟨name, args, values bytes⟩).1

/-- The host's part of a call whose bytes are read: an undefined byte is `.unspecified`, and a host
that does not return ends the run (`.trap`). -/
def answer (name : String) (args : List Nat) (bytes : Array Byte) : MemM Unit := fun m =>
  match byteValues? bytes.toList with
  | none => throw .unspecified
  | some buf =>
    if (m.host.afterCall ⟨name, args, buf⟩).1 then
      pure ((), m.hostStep (m.host.afterCall ⟨name, args, buf⟩).2)
    else throw .trap

/-- The bytes that a call reads; none, and no access, for an empty range. -/
def readBytes (p : Ptr) (n : Nat) : MemM (Array Byte) :=
  if n = 0 then pure #[] else loadBytes p n 1

/-- A call of the import `name` with the scalars `args` and the `n` bytes at `p`. -/
def importCall (name : String) (args : List Nat) (p : Ptr) (n : Nat) : MemM Unit := do
  let bytes ← readBytes p n
  answer name args bytes

/-! ## Contract -/

/-- The host resumes the program after the call that `importCall` makes. -/
def Resumes (name : String) (args : List Nat) (p : Ptr) (n : Nat) (m : Mem) : Prop :=
  ∀ bytes m1 buf, ((readBytes p n).run m).run = some (.ok (bytes, m1)) →
    byteValues? bytes.toList = some buf →
    (m1.host.ops.call m1.host.env ⟨name, args, buf⟩).1 = true

/-- What a call of the import does, for arguments of any type `α`. -/
def contract {α : Type} (name : String) (args : α → List Nat) (p : α → Ptr) (n : α → Nat)
    (pre : Mem → Prop) : External.Contract α Unit where
  pre := fun _ m => pre m
  post := fun a before _ after => after.blocks = before.blocks ∧ ∃ bytes m1 buf,
    ((readBytes (p a) (n a)).run before).run = some (.ok (bytes, m1)) ∧
      byteValues? bytes.toList = some buf ∧
      after = m1.hostStep (m1.host.afterCall ⟨name, args a, buf⟩).2
  frame := fun _ before after => after.blocks = before.blocks
  access := fun a _ entry => some entry.block = (p a).block ∧ entry.kind = .read
  failure := fun a before error =>
    (error = .illegal ∧ ((readBytes (p a) (n a)).run before).run = some (.error .illegal)) ∨
    (error = .unspecified ∧ ∃ bytes m1, ((readBytes (p a) (n a)).run before).run =
      some (.ok (bytes, m1)) ∧ byteValues? bytes.toList = none) ∨
    (error = .trap ∧ ¬Resumes name (args a) (p a) (n a) before)
  divergence := fun _ _ => False

theorem readBytes_cases (p : Ptr) (n : Nat) (m : Mem) :
    ((readBytes p n).run m).run = some (.error .illegal) ∨
    ∃ bytes m1, ((readBytes p n).run m).run = some (.ok (bytes, m1)) ∧ m1.blocks = m.blocks ∧
      m1.host = m.host ∧ ∃ delta : Array FootprintEntry, m1.footprint = m.footprint ++ delta ∧
        ∀ e ∈ delta.toList, some e.block = p.block ∧ e.kind = .read := by
  unfold readBytes
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    exact .inr ⟨#[], m, rfl, rfl, rfl, #[], by simp, by simp⟩
  · rw [ite_eq_right hn]
    rcases loadBytes_cases p n 1 m with h | ⟨b, blk, o, hacc, h⟩
    · exact .inl h
    · obtain ⟨hb, -⟩ := access_eq hacc
      refine .inr ⟨_, _, h, ?_, Mem.readAt_host, ?_⟩
      all_goals by_cases hK : blk.kind = .constGlobal
      · rw [Mem.readAt_const hK]
      · rw [Mem.readAt_of_ne hK]; rfl
      · rw [Mem.readAt_const hK]; exact ⟨#[], by simp, by simp⟩
      · rw [Mem.readAt_of_ne hK]
        refine ⟨#[_], rfl, fun e he => ?_⟩
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hb.symm, rfl⟩

/-- **Evidence of every import of the family**, for every host: the call reads the bytes of its range,
changes only the host, and stops with one of three errors: `.illegal` (the range is no readable
memory), `.unspecified` (an undefined byte) or `.trap` (the host ended the activation). -/
theorem evidence {α : Type} (name : String) (args : α → List Nat)
    (p : α → Ptr) (n : α → Nat) :
    (contract name args p n fun _ => True).Holds .total [.illegal, .unspecified, .trap] .tracked
      (fun a => importCall name (args a) (p a) (n a)) := by
  intro a before _
  dsimp only [importCall]
  rw [External.memM_bind_apply]
  rcases readBytes_cases (p a) (n a) before with h | ⟨bytes, m1, h, hbl, hh, delta, hd, he⟩
  · have h' : readBytes (p a) (n a) before = some (.error .illegal) := h
    rw [h']; exact ⟨by simp, .inl ⟨rfl, h⟩⟩
  have h' : readBytes (p a) (n a) before = some (.ok (bytes, m1)) := h
  rw [h']
  dsimp only [answer]
  cases hv : byteValues? bytes.toList with
  | none => exact ⟨by simp, .inr (.inl ⟨rfl, bytes, m1, h, hv⟩)⟩
  | some buf =>
    dsimp only
    by_cases hr : (m1.host.afterCall ⟨name, args a, buf⟩).1 = true
    · rw [ite_eq_left hr]
      exact ⟨⟨hbl, bytes, m1, buf, h, hv, rfl⟩, hbl, ⟨delta, hd, he⟩, fun h => nomatch h⟩
    · rw [ite_eq_right hr]
      exact ⟨by simp, .inr (.inr ⟨rfl, fun hret => hr (hret bytes m1 buf h hv)⟩)⟩

/-- **Evidence for a host that returns** (`hret`, from the precondition): the call ends no activation. -/
theorem evidence_returns {α : Type} (name : String) (args : α → List Nat) (p : α → Ptr)
    (n : α → Nat) {pre : Mem → Prop}
    (hret : ∀ m, pre m → ∀ a buf, (m.host.ops.call m.host.env ⟨name, args a, buf⟩).1 = true) :
    (contract name args p n pre).Holds .total [.illegal, .unspecified] .tracked
      (fun a => importCall name (args a) (p a) (n a)) := by
  intro a before hp
  have h := evidence name args p n a before trivial
  dsimp only at h ⊢
  revert h
  rcases importCall name (args a) (p a) (n a) before with _ | e | ⟨r, after⟩
  · exact fun h => h
  · rintro ⟨-, hf | hf | ⟨-, hf⟩⟩
    · exact ⟨by simp [hf.1], .inl hf⟩
    · exact ⟨by simp [hf.1], .inr (.inl hf)⟩
    · refine absurd (fun bytes m1 buf hr _ => ?_) hf
      rcases readBytes_cases (p a) (n a) before with h | ⟨_, _, h, -, hh, -⟩
      · rw [h] at hr; cases hr
      · rw [h] at hr; cases hr
        rw [hh]; exact hret before hp a buf
  · exact fun h => h

/-- The declared footprint of the family: the block of the range, read. -/
theorem respects {α : Type} (name : String) (args : α → List Nat) (p : α → Ptr) (n : α → Nat)
    (pre : Mem → Prop) :
    (contract name args p n pre).Respects ⟨fun a => [(p a).block], fun _ => []⟩ :=
  ⟨fun _ _ _ ⟨hb, hk⟩ => .inr ⟨by simp [hb], by simp [hk, AccessKind.isWrite]⟩,
    fun _ _ _ _ hf _ _ => by rw [hf]⟩

end Import
end Zig.Env
