import ZigLean.Sep.Std.ThreadCond
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Thread.StackPart
import ZigLean.Sep.Sync.LockRules
import ZigLean.Witness

/-!
# `Thread.Futex.Deadline` with no timeout

`Condition.wait` and `ResetEvent.waitUntilSet` (0.15.2) store a `Deadline` in a 48-byte block on
the waiter's stack. With `timeout = null` the block holds `dl0`: `Deadline.wait` reads `none` and
does one futex wait. `DLb` and `DL` are the facts on the block that a waiter keeps in its own part
(`Proofs/Threadsync/WaitGroup.lean`, `Proofs/Threadsync/Cond.lean`, `Proofs/Threadsync/Event.lean`).

`Deadline` is translated with `std.time.Timer` (its clock reads are `clock_gettime`, OSK-01), so
its definitions take the OS environment (`[Zig.Os.HasEnv]`); every theorem here holds for every
environment. Without a timeout no clock is read. This module names no translation: the facts that
read a translation's `Thread.Futex.Deadline` type and its `init` are in
`Proofs/Threadsync/DeadlineInit.lean` (and the instances' `ThreadFutexCode.dinit_eq`).
-/

open Zig Zig.Conc Zig.Conc.Proto Assn

namespace Threadsync

/-- The deadline with no timeout, as `Deadline.init(null)` returns it: the bytes of
`timeout = null`, and `started` undefined (`ThreadFutexCode.dl0`). -/
abbrev dl0 : Array Byte := Zig.ThreadFutexCode.dl0

/-- The deadline block after the store of `dl0`. -/
def bsD : Array Byte := writeBytes (Array.replicate 48 Byte.undef) 0 dl0

theorem dl0_size : dl0.size = 48 := by decide +kernel

theorem bsD_size : bsD.size = 48 := by
  unfold bsD; rw [writeBytes_size _ _ _ (by rw [dl0_size]; decide)]; simp

def isNone (r : Option (Except Error (Option (BitVec 64)))) : Bool :=
  match r with
  | some (.ok none) => true
  | _ => false

/-- A decode of `none` from its `isNone` check. -/
theorem none_of_isNone {r : Result (Option (BitVec 64))} (h : isNone r.run = true) : r = pure none := by
  revert h
  generalize r = r'
  intro h
  show r'.run = some (.ok none)
  unfold isNone at h
  split at h
  · assumption
  · cases h

theorem dl_none : (Enc.decode (bsD.extract 0 (0 + 16)) : Result (Option (BitVec 64))) = pure none :=
  none_of_isNone (by decide +kernel)

/-- Its read of `timeout` decodes only the bytes of `timeout`, in the bytes of every struct type
`α` (the `Thread.Futex.Deadline` of each translation; `Bytes α` names `α` only). -/
theorem dinit_timeout {α : Type} :
    (Bytes.get (Option (BitVec 64)) (α := α) dl0 0 : Result (Option (BitVec 64))) = pure none :=
  none_of_isNone (r := Bytes.get (Option (BitVec 64)) (α := Unit) dl0 0) (by decide +kernel)

/-- A heap of bytes in another block than block 0. -/
theorem hb0_of {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {h : Heap} {b : Nat}
    (hb : bytesAt p A S K bs h) (hpb : p.block = some b) (hb0 : b ≠ 0) : ∀ y, h (0, y) = none :=
  fun y => by
    cases e : h (0, y)
    · rfl
    · exfalso
      have hl : h (0, y) ≠ none := by rw [e]; simp
      obtain ⟨b', hb', -, hown⟩ := hb
      rw [hpb] at hb'; cases hb'
      rw [hown] at hl
      split at hl
      · rename_i hc; exact hb0 hc.1.symm
      · exact absurd rfl hl

/-- A deadline block `p` (part `hD`, bytes `bs`), not block 0. -/
structure DLb (p : Ptr) (bs : Array Byte) (hD : Heap) : Prop where
  off : p.off = 0
  blk : ∃ b, p.block = some b ∧ b ≠ 0
  bytes : ∃ A, A % 8 = 0 ∧ bytesAt p A 48 .stack bs hD

theorem DLb.b0 {p : Ptr} {bs : Array Byte} {hD : Heap} (h : DLb p bs hD) :
    ∀ y, hD (0, y) = none := by
  obtain ⟨b, hpb, hb0⟩ := h.blk
  obtain ⟨A, -, hb⟩ := h.bytes
  exact hb0_of hb hpb hb0

/-- The deadline block with no timeout. -/
abbrev DL (p : Ptr) (hD : Heap) : Prop := DLb p bsD hD

nonvacuity_witness none_of_isNone := ⟨pure none, rfl, trivial⟩

/-! ## The deadline block in a thread's part (full-state)

The waiter's part while it runs `Condition.wait` or `ResetEvent.waitUntilSet`: the deadline
block `q` with bytes `bs`, and its actual residual assertion `P b` (`DPart`), one instance of the
generic stack block of `ZigLean/Sep/Thread/StackPart.lean` (`SPart 48 8`). Its allocation and free
rules are the generic ones (`SPart.alloc`, `SPart.alloc_sp`, …); the store of `dl0` and the read
of `timeout` are the deadline's own. -/

open Zig Zig.FAssn in
/-- The deadline block and its actual block-indexed residual resource: the stack block
`SPart 48 8`, whose rules (`SPart.alloc`, `dstore`, `dload`, `SPart.free`, …) are its
interface. -/
abbrev DPart (P : BlockId → FAssn) (q : Ptr) (bs : Array Byte) : FAssn := SPart 48 8 P q bs

section DPart
open Zig Zig.FAssn

/-- The store of `dl0` (`Deadline.init(null)`) in the deadline block. -/
theorem dstore {P : BlockId → FAssn} {q : Ptr} {bs : Array Byte} (hbs : bs.size = 48) :
    FTTriple (DPart P q bs) (storeBytes q 8 dl0) (fun _ => DPart P q bsD) := by
  have hw : writeBytes bs 0 dl0 = bsD := by
    unfold bsD
    rw [writeBytes_all (by rw [dl0_size, hbs]), writeBytes_all (by rw [dl0_size]; simp)]
  exact (SPart.storeBytes dl0 (by rw [dl0_size]; decide) (by simp [dl0_size, hbs])
    (Nat.dvd_refl 8)).post fun _ _ h => by rwa [hw] at h

/-- The read of `timeout` (`none`) in the deadline block. -/
theorem dload {P : BlockId → FAssn} {q : Ptr} :
    FTTriple (DPart P q bsD) (Zig.load (Option (BitVec 64)) 8 q)
      (fun x => ⟪x = none⟫ ⋆ DPart P q bsD) := by
  intro m r rF hh hp hc ho
  obtain ⟨A, b, hq, h0, hA, hp⟩ := SPart.get hp
  have hl : FTTriple (up (bytesAt q A 48 .stack bsD) ⋆ bext b 48 .stack)
      (Zig.load (Option (BitVec 64)) 8 q)
      (fun x => ⟪x = none⟫ ⋆ (up (bytesAt q A 48 .stack bsD) ⋆ bext b 48 .stack)) := by
    have hs := bsD_size
    fsym [FTotalTriple.loadBlock (T := Option (BitVec 64)) (A := A) (S := 48) (K := .stack)
      (al := 8) hq (by decide) (by rw [bsD_size]; decide) dl_none (by simp [h0, hA])]
  have ht := (hl.frame (R := P b)).post
    (Q' := fun x => ⟪x = none⟫ ⋆ DPart P q bsD) fun _ r h => by
      obtain ⟨h1, h⟩ := sep_lift.mp (sep_assoc h)
      exact sep_lift.mpr ⟨h1, SPart.of hq h0 hA h⟩
  exact ht m r rF hh hp hc ho

/-- The actual deadline-bearing wait family: concrete Plain parts, or an owned stack token
with room for this block (`stackCharge 48 8 = 56`) and the `timespec` block std's translated
`Thread.Futex.wait` pushes inside it on Linux (`LinuxWaitCode`: `stackCharge 16 8 = 24`), and a
real unmetered residual. -/
abbrev deadlinePre : ThreadId → FAssn := stackPre 80

theorem deadlinePre.unmetered {t : ThreadId} {r : Res}
    (h : deadlinePre t r) : 0 < r.gh.ac.frag .unmetered :=
  stackPre.unmetered h

/-- The deadline's bytes and extent add no obligation to the residual's real tick resource. -/
theorem DPart.unmetered {DR : BlockId → FAssn}
    (hu : ∀ b r, DR b r → 0 < r.gh.ac.frag .unmetered)
    {q : Ptr} {bs : Array Byte} {r : Res} (h : DPart DR q bs r) :
    0 < r.gh.ac.frag .unmetered :=
  SPart.unmetered hu h

/-- The deadline's bytes and extent keep a Plain residual Plain: a blocking call while the block
lives (a mutex's `lock`, `MutexImpl.lock_plain_pre`) admits the part. -/
theorem DPart.plain {DR : BlockId → FAssn} (hpl : ∀ b r, DR b r → r.Plain)
    {q : Ptr} {bs : Array Byte} {r : Res} (h : DPart DR q bs r) : r.Plain :=
  SPart.plain hpl h

/-- Select one actual deadline residual for the shared wait proof (`stackPre.elim` for the
deadline block): the part inside the block admits the `timespec` block of the futex wait
(`stackPre 24`). -/
theorem deadlinePre.elim {t : ThreadId} {r₀ : Res}
    (hp : deadlinePre t r₀) :
    ∃ DR : BlockId → FAssn,
      (∀ b r, DR b r → 0 < r.gh.ac.frag .unmetered) ∧
      FTTriple ((· = r₀) ⋆ cur t) (allocStack 48 8)
        (fun q => DPart DR q (Array.replicate 48 .undef) ⋆ cur t) ∧
      (∀ q bs, bs.size = 48 → FTTriple (DPart DR q bs ⋆ cur t)
        (free q) (fun _ => (· = r₀) ⋆ cur t)) ∧
      (∀ q bs r, DPart DR q bs r → stackPre 24 t r) :=
  let ⟨DR, hu, halloc, hfree, hpre, _⟩ :=
    stackPre.elim (n := 48) (a := 8) (by decide) (by decide) (by decide) hp
  ⟨DR, hu, halloc, hfree, hpre⟩

/-- The deadline residual of a Plain caller (`deadlinePre`'s first admission): the caller's own
part, which stays Plain while the block lives, for a wait that blocks again with the block
(`Thread.Condition`'s re-lock). -/
theorem plain_elim {t : ThreadId} {r₀ : Res} (hp : r₀.Plain) :
    ∃ DR : BlockId → FAssn,
      (∀ b r, DR b r → r.Plain) ∧
      FTTriple ((· = r₀) ⋆ cur t) (allocStack 48 8)
        (fun q => DPart DR q (Array.replicate 48 .undef) ⋆ cur t) ∧
      (∀ q bs, bs.size = 48 → FTTriple (DPart DR q bs ⋆ cur t)
        (free q) (fun _ => (· = r₀) ⋆ cur t)) :=
  ⟨fun _ => (· = r₀), fun _ r hr => by subst hr; exact hp,
    (SPart.alloc r₀ hp (by decide) (by decide)).frame,
    fun _ _ hbs => (SPart.free (by decide) hbs).frame⟩

end DPart

end Threadsync
