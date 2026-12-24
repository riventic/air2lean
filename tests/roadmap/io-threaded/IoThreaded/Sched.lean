import IoThreaded.Slots
import ZigLean.Sep.Sync.IoFutex

/-!
# What `IoFutexImpl` does not say about the kernel's compare and about `userdata`

`IoFutexImpl.waitSched_wp` tells the implementation that the word's four bytes hold a `u32`, and
that the client's invariant survives the kernel's recorded read of them. std's `Io.Threaded` waits
in the kernel, whose compare is an atomic load (`Os.futexWord`). In a memory with a larger atomic
location over the word that another thread accessed concurrently, that load is a racing mixed-size
access: `.unspecified`, which no judgment allows. The protocol `wordP` asks only for the word's
bytes, so it admits such a memory (`mixed`), and `no_impl` refutes the rule for every instance
with the translated wait. The contract needs the client's word for the compare itself.

`slot_ne` is the gap of `IoFutexImpl.Slots`: a slot function of `Io.Threaded` first checks its
`userdata`, so it equals the wait only in a memory where that pointer is valid, not in all.

The file holds over all four translations (0.16.0 and 0.17.1, Linux and macOS).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Sched

open IoThreaded.Slots

/-- The word: the first four bytes of block `0`. -/
def word : Ptr := ⟨some 0, 0⟩

/-- The protocol that asks only for a word that holds `0`. -/
def wordP : Proto Tgt Unit where
  inv _ m := curBytes m 0 0 4 = Enc.encode (0 : BitVec 32)
  init _ _ := True
  fin _ := True

/-- Eight live zero bytes, over which thread `1` made an atomic access of eight bytes that did not
happen before anything of thread `0`. -/
def mixed : Mem :=
  let m := ((do let b ← Zig.alloc .global 8 8
                store (α := BitVec 64) 8 b 0) : MemM Unit).run {}
    |>.run.elim {} fun r => r.toOption.elim {} (·.2)
  { m with
    clocks := #[#[1, 0], #[0, 1]]
    threads := m.threads.push { spawner := 0, joined := false }
    footprint := #[{ tid := 1, clock := #[0, 1], block := 0, off := 0, len := 8, kind := .atomicRead }]
    atomics := #[{ block := 0, off := 0, len := 8, msgs := #[] }] }

/-- The run is at its first stop, an oracle's pick, and stops with `.unspecified` when it goes on
with the first option in `m`. -/
def pickUnspecified {α : Type} (m : Mem) : {n : Nat} → CoN Tgt α n → Bool
  | _, .sync (.pick _) _ k =>
    match k (0 : Nat) { m with current := 0 } with
    | .leaf (some (.error .unspecified)) => true
    | _ => false
  | _, _ => false

/-- The translated wait's compare is a racing mixed-size access in `mixed`. -/
theorem wait_unspecified :
    pickUnspecified mixed
      (Io_Threaded_Thread_futexWaitUncancelable word 0 none 1 mixed) = true := by
  decide +kernel

theorem mixed_word : curBytes mixed 0 0 4 = Enc.encode (0 : BitVec 32) := by decide +kernel

/-- `wordP` admits `mixed` at the stop, so no judgment holds of such a run. -/
theorem not_safe {α : Type} {Q : α → (ThreadId → Unit) → Mem → Nat → Prop} {N : Nat}
    {G : ThreadId → Unit} {n : Nat} (x : CoN Tgt (α × Mem) n)
    (hu : pickUnspecified mixed x = true) : ¬ wordP.Safe 0 Q N G x := by
  intro h
  cases x with
  | leaf => cases hu
  | sync op m k =>
    cases op with
    | pick count =>
      obtain ⟨-, g, -, -, hs⟩ := h
      have hs := hs (fun _ => ()) mixed rfl mixed_word (by decide +kernel) 0 (by omega)
      unfold pickUnspecified at hu
      dsimp only at hu hs
      split at hu
      · rename_i hk
        rw [hk] at hs
        simp [Proto.Safe, Error.nativeStops] at hs
      · cases hu
    | _ => cases hu

/-- **No instance of `IoFutexImpl` has the translated `futexWaitUncancelable` as its wait**, for
any `waitPre` and any `Admin` whose steps keep the word's bytes. -/
theorem no_impl (F : IoFutexImpl Tgt)
    (hF : ∀ io p e, F.wait io p e = Io_Threaded_Thread_futexWaitUncancelable p e none)
    (hA : ∀ t m₁ m₂, F.Admin t m₁ m₂ → curBytes m₂ 0 0 4 = curBytes m₁ 0 0 4) : False := by
  have h := F.waitSched_wp (P := wordP) (p := word) (e := 0) (t := 0)
    (G := fun _ => ()) (m := mixed) (n := 1) (g := ()) (Q := fun _ _ _ _ => True) ⟨⟩
    rfl rfl (by decide +kernel) mixed_word
    (fun _ m₁ m₂ _ hi hs => by
      show curBytes m₂ 0 0 4 = _
      unfold curBytes; rw [hs.1]; exact hi)
    (fun _ m₁ m₂ _ hi ha => (hA 0 m₁ m₂ ha).trans hi)
    (fun _ m₁ _ hi => ⟨0, fun b hb => by cases hb; exact hi⟩)
    (fun _ m₁ m₂ bid blk o _ hi _ _ hr => by
      show curBytes m₂ 0 0 4 = _
      unfold curBytes; rw [External.recordAccess_blocks hr]; exact hi)
    (fun _ _ _ _ _ _ => trivial)
  rw [hF] at h
  unfold Proto.WP at h
  exact not_safe _ wait_unspecified h

/-- The run has a first stop. -/
def stops {α : Type} : {n : Nat} → CoN Tgt α n → Bool
  | _, .sync .. => true
  | _, .leaf _ => false

/-- **A slot function of `Io.Threaded` is not its wait in every memory**: with a `userdata` whose
block does not exist the slot ends at its check, and the wait goes to the kernel. -/
theorem slot_ne :
    Io_Threaded_futexWaitUncancelable (some ⟨some 1, 0⟩) word 0 ≠
      Io_Threaded_Thread_futexWaitUncancelable word 0 none := by
  intro h
  have h := congrArg (fun f => stops (f 1 mixed)) h
  revert h
  decide +kernel

end IoThreaded.Sched
