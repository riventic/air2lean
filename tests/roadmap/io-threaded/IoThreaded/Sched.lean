import IoThreaded.Slots
import ZigLean.Conc.RunResult
import ZigLean.Sep.Sync.IoFutex

/-!
# Why the contract asks for the kernel's compare, and for `userdata` in each memory

std's `Io.Threaded` waits in the kernel, whose compare is an atomic load (`Os.futexWord`). In a
memory with a larger atomic location over the word that another thread accessed concurrently, that
load is a racing mixed-size access: `.unspecified`, which no judgment allows. The protocol `wordP`
asks only for the word's bytes, so it admits such a memory (`mixed`). It keeps the scheduler's steps
and the recorded read of the word (`wordP_keeps`), which is all that `IoFutexImpl.waitSched_wp`
asks of the word without `FutexCompare`, and the translated wait is not safe for it
(`wait_not_safe`). `FutexCompare` is what it lacks (`no_compare`).

`slot_ne` is why `IoFutexImpl.Slots` compares the functions in each memory that knows what they need:
a slot function of `Io.Threaded` first checks its `userdata`, so it equals the wait only where that
pointer is valid, not in all memories (`Client.slot_meets` is the equality where it is).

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

/-- **The translated wait is not safe for `wordP`**, whatever it is asked to end in. -/
theorem wait_not_safe (Q : Unit → (ThreadId → Unit) → Mem → Nat → Prop) :
    ¬ wordP.WP 0 (Io_Threaded_Thread_futexWaitUncancelable word 0 none) Q (fun _ => ()) mixed 1 := by
  unfold Proto.WP
  exact not_safe _ wait_unspecified

/-- `wordP` keeps the scheduler's steps and the recorded read of the word. -/
theorem wordP_keeps : (∀ G (m₁ m₂ : Mem), wordP.inv G m₁ → m₁.SchedOnly m₂ → wordP.inv G m₂) ∧
    ∀ G m₁ m₂ bid o, wordP.inv G m₁ →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → wordP.inv G m₂ :=
  ⟨fun _ m₁ m₂ hi hs => by
      show curBytes m₂ 0 0 4 = _
      unfold curBytes; rw [hs.1]; exact hi,
    fun _ m₁ m₂ _ _ hi hr => by
      show curBytes m₂ 0 0 4 = _
      unfold curBytes; rw [External.recordAccess_blocks hr]; exact hi⟩

/-- **`wordP` does not know the kernel's compare**: at `mixed` it is unspecified. -/
theorem no_compare : ¬ FutexCompare wordP 0 () word := fun h => by
  have hu : ((Os.futexWord word).run mixed).run = some (.error .unspecified) :=
    Witness.errOf_eq_some.mp (by decide +kernel)
  exact absurd (h.err (fun _ => ()) mixed .unspecified rfl mixed_word (by decide +kernel) hu)
    (by simp [Error.nativeStops])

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
