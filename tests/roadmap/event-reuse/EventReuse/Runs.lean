import EventReuse.Client
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Conc.RunResult

/-!
# Runs of the program that uses one `Io.Event` twice

The program runs over `io`, whose vtable is global 0 and whose two futex functions are the hand
model's (`handExt`).

* `hand_env`: the start memory has the environment that `Client`'s results ask for, so their premise
  is satisfiable; `hand_safe` is the result for this memory.
* `overlap_run`, `early_run`: two schedules in which the program ends with 36. In the first one the
  first task is still inside `set` when `main` resets the event. `mutations.py` changes one step of
  the program or of std's `reset`, and one of these runs then ends in another result.
-/

namespace EventReuse.Runs

open Zig Zig.Conc EventReuse EventReuse.Spec EventReuse.Client

/-- The vtable's functions: `futexWaitUncancelable`, `futexWake`. -/
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

@[reducible] def handExt : Ext where
  call0 := handCall

/-- The `Io` whose vtable is global 0. -/
def io : EventReuse.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes from its start to its futex slots, the only ones that the program reads. -/
def vtBytes : Array Byte := Array.replicate 104 Byte.undef ++ Enc.encode fw ++ Enc.encode fk

def gs : List (Array Byte × Nat × BlockKind) := [(vtBytes, 8, .constGlobal)]

/-! ## The environment -/

theorem hand_env (σ : Placement) : letI := handExt
    (Mem.ofGlobals σ gs).Knows ((IoFutexImpl.hand : IoFutexImpl Tgt).Env slots io) := by
  letI := handExt
  have hF : IoFutexImpl.hand.Slots (slots io) fw fk :=
    { wait := fun _ _ _ _ _ => rfl, wake := fun _ _ _ _ _ => rfl }
  have hw : vtBytes.extract 104 112 = Enc.encode fw := by decide +kernel
  have hk : vtBytes.extract 112 120 = Enc.encode fk := by decide +kernel
  exact hF.env .emp (IoFutexSlots.known_of_global (S := slots io) (j := 0) (v := 0) rfl (by decide)
    (by decide) rfl (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
    (by decide +kernel) (by decide +kernel)
    ((congrArg Enc.decode hw).trans (LawfulEnc.decode_encode _))
    ((congrArg Enc.decode hk).trans (LawfulEnc.decode_encode _)))

/-- **No run of `twice` over the hand model gives an error.** -/
theorem hand_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) : letI := handExt
    (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI := handExt
  twice_safe env henv (by decide +kernel) (hand_env σ) he

/-! ## The runs -/

/-- `twice` by the schedule whose first choices are `l` (then option 0). -/
def runTwice [Ext] (l : List Nat) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) (twice io)
    (Mem.ofGlobals .fresh gs)

attribute [local zig_run] handCall runTwice

/-- The second round starts while the first task is still inside `set`. -/
theorem overlap_run : letI := handExt
    Witness.okVal (runTwice [0, 2, 0, 0, 1, 1, 1, 2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1]) = some 36 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- The second task runs before `main` goes on after the second spawn. -/
theorem early_run : letI := handExt
    Witness.okVal (runTwice [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0,
      1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1]) = some 36 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end EventReuse.Runs
