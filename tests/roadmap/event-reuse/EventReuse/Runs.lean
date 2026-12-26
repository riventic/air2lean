import EventReuse.TimedClient
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Sep.Sync.IoFutexTimed
import ZigLean.Conc.RunResult

/-!
# Runs of the program that uses one `Io.Event` twice

The program runs over `io`, whose vtable is global 0. Its futex wait without a timeout and its wake
are the hand model's; with a timeout the wait is the OS model's timed futex wait (`Os.futexWait`),
whose expiry returns normally, as the slot's type `Cancelable!void` says (`handExt`).

* `hand_env`, `timed_env`: the start memory has the environment that the clients' results ask for, so
  their premise is satisfiable; `hand_safe` is the result of `twice` for this memory.
* `overlap_run`, `early_run`: two schedules in which the program ends with 36. In the first one the
  first task is still inside `set` when `main` resets the event. `mutations.py` changes one step of
  the program or of std's `reset`, and one of these runs then ends in another result.
* `mainWait`: one round with a wait with a timeout, whose runs differ between the versions
  (`TimedRuns.lean`, `TimedRuns016.lean`).
-/

namespace EventReuse.Runs

open Zig Zig.Conc EventReuse EventReuse.Spec EventReuse.Client

/-- The vtable's functions: `futexWait`, `futexWaitUncancelable`, `futexWake`, `now`. -/
def fc : Ptr := ⟨some 1000, 0⟩
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩
def fn : Ptr := ⟨some 1003, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

/-- `futexWait`: with a timeout the OS model's timed wait, whose every return is normal. -/
def waitCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) (t : Io_Timeout) :
    ConcM Tgt (Except ErrName Unit) :=
  if f == fc then
    match t with
    | .none => IoFutexImpl.hand.waitCancelable ⟨⟩ p x
    | _ => IoFutexImpl.osWaitTimed ⟨⟩ p x
  else throw .illegal

@[reducible] def handExt : Ext := { Ext.closed with call0 := waitCall, call1 := handCall }

/-- The `Io` whose vtable is global 0. -/
def io : EventReuse.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes from its start to its slot `now`, the last one that the programs read. -/
def vtBytes : Array Byte :=
  ⟨List.replicate 96 .undef ++ ((Enc.encode fc).toList ++ ((Enc.encode fw).toList ++
    ((Enc.encode fk).toList ++ (List.replicate 584 .undef ++ (Enc.encode fn).toList))))⟩

def gs : List (Array Byte × Nat × BlockKind) := [(vtBytes, 8, .constGlobal)]

/-! ## The environment -/

variable (σ : Placement) (e : List (Array Byte × Nat × BlockKind))

/-- A slot's function in `io`'s vtable. The program may have the globals `e` after it, also below. -/
theorem slot (S : IoVtable) (hS : S.vt = ⟨some 0, 0⟩) (o : Nat) (f : Ptr)
    (ho : o % 8 = 0) (hs : o + 8 ≤ vtBytes.size)
    (hf : vtBytes.extract o (o + 8) = Enc.encode f) : (Mem.ofGlobals σ (gs ++ e)).Knows (S.Slot o f) :=
  IoVtable.slot_of_global (j := 0) (v := 0) rfl (by decide) (by decide) hS (by simpa using ho)
    (by simpa using hs)
    (by simpa using (congrArg Enc.decode hf).trans (LawfulEnc.decode_encode _))

section

variable [Ext] (h₁ : Ext.call1 = handCall)
include h₁

/-- The start memory has the two futex slots of a wait without a timeout. -/
theorem hand_env :
    (Mem.ofGlobals σ (gs ++ e)).Knows ((IoFutexImpl.hand : IoFutexImpl Tgt).Env slots io) := by
  have hF : IoFutexImpl.hand.Slots (slots io) fw fk :=
    { wait := fun _ _ _ _ _ => by simp only [slots, h₁]; rfl
      wake := fun _ _ _ _ _ => by simp only [slots, h₁]; rfl }
  exact hF.env .emp (.sep ((slots io).slot_persistent _ _)
    (slot σ e (slots io).toIoVtable rfl 104 fw (by decide) (by decide +kernel) (by decide +kernel))
    (slot σ e (slots io).toIoVtable rfl 112 fk (by decide) (by decide +kernel) (by decide +kernel)))

/-- The waits of `waitCall` are waits with every timeout next to a lock, for the hand model's words. -/
def handTimed : (IoFutexImpl.hand : IoFutexImpl Tgt).TimedWord Io_Timeout TEnds where
  wait
    | .none => IoFutexImpl.hand.waitCancelable
    | _ => IoFutexImpl.osWaitTimed
  wait_wp to := by
    cases to
    · simpa [TEnds] using IoFutexImpl.hand_cancelWord
    all_goals simpa [TEnds] using IoFutexImpl.osWaitTimed_waitAt IoFutexImpl.hand

/-- `handTimed` at the timeouts and the clock of `T`, which it does not use. -/
def handFor (T : Timing) (v : EventReuse.Io) :
    (IoFutexImpl.hand : IoFutexImpl Tgt).TimedWord Io_Timeout TEnds T.Ok (T.clock v) :=
  (handTimed.imp fun _ _ => trivial).frame (T.clock v)

omit h₁ in
/-- The futex slots are those of the wait with a timeout, at every `T`. -/
theorem timed_of (T : Timing) (h₀ : Ext.call0 = waitCall) (r : Res)
    (h : (IoFutexImpl.hand.Env slots io ⋆ FAssn.emp ⋆ (tslot io).Slot 96 fc) r) :
    timedEnv IoFutexImpl.hand (handFor T) io r :=
  have hc : IoFutexImpl.TimedSlot (handFor T io) (tslot io) fc :=
    { wait := fun _ _ to _ _ _ => by simp only [tslot, h₀]; cases to <;> rfl }
  sep_mono_right (fun _ h => ⟨fc, _, hc, h⟩) h

/-- **The start memory has the futex slots** of a wait with a timeout. -/
theorem slots_env : (Mem.ofGlobals σ (gs ++ e)).Knows
    (IoFutexImpl.hand.Env slots io ⋆ FAssn.emp ⋆ (tslot io).Slot 96 fc) :=
  .sep (IoFutexImpl.env_persistent _ slots io) (hand_env σ e h₁) (.sep .emp .emp
    (slot σ e (tslot io).toIoVtable rfl 96 fc (by decide) (by decide +kernel) (by decide +kernel)))

/-- **The start memory has what the timed client's results ask for**. -/
theorem timed_env (T : Timing) (h₀ : Ext.call0 = waitCall) :
    (Mem.ofGlobals σ (gs ++ e)).Knows (timedEnv IoFutexImpl.hand (handFor T) io) :=
  (slots_env σ e h₁).mono (timed_of T h₀)

end

/-- **No run of `twice` over the hand model gives an error.** -/
theorem hand_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) : letI := handExt
    (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI := handExt
  twice_safe env henv (by decide +kernel) (hand_env σ [] rfl) he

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

/-! ## One round with a timeout -/

/-- The `Box`, global 1, at its start values. Its event is at 4. -/
def box (off : Int := 0) : Ptr := ⟨some 1, off⟩

def gsB : List (Array Byte × Nat × BlockKind) := gs ++ [(Array.replicate 12 (.int 0), 4, .global)]

/-- The deadline `d` of the clock `awake`. -/
def at_ (d : BitVec 96) : Io_Timeout := .deadline ⟨⟨d⟩, .awake⟩

/-- What `x` returned, next to a task that sets the event, and whether the event is set right after it. -/
def beside [Ext] {α : Type} (x : ConcM Tgt (Except ErrName α)) : ConcM Tgt (Except ErrName α × Bool) := do
  match ← ConcM.sync (.spawn (Tgt.add (box, io))) with
  | .error e => pure (.error e, false)
  | .ok a =>
    let r ← x
    let s ← Io_Event_isSet (box 4)
    ConcM.join a
    pure (r, s)

/-- The wait with the timeout `t`, `beside` the task. -/
def mainWait [Ext] (t : Io_Timeout) : ConcM Tgt (Except ErrName Unit × Bool) :=
  beside (Io_Event_waitTimeout (box 4) io t)

/-- A run from the globals `gs` whose schedule's first choices are `l` (then option 0). The threads
`woken` have a wake left over from an earlier futex wait. -/
def run [Ext] {α : Type} (main : ConcM Tgt α) (l : List Nat) (gs := gsB)
    (woken : Array ThreadId := #[]) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main
    { Mem.ofGlobals .fresh gs with woken := woken }

/-- The little-endian value of a word's bytes. -/
def value (bs : Array Byte) : Nat :=
  bs.foldr (fun b a => a * 256 + match b with | .int v => v.toNat | _ => 0) 0

/-- The value of a run, and the writes of the `Box`'s event: 0 `unset`, 1 `waiting`, 2 `is_set`. -/
def outcome {α : Type} (r : Result (α × Mem)) : Option (α × List Nat) :=
  match r.run with
  | some (.ok (v, m)) => some (v,
      match m.atomics.find? fun l => l.block == 1 && l.off == 4 with
      | some l => l.msgs.toList.map fun x => value x.bytes
      | none => [])
  | _ => none

end EventReuse.Runs
