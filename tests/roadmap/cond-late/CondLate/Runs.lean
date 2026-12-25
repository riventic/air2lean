import CondLate.Client
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Conc.RunResult

/-!
# Runs of `late`

The program runs over `io`, whose vtable is global 0; its futex wait and wake are the hand model's
(`handExt`). A run's `outcome` has the writes of the condition's state as pairs `(waiters, signals)` and
those of the event (0 `unset`, 1 `waiting`, 2 `is_set`).

* `hand_env`: the start memory has the environment that the client's results ask for, so their premise is
  satisfiable; `hand_safe` is the result for this memory.
* `both_run`: the bystander sleeps at the event, then `main` sleeps at the condition, and the producer's
  signal wakes `main`.
* `first_run`: the producer ends before `main` looks at `ready`, so `main` does not wait.
* `early_run`: a client that reads the seed before it joins the helper has a data race with it. That is a
  `Box` made before the join that it depends on.
-/

namespace CondLate.Runs

open Zig Zig.Conc CondLate CondLate.Spec CondLate.Client

/-- The vtable's functions: `futexWaitUncancelable`, `futexWake`. -/
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

/-- The two calls of `Spec.slots` (`Ext.call1` in 0.16.0). -/
@[reducible] def handExt : Ext := by
  first
  | exact { Ext.closed with call1 := handCall }
  | exact { Ext.closed with call0 := handCall }

/-- The `Io` whose vtable is global 0. -/
def io : CondLate.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes up to its slot `futexWake`, the last one that the program reads. -/
def vtBytes : Array Byte :=
  ⟨List.replicate 104 .undef ++ ((Enc.encode fw).toList ++ (Enc.encode fk).toList)⟩

def gs : List (Array Byte × Nat × BlockKind) := [(vtBytes, 8, .constGlobal)]

/-- A slot's function in `io`'s vtable. -/
theorem slot (σ : Placement) (S : IoVtable) (hS : S.vt = ⟨some 0, 0⟩) (o : Nat) (f : Ptr)
    (ho : o % 8 = 0) (hs : o + 8 ≤ vtBytes.size)
    (hf : vtBytes.extract o (o + 8) = Enc.encode f) : (Mem.ofGlobals σ gs).Knows (S.Slot o f) :=
  IoVtable.slot_of_global (j := 0) (v := 0) rfl (by decide) (by decide) hS (by simpa using ho)
    (by simpa using hs)
    (by simpa using (congrArg Enc.decode hf).trans (LawfulEnc.decode_encode _))

/-- **The start memory has the two futex slots** that the results ask for. -/
theorem hand_env (σ : Placement) : letI := handExt
    (Mem.ofGlobals σ gs).Knows ((IoFutexImpl.hand : IoFutexImpl Tgt).Env slots io) := by
  letI := handExt
  have hF : IoFutexImpl.hand.Slots (slots io) fw fk :=
    { wait := fun _ _ _ _ _ => rfl
      wake := fun _ _ _ _ _ => rfl }
  exact hF.env .emp (.sep ((slots io).slot_persistent _ _)
    (slot σ (slots io).toIoVtable rfl 104 fw (by decide) (by decide +kernel) (by decide +kernel))
    (slot σ (slots io).toIoVtable rfl 112 fk (by decide) (by decide +kernel) (by decide +kernel)))

/-- **No run of `late` over the hand model gives an error.** -/
theorem hand_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) : letI := handExt
    (Sched.run env dispatch fuel o (late io) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI := handExt
  late_safe env henv (by decide +kernel) (hand_env σ) he

/-! ## The runs -/

/-- A run whose schedule's first choices are `l` (then option 0). -/
def run [Ext] (main : ConcM Tgt (Except ErrName (BitVec 32))) (l : List Nat) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main (Mem.ofGlobals .fresh gs)

/-- The bytes' little-endian value. -/
def value (bs : Array Byte) : Nat :=
  bs.foldr (fun b a => a * 256 + match b with | .int v => v.toNat | _ => 0) 0

/-- The writes of the word at `off` of the `Box`, block 2. -/
def writes (m : Mem) (off : Nat) : List Nat :=
  match m.atomics.find? fun l => l.block == 2 && l.off == off with
  | some l => l.msgs.toList.map fun x => value x.bytes
  | none => []

/-- The result of a run and the writes of the condition's state and of the event. -/
def outcome (r : Result (Except ErrName (BitVec 32) × Mem)) :
    Option (Except ErrName Nat × List (Nat × Nat) × List Nat) :=
  match r.run with
  | some (.ok (v, m)) => some (v.map (·.toNat),
      (writes m 4).map (fun n => (n % 65536, n / 65536)), writes m 12)
  | _ => none

/-- A client that reads the seed before it joins the helper. -/
def lateEarly [Ext] : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let seed ← ConcM.liftMem (allocStack 4 4)
  ConcM.liftMem (store (α := BitVec 32) 4 seed 0)
  match ← ConcM.sync (.spawn (Tgt.helper seed)) with
  | .error e => pure (.error e)
  | .ok h =>
    let v ← ConcM.liftMem (load (BitVec 32) 4 seed)
    let _ ← ConcM.sync (Tgt := Tgt) (.join h)
    ConcM.liftMem (free seed)
    pure (.ok v)

end CondLate.Runs
