import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Fsym.AutoWP

/-!
# Loops whose thread is where the value last read says (P09, docs/invariant-synthesis.md)

A code structure (`Reads`) whose programs read the word of a futex event (`ZigLean/Sep/Sync/Event.lean`) until it is set, in
place of a translation. What a read gives says where the waiter is: `Proof.lean` walks `runSpin`, whose loop goes round with
two outcomes of its load, and `runDoze`, whose loop goes round with one and is entered after two outcomes of a
compare-exchange. The other loops are outside the family (`Air2Lean/InvGenFollow.lean`); the record of `Reads/Inv.lean` says
why each one is.
-/

namespace Reads

open Zig Zig.Conc Zig.Conc.Proto

section Forms

variable {Tgt σ E : Type}

/-- A read of the word into the local, until it is `is_set`. -/
def spinOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
  modify (setSt · v)
  if st (← get) != (2 : BitVec 32) then pure rep else pure stop

/-- A read of the word into the local, as long as it is `waiting`. -/
def dozeOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
  modify (setSt · v)
  if st (← get) == (1 : BitVec 32) then pure rep else pure stop

/-- A loop that only reads the local. -/
def blindOf (st : σ → BitVec 32) (rep stop : E) (_ : Ptr) : CM Tgt σ E := do
  callMC tick
  if st (← get) != (2 : BitVec 32) then pure rep else pure stop

/-- `op` on the word, again as long as the local is not `is_set`. -/
def opOf (op : RmwOp) (st : σ → BitVec 32) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let _ ← atomicRmwC op false AtomicOrder.acquire 4 p (1 : BitVec 32)
  if st (← get) != (2 : BitVec 32) then pure rep else pure stop

/-- A loop after a first read, unless this one gave `is_set`. -/
def readOf [Inhabited σ] (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (body : Ptr → CM Tgt σ E) (again : E → Bool)
    (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
    modify (setSt · v)
    if st (← get) != (2 : BitVec 32) then do
      let _ ← loop (body p) again
      pure ()
    else pure ()) default

/-- `cmpxchg(unset → waiting)`; at `waiting` the loop. -/
def enterOf [Inhabited σ] (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    let c ← cmpxchgC (n := 32) AtomicOrder.acquire AtomicOrder.acquire 4 p 0 1
    if Option.isSome c then do
      let v ← optPayload c
      modify (setSt · v)
    else modify (setSt · 1)
    if st (← get) == (1 : BitVec 32) then do
      let _ ← loop (body p) again
      pure ()
    else pure ()) default

/-- A loop after `op` on the word. -/
def afterOf [Inhabited σ] (op : RmwOp) (body : Ptr → CM Tgt σ E) (again : E → Bool) (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    let _ ← atomicRmwC op false AtomicOrder.acquire 4 p (1 : BitVec 32)
    let _ ← loop (body p) again) default

/-- A loop with no step before it. -/
def bareOf [Inhabited σ] (body : Ptr → CM Tgt σ E) (again : E → Bool) (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do let _ ← loop (body p) again) default

end Forms

/-- The programs. -/
structure Reads (Tgt : Type) where
  σ : Type
  [inh : Inhabited σ]
  st : σ → BitVec 32
  setSt : σ → BitVec 32 → σ
  st_setSt : ∀ s v, st (setSt s v) = v
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  spin : Ptr → CM Tgt σ E
  spin_eq : ∀ p, spin p = spinOf st setSt rep stop p
  runSpin : Ptr → ConcM Tgt Unit
  runSpin_eq : ∀ p, runSpin p = readOf st setSt spin again p
  doze : Ptr → CM Tgt σ E
  doze_eq : ∀ p, doze p = dozeOf st setSt rep stop p
  runDoze : Ptr → ConcM Tgt Unit
  runDoze_eq : ∀ p, runDoze p = enterOf st setSt doze again p
  -- no step on the path that repeats it
  blind : Ptr → CM Tgt σ E
  blind_eq : ∀ p, blind p = blindOf st rep stop p
  runBlind : Ptr → ConcM Tgt Unit
  runBlind_eq : ∀ p, runBlind p = readOf st setSt blind again p
  -- entered at a place that no step gives
  bare : Ptr → CM Tgt σ E
  bare_eq : ∀ p, bare p = dozeOf st setSt rep stop p
  runBare : Ptr → ConcM Tgt Unit
  runBare_eq : ∀ p, runBare p = bareOf bare again p
  -- the second iteration's step is not from the place that the first one ends at
  leave : Ptr → CM Tgt σ E
  leave_eq : ∀ p, leave p = opOf .add st rep stop p
  runLeave : Ptr → ConcM Tgt Unit
  runLeave_eq : ∀ p, runLeave p = afterOf .sub leave again p
  -- entered at a place that the iteration's step is not from
  late : Ptr → CM Tgt σ E
  late_eq : ∀ p, late p = opOf .sub st rep stop p
  runLate : Ptr → ConcM Tgt Unit
  runLate_eq : ∀ p, runLate p = afterOf .add late again p

attribute [instance] Reads.inh

/-- A statement for the refusals alone, which nothing proves: `sub` leaves a waiter where it is. -/
def StayStep : Prop :=
  ∀ {Tgt γ σ : Type} {P : Proto Tgt γ} {E : FEvent γ} {t : ThreadId} {g : γ} {G : ThreadId → γ} {m : Mem} {n : Nat} {s : σ}
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop},
    P.inv (upd G t (E.set g .w1)) m →
    (∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → P.inv (upd G₁ t (E.set g .w1)) m' → Q (b, s) G₁ m' k) →
    P.WP t ((atomicRmwC (n := 32) .sub false .acquire 4 E.W.ptr 1 : CM Tgt σ _).run s) Q G m n

/-- As `StayStep`: `add` takes a waiter out of the event's code. -/
def LeaveStep : Prop :=
  ∀ {Tgt γ σ : Type} {P : Proto Tgt γ} {E : FEvent γ} {t : ThreadId} {g : γ} {G : ThreadId → γ} {m : Mem} {n : Nat} {s : σ}
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop},
    P.inv (upd G t (E.set g .w1)) m →
    (∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → P.inv (upd G₁ t (E.set g .out)) m' → Q (b, s) G₁ m' k) →
    P.WP t ((atomicRmwC (n := 32) .add false .acquire 4 E.W.ptr 1 : CM Tgt σ _).run s) Q G m n

end Reads
