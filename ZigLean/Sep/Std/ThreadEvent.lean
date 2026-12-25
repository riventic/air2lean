import ZigLean.Sep.Std.ThreadMutex
import ZigLean.Sep.Sync.Event

/-!
# `Thread.ResetEvent` (`FutexImpl`) as code, once for every program and Zig version

`Thread.ResetEvent` with its `FutexImpl` (Zig 0.14.1 and 0.15.2; Linux and macOS: the futex under
it is the program's `Thread.Futex`) is the same code in every program that uses it, up to names
and one version delta: 0.14.1's `ResetEvent.wait` unwraps the payload of a successful
`FutexImpl.wait` (`callRC (unwrapPayload x)`), 0.15.2's does not. `ThreadEventCode Tgt` is that
code passed as parameters, as `ThreadCondCode` (`ZigLean/Sep/Std/ThreadCond.lean`) is for
`Thread.Condition`: a program's functions with their unfolding equations over the code's normal
form (`bind_assoc`, `pure_bind`, `ite_bind`), the generated matches on the code's own exits as
continuations of which the proof uses only their values at the exits it takes (so the version
delta is in a continuation, `wait_eq`'s `kok`, and needs no field), the state's fields (`state`,
`futex_deadline`) as getters and setters, and the program's futex code (`ThreadFutexCode`,
`ZigLean/Sep/Std/ThreadFutex.lean`, which the structure extends: `Thread.Futex.wake`,
`debug.assert`, and `Thread.Futex.Deadline`'s `init` and `wait`). `reset` and `ResetEvent.isSet` are
the normal form itself in a program that never calls them.

The fields are programs and equations between programs only; the event contract (`EventImpl`) is
proved once over them (`ThreadEventCode.impl`, `Proofs/Threadsync/EventCode.lean`), and each
translation instantiates the fields with its generated names and `rfl`/`simp` proofs of the
equations. The proof takes the target's wake of the setter as a premise: on Linux it is
`LinuxWakeCode.swWake_wp` (below), on macOS `DarwinWakeCode.swWake_wp` (below) over the
`DarwinImpl.wake` loop. The waiter's ghost value (`gD`) and its rules are here too.
-/

namespace Zig

open Conc

namespace ThreadEventCode

variable {Tgt σ E : Type}

/-- `FutexImpl.isSet` in normal form: an acquire load of the word, compared with `is_set` (2);
`fin` is the generated match on the function's exit. -/
def isSetOf [Inhabited σ] (ret : Bool → E) (fin : E → ConcM Tgt Bool) (p : Ptr) :
    ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
      pure (ret (v == (2 : BitVec 32)))) : CM Tgt σ E) default
  fin e

/-- `FutexImpl.set` in normal form: a relaxed peek (already `is_set`: the return), else a release
`xchg(is_set)` and, if it read `waiting` (1), the wake of every waiter
(`Thread.Futex.wake(p, maxInt(u32))`). -/
def fsetOf [Inhabited σ] (wake : Ptr → BitVec 32 → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicLoadC (n := 32) AtomicOrder.relaxed 4 p
      if v == (2 : BitVec 32) then pure ret
      else do
        let o ← atomicRmwC RmwOp.xchg false AtomicOrder.release 4 p (2 : BitVec 32)
        if o == (1 : BitVec 32) then do
          let _ ← callC (wake p 4294967295)
          pure ret
        else pure ret) : CM Tgt σ E) default
  fin e

/-- `waitUntilSet`'s loop body in normal form: the loop-entry tick, `Deadline.wait` at the word
with the value `waiting` (1), an acquire load of the word into `state`; `state ≠ waiting` ends
the loop (`stop`), else `kd` of the wait's result (its value at `.ok ()` is the repeat). -/
def wusBodyOf (dwait : Ptr → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
    (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (stop : E)
    (kd : Except ErrName Unit → CM Tgt σ E) (p q : Ptr) : CM Tgt σ E := do
  callMC tick
  let r ← callC (dwait q p 1)
  let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
  modify fun s => setSt s v
  let s ← get
  if (st s != (1 : BitVec 32)) = true then pure stop
  else kd r

/-- `waitUntilSet`'s end: `assert(state == is_set)` and the return of `.ok ()`. -/
def wusFinOf (st : σ → BitVec 32) (dassert : Bool → Result Unit)
    (ret : Except ErrName Unit → E) : CM Tgt σ E := do
  let s ← get
  callRC (dassert (st s == (2 : BitVec 32)))
  pure (ret (.ok ()))

/-- `waitUntilSet` after its `cmpxchg`: with `state == waiting`, `Deadline.init` stored in the
deadline block and the loop, `kl` the generated match after it; else the end (`wusFinOf`). -/
def wusTailOf (st : σ → BitVec 32) (fd : σ → Ptr) (dassert : Bool → Result Unit)
    (dinit : Option (BitVec 64) → ConcM Tgt (Array Byte)) (body : Ptr → Ptr → CM Tgt σ E)
    (again : E → Bool) (kl : E → CM Tgt σ E) (ret : Except ErrName Unit → E) (p : Ptr)
    (o : Option (BitVec 64)) : CM Tgt σ E := do
  let s ← get
  if (st s == (1 : BitVec 32)) = true then do
    let s ← get
    let b ← callC (dinit o)
    storeBytes (fd s) 8 b
    let y ← loop (body p (fd s)) again
    kl y
  else wusFinOf st dassert ret

/-- `waitUntilSet` in normal form: the deadline block on the stack; an acquire load of the word
into `state`; if it is `unset` (0), the acquire `cmpxchg(unset → waiting)`, whose read value (or
`waiting` on success) is the new `state`; then the tail (`wusTailOf`); the `free` of the block;
`fin` the generated match on the function's exit. -/
def wusOf [Inhabited σ] (st : σ → BitVec 32) (fd : σ → Ptr) (setSt : σ → BitVec 32 → σ)
    (setFd : σ → Ptr → σ) (dassert : Bool → Result Unit)
    (dinit : Option (BitVec 64) → ConcM Tgt (Array Byte)) (body : Ptr → Ptr → CM Tgt σ E)
    (again : E → Bool) (kl : E → CM Tgt σ E) (ret : Except ErrName Unit → E)
    (fin : E → ConcM Tgt (Except ErrName Unit)) (p : Ptr) (o : Option (BitVec 64)) :
    ConcM Tgt (Except ErrName Unit) := do
  let s33 ← allocStack 48 8
  let e ← StateT.run' ((do
      let v ← atomicLoadC (n := 32) AtomicOrder.acquire 4 p
      modify fun s => setSt s v
      let s ← get
      if (st s == (0 : BitVec 32)) = true then do
        let s ← get
        let c ← cmpxchgC AtomicOrder.acquire AtomicOrder.acquire 4 p (st s) (1 : BitVec 32)
        if Option.isSome c then do
          let y ← optPayload c
          modify fun s => setSt s y
          wusTailOf st fd dassert dinit body again kl ret p o
        else do
          modify fun s => setSt s 1
          wusTailOf st fd dassert dinit body again kl ret p o
      else wusTailOf st fd dassert dinit body again kl ret p o) : CM Tgt σ E) (setFd default s33)
  free s33
  fin e

/-- `FutexImpl.wait` in normal form: `isSet`, and if the event is not set `waitUntilSet`. -/
def fwaitOf [Inhabited σ] (isSet : Ptr → ConcM Tgt Bool)
    (wus : Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (o : Option (BitVec 64)) : ConcM Tgt (Except ErrName Unit) := do
  let e ← StateT.run' ((do
      let b ← callC (isSet p)
      if (!b) = true then do
        let r ← callC (wus p o)
        pure (ret r)
      else pure (ret (.ok ()))) : CM Tgt σ E) default
  fin e

/-- `ResetEvent.wait` in normal form: `FutexImpl.wait(…, null)`; on success `kok` (0.14.1 unwraps
the payload first), on an error `kerr` (never taken). -/
def waitOf [Inhabited σ] (fwait : Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (kok kerr : Except ErrName Unit → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let r ← callC (fwait p none)
      if isNonErr r = true then kok r else kerr r) : CM Tgt σ E) default
  fin e

/-- `FutexImpl.reset` in normal form: a relaxed store of `unset` (0) in the inlined atomic's block
(its exit `mid`), then the generated match on that exit (`k`). -/
def fresetOf [Inhabited σ] (mid : E) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let y ← (do
        let _ ← atomicStoreC AtomicOrder.relaxed 4 p (0 : BitVec 32)
        pure mid : CM Tgt σ E)
      k y) : CM Tgt σ E) default
  fin e

/-- `ResetEvent.isSet` in normal form: the call of `FutexImpl.isSet`. -/
def peekOf [Inhabited σ] (isSet : Ptr → ConcM Tgt Bool) (ret : Bool → E)
    (fin : E → ConcM Tgt Bool) (p : Ptr) : ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let b ← callC (isSet p)
      pure (ret b)) : CM Tgt σ E) default
  fin e

end ThreadEventCode

/-- `Thread.ResetEvent`'s (`FutexImpl`) code in a program's generated code (module doc). -/
structure ThreadEventCode (Tgt : Type) extends ThreadFutexCode Tgt where
  /-- `FutexImpl.isSet`: its locals and exits, its return. -/
  σi : Type
  [inhi : Inhabited σi]
  Ei : Type
  iret : Bool → Ei
  isSet : Ptr → ConcM Tgt Bool
  isSet_eq : ∃ fin : Ei → ConcM Tgt Bool,
    (∀ p, isSet p = ThreadEventCode.isSetOf (σ := σi) iret fin p) ∧ ∀ b, fin (iret b) = pure b
  /-- `FutexImpl.set`: its locals and exits, its return. -/
  σs : Type
  [inhs : Inhabited σs]
  Es : Type
  sret : Es
  fset : Ptr → ConcM Tgt Unit
  fset_eq : ∃ fin : Es → ConcM Tgt Unit,
    (∀ p, fset p = ThreadEventCode.fsetOf (σ := σs) wake sret fin p) ∧ fin sret = pure ()
  /-- `ResetEvent.set`: the call of `FutexImpl.set`. -/
  FS : UnitFrame Tgt
  set : Ptr → ConcM Tgt Unit
  set_eq : ∀ p, set p = ThreadMutexCode.wrapOf (σ := FS.σ) fset FS.ret FS.fin p
  /-- `waitUntilSet`'s locals (`state`, `futex_deadline`) and exits: its return, the loop's end
  and repeat. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  st : σ → BitVec 32
  fd : σ → Ptr
  setSt : σ → BitVec 32 → σ
  setFd : σ → Ptr → σ
  st_setSt : ∀ s v, st (setSt s v) = v := by intros; rfl
  fd_setSt : ∀ s v, fd (setSt s v) = fd s := by intros; rfl
  fd_setFd : ∀ s v, fd (setFd s v) = v := by intros; rfl
  ret : Except ErrName Unit → E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  again_ret : ∀ v, again (ret v) = false := by intro; rfl
  /-- The loop's body; an error of `Deadline.wait` (a timeout) is the function's return. -/
  body : Ptr → Ptr → CM Tgt σ E
  body_eq : ∃ kd : Except ErrName Unit → CM Tgt σ E,
    (∀ p q, body p q = ThreadEventCode.wusBodyOf dwait st setSt stop kd p q) ∧
      kd (.ok ()) = pure rep ∧ ∀ e, kd (.error e) = pure (ret (.error e))
  /-- `waitUntilSet`. -/
  wus : Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  wus_eq : ∃ (kl : E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName Unit)),
    (∀ p o, wus p o =
      ThreadEventCode.wusOf st fd setSt setFd dassert dinit body again kl ret fin p o) ∧
    kl stop = ThreadEventCode.wusFinOf st dassert ret ∧ (∀ v, kl (ret v) = pure (ret v)) ∧
      ∀ v, fin (ret v) = pure v
  /-- `FutexImpl.wait`: its locals and exits, its return. -/
  σf : Type
  [inhf : Inhabited σf]
  Ef : Type
  fret : Except ErrName Unit → Ef
  fwait : Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  fwait_eq : ∃ fin : Ef → ConcM Tgt (Except ErrName Unit),
    (∀ p o, fwait p o = ThreadEventCode.fwaitOf (σ := σf) isSet wus fret fin p o) ∧
      ∀ v, fin (fret v) = pure v
  /-- `ResetEvent.wait`: its locals and exits, its return. -/
  σw : Type
  [inhw : Inhabited σw]
  Ew : Type
  wret : Ew
  wait : Ptr → ConcM Tgt Unit
  wait_eq : ∃ (kok kerr : Except ErrName Unit → CM Tgt σw Ew) (fin : Ew → ConcM Tgt Unit),
    (∀ p, wait p = ThreadEventCode.waitOf fwait kok kerr fin p) ∧
      kok (.ok ()) = pure wret ∧ fin wret = pure ()
  /-- `FutexImpl.reset`, `ResetEvent.reset` (the call of it) and `ResetEvent.isSet`. A program that
  never calls one has none in its generated code: its instance takes the normal form (the
  default). -/
  freset : Ptr → ConcM Tgt Unit := ThreadEventCode.fresetOf (σ := Unit) () pure pure
  freset_eq : ∃ (σ E : Type) (_ : Inhabited σ) (mid r : E) (k : E → CM Tgt σ E)
      (fin : E → ConcM Tgt Unit),
    (∀ p, freset p = ThreadEventCode.fresetOf mid k fin p) ∧ k mid = pure r ∧
      fin r = pure () := by
    exact ⟨Unit, Unit, inferInstance, (), (), pure, pure, fun _ => rfl, rfl, rfl⟩
  FR : UnitFrame Tgt := { σ := Unit, E := Unit, ret := (), fin := pure }
  reset : Ptr → ConcM Tgt Unit := ThreadMutexCode.wrapOf (σ := FR.σ) freset FR.ret FR.fin
  reset_eq : ∀ p, reset p = ThreadMutexCode.wrapOf (σ := FR.σ) freset FR.ret FR.fin p := by
    exact fun _ => rfl
  peek : Ptr → ConcM Tgt Bool := ThreadEventCode.peekOf (σ := Unit) isSet id pure
  peek_eq : ∃ (σ E : Type) (_ : Inhabited σ) (r : Bool → E) (fin : E → ConcM Tgt Bool),
    (∀ p, peek p = ThreadEventCode.peekOf (σ := σ) isSet r fin p) ∧ ∀ b, fin (r b) = pure b := by
    exact ⟨Unit, Bool, inferInstance, id, pure, fun _ => rfl, fun _ => rfl⟩

namespace ThreadEventCode

attribute [instance] ThreadEventCode.inhi ThreadEventCode.inhs ThreadEventCode.inh
  ThreadEventCode.inhf ThreadEventCode.inhw

/-! ## The waiter's ghost value -/

section
variable {Tgt γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- A waiter's ghost value: `g` at the event's place `p`, with the part `r` (its deadline
block). -/
abbrev gD (L : FLock γ) (E : FEvent γ) (g : γ) (p : EPh) (r : Res) : γ := L.setPart (E.set g p) r

theorem gD_ph (hE : L.Fits (E.prim L) P U ok) {g : γ} {p : EPh} {r : Res} :
    E.ph (gD L E g p r) = p := by
  rw [hE.ph_part, E.ph_set]

theorem gD_lph (hE : L.Fits (E.prim L) P U ok) {g : γ} {p : EPh} {r : Res} :
    L.ph (gD L E g p r) = L.ph g := by
  rw [L.ph_setPart, hE.lph]

theorem gD_set (hE : L.Fits (E.prim L) P U ok) {g : γ} {p q : EPh} {r : Res} :
    E.set (gD L E g p r) q = gD L E g q r := by
  rw [hE.set_part, E.set_set]

theorem gD_setPart {g : γ} {p : EPh} {r r' : Res} :
    L.setPart (gD L E g p r) r' = gD L E g p r' := L.setPart_setPart _ _ _

theorem gD_part {g : γ} {p : EPh} {r : Res} : L.part (gD L E g p r) = r := L.part_setPart _ _

theorem gD_self (hE : L.Fits (E.prim L) P U ok) {g : γ} {p : EPh} :
    gD L E g p (L.part g) = E.set g p := by
  have := L.setPart_self (E.set g p); rwa [hE.lpart] at this

end

end ThreadEventCode

namespace LinuxWakeCode

open Proto

variable {Tgt : Type} (K : LinuxWakeCode Tgt) {γ : Type} {L : FLock γ} {E : FEvent γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- **The setter's wake** on Linux (`ThreadEventCode.impl`'s `hwake`): `wake(maxInt(u32))` at
`sw` by `Thread.Futex.wake` (`wake_wp`, no loop) is the OS wake of up to `wakeLimit` waiters
(`FEvent.wp_osWake`); it is done (`sd`). -/
theorem swWake_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {g : γ} (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (_hu : 0 < (L.part g).gh.ac.frag .unmetered) (_hjoin : FEvent.GoneUnjoined L E P t g)
    {G : ThreadId → γ} {m : Mem} {k : Nat} (_hc : m.current = t)
    (hi : P.inv (upd G t (E.set g .sw)) m) :
    P.WP t (K.wake E.W.ptr (4294967295 : BitVec 32)) (fun _ G' m' d' => d' < k ∧
      m'.current = t ∧ (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m') G m k :=
  K.wake_wp hcost (by decide) (hE.wordWordAt (hE.wRest rfl) hi) fun v _ =>
    FEvent.wp_osWake hE (fun k hk => by cases hk; exact Os.Linux.wakeLimit_pos v)
      (E.ph_set _ _) (by rw [hE.lph]; exact hgo) hi fun k₃ hk₃ r G₃ m₃ hc₃ hr => by
    rcases hr with ⟨⟨j, rfl, hj⟩, hs₃, hi₃⟩ | ⟨hsp, -⟩
    · rw [E.set_set] at hi₃
      exact ⟨j, rfl, Nat.le_trans (hj _ rfl) (Os.Linux.wakeLimit_le v), by omega, hc₃, hs₃, hi₃⟩
    · cases hsp

end LinuxWakeCode

namespace DarwinWakeCode

variable {Tgt : Type} (K : DarwinWakeCode Tgt) {γ : Type} {L : FLock γ} {E : FEvent γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

open FEvent (GoneUnjoined)

/-- The tick of std's macOS wake loop by the setter at `sw`, paid from its positive unmetered
fragment: out of the lock's code by the lock's invariant, `gone` by its existence (`Inv.swex`)
and THR-12 (`FLock.Fits.wp_tick_unmetered_exactUnjoined`). -/
theorem tickSw (hE : L.Fits (E.prim L) P U ok) {t : ThreadId} {g : γ}
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (hjoin : GoneUnjoined L E P t g) {G : ThreadId → γ} {m : Mem} {d : Nat}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hc : m.current = t) (hi : P.inv (upd G t (E.set g .sw)) m)
    (h : ∀ m', m'.current = t → P.inv (upd G t (E.set g .sw)) m' → Q () G m' d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G m d := by
  have hu' : 0 < (L.part (E.set g .sw)).gh.ac.frag .unmetered := by rw [hE.lpart]; exact hu
  rcases hgo with hgo | hgo
  · exact hE.wp_tick_unmetered_exact hi hc (by rw [hE.lph, hgo]; decide) hu'
      fun hc' hi' => h _ hc' hi'
  · obtain ⟨rX, -, hU⟩ := (hE.inv _ _).mp hi
    exact hE.wp_tick_unmetered_exactUnjoined hi hc
      ((hE.wInv _ _ _ hU).swex t (by rw [upd_self, E.ph_set]))
      (hjoin hgo _ m .sw (by rw [upd_self]) hi) hu' fun hc' hi' => h _ hc' hi'

/-- **The setter's wake** on macOS (`ThreadEventCode.impl`'s `hwake`): `wake(maxInt(u32))` at
`sw` is std's loop of `__ulock_wake` with `WAKE_ALL`, repeated on a spurious `EINTR`
(`DarwinWakeCode.wake_wp`); each tick is paid by `tickSw`; it is done (`sd`). -/
theorem swWake_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {g : γ} (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hjoin : GoneUnjoined L E P t g)
    {G : ThreadId → γ} {m : Mem} {k : Nat} (hc : m.current = t)
    (hi : P.inv (upd G t (E.set g .sw)) m) :
    P.WP t (K.wake E.W.ptr (4294967295 : BitVec 32)) (fun _ G' m' d' => d' < k ∧
      m'.current = t ∧ (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m') G m k :=
  K.wake_wp hcost (by decide)
    (I := fun G m => m.current = t ∧ P.inv (upd G t (E.set g .sw)) m)
    (D := fun G m => m.current = t ∧ (E.OneShot → E.IsSet m) ∧ P.inv (upd G t (E.set g .sd)) m)
    (fun _ _ hI => hE.wordWordAt (hE.wRest rfl) hI.2)
    (fun hI hq => tickSw hE hgo hu hjoin hI.1 hI.2 fun m' hc' hi' => hq m' ⟨hc', hi'⟩)
    (fun hI hq => FLock.wp_pick hE hI.2
      (fun k hk a G₁ m' hc hi' => hq k hk a G₁ m' ⟨hc, hi'⟩) hcost)
    (fun hI hq => FEvent.wp_osWake hE (spurious := true)
      (fun k hk => by
        rw [show (if Zig.gt false (4294967295 : BitVec 32) (1 : BitVec 32) then
          (none : Option Nat) else some 1) = none by decide] at hk
        cases hk)
      (E.ph_set _ _) (by rw [hE.lph]; exact hgo) hI.2 fun k hk r G₁ m' hc hr =>
        hq k hk r G₁ m' (by
          rcases hr with ⟨⟨j, rfl, -⟩, hs, hi'⟩ | ⟨-, rfl, hi'⟩
          · rw [E.set_set] at hi'
            exact .inl ⟨⟨j, rfl⟩, hc, hs, hi'⟩
          · exact .inr ⟨rfl, hc, hi'⟩))
    ⟨hc, hi⟩ fun _ _ _ hd hD => ⟨hd, hD⟩

end DarwinWakeCode

end Zig
