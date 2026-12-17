import ZigLean.Sep.Full.ThreadMutex
import ZigLean.Sep.Full.Mutex
import ZigLean.Sep.Full.Cond

/-!
# `Thread.Condition` (`FutexImpl`) as code, once for every program and Zig version

`Thread.Condition` with its `FutexImpl` (Zig 0.14.1 and 0.15.2; Linux and macOS: the futex under
it is the program's `Thread.Futex`) is the same code in every program that uses it, up to names
and one version delta: 0.14.1's `FutexImpl.wait` and `Condition.wait` unwrap the payload of a
successful `Deadline.wait`/`FutexImpl.wait` (`callRC (unwrapPayload x)`), 0.15.2's do not (`pay`,
`payW`, whose value at `.ok ()` is `pure ()`). The translations also number the wait's generated
loops and exits differently (0.15.2 `loop107`/`.br106`, 0.14.1 `loop108`/`.br107`).
`ThreadCondCode Tgt` is that code passed as parameters, as `IoCondCode` (`ZigLean/Sep/Full/IoCond.lean`)
is for `Io.Condition`: a program's functions with their unfolding equations over the code's normal
form (`bind_assoc`, `pure_bind`, `ite_bind`), the generated matches on the code's own exits as
continuations of which the proof uses only their values at the exits it takes, the state's fields
(`epoch`, `state`, `futex_deadline`) as getters and setters, and the callees as fields: the mutex
the wait unlocks and locks (`M : MutexImpl`), the program's `Thread.Futex.wake` (`wake`), its
`debug.assert`, and `Thread.Futex.Deadline`'s `init` and `wait` (with no timeout `wait` is one
futex wait; its timeout branch is a continuation the proof never takes).

The fields are programs and equations between programs only; the condition contract (`CondImpl`)
is proved once over them (`ThreadCondCode.impl`, `Proofs/Threadsync/CondCode.lean`), and each
translation instantiates the fields with its generated names and `rfl`/`simp` proofs of the
equations. The proof takes the target's wake at the epoch as a premise: on Linux it is
`LinuxWakeCode.epWake_wp` (below), on macOS the program's `DarwinImpl.wake` loop
(`Proofs/Threadsync/Cond.lean`).
-/

namespace Zig
namespace Full

open Conc

namespace ThreadCondCode

/-- The bytes of `Deadline.init(null)`: `timeout = null`, `started` undefined. -/
def dl0 : Array Byte :=
  writeBytes (Array.replicate 48 Byte.undef) 0 (Enc.encode (none : Option (BitVec 64)))

variable {Tgt σ E : Type}

/-- `wake(.one)`'s loop body in normal form: the loop-entry tick; `waiters - signals` from the
state value read last; nothing to wake ends the loop (`ret`); else the release `cmpxchg` that adds
one signal, on failure a repeat with the value read (`rep`), on success the epoch's increment and
the futex wake of one thread. -/
def w1bodyOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ)
    (wake : Ptr → BitVec 32 → ConcM Tgt Unit) (rep ret : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let x ← get
  let x ← divTrunc false (st x &&& 65535) 1
  let x_1 ← get
  let x_2 ← divTrunc false (st x_1 &&& 4294901760) 65536
  let x ← sub false x x_2
  if x == (0 : BitVec 32) then pure ret
  else do
    let y ← get
    let y ← add false (st y) 65536
    let x_3 ← get
    let y ← cmpxchgWeakC AtomicOrder.release AtomicOrder.relaxed 4 p (st x_3) y
    if Option.isSome y then do
      let y ← optPayload y
      modify fun s => setSt s y
      pure rep
    else do
      let i36 ← callMC (ptrProject p fun x => Ptr.add x 4)
      let _ ← atomicRmwC RmwOp.add false AtomicOrder.release 4 i36 (1 : BitVec 32)
      let i42 ← callMC (ptrProject p fun x => Ptr.add x 4)
      callC (wake i42 1)
      pure ret

/-- `wake(.all)`'s loop body in normal form: as `w1bodyOf`, but the `cmpxchg` adds
`waiters - signals` signals and the wake is of that many threads. -/
def wAbodyOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ)
    (wake : Ptr → BitVec 32 → ConcM Tgt Unit) (rep ret : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let x ← get
  let x ← divTrunc false (st x &&& 65535) 1
  let x_1 ← get
  let x_2 ← divTrunc false (st x_1 &&& 4294901760) 65536
  let x ← sub false x x_2
  if x == (0 : BitVec 32) then pure ret
  else do
    let x_3 ← get
    let x_4 ← mul false 65536 x
    let x_5 ← add false (st x_3) x_4
    let x_6 ← get
    let x_7 ← cmpxchgWeakC AtomicOrder.release AtomicOrder.relaxed 4 p (st x_6) x_5
    if Option.isSome x_7 then do
      let y ← optPayload x_7
      modify fun s => setSt s y
      pure rep
    else do
      let i37 ← callMC (ptrProject p fun x => Ptr.add x 4)
      let _ ← atomicRmwC RmwOp.add false AtomicOrder.release 4 i37 (1 : BitVec 32)
      let i43 ← callMC (ptrProject p fun x => Ptr.add x 4)
      callC (wake i43 x)
      pure ret

/-- `FutexImpl.wake` in normal form: the relaxed load of the state, then the loop. `fin` is the
generated match on the function's exit. -/
def wentryOf [Inhabited σ] (setSt : σ → BitVec 32 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' (do
      let v ← atomicLoadC (n := 32) AtomicOrder.relaxed 4 p
      modify fun s => setSt s v
      loop (body p) again) default
  fin e

/-- `Deadline.wait` in normal form: the load of `timeout`; with none, one futex wait at
`(p, e)`; with a timeout, `kT` (the timed wait, never taken by these proofs). -/
def dwaitOf [Inhabited σ] (kT : Ptr → Ptr → BitVec 32 → Option (BitVec 64) → CM Tgt σ E)
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit)) (q p : Ptr)
    (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) := do
  let r ← StateT.run' (do
      let x ← load (Option (BitVec 64)) 8 q
      if Option.isSome x then kT q p e x
      else do
        threadFutexWaitC p e
        pure (ret (.ok ()))) default
  fin r

/-- The wait's inner loop body in normal form: the loop-entry tick; if the state value read last
has a signal, the acquire `cmpxchg` that takes it with the waiter's registration (`- 1 - 65536`);
on failure a repeat with the value read (`rep`), on success `lock` and the return (`done`);
without a signal the loop ends (`stop`). -/
def innerOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (lock : Ptr → ConcM Tgt Unit)
    (rep stop done : E) (p q : Ptr) : CM Tgt σ E := do
  callMC tick
  let x ← get
  if (st x &&& 4294901760 != 0) = true then do
    let x ← get
    let x ← sub false (st x) 1
    let x ← sub false x 65536
    let x_1 ← get
    let x ← cmpxchgWeakC AtomicOrder.acquire AtomicOrder.relaxed 4 p (st x_1) x
    if Option.isSome x then do
      let x ← optPayload x
      modify fun s => setSt s x
      pure rep
    else do
      callC (lock q)
      pure done
  else pure stop

/-- The wait's outer loop body in normal form: the loop-entry tick, `Deadline.wait` at the epoch
the waiter saved; on success (`pay`: 0.14.1 unwraps the payload) the epoch's and the state's
loads and the inner loop, `k` the generated match after it; on an error `kerr` (never taken). -/
def outerOf (ep : σ → BitVec 32) (setEp setSt : σ → BitVec 32 → σ)
    (dwait : Ptr → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
    (pay : Except ErrName Unit → CM Tgt σ Unit) (inner : Ptr → Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E)
    (kerr : Ptr → Ptr → Ptr → Except ErrName Unit → CM Tgt σ E) (p q d : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let i31 ← callMC (ptrProject p fun x => Ptr.add x 4)
  let s ← get
  let i33 ← callC (dwait d i31 (ep s))
  if isNonErr i33 = true then do
    pay i33
    let i93 ← callMC (ptrProject p fun x => Ptr.add x 4)
    let v94 ← atomicLoadC (n := 32) AtomicOrder.acquire 4 i93
    modify fun s => setEp s v94
    let v101 ← atomicLoadC (n := 32) AtomicOrder.relaxed 4 p
    modify fun s => setSt s v101
    let y ← loop (inner p q) again
    k y
  else kerr p q d i33

/-- `FutexImpl.wait` in normal form: the deadline block on the stack; the epoch's load, the
registration (`state += 1`, with its `assert`), `unlock`, `Deadline.init` stored in the block, and
the outer loop; the `free` of the block; `fin` the generated match on the function's exit. -/
def fwaitOf [Inhabited σ] (st : σ → BitVec 32) (fd : σ → Ptr)
    (setEp setSt : σ → BitVec 32 → σ) (setFd : σ → Ptr → σ) (dassert : Bool → Result Unit)
    (unlock : Ptr → ConcM Tgt Unit) (dinit : Option (BitVec 64) → ConcM Tgt (Array Byte))
    (outer : Ptr → Ptr → Ptr → CM Tgt σ E) (again : E → Bool)
    (fin : E → ConcM Tgt (Except ErrName Unit)) (p q : Ptr) (o : Option (BitVec 64)) :
    ConcM Tgt (Except ErrName Unit) := do
  let s26 ← allocStack 48 8
  let e ← StateT.run' (do
      let i5 ← callMC (ptrProject p fun x => Ptr.add x 4)
      let v6 ← atomicLoadC (n := 32) AtomicOrder.acquire 4 i5
      modify fun s => setEp s v6
      let v13 ← atomicRmwC RmwOp.add false AtomicOrder.relaxed 4 p (1 : BitVec 32)
      modify fun s => setSt s v13
      let s1 ← get
      callRC (dassert (st s1 &&& 65535 != 65535))
      let s2 ← get
      let i23 ← add false (st s2) 1
      modify fun s => setSt s i23
      callC (unlock q)
      let s3 ← get
      let i27 ← callC (dinit o)
      storeBytes (fd s3) 8 i27
      loop (outer p q (fd s3)) again) (setFd default s26)
  free s26
  fin e

/-- `Condition.wait` in normal form: `FutexImpl.wait(…, null)`; on success (`pay`: 0.14.1
unwraps the payload) the return, on an error `kerr` (never taken). -/
def waitOf [Inhabited σ] (fwait : Ptr → Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (pay : Except ErrName Unit → CM Tgt σ Unit) (kerr : Ptr → Ptr → Except ErrName Unit → CM Tgt σ E)
    (ret : E) (fin : E → ConcM Tgt Unit) (p q : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' (do
      let i3 ← callC (fwait p q none)
      if isNonErr i3 = true then do
        pay i3
        pure ret
      else kerr p q i3) default
  fin e

end ThreadCondCode

/-- `Thread.Condition`'s (`FutexImpl`) code in a program's generated code (module doc). -/
structure ThreadCondCode (Tgt : Type) where
  /-- The mutex the wait unlocks and locks again. -/
  M : MutexImpl Tgt
  /-- The program's `Thread.Futex.wake` and `debug.assert`. -/
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  dassert : Bool → Result Unit
  dassert_true : (dassert true).run = some (.ok ()) := by rfl
  /-- `Thread.Futex.Deadline.init`: with no timeout, the bytes `dl0`. -/
  dinit : Option (BitVec 64) → ConcM Tgt (Array Byte)
  dinit_eq : dinit none = pure ThreadCondCode.dl0
  /-- `Thread.Futex.Deadline.wait`: its locals and exits, its return. -/
  σd : Type
  [inhd : Inhabited σd]
  Ed : Type
  dret : Except ErrName Unit → Ed
  dwait : Ptr → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)
  dwait_eq : ∃ (kT : Ptr → Ptr → BitVec 32 → Option (BitVec 64) → CM Tgt σd Ed)
      (fin : Ed → ConcM Tgt (Except ErrName Unit)),
    (∀ q p e, dwait q p e = ThreadCondCode.dwaitOf kT dret fin q p e) ∧
      ∀ v, fin (dret v) = pure v
  /-- `FutexImpl.wake(.one)`'s locals (`state`) and exits: the return, the loop's repeat. -/
  σs : Type
  [inhs : Inhabited σs]
  Es : Type
  sst : σs → BitVec 32
  ssetSt : σs → BitVec 32 → σs
  sst_set : ∀ s v, sst (ssetSt s v) = v := by intros; rfl
  sret : Es
  srep : Es
  sagain : Es → Bool
  sagain_rep : sagain srep = true := by rfl
  sagain_ret : sagain sret = false := by rfl
  sbody : Ptr → CM Tgt σs Es
  sbody_eq : ∀ p, sbody p = ThreadCondCode.w1bodyOf sst ssetSt wake srep sret p
  wakeOne : Ptr → ConcM Tgt Unit
  wakeOne_eq : ∃ fin : Es → ConcM Tgt Unit,
    (∀ p, wakeOne p = ThreadCondCode.wentryOf ssetSt sbody sagain fin p) ∧ fin sret = pure ()
  /-- `signal`: the call of `wake(.one)`. -/
  FS : UnitFrame Tgt
  signal : Ptr → ConcM Tgt Unit
  signal_eq : ∀ p, signal p = ThreadMutexCode.wrapOf (σ := FS.σ) wakeOne FS.ret FS.fin p
  /-- `FutexImpl.wake(.all)`'s locals and exits, as `wake(.one)`'s. -/
  σb : Type
  [inhb : Inhabited σb]
  Eb : Type
  bst : σb → BitVec 32
  bsetSt : σb → BitVec 32 → σb
  bst_set : ∀ s v, bst (bsetSt s v) = v := by intros; rfl
  bret : Eb
  brep : Eb
  bagain : Eb → Bool
  bagain_rep : bagain brep = true := by rfl
  bagain_ret : bagain bret = false := by rfl
  bbody : Ptr → CM Tgt σb Eb
  bbody_eq : ∀ p, bbody p = ThreadCondCode.wAbodyOf bst bsetSt wake brep bret p
  wakeAll : Ptr → ConcM Tgt Unit
  wakeAll_eq : ∃ fin : Eb → ConcM Tgt Unit,
    (∀ p, wakeAll p = ThreadCondCode.wentryOf bsetSt bbody bagain fin p) ∧ fin bret = pure ()
  /-- `broadcast`: the call of `wake(.all)`. -/
  FB : UnitFrame Tgt
  broadcast : Ptr → ConcM Tgt Unit
  broadcast_eq : ∀ p, broadcast p = ThreadMutexCode.wrapOf (σ := FB.σ) wakeAll FB.ret FB.fin p
  /-- `FutexImpl.wait`'s locals (`epoch`, `state`, `futex_deadline`) and exits: the return of
  `.ok ()` (`done`), the inner loop's end and repeat, the outer loop's repeat. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ep : σ → BitVec 32
  st : σ → BitVec 32
  fd : σ → Ptr
  setEp : σ → BitVec 32 → σ
  setSt : σ → BitVec 32 → σ
  setFd : σ → Ptr → σ
  ep_setEp : ∀ s v, ep (setEp s v) = v := by intros; rfl
  ep_setSt : ∀ s v, ep (setSt s v) = ep s := by intros; rfl
  st_setSt : ∀ s v, st (setSt s v) = v := by intros; rfl
  st_setEp : ∀ s v, st (setEp s v) = st s := by intros; rfl
  fd_setEp : ∀ s v, fd (setEp s v) = fd s := by intros; rfl
  fd_setSt : ∀ s v, fd (setSt s v) = fd s := by intros; rfl
  fd_setFd : ∀ s v, fd (setFd s v) = v := by intros; rfl
  done : E
  istop : E
  irep : E
  orep : E
  iagain : E → Bool
  oagain : E → Bool
  iagain_rep : iagain irep = true := by rfl
  iagain_stop : iagain istop = false := by rfl
  iagain_done : iagain done = false := by rfl
  oagain_rep : oagain orep = true := by rfl
  oagain_done : oagain done = false := by rfl
  /-- The inner loop's body. -/
  inner : Ptr → Ptr → CM Tgt σ E
  inner_eq : ∀ p q, inner p q =
    ThreadCondCode.innerOf st setSt (fun q => M.lock q ⟨⟩) irep istop done p q
  /-- The step after a successful `Deadline.wait` (0.14.1: `unwrapPayload`). -/
  pay : Except ErrName Unit → CM Tgt σ Unit
  pay_ok : pay (.ok ()) = pure ()
  /-- The outer loop's body. -/
  outer : Ptr → Ptr → Ptr → CM Tgt σ E
  outer_eq : ∃ (k : E → CM Tgt σ E) (kerr : Ptr → Ptr → Ptr → Except ErrName Unit → CM Tgt σ E),
    (∀ p q d, outer p q d =
      ThreadCondCode.outerOf ep setEp setSt dwait pay inner iagain k kerr p q d) ∧
    k istop = pure orep ∧ k done = pure done
  /-- `FutexImpl.wait`. -/
  fwait : Ptr → Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  fwait_eq : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p q o, fwait p q o = ThreadCondCode.fwaitOf st fd setEp setSt setFd dassert
      (fun q => M.unlock q ⟨⟩) dinit outer oagain fin p q o) ∧ fin done = pure (.ok ())
  /-- `Condition.wait`: its locals and exits, the step after a successful `FutexImpl.wait`
  (0.14.1: `unwrapPayload`). -/
  σw : Type
  [inhw : Inhabited σw]
  Ew : Type
  wret : Ew
  payW : Except ErrName Unit → CM Tgt σw Unit
  payW_ok : payW (.ok ()) = pure ()
  wait : Ptr → Ptr → ConcM Tgt Unit
  wait_eq : ∃ (kerr : Ptr → Ptr → Except ErrName Unit → CM Tgt σw Ew) (fin : Ew → ConcM Tgt Unit),
    (∀ p q, wait p q = ThreadCondCode.waitOf fwait payW kerr wret fin p q) ∧ fin wret = pure ()

namespace ThreadCondCode

attribute [instance] ThreadCondCode.inhd ThreadCondCode.inhs ThreadCondCode.inhb
  ThreadCondCode.inh ThreadCondCode.inhw

end ThreadCondCode

namespace LinuxWakeCode

open Proto

-- Unification must not unfold `WP` into the program (as in `ZigLean/Sep/Full/IoMutex.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : LinuxWakeCode Tgt) {γ : Type} {L : FLock γ} {C : FCond γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- **The signaller's wake at the epoch** on Linux (`ThreadCondCode.impl`'s `hwake`): the wake of
up to `w` waiters (`signal`: `wake(1)`; `broadcast`: `wake(waiters - signals)`) by `Thread.Futex.wake`
(`wake_wp`, down to the OS wake `FCond.wp_osWakeEp`), at `wk nw q h` with `0 < nw ≤ w` (and
`nw < 2^31`, within std's clamp): one OS wake of `min(w, 2^31 − 1)`, no tick; `t` is out. -/
theorem epWake_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} {q nw : Nat} {sh : Array Word.Entry}
    {w : BitVec 32} (hw : 0 < w.toNat) (hnw : nw ≤ w.toNat) (hnb : nw < 2 ^ 31)
    (hg : C.ph g = .wk nw q sh) (_hgo : L.ph g ≠ .gone)
    (_hu : 0 < (L.part g).gh.ac.frag .unmetered) (_hcur : m.current = t)
    (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d', d' < n → ∀ G₁ m', m'.current = t → C.S.Prefix sh m' →
      P.inv (upd G₁ t (C.set g .out)) m' → Q () G₁ m' d') :
    P.WP t (K.wake C.Ep.ptr w) Q G m n :=
  K.wake_wp hcost (by rintro rfl; exact absurd hw (by decide))
    (hC.wordWordAt (hC.wRest (.inr rfl)) hi) fun v hv =>
    FCond.wp_osWakeEp hC (fun k hk => by cases hk; exact Os.Linux.le_wakeLimit (by omega) (by omega))
      hg hi
      fun k hk r G₁ m' hcu hr => by
        rcases hr with ⟨⟨j, rfl, hj⟩, hp, hi'⟩ | ⟨hs, -⟩
        · exact ⟨j, rfl, Nat.le_trans (hj _ rfl) (Os.Linux.wakeLimit_le v),
            h k (by omega) G₁ m' hcu hp hi'⟩
        · cases hs

end LinuxWakeCode

end Full
end Zig
