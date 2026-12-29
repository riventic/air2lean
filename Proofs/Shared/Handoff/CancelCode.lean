import Proofs.Shared.Handoff.ThreadCode
import ZigLean.Sep.Inv.Protocol

/-!
# The hand-off with a wait that can end with an error, once for every translation and implementation

`handoff` of `tests/roadmap/cond-cancel/receive.zig` and `tests/roadmap/cond-timeout/cond_timeout.zig`:
`main` spawns a producer and receives its value. `receive` waits with a condition wait that can end
with an error, and returns that error; `main` then receives again with the condition's own wait.
`CancelHandoffCode` is the generated code: the names of a translation with their equations over the
normal forms `producerOf`, `receiveOf` and `mainOf`, and the sync objects as their contracts
(`MutexImpl`, `CondImpl`, `EventImpl`). `run_spec` and `run_safe` are stated once: the result is 7
under every schedule, and no schedule gives an error.

**The wait of `receive`** is a parameter (`CancelHandoffCode.wait`) with one obligation (`hw`): `main`
comes back holding the mutex, with a result in `W`. `waitCancel_ok` is it for the cancelable wait of
every `CondCancelImpl`, and `waitTimeout_ok` for the wait with a timeout of every `CondTimedImpl`.

**The two receivers** are one form (`ReceiverCode`), over the wait that they call and what they do
with its result; the walk (`ReceiverCode.receive_wp`) has one obligation, on the wait.

**What a thread owns.** `main` holds a resource `R` of the program's globals through all its waits
(`timed R`): what an implementation needs of the waiting thread, as a clock's state or a `threadlocal`
variable. The waits' obligations ask that the implementation is ready with it at every state of the
protocol (`Ready`), where the threads' records list their `threadlocal` instances (`Shape.tls_main`).
The producer makes its instances at its start and frees them at its end (`FLock.Fits.wp_withTls`).

The `Box` is the `std.Thread` hand-off's (`threadLo`, `box0`).
-/

namespace Zig.Handoff

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

/-! ## The normal forms -/

namespace CancelHandoffCode

variable {Tgt ι σ E β ω R : Type}

/-- The producer: under the mutex `v = 7` and `ready = true`; then the condition's `broadcast` when
`all`, else its `signal`, and the event's `set`. -/
def producerOf [Inhabited σ] (eb : BoolEnc)
    (lock unlock signal broadcast set : Ptr → ι → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) (all : Bool) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 16))
      Zig.store (α := BitVec 32) 4 q (7 : BitVec 32)
      let q ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 q true)
      callC (unlock p io)
      if all then do
        let q ← callMC (ptrProject p (·.add 4))
        callC (broadcast q io)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        pure ret
      else do
        let q ← callMC (ptrProject p (·.add 4))
        callC (signal q io)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        pure ret) : CM Tgt σ E) default
  fin e

/-- The body of a receiver's `ready` loop: the load of `ready`; at `false` the wait `wait`, and the
code `after` with its result, else the loop's end. -/
def loopOf (eb : BoolEnc) (wait : Ptr → ι → Ptr → ConcM Tgt ω) (after : Ptr → ι → ω → CM Tgt σ E)
    (stop : E) (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  let q ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 q)
  if !r then do
    let q ← callMC (ptrProject p (·.add 4))
    let x ← callC (wait q io p)
    after p io x
  else pure stop

/-- A receiver after its loop's end: the load of `v` and the mutex's `unlock`. -/
def readOf (unlock : Ptr → ι → ConcM Tgt Unit) (ret : BitVec 32 → E) (p : Ptr) (io : ι) :
    CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 q
  callC (unlock p io)
  pure (ret v)

/-- A receiver: the mutex's `lock`, its loop, and the generated match `k` after it. -/
def receiveOf [Inhabited σ] (lock : Ptr → ι → ConcM Tgt Unit) (body : Ptr → ι → CM Tgt σ E)
    (again : E → Bool) (k : Ptr → ι → E → CM Tgt σ E) (fin : E → ConcM Tgt R) (p : Ptr) (io : ι) :
    ConcM Tgt R := do
  let e ← StateT.run' (do
      callC (lock p io)
      let e ← loop (body p io) again
      k p io e) default
  fin e

/-- `main` after it has the value: the event's wait and the join of the producer. -/
def tailOf (ewait : Ptr → ι → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (io : ι) (t : ThreadId) (v : BitVec 32) : CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 12))
  callC (ewait q io)
  let _ ← joinC t
  pure (ret (.ok v))

/-- `main`: the `Box`, the spawn of the producer, the receiver `receive`, after its error the receiver
`receiveU`, and the end. The match on the value's block is `k`. -/
def mainOf [Enc β] (z : β) (sw : Ptr × ι × Bool → Tgt)
    (receive : Ptr → ι → ConcM Tgt (Except ErrName (BitVec 32)))
    (receiveU : Ptr → ι → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E)
    (br : BitVec 32 → E) (k : Ptr → ι → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) (io : ι)
    (all : Bool) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := β) 4 (bOf s) z
      let r ← spawnC (sw (bOf s, io, all))
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let e ← (do
          let x ← callC (receive (bOf s) io)
          if isNonErr x then do
            let v ← callRC (unwrapPayload x)
            pure (br v)
          else do
            let _ ← callRC (unwrapErr x)
            let v ← callC (receiveU (bOf s) io)
            pure (br v))
        k (bOf s) io t e) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end CancelHandoffCode

open CancelHandoffCode

/-- A receiver in a program's generated code, over the mutex `M` and the condition wait `wait`: after
a result `x` with `leave x` it unlocks and returns `out x`, else it repeats its loop; at the loop's
end it returns `val v`. -/
structure ReceiverCode {Tgt ι ω R : Type} (M : MutexImpl Tgt ι) (eb : BoolEnc)
    (wait : Ptr → ι → Ptr → ConcM Tgt ω) (leave : ω → Bool) (out : ω → R) (val : BitVec 32 → R) where
  /-- The mutex's contended value fits the `Box`'s layout. -/
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3 := by
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  σ : Type
  [inh : Inhabited σ]
  E : Type
  stop : E
  rep : E
  ret : R → E
  again : E → Bool
  again_stop : again stop = false := by rfl
  again_rep : again rep = true := by rfl
  again_ret : ∀ r, again (ret r) = false := by intros; rfl
  after : Ptr → ι → ω → CM Tgt σ E
  after_eq : ∀ p io x, after p io x =
    if leave x then (do callC (M.unlock p io); pure (ret (out x))) else pure rep
  body : Ptr → ι → CM Tgt σ E
  body_eq : ∀ p io, body p io = loopOf eb wait after stop p io
  k : Ptr → ι → E → CM Tgt σ E
  k_stop : ∀ p io, k p io stop = readOf M.unlock (fun v => ret (val v)) p io := by intros; rfl
  k_ret : ∀ p io r, k p io (ret r) = pure (ret r) := by intros; rfl
  fin : E → ConcM Tgt R
  fin_ret : ∀ r, fin (ret r) = pure r := by intros; rfl
  receive : Ptr → ι → ConcM Tgt R
  receive_eq : ∀ p io, receive p io = receiveOf M.lock body again k fin p io

attribute [instance] ReceiverCode.inh

/-- The result of a receiver whose wait ended with an error: that error. -/
def ReceiverCode.failed : Except ErrName Unit → Except ErrName (BitVec 32)
  | .error n => .error n
  | .ok _ => .ok 0

/-- `handoff` in a program's generated code (module doc). -/
structure CancelHandoffCode (Tgt ι : Type) where
  /-- The mutex, the condition and the event the code calls. -/
  M : MutexImpl Tgt ι
  C : CondImpl Tgt ι
  hC : M.c = C.c := by rfl
  Ev : EventImpl Tgt ι
  /-- The wait of `receive`, which can end with an error. -/
  wait : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  /-- The translation's `bool`, of `ready`. -/
  eb : BoolEnc
  producer : Ptr → ι → Bool → ConcM Tgt Unit
  producer_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io all, producer p io all =
      producerOf (σ := σ) eb M.lock M.unlock C.signal C.broadcast Ev.set ret fin p io all) ∧
    fin ret = pure ()
  /-- The receivers: with that wait, and with the condition's own. -/
  X : ReceiverCode M eb wait (fun x => !isNonErr x) ReceiverCode.failed .ok
  XU : ReceiverCode M eb C.wait (fun _ => false) (fun _ => 0) fun v => v
  /-- The producer's spawn target and its inverse. -/
  sw : Ptr × ι × Bool → Tgt
  argOf : Tgt → Option (Ptr × ι × Bool)
  hsw : ∀ a, argOf (sw a) = some a := by intros; rfl
  /-- The program's `threadlocal` globals (`tlsInit`): the producer makes and frees its instances. -/
  tls : List (BlockId × Array Byte × Nat) := []
  tls_ok : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size := by nofun
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt a, argOf tgt = some a →
    dispatch tgt = ConcM.withTls tls ((fun _ => ()) <$> producer a.1 a.2.1 a.2.2)
  /-- The `Box`'s start value, which `main` stores. -/
  β : Type
  [enc : Enc β]
  z : β
  z_bytes : Enc.encode z = ThreadHandoffCode.box0 eb
  main : ι → Bool → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : BitVec 32 → E)
      (k : Ptr → ι → ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr),
    (∀ io all, main io all =
      mainOf (σ := σ) z sw X.receive XU.receive ret br k fin init bOf io all) ∧
      (∀ p io t v, k p io t (br v) = tailOf Ev.wait ret p io t v) ∧
      (∀ v, fin (ret v) = pure v) ∧ ∀ p, bOf (init p) = p

open Classical in
/-- The producer's `Box`, for a target that captured `main`'s `io`: `argOf` gives a target's captured
values. -/
noncomputable def argProd {Tgt ι : Type} (argOf : Tgt → Option (Ptr × ι × Bool)) (io : ι)
    (tgt : Tgt) : Option Ptr :=
  (argOf tgt).bind fun a => if a.2.1 = io then some a.1 else none

/-! ## The receivers -/

namespace ReceiverCode

variable {Tgt ι ω R : Type} {M : MutexImpl Tgt ι} {eb : BoolEnc} {wait : Ptr → ι → Ptr → ConcM Tgt ω}
  {leave : ω → Bool} {out : ω → R} {val : BitVec 32 → R} (X : ReceiverCode M eb wait leave out val)
  {b : BlockId} {V : FAssn} {tls : Array (BlockId × BlockId)} {prodOf : Tgt → Option Ptr}

/-- The layout of the receiver's `Box` in the block `b`. -/
abbrev lo (b : BlockId) (V : FAssn) (tls : Array (BlockId × BlockId)) : Layout :=
  threadLo b V M.c X.c_ok eb tls

/-- The loop's invariant: `main` holds the mutex at `run`, with a part in `T`. -/
def loopInv (P : Proto Tgt Gh) (T : FAssn) {σ : Type} (_ : σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  m.current = 0 ∧ ∃ rM rL, T rM ∧ P.inv (upd G 0 (gH rM rL { ph := .run })) m

/-- The loop's end: `main` holds the mutex and read `ready = true`, or it is out of the mutex, after a
wait whose result `x` ended the receiver. -/
def loopPost (P : Proto Tgt Gh) (T : FAssn) (W : ω → Prop) (r : X.E × X.σ) (G : ThreadId → Gh)
    (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ ((r.1 = X.stop ∧ ∃ rM rL, T rM ∧
      P.inv (upd G 0 (gH rM rL { ph := .run })) m ∧ (G 1).2.ph.hasR = true) ∨
    ∃ x, r.1 = X.ret (out x) ∧ leave x = true ∧ W x ∧
      ∃ rM, T rM ∧ P.inv (upd G 0 (gO rM { ph := .run })) m)

variable {io : ι} (hM : (proto (X.lo b V tls) prodOf).Gives (M.env io)) {T : FAssn}
  (hpl : ∀ r, T r → r.Plain) {W : ω → Prop}
  -- the obligation of the wait: `main`, which holds the mutex and read `ready = false`, holds it
  -- again, with a result in `W`
  (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, T rM →
    (proto (X.lo b V tls) prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m → m.current = 0 →
    (G 1).2.ph.hasR = false →
    (proto (X.lo b V tls) prodOf).WP 0
      (wait ((X.lo b V tls).st.ptr.add 4) io (X.lo b V tls).st.ptr) (fun x G' m' d' =>
        d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL', T rM' ∧
          (proto (X.lo b V tls) prodOf).inv (upd G' 0 (gH rM' rL' { ph := .run })) m')
      G m d)

include hM hpl hw

theorem loop_body (s : X.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : loopInv (proto (X.lo b V tls) prodOf) T s G m d) :
    (proto (X.lo b V tls) prodOf).WP 0 ((X.body (X.lo b V tls).st.ptr io).run s)
      (fun r G' m' d' =>
        if X.again r.1 then loopInv (proto (X.lo b V tls) prodOf) T r.2 G' m' d' ∧
          (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : X.σ) => 0) s)
        else X.loopPost (proto (X.lo b V tls) prodOf) T W r G' m' d') G m d := by
  obtain ⟨hc, rM, rL, hT, hi⟩ := h
  rw [X.body_eq, loopOf]
  simp only [X.after_eq]
  fsym [WP.liftMem_pure (projI (Lo := X.lo b V tls) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := X.lo b V tls) (prodOf := prodOf)).wp_tick_plain,
    wp_holdRun (Lo := X.lo b V tls) (prodOf := prodOf), hw,
    wp_unlockRun (Lo := X.lo b V tls) (prodOf := prodOf) M rfl rfl io hM, hpl,
    X.again_rep, X.again_stop, X.again_ret, loopInv, loopPost]

/-- **A receiver**: the producer's 7, or what it makes of the result of a wait that ended it; `main` is
out of the mutex and of the condition, so it can wait again. -/
theorem receive_wp {rM : Res} (hT : T rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (X.lo b V tls) prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto (X.lo b V tls) prodOf).WP 0 (X.receive (X.lo b V tls).st.ptr io)
      (fun r G' m' _ => (r = val 7 ∨ ∃ x, r = out x ∧ leave x = true ∧ W x) ∧ m'.current = 0 ∧
        ∃ rM', T rM' ∧ (proto (X.lo b V tls) prodOf).inv (upd G' 0 (gO rM' { ph := .run })) m')
      G m d := by
  rw [X.receive_eq, receiveOf]
  fsym [WP.liftMem_pure (projI (Lo := X.lo b V tls) (prodOf := prodOf) _ _) rfl,
    wp_lockM (Lo := X.lo b V tls) (prodOf := prodOf) M rfl rfl io hM,
    WP.loop _ _ (loopInv (proto (X.lo b V tls) prodOf) T) (fun _ => 0)
      (X.loopPost (proto (X.lo b V tls) prodOf) T W) (X.loop_body hM hpl hw),
    wp_holdRun (Lo := X.lo b V tls) (prodOf := prodOf), vOf_ready,
    wp_unlockRun (Lo := X.lo b V tls) (prodOf := prodOf) M rfl rfl io hM, hpl,
    loopInv, loopPost, X.k_stop, X.k_ret, readOf, X.fin_ret]

theorem receive_wp' {rM : Res} (hT : T rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (X.lo b V tls) prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto (X.lo b V tls) prodOf).WP 0 (X.receive (X.lo b V tls).st.ptr io)
      (fun r G' m' _ => (r = val 7 ∨ ∃ x, r = out x ∧ leave x = true ∧ W x) ∧ m'.current = 0 ∧
        ∃ rM', T rM' ∧ (proto (X.lo b V tls) prodOf).inv (upd G' 0 (gO rM' { ph := .run })) m')
      G m d := by
  rw [X.receive_eq, receiveOf]
  fsym [WP.liftMem_pure (projI (Lo := X.lo b V tls) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := X.lo b V tls) (prodOf := prodOf)).wp_tick_plain,
    wp_lockM (Lo := X.lo b V tls) (prodOf := prodOf) M rfl rfl io hM,
    WP.loop_on _ _ (loopInv (proto (X.lo b V tls) prodOf) T),
    wp_holdRun (Lo := X.lo b V tls) (prodOf := prodOf), vOf_ready, hw,
    wp_unlockRun (Lo := X.lo b V tls) (prodOf := prodOf) M rfl rfl io hM, hpl,
    X.body_eq, loopOf, X.after_eq, X.again_rep, X.again_stop, X.again_ret,
    loopInv, X.k_stop, X.k_ret, readOf, X.fin_ret]

end ReceiverCode

namespace CancelHandoffCode

attribute [instance] CancelHandoffCode.enc

variable {Tgt ι : Type} (K : CancelHandoffCode Tgt ι) (b : BlockId) (V : FAssn) (io : ι)

/-- The `Box`'s layout of the instance in the block `b`, with the environment `V` of the sync objects
and `main`'s instances of the program's `threadlocal` globals. -/
abbrev lo : Layout := K.X.lo b V (Mem.mainIds K.tls)

/-- The instance's protocol. -/
noncomputable abbrev P : Proto Tgt Gh := proto (K.lo b V) (argProd K.argOf io)

section Walks

variable {b V}
  (hM : ∀ m : Mem, m.Knows V → m.Knows (K.M.env io))
  (hC : ∀ m : Mem, m.Knows V → m.Knows (K.C.env io))
  (hE : ∀ m : Mem, m.Knows V → m.Knows (K.Ev.env io))

/-! ## The producer -/

include hM hC hE

/-- **The producer** with the instances `i`, from its start at `lk` to the end of its `set`. -/
theorem producer_wp (all : Bool) (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    {i : Array (BlockId × BlockId)}
    (hi : (K.P b V io).inv (upd G 1 (gO rp { ph := .lk, tls := i })) m) (_ : m.current = 1) :
    (K.P b V io).WP 1 (K.producer (K.lo b V).st.ptr io all) (fun _ G' m' _ => m'.current = 1 ∧
      (K.P b V io).inv (upd G' 1 (gO rp { ph := .fin, tls := i })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.producer_eq
  have gM : (K.P b V io).Gives (K.M.env io) := fun _ _ h => hM _ (gives h)
  have gC : (K.P b V io).Gives (K.C.env io) := fun _ _ h => hC _ (gives h)
  have gE : (K.P b V io).Gives (K.Ev.env io) := fun _ _ h => hE _ (gives h)
  rw [he, producerOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b V) (prodOf := argProd K.argOf io) _ _) rfl,
    wp_lockP (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.M rfl rfl io gM hp,
    wp_unlockP (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.M rfl rfl io gM hp,
    wp_signal (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.C rfl io gC hp,
    wp_broadcast (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.C rfl io gC hp,
    wp_setPart (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.Ev rfl io gE hp,
    (fitsL (Lo := K.lo b V) (prodOf := argProd K.argOf io)).wp_hold
      (g' := fun r => gH rp r { ph := .v7, tls := i }),
    (fitsL (Lo := K.lo b V) (prodOf := argProd K.argOf io)).wp_hold
      (g' := fun r => gH rp r { ph := .rdy, tls := i }),
    U_storeHeld (Lo := K.lo b V), vOf, Ph.hasV, Ph.hasR, hfin]

/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`, with its
instances of the `threadlocal` globals. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b V io).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b V io).inv G m) :
    (K.P b V io).WP u (K.dispatch tgt) ((K.P b V io).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  obtain ⟨⟨p, v, all⟩, ha, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨rfl, rfl⟩ : v = io ∧ p = (K.lo b V).st.ptr := by
    dsimp only at hp; split at hp
    · exact ⟨‹_›, Option.some.inj hp⟩
    · cases hp
  rw [K.dispatch_eq tgt _ ha]
  exact (fitsL (Lo := K.lo b V) (prodOf := argProd K.argOf v)).wp_withTls rfl K.tls_ok
    (s := fun r i => gO r { ph := .lk, tls := i }) (e := fun r i => gO r { ph := .fin, tls := i })
    (fun _ _ => ⟨nofun, rfl, fun _ => rfl⟩) (fun _ _ => ⟨nofun, rfl, fun _ => rfl⟩)
    (fun _ _ _ ids h => inv_setTls rfl h ids)
    (fun G m d r i hr h hc => K.producer_wp v hM hC hE all G m d hr h hc)
    (fun G m r i h => by
      obtain ⟨_, -, hU⟩ := id h
      have := hU.shape.tls_prod (by rw [upd_self]; rfl)
      rwa [upd_self] at this)
    (fun _ _ _ _ _ _ h => qkid (inv_end h)) hpP
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl

/-! ## `main` -/

section Waits

omit hM hC hE

/-- **The cancelable wait** of every implementation that is ready with every part in `T`. -/
theorem waitCancel_ok {T : FAssn} (cci : CondCancelImpl Tgt ι) (hMc : K.M.c = cci.c)
    (hV : ∀ m : Mem, m.Knows V → m.Knows (cci.cancelEnv io)) (hpl : ∀ r, T r → r.Plain)
    -- it can take a cancel request at `main`'s part, at every state of the protocol
    (hrdy : ∀ G m r, T r → (L (K.lo b V)).part (G 0) = r → m.current = 0 →
      (K.P b V io).inv G m → cci.Ready 0 r m)
    {rM rL : Res} {G : ThreadId → Gh} {m : Mem} {d : Nat} (hT : T rM)
    (hi : (K.P b V io).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (K.P b V io).WP 0 (cci.waitCancelable ((K.lo b V).st.ptr.add 4) io (K.lo b V).st.ptr)
      (fun x G' m' d' => d' < d ∧ m'.current = 0 ∧ (x = .ok () ∨ x = .error "Canceled") ∧
        ∃ rM' rL', T rM' ∧ (K.P b V io).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hx, rL, hi⟩ => ⟨hd, hc, hx, rM, rL, hT, hi⟩)
    (wp_cwaitCancel cci hMc rfl rfl io (fun _ _ h => hV _ (gives h)) (hpl _ hT)
      (fun G m hp hc hi => hrdy G m _ hT hp hc hi) hi hc hr)

/-- **The wait with a timeout** of every implementation that is ready with the clock's state in
`main`'s part, for every timeout with `Ok`. -/
theorem waitTimeout_ok {A : Type} {Ok Expired : A → Prop} (cti : CondTimedImpl Tgt ι Ok Expired)
    (hMc : K.M.c = cti.c) (hV : ∀ m : Mem, m.Knows V → m.Knows (cti.timedEnv io)) {to : A}
    (hto : Ok to)
    (hrdy : ∀ G m r, timed (cti.clock io) r → (L (K.lo b V)).part (G 0) = r → m.current = 0 →
      (K.P b V io).inv G m → cti.Ready 0 r m)
    {rM rL : Res} {G : ThreadId → Gh} {m : Mem} {d : Nat} (hK : timed (cti.clock io) rM)
    (hi : (K.P b V io).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (K.P b V io).WP 0 (cti.waitTimeout ((K.lo b V).st.ptr.add 4) io (K.lo b V).st.ptr to)
      (fun x G' m' d' => d' < d ∧ m'.current = 0 ∧
        (x = .ok () ∨ x = .error "Canceled" ∨ x = .error "Timeout" ∧ Expired to) ∧
        ∃ rM' rL', timed (cti.clock io) rM' ∧
          (K.P b V io).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hx, h⟩ => ⟨hd, hc, hx.imp_right (Or.imp_left And.left), h⟩)
    (wp_cwaitTimeout cti hMc rfl rfl io (fun _ _ h => hV _ (gives h)) hto hK hrdy hi hc hr)

end Waits

omit hC hE

/-- **`receive`**: the producer's 7, or an error that the wait can end with (`W`); `main` is out of the
mutex and of the condition, so it can wait again. -/
theorem receive_wp {T : FAssn} (hpl : ∀ r, T r → r.Plain) {W : Except ErrName Unit → Prop}
    -- the obligation of the wait (`waitCancel_ok`, `waitTimeout_ok`)
    (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, T rM →
      (K.P b V io).inv (upd G 0 (gH rM rL { ph := .run })) m → m.current = 0 →
      (G 1).2.ph.hasR = false →
      (K.P b V io).WP 0 (K.wait ((K.lo b V).st.ptr.add 4) io (K.lo b V).st.ptr) (fun x G' m' d' =>
        d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL', T rM' ∧
          (K.P b V io).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d)
    {rM : Res} (hT : T rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (K.P b V io).inv (upd G 0 (gO rM { ph := .run })) m) :
    (K.P b V io).WP 0 (K.X.receive (K.lo b V).st.ptr io) (fun r G' m' _ =>
      (r = .ok 7 ∨ ∃ e, r = .error e ∧ W (.error e)) ∧ m'.current = 0 ∧
      ∃ rM', T rM' ∧ (K.P b V io).inv (upd G' 0 (gO rM' { ph := .run })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hr, h⟩ => ⟨hr.imp_right fun ⟨x, hx, hl, hW⟩ => by
      cases x with
      | ok _ => cases hl
      | error e => exact ⟨e, hx, hW⟩, h⟩)
    (K.X.receive_wp (fun _ _ h => hM _ (gives h)) hpl hw hT hi)

include hC

/-- **`receiveUncancelable`**: the producer's 7. -/
theorem receiveU_wp {T : FAssn} (hpl : ∀ r, T r → r.Plain) {rM : Res} (hT : T rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (K.P b V io).inv (upd G 0 (gO rM { ph := .run })) m) :
    (K.P b V io).WP 0 (K.XU.receive (K.lo b V).st.ptr io) (fun r G' m' _ =>
      r = 7 ∧ m'.current = 0 ∧
      ∃ rM', T rM' ∧ (K.P b V io).inv (upd G' 0 (gO rM' { ph := .run })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hr, h⟩ => ⟨hr.resolve_right fun ⟨_, _, hl, _⟩ => Bool.noConfusion hl, h⟩)
    (K.XU.receive_wp (W := fun _ => True) (fun _ _ h => hM _ (gives h)) hpl
      (fun hT hi hc hr => WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi⟩ => ⟨hd, hc, trivial, _, rL, hT, hi⟩)
        (wp_cwait K.C K.hC rfl rfl io (fun _ _ h => hC _ (gives h)) (hpl _ hT) hi hc hr)) hT hi)

variable {R : FAssn} {W : Except ErrName Unit → Prop}
  -- the obligation of the wait of `receive` (`waitCancel_ok`, `waitTimeout_ok`)
  (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, timed R rM →
    (K.P b V io).inv (upd G 0 (gH rM rL { ph := .run })) m → m.current = 0 →
    (G 1).2.ph.hasR = false →
    (K.P b V io).WP 0 (K.wait ((K.lo b V).st.ptr.add 4) io (K.lo b V).st.ptr) (fun x G' m' d' =>
      d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL', timed R rM' ∧
        (K.P b V io).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d)

include hE hw

/-- **`main`**, from the start memory of a program with the globals `gs`, which hold the environment
of the sync objects and `R`. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = b) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
    (hR : (Mem.ofGlobals σ₀ gs).Has R) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobalsTls σ₀ gs K.tls)
    (all : Bool) (d : Nat) :
    (K.P b V io).WP 0 (K.main io all) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rK, rG, hrK, hG, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_ownTls hfit hV hR hm₀
  have hpl : (R ⋆ plain) (upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩ 0) := by
    rw [upd_self]; exact sep_plain_intro hrK
  rw [hgs] at hb
  have hts : 0 < m₀.threads.size := by rw [hth]; exact Nat.one_pos
  clear hm₀ hV hR
  have hzB : (Enc.encode K.z).size = 24 := by
    rw [K.z_bytes]; exact ThreadHandoffCode.box0_size K.eb
  obtain ⟨hs, hW, hz, hV', hv, hr⟩ := ThreadHandoffCode.bs0_facts K.eb
  obtain ⟨σ, E, ret, br, k, fin, init, bOf, he, hk, hfin, hbo⟩ := K.main_eq
  have hsw : argProd K.argOf io (K.sw ((K.lo b V).st.ptr, io, all)) = some (K.lo b V).st.ptr := by
    simp only [argProd, K.hsw, Option.bind_some, ↓reduceIte]
  have gE : (K.P b V io).Gives (K.Ev.env io) := fun _ _ h => hE _ (gives h)
  rw [he, mainOf]
  fsym [FTriple.allocStack', inv_of_box_timed (Lo := K.lo b V) (prodOf := argProd K.argOf io)
      (K := R) hG (hs := hs) (hc := ⟨rfl, rfl, rfl, rfl⟩) (hW := hW) (hC := hz) (hV' := hV')
      (hV := hv) (hR := hr) (hIo := fun h => absurd h (by show ¬ (0 = 16); decide)),
    inv_spawn (Lo := K.lo b V) (prodOf := argProd K.argOf io),
    WP.liftMem_pure (projI (Lo := K.lo b V) (prodOf := argProd K.argOf io) _ _) rfl,
    K.receive_wp io hM (fun _ => timed_plain) hw,
    K.receiveU_wp (b := b) io hM hC (T := timed R) (fun _ => timed_plain),
    wp_ewaitRun (Lo := K.lo b V) (prodOf := argProd K.argOf io) K.Ev rfl io gE,
    wp_join (Lo := K.lo b V) (prodOf := argProd K.argOf io), StructLo.BlkOk.freeable,
    StructLo.BlkOk.of_blocks, allConsumed_of_threads, timed_plain, plain_intro, hsw, K.z_bytes, hb,
    hk,
    tailOf, hfin, hbo]

end Walks

/-! ## The results, for every instance -/

section Results

variable {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs) {σ₀ : Placement}
  -- the environment of the sync objects
  {V : FAssn} (hM : ∀ m : Mem, m.Knows V → m.Knows (K.M.env io))
  (hC : ∀ m : Mem, m.Knows V → m.Knows (K.C.env io))
  (hE : ∀ m : Mem, m.Knows V → m.Knows (K.Ev.env io)) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
  {R : FAssn} (hR : (Mem.ofGlobals σ₀ gs).Has R)
  {W : Except ErrName Unit → Prop}
  -- the obligation of the wait of `receive` (`waitCancel_ok`, `waitTimeout_ok`)
  (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, timed R rM →
    (K.P gs.length V io).inv (upd G 0 (gH rM rL { ph := .run })) m → m.current = 0 →
    (G 1).2.ph.hasR = false →
    (K.P gs.length V io).WP 0
      (K.wait ((K.lo gs.length V).st.ptr.add 4) io (K.lo gs.length V).st.ptr) (fun x G' m' d' =>
        d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL', timed R rM' ∧
          (K.P gs.length V io).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d)
  (all : Bool) (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}

include hfit hM hC hE hV hR hw henv

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s first wait ends with
an error. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io all) (Mem.ofGlobalsTls σ₀ gs K.tls)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length V io).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp io hM hC hE) (fun _ _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io hM hC hE hw hfit rfl hV hR rfl all) h
  exact hv

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no illegal call, no panic. -/
theorem run_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env K.dispatch fuel o (K.main io all) (Mem.ofGlobalsTls σ₀ gs K.tls)).run ≠
      some (.error e) :=
  (K.P gs.length V io).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp io hM hC hE) (fun _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io hM hC hE hw hfit rfl hV hR rfl all) he

end Results

end CancelHandoffCode

end Zig.Handoff
