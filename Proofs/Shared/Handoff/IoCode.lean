import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `Io` hand-off, once for every translation and every implementation

`handoff`/`handoffAll` of `examples/sync` as a code structure (`IoHandoffCode`): the program's
generated functions with their unfolding equations over a normal form (`producerOf`, `bodyOf`,
`tailOf`, `mainOf`), and the sync objects the code calls as contracts (`MutexImpl`, `CondImpl`,
`EventImpl`). The walks (`producer_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contracts' rules (through the hand-off's
operations, `Proofs/Shared/Handoff/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the values its `main` stores into the sync
objects with their bytes) and the code equations; it proves nothing about the protocol.

The producer wakes `main` with the condition's `signal` or its `broadcast` (`wake`, `hwake`): the
hand-off's protocol has one waiter, so either gives the wake-up (`Handoff.wp_signal`,
`Handoff.wp_broadcast` from `CondImpl.signal_wp`, `CondImpl.broadcast_wp`).

The `Box`'s layout is `Io`'s (`ioLo`: `io` at 0, the mutex at 16, the condition's state and epoch
at 20 and 24, the event at 28, `v` at 32, `ready` at 36).
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Box`'s layout with an `Io` (module doc), with the translation's `bool` encoding `eb`.
Reducible, so that its `eb` is the code's encoding for `fsym`'s rules. -/
abbrev ioLo (eb : BoolEnc) : Layout where
  size := 40
  align := 8
  io := 16
  mo := 16
  so := 20
  vo := 28
  xo := 32
  ro := 36
  c := 2
  c_ok := by decide
  eb := eb
  ok := by decide
  fits := by decide

namespace IoHandoffCode

variable {Tgt σ E μM μC μE : Type}

/-- The producer in normal form: under the mutex (`lock`, `unlock` at `p + 16`) `v = 7` and
`ready = true` (a `bool` of the encoding `eb`); then the condition's wake-up (`wake`, at `p + 20`)
and the event's `set` (at `p + 28`). The `io` of each call is read from the `Box`. `fin` is the
generated match on the function's exit. -/
def producerOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let pv ← callMC (ptrProject p (·.add 32))
      Zig.store (α := BitVec 32) 4 pv (7 : BitVec 32)
      let pr ← callMC (ptrProject p (·.add 36))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr true)
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (unlock pm io)
      let pc ← callMC (ptrProject p (·.add 20))
      let io ← Zig.load Io 8 p
      let _ ← callC (wake pc io)
      let pe ← callMC (ptrProject p (·.add 28))
      let io ← Zig.load Io 8 p
      let _ ← callC (set pe io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main`'s `ready` loop body in normal form: the loop-entry tick, the load of `ready` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 20` with the mutex
`p + 16`) and a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (io : Io)
    (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let pr ← callMC (ptrProject p (·.add 36))
  let r ← (letI := eb.enc; Zig.load Bool 1 pr)
  if !r then do
    let pc ← callMC (ptrProject p (·.add 20))
    let pm ← callMC (ptrProject p (·.add 16))
    let _ ← callC (wait pc io pm)
    pure rep
  else pure stop

/-- `main` after its loop's end, in normal form: the load of `v`, the mutex's `unlock`, the
event's wait, the join of the producer; the result is `v`. -/
def tailOf (unlock ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (io : Io) (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let pv ← callMC (ptrProject p (·.add 32))
  let v ← Zig.load (BitVec 32) 4 pv
  let pm ← callMC (ptrProject p (·.add 16))
  let _ ← callC (unlock pm io)
  let pe ← callMC (ptrProject p (·.add 28))
  let _ ← callC (ewait pe io)
  let _ ← joinC tid
  pure (ret (.ok v))

/-- `main` in normal form: the `Box` (a stack block; the locals `init` hold its pointer, `bOf`),
the stores of its fields (`zM`, `zC`, `zE`: the sync objects' start values), the spawn of the
producer (`sw`; its failure is the result), the mutex's `lock`, the `ready` loop, then `k`, the
generated match after the loop; the free of the `Box`, and `fin`, the match on the function's
exit. `ready` is a `bool` of the encoding `eb`. -/
def mainOf [Enc μM] [Enc μC] [Enc μE] (eb : BoolEnc) (sw : Ptr → Tgt) (zM : μM) (zC : μC)
    (zE : μE) (lock : Ptr → Io → ConcM Tgt Unit) (body : Io → Ptr → CM Tgt σ E)
    (again : E → Bool)
    (ret : Except ErrName (BitVec 32) → E) (k : Io → Ptr → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr)
    (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pm ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μM) 4 pm zM
      let pc ← callMC (ptrProject (bOf s) (·.add 20))
      Zig.store (α := μC) 4 pc zC
      let pr ← callMC (ptrProject (bOf s) (·.add 36))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr false)
      let pe ← callMC (ptrProject (bOf s) (·.add 28))
      Zig.store (α := μE) 4 pe zE
      let pv ← callMC (ptrProject (bOf s) (·.add 32))
      Zig.store (α := BitVec 32) 4 pv (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let pm ← callMC (ptrProject (bOf s) (·.add 16))
        let _ ← callC (lock pm io)
        let y ← loop (body io (bOf s)) again
        k io (bOf s) tid y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end IoHandoffCode

/-- The `Box`'s sync objects in a translation: the contracts of the functions the code calls and
the values `main` stores into the `Box`. A translation gives them once, for each of its hand-off
programs. -/
structure IoBoxObjs (Tgt : Type) where
  /-- The sync objects the code calls; the mutex's contended value is the layout's. -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  Ev : EventImpl Tgt
  /-- The sync objects ask for nothing in the memory: the hand-off's protocol does not carry an
  environment. -/
  envM : EnvFree M.env := by exact .emp
  envC : EnvFree C.env := by exact .emp
  envE : EnvFree Ev.env := by exact .emp
  /-- The translation's `bool` encoding, of `ready`. -/
  eb : BoolEnc
  hM : (ioLo eb).c = M.c
  hC : (ioLo eb).c = C.c
  /-- The sync objects' start values, which `main` stores: all their bytes are 0. -/
  μM : Type
  μC : Type
  μE : Type
  [encM : Enc μM]
  [encC : Enc μC]
  [encE : Enc μE]
  zM : μM
  zC : μC
  zE : μE
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  zC_bytes : Enc.encode zC = Enc.encode (0 : BitVec 64)
  zE_bytes : Enc.encode zE = Enc.encode (0 : BitVec 32)

/-- The `Io` hand-off's code in a program's generated code (module doc). -/
structure IoHandoffCode (Tgt : Type) extends IoBoxObjs Tgt where
  /-- The producer's spawn target and its reader. -/
  sw : Ptr → Tgt
  prodOf : Tgt → Option Ptr
  hsw : ∀ p, prodOf (sw p) = some p := by intros; rfl
  /-- The producer: its locals and exit, the generated match on its exit, its wake-up. -/
  σp : Type
  [inhp : Inhabited σp]
  Ep : Type
  pret : Ep
  pfin : Ep → ConcM Tgt Unit
  pfin_ret : pfin pret = pure () := by rfl
  wake : Ptr → Io → ConcM Tgt Unit
  hwake : wake = C.signal ∨ wake = C.broadcast
  producer : Ptr → ConcM Tgt Unit
  producer_eq : ∀ p, producer p =
    IoHandoffCode.producerOf (σ := σp) eb M.lock M.unlock wake Ev.set pret pfin p
  /-- The spawn targets: the producer's target runs the producer. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, prodOf tgt = some p → dispatch tgt = (fun _ => ()) <$> producer p
  /-- `main`: its locals (with the `Box`'s pointer) and exits (the return, the loop's end, its
  repeat). -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The `ready` loop's body. -/
  body : Io → Ptr → CM Tgt σ E
  body_eq : ∀ io p, body io p = IoHandoffCode.bodyOf eb C.wait rep stop io p
  /-- The generated match after the loop: at the loop's end, the tail. -/
  k : Io → Ptr → ThreadId → E → CM Tgt σ E
  k_stop : ∀ io p tid, k io p tid stop = IoHandoffCode.tailOf M.unlock Ev.wait ret io p tid := by
    intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io =
    IoHandoffCode.mainOf eb sw zM zC zE M.lock body again ret k fin init bOf io

namespace IoHandoffCode

attribute [instance] IoBoxObjs.encM IoBoxObjs.encC IoBoxObjs.encE IoHandoffCode.inhp
  IoBoxObjs.envM IoBoxObjs.envC IoBoxObjs.envE

variable {Tgt : Type} (K : IoHandoffCode Tgt)

/-! ## The producer -/

/-- **The producer**: from its start at `lk` to its end. -/
theorem producer_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (proto (ioLo K.eb) K.prodOf).inv (upd G 1 (gO rp { ph := .lk })) m) (hc : m.current = 1) :
    (proto (ioLo K.eb) K.prodOf).WP 1 (K.producer sPtr) (fun _ G' m' _ => m'.current = 1 ∧
      (proto (ioLo K.eb) K.prodOf).inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  rw [K.producer_eq, producerOf]
  -- the wake-up is the contract's `signal` or its `broadcast`
  have hw : ∀ (p : Ptr), p = (ioLo K.eb).WS.ptr → ∀ (io : Io) {G : ThreadId → Gh} {m : Mem} {d : Nat},
      (proto (ioLo K.eb) K.prodOf).inv (upd G 1 (gO rp { ph := .sg })) m →
      (proto (ioLo K.eb) K.prodOf).WP 1 (K.wake p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
        (proto (ioLo K.eb) K.prodOf).inv (upd G' 1 (gO rp { ph := .st })) m') G m d := by
    intro p hp' io G m d hi
    obtain h | h := K.hwake <;> rw [h]
    · exact wp_signal K.C hp' io hp hi
    · exact wp_broadcast K.C hp' io hp hi
  fsym [WP.liftMem_pure (projI (Lo := ioLo K.eb) (prodOf := K.prodOf) _ _) rfl,
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_tick_plain,
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_readIo (ioLo K.eb).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht _ hcs => U_rec hu hcs rfl ht (by decide)
        (by show Enc.size Io ≤ 16; decide)),
    wp_lockP (Lo := ioLo K.eb) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ hp,
    wp_unlockP (Lo := ioLo K.eb) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩,
    hw _ rfl ⟨⟩,
    wp_set (Lo := ioLo K.eb) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ hp,
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .v7 }),
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .rdy }),
    U_storeHeld (Lo := ioLo K.eb), vOf, Ph.hasV, Ph.hasR, K.pfin_ret]

/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`, so
`dispatch` runs the producer, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (proto (ioLo K.eb) K.prodOf).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (proto (ioLo K.eb) K.prodOf).inv G m) :
    (proto (ioLo K.eb) K.prodOf).WP u (K.dispatch tgt) ((proto (ioLo K.eb) K.prodOf).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.producer_wp G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hi'

/-! ## `main` -/

/-- The `ready` loop's invariant: `main` holds the mutex at `run`. -/
def loopInv (rM : Res) (_ : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ ∃ rL, (proto (ioLo K.eb) K.prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m

/-- The `ready` loop ends: `main` read `ready = true`. -/
def loopPost (rM : Res) (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop ∧ m.current = 0 ∧
    ∃ rL, (proto (ioLo K.eb) K.prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m ∧
      (G 1).2.ph.hasR = true

theorem loop_body (rM : Res) (hpl : rM.Plain) (io : Io) (s : K.σ) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : K.loopInv rM s G m d) :
    (proto (ioLo K.eb) K.prodOf).WP 0 ((K.body io sPtr).run s) (fun r G' m' d' =>
      if K.again r.1 then K.loopInv rM r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.loopPost rM r G' m' d') G m d := by
  obtain ⟨hc, rL, hi⟩ := h
  rw [K.body_eq, bodyOf]
  -- `ready`: the lock holder's step at `main`'s place (`FLock.Fits.wp_hold`); `false`: the
  -- condition wait
  fsym [WP.liftMem_pure (projI (Lo := ioLo K.eb) (prodOf := K.prodOf) _ _) rfl,
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_tick_plain,
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rM r { ph := .run }),
    U_holdStep (Lo := ioLo K.eb), wp_cwait (Lo := ioLo K.eb) (prodOf := K.prodOf) K.C K.hC rfl rfl io hpl,
    K.again_rep, K.again_stop, loopInv, loopPost]

/-- **`main`**, from the start memory `m₀` of a translation with no globals: the `Box` (block 0, a
stack block in the plain mode, which `main` keeps) and its fields' stores; the protocol's start
with `main`'s part (`inv_of_box`) and the spawn; `lock`, the `ready` loop, `v` (the lock holder's
step, `FLock.Fits.wp_hold`: the producer stored 7, `vOf_ready`), `unlock`, the event wait, the
join of the producer, the free of the `Box`. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    (proto (ioLo K.eb) K.prodOf).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  have hzC : (Enc.encode K.zC).size = 8 := by rw [K.zC_bytes]; decide +kernel
  have hzE : (Enc.encode K.zE).size = 4 := by rw [K.zE_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := ioLo K.eb) (prodOf := K.prodOf), inv_spawn (Lo := ioLo K.eb) (prodOf := K.prodOf),
    WP.liftMem_pure (projI (Lo := ioLo K.eb) (prodOf := K.prodOf) _ _) rfl,
    wp_lockM (Lo := ioLo K.eb) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ _,
    WP.loop _ _ (K.loopInv _) (fun _ => 0) (K.loopPost _) (K.loop_body _ _ ⟨⟩),
    (fitsL (Lo := ioLo K.eb) (prodOf := K.prodOf)).wp_hold (g' := (fun rM r => gH rM r { ph := .run }) _),
    U_holdStep (Lo := ioLo K.eb), vOf_ready,
    wp_unlockM (Lo := ioLo K.eb) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩,
    wp_ewait (Lo := ioLo K.eb) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ _,
    wp_join (Lo := ioLo K.eb) (prodOf := K.prodOf), StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks,
    joinedAll_of_threads, K.hsw, K.b_init, K.zM_bytes, K.zC_bytes, K.zE_bytes, K.k_stop, tailOf,
    K.fin_ret, loopInv, loopPost, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io)

include henv

/-- **The hand-off gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (proto (ioLo K.eb) K.prodOf).run_sound env (Proto.of_available henv)
    K.dispatch G0 K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io) h
  exact hv

/-- **No run of the hand-off gives an error**: no data race, no deadlock at a futex, no
`unreachable`, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (proto (ioLo K.eb) K.prodOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io)

end Results

end IoHandoffCode

end Handoff
end Zig
