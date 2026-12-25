import Proofs.Shared.EventRounds.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The client `twice` of an event, once for every translation and every implementation

`twice` waits on an event, resets it and waits on it again (`event_reuse.zig`): `main` spawns a task
that adds 3 to a value under a mutex and sets the event, waits and reads the value, and does both again.
`TwiceCode` is its generated code: the names of a translation with their equations over the normal
forms `addOf`, `nextOf` and `mainOf`, and the sync objects as their contracts (`MutexImpl`,
`EventImpl`). `run_spec` and `run_safe` are stated once: the result is 36 under every schedule, and no
schedule gives an error.

**The wait of a round** is a parameter (`TwiceCode.wait`) with one obligation (`hw`): when it
returns, the round's task has set the event. `waitPlain` is the event's own wait (`waitPlain_ok`), and
`waitRetry` a wait that can also end with an error, after which `main` waits again without one
(`waitRetry_ok`, for every `EventTimedImpl`).

**What a thread owns.** `main` holds a resource `R` of the program's globals through all its waits
(`timed R`): what an implementation needs of the waiting thread, as a clock's state or a `threadlocal`
variable. `waitRetry_ok` asks that the implementation is ready with it at every state of the protocol
(`Ready`), where the threads' records list their `threadlocal` instances (`Shape.tls_main`). A task
makes its instances at its start and frees them at its end (`task_wp`).
-/

namespace Zig.EventRounds

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Zig.Handoff (timed timed_plain)

/-! ## The normal forms -/

section Forms

variable {Tgt ι σ E β : Type}

/-- A task: it adds 3 to the value under the mutex, then sets the event. -/
def addOf [Inhabited σ] (lock unlock set : Ptr → ι → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 8))
      let v ← Zig.load (BitVec 32) 4 q
      let v ← Zig.add false v (3 : BitVec 32)
      Zig.store (α := BitVec 32) 4 q v
      callC (unlock p io)
      let q ← callMC (ptrProject p (·.add 4))
      callC (set q io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- A round of `main`: its wait `w`, the check that the event is set, and the value under the mutex. -/
def nextOf [Inhabited σ] (lock unlock : Ptr → ι → ConcM Tgt Unit) (isSet : Ptr → ConcM Tgt Bool)
    (asrt : Bool → Result Unit) (w : Ptr → ι → CM Tgt σ Unit) (ret : BitVec 32 → E)
    (fin : E → ConcM Tgt (BitVec 32)) (p : Ptr) (io : ι) : ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      w p io
      let q ← callMC (ptrProject p (·.add 4))
      let b ← callC (isSet q)
      callRC (asrt b)
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 8))
      let v ← Zig.load (BitVec 32) 4 q
      callC (unlock p io)
      pure (ret v)) : CM Tgt σ E) default
  fin e

/-- `main` after its second spawn. -/
def tailOf (next : Ptr → ι → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (io : ι) (x : BitVec 32) (t u : ThreadId) : CM Tgt σ E := do
  let y ← callC (next p io)
  let _ ← joinC t
  let _ ← joinC u
  let a ← Zig.mul false (10 : BitVec 32) x
  let v ← Zig.add false a y
  pure (ret (.ok v))

/-- `main`: the two rounds, with the reset of the event between them. The match on the exit of the
second spawn's block is `k`. -/
def mainOf [Enc β] (z : β) (sw : Ptr × ι → Tgt) (next : Ptr → ι → ConcM Tgt (BitVec 32))
    (reset : Ptr → ConcM Tgt Unit) (isSet : Ptr → ConcM Tgt Bool) (asrt : Bool → Result Unit)
    (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ι → BitVec 32 → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) (io : ι) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 12 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := β) 4 (bOf s) z
      let r ← spawnC (sw (bOf s, io))
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let x ← callC (next (bOf s) io)
        let q ← callMC (ptrProject (bOf s) (·.add 4))
        callC (reset q)
        let q ← callMC (ptrProject (bOf s) (·.add 4))
        let b ← callC (isSet q)
        callRC (asrt (!b))
        let e ← (do
          let r ← spawnC (sw (bOf s, io))
          if isNonErr r then do
            let u ← callRC (unwrapPayload r)
            pure (br u)
          else do
            let _ ← callRC (unwrapErr r)
            let n ← callRC (unwrapErr r)
            let _ ← joinC t
            pure (ret (.error n)))
        k (bOf s) io x t e) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end Forms

/-- `twice` in a program's generated code (module doc). -/
structure TwiceCode (Tgt ι : Type) where
  /-- The mutex and the event the code calls. -/
  M : MutexImpl Tgt ι
  hM : M.c = 2 := by rfl
  Ev : EventImpl Tgt ι
  asrt : Bool → Result Unit
  asrt_true : asrt true = pure () := by rfl
  /-- The wait of a round. -/
  wait : ∀ {σ : Type}, Ptr → ι → CM Tgt σ Unit
  add : Ptr → ι → ConcM Tgt Unit
  add_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, add p io = addOf (σ := σ) M.lock M.unlock Ev.set ret fin p io) ∧ fin ret = pure ()
  next : Ptr → ι → ConcM Tgt (BitVec 32)
  next_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : BitVec 32 → E)
      (fin : E → ConcM Tgt (BitVec 32)),
    (∀ p io, next p io = nextOf (σ := σ) M.lock M.unlock Ev.isSet asrt wait ret fin p io) ∧
      ∀ v, fin (ret v) = pure v
  /-- A task's spawn target and its inverse. -/
  sw : Ptr × ι → Tgt
  argOf : Tgt → Option (Ptr × ι)
  hsw : ∀ a, argOf (sw a) = some a := by intros; rfl
  /-- The program's `threadlocal` globals (`tlsInit`): a task makes and frees its instances. -/
  tls : List (BlockId × Array Byte × Nat) := []
  tls_ok : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size := by nofun
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt a, argOf tgt = some a →
    dispatch tgt = ConcM.withTls tls ((fun _ => ()) <$> add a.1 a.2)
  /-- The struct's start value: 12 bytes, the mutex free, the event unset, the value 0. -/
  β : Type
  [enc : Enc β]
  z : β
  z_bytes : (Enc.encode z).size = 12 ∧
    (writeBytes (Array.replicate 12 Byte.undef) 0 (Enc.encode z)).size = 12 ∧
    (writeBytes (Array.replicate 12 Byte.undef) 0 (Enc.encode z)).extract 0 4 =
      Enc.encode (0 : BitVec 32) ∧
    (writeBytes (Array.replicate 12 Byte.undef) 0 (Enc.encode z)).extract 4 8 =
      Enc.encode (0 : BitVec 32) ∧
    (writeBytes (Array.replicate 12 Byte.undef) 0 (Enc.encode z)).extract 8 12 =
      Enc.encode (0 : BitVec 32) := by decide +kernel
  main : ι → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
      (k : Ptr → ι → BitVec 32 → ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr),
    (∀ io, main io = mainOf (σ := σ) z sw next Ev.reset Ev.isSet asrt ret br k fin init bOf io) ∧
      (∀ p io x t u, k p io x t (br u) = tailOf next ret p io x t u) ∧
      (∀ v, fin (ret v) = pure v) ∧ ∀ p, bOf (init p) = p

namespace TwiceCode

attribute [instance] TwiceCode.enc

variable {Tgt ι : Type} (K : TwiceCode Tgt ι) (io : ι)

open Classical in
/-- A task's struct, for a target that captured `main`'s `io`. -/
noncomputable def taskOf (tgt : Tgt) : Option Ptr :=
  (K.argOf tgt).bind fun a => if a.2 = io then some a.1 else none

/-- The instance's protocol. -/
noncomputable abbrev P [TlsSite] : Proto Tgt Gh := proto (K.taskOf io)

/-! ## The waits -/

/-- The event's own wait. -/
def waitPlain (Ev : EventImpl Tgt ι) {σ : Type} (p : Ptr) (io : ι) : CM Tgt σ Unit := do
  let q ← callMC (ptrProject p (·.add 4))
  callC (Ev.wait q io)

/-- A wait `w` that can end with an error, then the event's own wait. -/
def waitRetry (Ev : EventImpl Tgt ι) (w : Ptr → ι → ConcM Tgt (Except ErrName Unit)) {σ : Type}
    (p : Ptr) (io : ι) : CM Tgt σ Unit := do
  let q ← callMC (ptrProject p (·.add 4))
  let r ← callC (w q io)
  if isNonErr r then pure ()
  else do
    let _ ← callRC (unwrapErr r)
    let q ← callMC (ptrProject p (·.add 4))
    callC (Ev.wait q io)

section Walks

variable [TlsSite] (hM : (K.P io).Gives (K.M.env io)) (hE : (K.P io).Gives (K.Ev.env io))

include hE

theorem waitPlain_ok (R : FAssn) {σ : Type} {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res}
    (hK : timed R rM) {G : ThreadId → Gh} {m : Mem} {d : Nat} (s : σ)
    (hi : (K.P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (K.P io).WP 0 ((waitPlain K.Ev sPtr io).run s) (fun r G' m' _ => r = ((), s) ∧ m'.current = 0 ∧
      ∃ rM', timed R rM' ∧ (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d := by
  have hpl := timed_plain hK
  unfold waitPlain
  fsym [WP.liftMem_pure (projI (taskOf := K.taskOf io) _ _) rfl,
    wp_ewait (taskOf := K.taskOf io) K.Ev io hE rfl hq hpl]

/-- **A wait that can end with an error, then the event's own wait**, for every implementation of the
wait that is ready with `R` in `main`'s part. -/
theorem waitRetry_ok {T : Type} {Ok Ends Expired : T → Prop}
    (eti : EventTimedImpl Tgt ι Ok Ends Expired) (hT : (K.P io).Gives (eti.timedEnv io)) {to : T}
    (hto : Ok to)
    (hrdy : ∀ G m r, timed (eti.clock io) r → L.part (G 0) = r → m.current = 0 →
      (K.P io).inv G m → eti.Ready 0 r m)
    {σ : Type} {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res} (hK : timed (eti.clock io) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (s : σ)
    (hi : (K.P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (K.P io).WP 0 ((waitRetry K.Ev (fun p io => eti.waitTimeout p io to) sPtr io).run s)
      (fun r G' m' _ => r = ((), s) ∧ m'.current = 0 ∧
        ∃ rM', timed (eti.clock io) rM' ∧ (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m')
      G m d := by
  unfold waitRetry
  fsym [WP.liftMem_pure (projI (taskOf := K.taskOf io) _ _) rfl,
    wp_ewaitTimeout (taskOf := K.taskOf io) eti io hT rfl hq hto (hrdy := hrdy),
    wp_ewait (taskOf := K.taskOf io) K.Ev io hE rfl hq, timed_plain]

/-! ## The tasks -/

include hM

set_option maxHeartbeats 800000 in
/-- **A task** (thread 1 or 2) with the instances `i`, from `lk` to the end of its `set`. -/
theorem add_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    {i : Array (BlockId × BlockId)}
    (hi : (K.P io).inv (upd G u (gO rp { ph := .lk, tls := i })) m) (_hu : u = 1 ∨ u = 2)
    (_ : m.current = u) : (K.P io).WP u (K.add sPtr io) (fun _ G' m' _ => m'.current = u ∧
      (K.P io).inv (upd G' u (gO rp { ph := .fin, tls := i })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.add_eq
  rw [he, addOf]
  fsym [WP.liftMem_pure (projI (taskOf := K.taskOf io) _ _) rfl,
    wp_lockT (taskOf := K.taskOf io) K.M K.hM.symm rfl io hM hp,
    wp_unlock (taskOf := K.taskOf io) K.M K.hM.symm rfl io hM _ hp,
    wp_set (taskOf := K.taskOf io) K.Ev io hE rfl hp,
    (fitsL (taskOf := K.taskOf io)).wp_hold (g' := fun r => gH rp r { ph := .hl, tls := i }),
    (fitsL (taskOf := K.taskOf io)).wp_hold (g' := fun r => gH rp r { ph := .un, tls := i }),
    U_hold, cnt1_le, cnt2_le, cnt_un_l, cnt_un_r, cnt_hl, Nat.zero_add, Nat.add_zero, hfin]

/-- **A task with its `threadlocal` instances**: it makes them (`FLock.Fits.wp_tlsEnter`), runs with
them in its part, and frees them (`wp_tlsExit`). -/
theorem task_wp {u : ThreadId} (hu : 0 < u) (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res}
    (hp : plain rp) (hi : (K.P io).inv (upd G u (gO rp { ph := .lk })) m) (hc : m.current = u) :
    (K.P io).WP u (ConcM.withTls K.tls ((fun _ => ()) <$> K.add sPtr io)) ((K.P io).QKid u) G m d := by
  have hF := fitsL (taskOf := K.taskOf io)
  have hend : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {r : Res} {i : Array (BlockId × BlockId)},
      plain r → (K.P io).inv (upd G u (gO r { ph := .fin, tls := i })) m →
      (K.P io).QKid u () G m d := fun hr h =>
    qkid_fin hu ⟨rfl, rfl, rfl, FAssn.Unshared.plain _ hr⟩ (inv_end h)
  have hu12 : u = 1 ∨ u = 2 := task12 hi (by rw [upd_self]; rfl)
  have htls := K.tls_ok
  revert htls
  generalize K.tls = tls
  intro htls
  cases tls with
  | nil =>
    exact WP.map (WP.mono (fun _ _ _ _ h => hend hp h.2)
      (K.add_wp io hM hE G m d (Res.plain_of hp) hi hu12 hc))
  | cons x tls =>
    refine WP.bind (hF.wp_tlsEnter (R := plain) rfl htls (g := gO rp { ph := .lk }) (nofun) hp hc hi
      fun ids m₁ r hr hc₁ hi₁ => WP.bind (WP.map (WP.mono (fun _ G₂ m₂ _ h => ?_)
        (K.add_wp io hM hE G _ d ?_ (inv_setTls rfl hi₁ ids) hu12 hc₁))))
    · obtain ⟨hc₂, hi₂⟩ := h
      have hids : m₂.tlsOf u = ids := by
        obtain ⟨_, -, hU⟩ := id hi₂
        have := hU.shape.tls_task (t := u) (by rw [upd_self]; rfl)
        rwa [upd_self] at this
      exact hF.wp_tlsExit (R := plain) rfl (g := gO r { ph := .fin, tls := ids }) (nofun)
        (by rw [hids]; exact sep_comm (sep_mono_right (fun _ h => h.dying htls) hr)) hc₂ hi₂
        fun m₃ r₃ hr₃ _ hi₃ => hend hr₃ hi₃
    · obtain ⟨r₁, r₂, -, rfl, h, -⟩ := hr
      exact (Res.plain_of h).rsum_left r₂

/-- **The spawn targets**: a target the protocol admits is a task's on the struct. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P io).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P io).inv G m) :
    (K.P io).WP u (K.dispatch tgt) ((K.P io).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  obtain ⟨⟨p, v⟩, ha, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨rfl, rfl⟩ : v = io ∧ p = sPtr := by
    dsimp only at hp; split at hp
    · exact ⟨‹_›, Option.some.inj hp⟩
    · cases hp
  rw [K.dispatch_eq tgt _ ha]
  exact K.task_wp v hM hE hu G _ d hpP
    (by rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
        exact fitsL.inv_cur u hi (by rw [hgu]; nofun)) rfl

/-! ## `main` -/

variable {R : FAssn}
  -- the obligation of a round's wait: `main`, whose part has `R`, comes back with `R`, and the
  -- round's task has set the event
  (hw : ∀ {σ : Type} {q₀ q₁ : Ph}, Waits q₀ q₁ → ∀ {rM : Res}, timed R rM →
    ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} (s : σ),
    (K.P io).inv (upd G 0 (gO rM { ph := q₀ })) m →
    (K.P io).WP 0 ((K.wait sPtr io).run s) (fun r G' m' _ => r = ((), s) ∧ m'.current = 0 ∧
      ∃ rM', timed R rM' ∧ (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d)

omit hE
include hw

/-- **A round of `main`**: it waits for the round's task and reads the value. -/
theorem next_wp {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res} (hK : timed R rM) {G : ThreadId → Gh}
    {m : Mem} {d : Nat} (hi : (K.P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (K.P io).WP 0 (K.next sPtr io) (fun r G' m' _ => r = BitVec.ofNat 32 q₁.val ∧ m'.current = 0 ∧
      ∃ rM', timed R rM' ∧ (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.next_eq
  have ha : AfterWait q₁ := hq.imp (·.2) (·.2)
  have hl : q₁ ≠ .hl := by rcases ha with rfl | rfl <;> decide
  rw [he, nextOf, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
  clear he
  refine WP.bind (WP.mono (fun x G₁ m₁ d₁ h => ?_) (hw hq hK default hi))
  obtain ⟨rfl, hc, rM', hK', hi'⟩ := h
  clear hw hi hK
  have hpl := timed_plain hK'
  refine WP.mono (Q := fun r G' m' _ => r = BitVec.ofNat 32 q₁.val ∧ m'.current = 0 ∧
    (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m')
    (fun _ _ _ _ h => ⟨h.1, h.2.1, rM', hK', h.2.2⟩) ?_
  clear hK'
  fsym [WP.liftMem_pure (projI (taskOf := K.taskOf io) _ _) rfl,
    wp_isSetT (taskOf := K.taskOf io) K.Ev rfl ha, K.asrt_true,
    wp_lockM (taskOf := K.taskOf io) K.M K.hM.symm rfl io hM ha hpl,
    wp_unlock (taskOf := K.taskOf io) K.M K.hM.symm rfl io hM hl hpl,
    (fitsL (taskOf := K.taskOf io)).wp_hold (g' := fun r => gH rM' r { ph := q₁ }), U_hold, hfin]

set_option maxHeartbeats 1600000 in
/-- **`main`**, from the start memory of a program with the globals `gs`, which hold the environment
of the sync objects and `R`. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (htl : Mem.mainIds K.tls = TlsSite.tls) (hV : (Mem.ofGlobals σ₀ gs).Knows StructSite.env)
    (hR : (Mem.ofGlobals σ₀ gs).Has R) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobalsTls σ₀ gs K.tls)
    (d : Nat) : (K.P io).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rK, rG, hrK, hG, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_ownTls hfit hV hR hm₀
  have hpl : (R ⋆ plain) (upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩ 0) := by
    rw [upd_self]; exact sep_plain_intro hrK
  rw [hgs] at hb
  rw [htl] at hth
  have hts : 0 < m₀.threads.size := by rw [hth]; exact Nat.one_pos
  clear hm₀ hV hR
  obtain ⟨hzB, hs, hz0, hz1, hz2⟩ := K.z_bytes
  obtain ⟨σ, E, ret, br, k, fin, init, bOf, he, hk, hfin, hbo⟩ := K.main_eq
  have hsw : K.taskOf io (K.sw (sPtr, io)) = some sPtr := by
    simp only [taskOf, K.hsw, Option.bind_some, ↓reduceIte]
  rw [he, mainOf]
  fsym [FTriple.allocStack', inv_of_box_timed (taskOf := K.taskOf io) (K := R) hG (hs := hs)
      (hM := hz0) (hE := hz1) (hN := hz2),
    inv_spawn1 (taskOf := K.taskOf io), inv_spawn2 (taskOf := K.taskOf io),
    WP.liftMem_pure (projI (taskOf := K.taskOf io) _ _) rfl,
    K.next_wp io hM hw (.inl ⟨rfl, rfl⟩), K.next_wp io hM hw (.inr ⟨rfl, rfl⟩), Ph.val,
    wp_reset (taskOf := K.taskOf io) K.Ev rfl, wp_isSetF (taskOf := K.taskOf io) K.Ev rfl,
    K.asrt_true, wp_join1 (taskOf := K.taskOf io), wp_join2 (taskOf := K.taskOf io),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), joinedAll_of_threads,
    timed_plain, plain_intro, hsw, hb, hk, tailOf, hfin, hbo]

end Walks

/-! ## The results, for every instance -/

/-- The site of a run from the globals `gs`, with the environment `V` of the sync objects. -/
abbrev site (gs : List (Array Byte × Nat × BlockKind)) (V : FAssn) : TlsSite :=
  { b := gs.length, env := V, tls := Mem.mainIds K.tls }

section Results

variable {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs) {σ₀ : Placement}
  -- the environment of the sync objects
  {V : FAssn} (hM : ∀ m : Mem, m.Knows V → m.Knows (K.M.env io))
  (hE : ∀ m : Mem, m.Knows V → m.Knows (K.Ev.env io)) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
  {R : FAssn} (hR : (Mem.ofGlobals σ₀ gs).Has R)
  -- the obligation of a round's wait (as in the walks)
  (hw : letI := K.site gs V
    ∀ {σ : Type} {q₀ q₁ : Ph}, Waits q₀ q₁ → ∀ {rM : Res}, timed R rM →
    ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} (s : σ),
    (K.P io).inv (upd G 0 (gO rM { ph := q₀ })) m →
    (K.P io).WP 0 ((K.wait sPtr io).run s) (fun r G' m' _ => r = ((), s) ∧ m'.current = 0 ∧
      ∃ rM', timed R rM' ∧ (K.P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d)

include hfit hM hE hV hR hw

variable (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}

include henv

/-- **`twice` gives 36 under every schedule**: the first wait returned after the first task's store,
the second after both. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run =
      some (.ok (v, m))) : v = .ok 36 := by
  letI := K.site gs V
  obtain ⟨_, _, hv, -⟩ := (K.P io).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp io (fun _ _ hi => hM _ (gives hi)) fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io (fun _ _ hi => hM _ (gives hi)) hw hfit rfl rfl hV hR rfl) h
  exact hv

/-- **No run of `twice` gives an error**: no data race, no deadlock, no failed assertion, no panic. -/
theorem run_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run ≠
      some (.error e) :=
  letI := K.site gs V
  (K.P io).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp io (fun _ _ hi => hM _ (gives hi)) fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io (fun _ _ hi => hM _ (gives hi)) hw hfit rfl rfl hV hR rfl) he

end Results

end TwiceCode

end Zig.EventRounds
