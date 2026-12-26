import Proofs.Shared.EventOnce.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The client `once` of a timed event, once for every translation and every implementation

`once` stores a `Box` that is an event, spawns a task that sets it, waits for it with a timeout, reads
whether it is set and joins the task (`event_timed.zig`). The threads share no mutex. `OnceCode` is its
generated code: the names of a translation with their equations over the normal forms `setOf` and
`onceOf`, for the event as its contract (`EventTimedImpl`). `run_spec` and `run_safe` are stated once:
under every schedule the result is 0, 2 or 3 (`Result`), and no schedule gives an error.

- 3: the wait returned, so the event is set, and the read finds it so.
- 2: the wait ended with an error, and the read finds the event set.
- 0: the wait ended with an error, and the read does not find it set.

Not 1: after a wait that returned, the event stays set.

`main` holds what the implementation needs of the waiting thread (`EventTimedImpl.clock`, as a clock's
state) from the program's start (`Mem.Has`) and through its wait (`timed`), and the implementation is
ready with it at every state of the protocol (`Ready`). The task makes its `threadlocal` instances at its
start and frees them at its end (`task_wp`).
-/

namespace Zig.EventOnce

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Zig.Handoff (timed timed_plain)

/-! ## The normal forms -/

section Forms

variable {Tgt ι σ E β : Type}

/-- The task: it sets the event. -/
def setOf [Inhabited σ] (set : Ptr → ι → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr)
    (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (set p io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- The end of `main`: it joins the task `t` and returns its result `rOf`. -/
def joinOf (ret : Except ErrName (BitVec 32) → E) (rOf : σ → BitVec 32) (t : ThreadId) :
    CM Tgt σ E := do
  let _ ← joinC t
  let s ← get
  pure (ret (.ok (rOf s)))

/-- `main` after its wait: 2 more if the event is set. The match on the exit of the block is `k`. -/
def readOf (isSet : Ptr → ConcM Tgt Bool) (rOf : σ → BitVec 32) (setR : BitVec 32 → σ → σ) (br : E)
    (k : ThreadId → E → CM Tgt σ E) (p : Ptr) (t : ThreadId) : CM Tgt σ E := do
  let e ← (do
    let b ← callC (isSet p)
    if b then do
      let s ← get
      let v ← Zig.add false (rOf s) (2 : BitVec 32)
      modify (setR v)
      pure br
    else pure br)
  k t e

/-- `main`: the store, the spawn, and the wait `w`, which gives 1, or 0 after an error. `ok` is what follows
a wait that returned: to the end `br` of the wait's block, in some versions after a read of the empty
payload. The match on the exit of the block is `k`. -/
def onceOf [Enc β] (z : β) (sw : Ptr × ι → Tgt) (w : Ptr → ι → ConcM Tgt (Except ErrName Unit))
    (setR : BitVec 32 → σ → σ) (ret : Except ErrName (BitVec 32) → E)
    (ok : Except ErrName Unit → CM Tgt σ E) (br : E) (k : Ptr → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) (io : ι) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := β) 4 (bOf s) z
      let r ← spawnC (sw (bOf s, io))
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        modify (setR 1)
        let e ← (do
          let r ← callC (w (bOf s) io)
          if isNonErr r then ok r
          else do
            let _ ← callRC (unwrapErr r)
            modify (setR 0)
            pure br)
        k (bOf s) t e) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end Forms

/-- `once` in a program's generated code, for the event `Ev` and the timeout `to` (module doc). -/
structure OnceCode (Tgt ι : Type) {T : Type} {Ok Ends Expired : T → Prop}
    (Ev : EventTimedImpl Tgt ι Ok Ends Expired) (to : T) where
  /-- The task. -/
  setter : Ptr → ι → ConcM Tgt Unit
  setter_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, setter p io = setOf (σ := σ) Ev.set ret fin p io) ∧ fin ret = pure ()
  /-- The task's spawn target and its inverse. -/
  sw : Ptr × ι → Tgt
  argOf : Tgt → Option (Ptr × ι)
  hsw : ∀ a, argOf (sw a) = some a := by intros; rfl
  /-- The program's `threadlocal` globals (`tlsInit`): the task makes and frees its instances. -/
  tls : List (BlockId × Array Byte × Nat) := []
  tls_ok : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size := by nofun
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt a, argOf tgt = some a →
    dispatch tgt = ConcM.withTls tls ((fun _ => ()) <$> setter a.1 a.2)
  /-- The `Box`'s start value: the event unset. -/
  β : Type
  [enc : Enc β]
  z : β
  z_bytes : (Enc.encode z).size = 4 ∧
    writeBytes (Array.replicate 4 Byte.undef) 0 (Enc.encode z) = Enc.encode (0 : BitVec 32) := by
      decide +kernel
  main : ι → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E)
      (ok : Except ErrName Unit → CM Tgt σ E) (br₁ br₂ : E)
      (k₁ : Ptr → ThreadId → E → CM Tgt σ E) (k₂ : ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr)
      (rOf : σ → BitVec 32) (setR : BitVec 32 → σ → σ),
    (∀ io, main io = onceOf (σ := σ) z sw (fun p io => Ev.waitTimeout p io to) setR ret ok br₁ k₁
        fin init bOf io) ∧
      ok (.ok ()) = pure br₁ ∧
      (∀ p t, k₁ p t br₁ = readOf Ev.isSet rOf setR br₂ k₂ p t) ∧
      (∀ t, k₂ t br₂ = joinOf ret rOf t) ∧
      (∀ v, fin (ret v) = pure v) ∧ (∀ p, bOf (init p) = p) ∧ ∀ v s, rOf (setR v s) = v

namespace OnceCode

attribute [instance] OnceCode.enc

variable {Tgt ι T : Type} {Ok Ends Expired : T → Prop} {Ev : EventTimedImpl Tgt ι Ok Ends Expired}
  {to : T} (K : OnceCode Tgt ι Ev to) (io : ι)

open Classical in
/-- The task's `Box`, for a target that captured `main`'s `io`. -/
noncomputable def taskOf (tgt : Tgt) : Option Ptr :=
  (K.argOf tgt).bind fun a => if a.2 = io then some a.1 else none

/-- The instance's protocol. -/
noncomputable abbrev P [TlsSite] : Proto Tgt Gh := proto (K.taskOf io)

section Walks

variable [TlsSite] (hE : (K.P io).Gives (Ev.env io))
include hE

/-! ## The task -/

/-- **The task** with the instances `i`, to the end of its `set`. -/
theorem setter_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    {i : Array (BlockId × BlockId)}
    (hi : (K.P io).inv (upd G u (gO rp { ph := .st, tls := i })) m)
    (_ : m.current = u) : (K.P io).WP u (K.setter sPtr io) (fun _ G' m' _ => m'.current = u ∧
      (K.P io).inv (upd G' u (gO rp { ph := .fin, tls := i })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.setter_eq
  rw [he, setOf]
  fsym [wp_set (taskOf := K.taskOf io) Ev.toEventImpl io hE rfl hp, hfin]

/-- **The task with its `threadlocal` instances**: it makes them (`FLock.Fits.wp_tlsEnter`), runs with
them in its part, and frees them (`wp_tlsExit`). -/
theorem task_wp {u : ThreadId} (hu : 0 < u) (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res}
    (hp : plain rp) (hi : (K.P io).inv (upd G u (gO rp { ph := .st })) m) (hc : m.current = u) :
    (K.P io).WP u (ConcM.withTls K.tls ((fun _ => ()) <$> K.setter sPtr io)) ((K.P io).QKid u)
      G m d := by
  have hF := fitsL (taskOf := K.taskOf io)
  have hend : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {r : Res} {i : Array (BlockId × BlockId)},
      plain r → (K.P io).inv (upd G u (gO r { ph := .fin, tls := i })) m →
      (K.P io).QKid u () G m d := fun hr h =>
    qkid_fin hu ⟨rfl, rfl, rfl, FAssn.Unshared.plain _ hr⟩ (inv_end h)
  have htls := K.tls_ok
  revert htls
  generalize K.tls = tls
  intro htls
  cases tls with
  | nil =>
    exact WP.map (WP.mono (fun _ _ _ _ h => hend hp h.2)
      (K.setter_wp io hE G m d (Res.plain_of hp) hi hc))
  | cons x tls =>
    refine WP.bind (hF.wp_tlsEnter (R := plain) rfl htls (g := gO rp { ph := .st }) (nofun) hp hc hi
      fun ids m₁ r hr hc₁ hi₁ => WP.bind (WP.map (WP.mono (fun _ G₂ m₂ _ h => ?_)
        (K.setter_wp io hE G _ d ?_ (inv_setTls rfl hi₁ ids) hc₁))))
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

/-- **The spawn targets**: a target the protocol admits is the task's on the `Box`. -/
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
  exact K.task_wp v hE hu G _ d hpP
    (by rw [show gO rp { ph := .st } = G u from hgu.symm, upd_same]
        exact fitsL.inv_cur u hi (by rw [hgu]; nofun)) rfl

/-! ## `main` -/

omit hE

/-- **`main`**, from the start memory of a program with the globals `gs`, which hold the environment
of the event and what its wait needs. -/
theorem main_wp (hT : (K.P io).Gives (Ev.timedEnv io)) (hto : Ok to)
    (hrdy : ∀ G m r, timed (Ev.clock io) r → L.part (G 0) = r → m.current = 0 →
      (K.P io).inv G m → Ev.Ready 0 r m)
    {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (htl : Mem.mainIds K.tls = TlsSite.tls) (hV : (Mem.ofGlobals σ₀ gs).Knows StructSite.env)
    (hR : (Mem.ofGlobals σ₀ gs).Has (Ev.clock io)) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobalsTls σ₀ gs K.tls)
    (d : Nat) : (K.P io).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rK, rG, hrK, hG, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_ownTls hfit hV hR hm₀
  have hpl : (Ev.clock io ⋆ plain)
      (upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩ 0) := by
    rw [upd_self]; exact sep_plain_intro hrK
  rw [hgs] at hb
  rw [htl] at hth
  have hts : 0 < m₀.threads.size := by rw [hth]; exact Nat.one_pos
  clear hm₀ hV hR
  obtain ⟨hzB, hz⟩ := K.z_bytes
  have hs : (writeBytes (Array.replicate 4 Byte.undef) 0 (Enc.encode K.z)).size = 4 := by
    rw [hz]; exact LawfulEnc.size_encode _
  obtain ⟨σ, E, ret, ok, br₁, br₂, k₁, k₂, fin, init, bOf, rOf, setR, he, hok, hk₁, hk₂, hfin, hbo,
    hro⟩ := K.main_eq
  have hsw : K.taskOf io (K.sw (sPtr, io)) = some sPtr := by
    simp only [taskOf, K.hsw, Option.bind_some, ↓reduceIte]
  rw [he, onceOf]
  fsym [FTriple.allocStack', inv_of_box_timed (taskOf := K.taskOf io) (K := Ev.clock io) hG (hs := hs)
      (hE := hz),
    inv_spawn (taskOf := K.taskOf io),
    wp_ewaitTimeout (taskOf := K.taskOf io) Ev io hT rfl hto (hrdy := hrdy),
    wp_isSet (taskOf := K.taskOf io) Ev.toEventImpl rfl, wp_join (taskOf := K.taskOf io),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), joinedAll_of_threads,
    timed_plain, plain_intro, hsw, hb, hok, hk₁, hk₂, readOf, joinOf, hfin, hbo, hro, Result]

end Walks

/-! ## The results, for every instance -/

/-- The site of a run from the globals `gs`, with the environment `V` of the event. -/
abbrev site (gs : List (Array Byte × Nat × BlockKind)) (V : FAssn) : TlsSite :=
  { b := gs.length, env := V, tls := Mem.mainIds K.tls }

section Results

variable {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs) {σ₀ : Placement}
  -- the environment of the event
  {V : FAssn} (hE : ∀ m : Mem, m.Knows V → m.Knows (Ev.env io))
  (hT : ∀ m : Mem, m.Knows V → m.Knows (Ev.timedEnv io)) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
  -- what the wait needs of `main`, as the clock's state
  (hR : (Mem.ofGlobals σ₀ gs).Has (Ev.clock io))
  (hrdy : letI := K.site gs V
    ∀ G m r, timed (Ev.clock io) r → L.part (G 0) = r → m.current = 0 →
      (K.P io).inv G m → Ev.Ready 0 r m) (hto : Ok to)

include hfit hE hT hV hR hrdy hto

variable (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}

include henv

/-- **`once` gives 0, 2 or 3 under every schedule** (module doc). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run =
      some (.ok (v, m))) : Result v := by
  letI := K.site gs V
  obtain ⟨_, _, hv, -⟩ := (K.P io).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp io fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io (fun _ _ hi => hT _ (gives hi)) hto hrdy hfit rfl rfl hV hR rfl) h
  exact hv

/-- **No run of `once` gives an error**: no data race, no deadlock, no use of the `Box` after its end, no
panic. -/
theorem run_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run ≠
      some (.error e) :=
  letI := K.site gs V
  (K.P io).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp io fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io (fun _ _ hi => hT _ (gives hi)) hto hrdy hfit rfl rfl hV hR rfl) he

end Results

end OnceCode

end Zig.EventOnce
