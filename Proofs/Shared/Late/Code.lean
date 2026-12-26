import Proofs.Shared.Late.Ops
import ZigLean.Sep.Sync.ForkJoinFirst

/-!
# The client `late`, once for every translation and every implementation

`late` (`tests/roadmap/cond-late/cond_late.zig`) uses a mutex and a condition that start after a join:
`main` spawns a helper that gives the first value and joins it, and stores the `Box` only then. A
bystander may sleep at an event of the `Box` while `main` and a producer use the condition. `LateCode` is
the generated code: a translation's names with their equations over the normal forms (`byOf`, `prodOf`,
`bodyOf`, `mainOf`), and the sync objects as their contracts (`MutexImpl`, `CondImpl`, `EventImpl`).
`run_spec` and `run_safe` are stated once: the result is 7 under every schedule, and no schedule gives an
error.

**Two protocols.** Until the join there is no `Box`, so no lock and no condition: the first phase is
`ForkJoin.first` with the helper's contract (`Seed`), and what `main` runs after the join is walked
under the protocol of the lock and the condition (`Late.proto`), which starts at `main`'s stores
(`inv_of_box`). `phased` is the protocol of the whole program.
-/

namespace Zig.Late

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Zig.Handoff (Layout timed timed_plain)

/-! ## The normal forms -/

section Forms

variable {Tgt ι σ E μM μC μE : Type}

/-- The bystander: it waits on the event. -/
def byOf [Inhabited σ] (ewait : Ptr → ι → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let q ← callMC (ptrProject p (·.add 12))
      callC (ewait q io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- The producer: under the mutex it adds 4 to `v` and stores `ready`; then it signals. -/
def prodOf [Inhabited σ] (eb : BoolEnc) (lock unlock signal : Ptr → ι → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 16))
      let v ← Zig.load (BitVec 32) 4 q
      let v ← Zig.add false v (4 : BitVec 32)
      Zig.store (α := BitVec 32) 4 q v
      let q ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 q true)
      callC (unlock p io)
      let q ← callMC (ptrProject p (·.add 4))
      callC (signal q io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- The body of `main`'s loop: while `ready` is false, the condition's wait. -/
def bodyOf (eb : BoolEnc) (wait : Ptr → ι → Ptr → ConcM Tgt Unit) (rep stop : E) (io : ι)
    (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let q ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 q)
  if !r then do
    let q ← callMC (ptrProject p (·.add 4))
    callC (wait q io p)
    pure rep
  else pure stop

/-- `main` after its loop: it reads `v`, sets the event and joins the bystander `t` and the producer
`u`. -/
def tailOf (unlock set : Ptr → ι → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (io : ι) (t u : ThreadId) : CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 q
  callC (unlock p io)
  let q ← callMC (ptrProject p (·.add 12))
  callC (set q io)
  let _ ← joinC t
  let _ ← joinC u
  pure (ret (.ok v))

/-- `main` after its join of the helper: it stores the `Box`, whose `v` is the seed's value, and spawns
the bystander and the producer. The match on the exit of the second spawn's block is `k`. -/
def restOf [Enc μM] [Enc μC] [Enc μE] (eb : BoolEnc) (zM : μM) (zC : μC) (zE : μE)
    (swB swP : Ptr × ι → Tgt) (set : Ptr → ι → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ι → ThreadId → E → CM Tgt σ E) (bOf : σ → Ptr) (io : ι) (s : Ptr) : CM Tgt σ E := do
  let p ← pure (bOf (← get))
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 s
  Zig.store (α := BitVec 32) 4 q v
  Zig.store (α := μM) 4 p zM
  let q ← callMC (ptrProject p (·.add 4))
  Zig.store (α := μC) 4 q zC
  let q ← callMC (ptrProject p (·.add 12))
  Zig.store (α := μE) 4 q zE
  let q ← callMC (ptrProject p (·.add 20))
  (letI := eb.enc; Zig.store (α := Bool) 1 q false)
  let r ← spawnC (swB (p, io))
  match r with
  | .error _ => do
    let n ← callRC (unwrapErr r)
    pure (ret (.error n))
  | .ok t => do
    let e ← (do
      let r ← spawnC (swP (p, io))
      if isNonErr r then do
        let u ← callRC (unwrapPayload r)
        pure (br u)
      else do
        let _ ← callRC (unwrapErr r)
        let n ← callRC (unwrapErr r)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        let _ ← joinC t
        pure (ret (.error n)))
    k p io t e

/-- `main`: the helper's spawn and join, then `rest`. -/
def mainOf (swH : Ptr → Tgt) (ret : Except ErrName (BitVec 32) → E) (rest : Ptr → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → σ) (sOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let s2 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← pure (sOf (← get))
      Zig.store (α := BitVec 32) 4 s (0 : BitVec 32)
      let r ← spawnC (swH s)
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let _ ← joinC t
        rest s) : CM Tgt σ E) (init s1 s2)
  Zig.free s2
  Zig.free s1
  fin e

end Forms

/-- `late` in a program's generated code (module doc). -/
structure LateCode (Tgt ι : Type) where
  /-- The mutex, the condition and the event the code calls. -/
  M : MutexImpl Tgt ι
  hM : M.c = 2 := by rfl
  C : CondImpl Tgt ι
  hC : C.c = 2 := by rfl
  Ev : EventImpl Tgt ι
  /-- The translation's `bool` encoding, of `ready`. -/
  eb : BoolEnc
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
  /-- The spawn targets and their inverse: the helper's has the seed's pointer; the bystander's (`false`)
  and the producer's (`true`) have the `Box`'s and the `io`. -/
  swH : Ptr → Tgt
  swB : Ptr × ι → Tgt
  swP : Ptr × ι → Tgt
  argOf : Tgt → Ptr ⊕ Bool × Ptr × ι
  hswH : ∀ p, argOf (swH p) = .inl p := by intros; rfl
  hswB : ∀ a, argOf (swB a) = .inr (false, a) := by intros; rfl
  hswP : ∀ a, argOf (swP a) = .inr (true, a) := by intros; rfl
  by_ : Ptr → ι → ConcM Tgt Unit
  by_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, by_ p io = byOf (σ := σ) Ev.wait ret fin p io) ∧ fin ret = pure ()
  prod : Ptr → ι → ConcM Tgt Unit
  prod_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, prod p io = prodOf (σ := σ) eb M.lock M.unlock C.signal ret fin p io) ∧
      fin ret = pure ()
  dispatch : Tgt → ConcM Tgt Unit
  /-- The helper stores 3 into the seed. -/
  dispatch_helper : ∀ tgt p, argOf tgt = .inl p →
    dispatch tgt = discard (ConcM.liftMem (store (α := BitVec 32) 4 p 3))
  dispatch_kid : ∀ tgt b p io, argOf tgt = .inr (b, p, io) →
    dispatch tgt = discard (if b then prod p io else by_ p io)
  main : ι → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E) (rep stop : E)
      (again : E → Bool) (body : ι → Ptr → CM Tgt σ E)
      (k : Ptr → ι → ThreadId → E → CM Tgt σ E) (k₂ : Ptr → ι → ThreadId → ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → σ) (sOf bOf : σ → Ptr),
    (∀ io, main io = mainOf swH ret (restOf eb zM zC zE swB swP Ev.set ret br k bOf io) fin init
      sOf) ∧
      (∀ p io t u, k p io t (br u) = (do
        callC (M.lock p io)
        let e ← loop (body io p) again
        k₂ p io t u e)) ∧
      (∀ io p, body io p = bodyOf eb C.wait rep stop io p) ∧
      (∀ p io t u, k₂ p io t u stop = tailOf M.unlock Ev.set ret p io t u) ∧
      again rep = true ∧ again stop = false ∧ (∀ v, fin (ret v) = pure v) ∧
      ∀ p q, sOf (init p q) = p ∧ bOf (init p q) = q

namespace LateCode

attribute [instance] LateCode.encM LateCode.encC LateCode.encE

variable {Tgt ι : Type} (K : LateCode Tgt ι) (io : ι)

/-- The `Box`'s layout (no `io`; the mutex at 0, the condition at 4, the event at 12, `v` at 16, `ready`
at 20) in the block `b`, for sync objects with the environment `env`. Reducible, so that its `eb` is the
code's encoding for `fsym`'s rules. -/
abbrev lo (b : BlockId) (env : FAssn) : Layout where
  b := b
  env := env
  size := 24
  align := 4
  io := 0
  mo := 0
  so := 4
  vo := 12
  xo := 16
  ro := 20
  c := 2
  c_ok := by decide
  eb := K.eb
  ok := by decide
  fits := by decide

open Classical in
/-- The `Box` of a bystander or a producer, for a target that captured `main`'s `io`. -/
noncomputable def kidOf (tgt : Tgt) : Option (Bool × Ptr) :=
  match K.argOf tgt with
  | .inl _ => none
  | .inr (b, p, v) => if v = io then some (b, p) else none

/-- The helper's contract: it gets the seed and gives it back with 3. -/
def Seed (tgt : Tgt) (B R : FAssn) : Prop :=
  ∃ p, K.argOf tgt = .inl p ∧ B = up (pts p 4 (0 : BitVec 32)) ∧ R = up (pts p 4 (3 : BitVec 32))

variable (b : BlockId) (V : FAssn)

/-- The protocol from `main`'s stores into the `Box` on. -/
noncomputable abbrev P₂ : Proto Tgt Gh := proto (K.lo b V) (K.kidOf io)

/-- The protocol of the whole program. -/
noncomputable abbrev P : Proto Tgt (Phased ForkJoin.FG Gh) :=
  phased (ForkJoin.first K.Seed) (K.P₂ io b V) gN gE

/-! ## The threads -/

section Kids

variable {b V} (hM : (K.P₂ io b V).Gives (K.M.env io)) (hC : (K.P₂ io b V).Gives (K.C.env io))
  (hE : (K.P₂ io b V).Gives (K.Ev.env io))

include hE in
/-- **The bystander**, thread 2, from its start to its end. -/
theorem by_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (K.P₂ io b V).inv (upd G 2 (gO rp { ph := .bw })) m) (_ : m.current = 2) :
    (K.P₂ io b V).WP 2 (K.by_ (K.lo b V).st.ptr io) (fun _ G' m' _ => m'.current = 2 ∧
      (K.P₂ io b V).inv (upd G' 2 (⟨.gone, rp, rnil⟩, { ph := .bf })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.by_eq
  rw [he, byOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b V) (kidOf := K.kidOf io) _ _) rfl,
    wp_ewait (Lo := K.lo b V) (kidOf := K.kidOf io) K.Ev rfl io hE hp, hfin]

include hM hC in
/-- **The producer**, thread 3, from its start to its end. -/
theorem prod_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (K.P₂ io b V).inv (upd G 3 (gO rp { ph := .lk })) m) (_ : m.current = 3) :
    (K.P₂ io b V).WP 3 (K.prod (K.lo b V).st.ptr io) (fun _ G' m' _ => m'.current = 3 ∧
      (K.P₂ io b V).inv (upd G' 3 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  obtain ⟨σ, E, _, ret, fin, he, hfin⟩ := K.prod_eq
  rw [he, prodOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b V) (kidOf := K.kidOf io) _ _) rfl,
    wp_lockP (Lo := K.lo b V) (kidOf := K.kidOf io) K.M K.hM.symm rfl io hM hp,
    wp_unlockP (Lo := K.lo b V) (kidOf := K.kidOf io) K.M K.hM.symm rfl io hM hp,
    wp_signal (Lo := K.lo b V) (kidOf := K.kidOf io) K.C rfl io hC hp,
    wp_holdProd (Lo := K.lo b V) (kidOf := K.kidOf io) .hl .hl (.inl rfl) (.inl rfl)
      (x := load (BitVec 32) 4 _),
    wp_holdProd (Lo := K.lo b V) (kidOf := K.kidOf io) .hl .v7 (.inl rfl) (.inr (.inl rfl)),
    wp_holdProd (Lo := K.lo b V) (kidOf := K.kidOf io) .v7 .rdy (.inr rfl) (.inr (.inr rfl)),
    vOf, Ph.hasV, Ph.hasR, hfin]

include hM hC hE in
/-- **The spawn targets of the second phase**: a target its protocol admits is the bystander's or the
producer's on the `Box`. -/
theorem kid_wp (tgt : Tgt) (g : Gh) (hg : (K.P₂ io b V).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P₂ io b V).inv G m) :
    (K.P₂ io b V).WP u (K.dispatch tgt) ((K.P₂ io b V).QKid u) G { m with current := u } d := by
  obtain ⟨c, hk, rp, hpP, rfl⟩ := hg
  have hk : K.kidOf io tgt = some (c, (K.lo b V).st.ptr) := hk
  have ha : K.argOf tgt = .inr (c, (K.lo b V).st.ptr, io) := by
    unfold kidOf at hk
    split at hk
    · cases hk
    · rename_i h
      split at hk
      · rename_i hv; cases hk; rw [h, hv]
      · cases hk
  have hsh : (G u).2.ph = if c then .lk else .bw := by rw [hgu]
  have hi' : (K.P₂ io b V).inv (upd G u (gO rp { ph := if c then .lk else .bw }))
      { m with current := u } := by
    rw [show gO rp _ = G u from hgu.symm, upd_same]
    exact fitsL.inv_cur u hi (by rw [hgu]; nofun)
  obtain ⟨rX, -, hU⟩ := hi
  rw [K.dispatch_kid tgt _ _ _ ha]
  cases c with
  | false =>
    obtain rfl : u = 2 := hU.shape.by2 (u := u) (by show (G u).2.ph.isBy = true; rw [hsh]; rfl)
    refine WP.map (WP.mono ?_ (K.by_wp io hE G _ d (Res.plain_of hpP) hi' rfl))
    rintro _ G' m' _ ⟨-, h⟩
    exact qkid (.inl rfl) hpP h
  | true =>
    obtain rfl : u = 3 := hU.shape.prod (u := u) (by show (G u).2.ph.isProd = true; rw [hsh]; rfl)
    refine WP.map (WP.mono ?_ (K.prod_wp io hM hC G _ d (Res.plain_of hpP) hi' rfl))
    rintro _ G' m' _ ⟨-, h⟩
    exact qkid (.inr rfl) hpP h

/-- **The helper's body** keeps its contract, and makes no atomic location and no waiter. -/
theorem helper_ok (tgt : Tgt) (B R : FAssn) (h : K.Seed tgt B R) :
    ∃ (α : Type) (x : MemM α), K.dispatch tgt = discard (ConcM.liftMem x) ∧
      FTTriple B x (fun _ => R) ∧ ∀ m a m', (x.run m).run = some (.ok (a, m')) →
        m'.atomics = m.atomics ∧ m'.waiters = m.waiters := by
  obtain ⟨p, ha, rfl, rfl⟩ := h
  exact ⟨_, _, K.dispatch_helper _ _ ha, by fsym, fun _ _ _ h =>
    have h := store_runFacts h; ⟨h.1, h.2.1⟩⟩

include hM hC hE in
/-- **Every spawn target**, in the phase in which it starts. -/
theorem dispatch_wp : ∀ (tgt : Tgt) (g : Phased ForkJoin.FG Gh), (K.P io b V).init tgt g →
    ∀ (u : ThreadId) (G : ThreadId → Phased ForkJoin.FG Gh) (m : Mem) (d : Nat), 0 < u → G u = g →
    (K.P io b V).inv G m →
    (K.P io b V).WP u (K.dispatch tgt) ((K.P io b V).QKid u) G { m with current := u } d :=
  phased_kid rfl (fun _ _ _ => rfl) rfl fin_gE rfl rfl (ForkJoin.first_kid K.helper_ok) (K.kid_wp io hM hC hE)

end Kids

/-! ## `main` -/

/-- `main`'s post: `late` returns 7, and every thread is joined. -/
def QM {γ : Type} : Except ErrName (BitVec 32) → (ThreadId → γ) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 7 ∧ allConsumed m

/-- The loop's invariant: `main` holds the mutex at `run`. -/
def loopInv {σ : Type} (rM : Res) (_ : σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ ∃ rL, (K.P₂ io b V).inv (upd G 0 (gH rM rL { ph := .run })) m

/-- The loop ends: `main` read `ready = true`. -/
def loopPost {σ E : Type} (stop : E) (rM : Res) (r : E × σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = stop ∧ m.current = 0 ∧
    ∃ rL, (K.P₂ io b V).inv (upd G 0 (gH rM rL { ph := .run })) m ∧ (G 3).2.ph.hasR = true

section Main

variable {b V} (hM : (K.P₂ io b V).Gives (K.M.env io)) (hC : (K.P₂ io b V).Gives (K.C.env io))
  (hE : (K.P₂ io b V).Gives (K.Ev.env io))

include hC in
theorem loop_body {σ E : Type} {rep stop : E} {again : E → Bool} (har : again rep = true)
    (has : again stop = false) (rM : Res) (hpl : rM.Plain) (s : σ) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : K.loopInv io b V rM s G m d) :
    (K.P₂ io b V).WP 0 ((bodyOf K.eb K.C.wait rep stop io (K.lo b V).st.ptr).run s)
      (fun r G' m' d' => if again r.1 then K.loopInv io b V rM r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : σ) => 0) s)
      else K.loopPost io b V stop rM r G' m' d') G m d := by
  obtain ⟨hc, rL, hi⟩ := h
  rw [bodyOf]
  -- `ready`: the lock holder's step (`wp_holdRun`); `false`: the condition's wait
  fsym [WP.liftMem_pure (projI (Lo := K.lo b V) (kidOf := K.kidOf io) _ _) rfl,
    (fitsL (Lo := K.lo b V) (kidOf := K.kidOf io)).wp_tick_plain,
    wp_holdRun (Lo := K.lo b V) (kidOf := K.kidOf io),
    wp_cwait (Lo := K.lo b V) (kidOf := K.kidOf io) K.C K.hC.symm rfl rfl io hC hpl,
    har, has, loopInv, loopPost]

include hM hC hE in
set_option maxHeartbeats 3200000 in
/-- **`main` after its join of the helper**, from the first phase's state: the part `r` has the `Box`'s and
the seed's blocks, and the environment `V` that the first phase kept for `main`. This code runs under the
second protocol (`ForkJoin.first_rest`), which starts after `main`'s stores into the `Box`
(`inv_of_box`). -/
theorem rest_wp {σ E : Type} {ret : Except ErrName (BitVec 32) → E} {br : ThreadId → E} {rep stop : E}
    {again : E → Bool} {body : ι → Ptr → CM Tgt σ E} {k : Ptr → ι → ThreadId → E → CM Tgt σ E}
    {k₂ : Ptr → ι → ThreadId → ThreadId → E → CM Tgt σ E} {bOf : σ → Ptr}
    (hk : ∀ p io t u, k p io t (br u) = (do
        callC (K.M.lock p io)
        let e ← loop (body io p) again
        k₂ p io t u e))
    (hbody : ∀ io p, body io p = bodyOf K.eb K.C.wait rep stop io p)
    (hk₂ : ∀ p io t u, k₂ p io t u stop = tailOf K.M.unlock K.Ev.set ret p io t u)
    (har : again rep = true) (has : again stop = false) {s : σ} (hs : bOf s = (K.lo b V).st.ptr)
    {b₀ : BlockId} {A : Nat} (hA : A % 4 = 0)
    {G : ThreadId → Phased ForkJoin.FG Gh} {r : Res} {m : Mem} (d : Nat)
    (hi : ForkJoin.First K.Seed G r [] [1] m) (hcur : m.current = 0)
    (hr : (((up (bytesAt (K.lo b V).st.ptr A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack) ⋆
      up (pts ⟨some b₀, 0⟩ 4 (3 : BitVec 32)) ⋆ bext b₀ 4 .stack) ⋆ (Backdrop V ⋆ plain)) r) :
    (K.P io b V).WP 0 ((restOf K.eb K.zM K.zC K.zE K.swB K.swP K.Ev.set ret br k bOf io
      ⟨some b₀, 0⟩).run s) (fun a _ m' _ => a.1 = ret (.ok 7) ∧ Done [b, b₀] m') G m d := by
  obtain ⟨ho₀, hat, hq, h0, hS, hall⟩ := hi.facts
  have h1 := hS 1 (List.mem_singleton_self _)
  have h2 : m.threads.size = 2 := by
    have h := (Array.getElem?_eq_some_iff.mp h1).1
    refine Nat.le_antisymm (Nat.le_of_not_lt fun h' => ?_) h
    exact absurd (List.mem_singleton.mp (hall 2 (by decide) h')) (by decide)
  obtain ⟨rG, hG, ho⟩ := ForkJoin.know_rest (t := 0) (E := V) ho₀ (by rw [h2]; decide) (by
    rw [upd_self]
    rw [sep_left_comm_eq] at hr
    exact sep_mono_right (fun _ _ => trivial) hr)
  refine WP.mono (fun _ _ _ _ ⟨_, h⟩ => h) (ForkJoin.first_rest fin_gE rfl hi fun G₂ hG₂ => ?_)
  rw [h2] at hG₂
  replace hG₂ : ∀ g, upd G₂ 0 g = upd G0 0 g := hG₂
  replace hr := (congrArg _ (upd_self (fun _ => rnil) 0 r)).mpr hr
  clear hi hall hS ho₀
  have hsB : K.kidOf io (K.swB ((K.lo b V).st.ptr, io)) = some (false, (K.lo b V).st.ptr) := by
    simp only [kidOf, K.hswB, ↓reduceIte]
  have hsP : K.kidOf io (K.swP ((K.lo b V).st.ptr, io)) = some (true, (K.lo b V).st.ptr) := by
    simp only [kidOf, K.hswP, ↓reduceIte]
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  have hzC : (Enc.encode K.zC).size = 8 := by rw [K.zC_bytes]; decide +kernel
  have hzE : (Enc.encode K.zE).size = 4 := by rw [K.zE_bytes]; decide +kernel
  have htd : ∀ {rM : Res}, timed (bext b₀ 4 .stack) rM → (bext b₀ 4 .stack ⋆ fun _ => True) rM :=
    sep_mono_right (fun _ _ => trivial)
  unfold restOf
  fsym [inv_of_box (Lo := K.lo b V) (kidOf := K.kidOf io) (K := bext b₀ 4 .stack)
      (X := up (pts ⟨some b₀, 0⟩ 4 (3 : BitVec 32)) ⋆ Backdrop V) hG (hG₀ := hG₂),
    inv_spawn2 (Lo := K.lo b V) (kidOf := K.kidOf io),
    inv_spawn3 (Lo := K.lo b V) (kidOf := K.kidOf io),
    WP.liftMem_pure (projI (Lo := K.lo b V) (kidOf := K.kidOf io) _ _) rfl,
    wp_lockM (Lo := K.lo b V) (kidOf := K.kidOf io) K.M K.hM.symm rfl io hM _,
    WP.loop _ _ (K.loopInv io b V _) (fun _ => 0) (K.loopPost io b V stop _)
      (K.loop_body io hC har has _ _),
    wp_holdRun (Lo := K.lo b V) (kidOf := K.kidOf io), vOf_ready,
    wp_unlockM (Lo := K.lo b V) (kidOf := K.kidOf io) K.M K.hM.symm rfl io hM _,
    wp_set (Lo := K.lo b V) (kidOf := K.kidOf io) K.Ev rfl io hE _,
    wp_join2 (Lo := K.lo b V) (kidOf := K.kidOf io) (K := bext b₀ 4 .stack),
    wp_join3 (Lo := K.lo b V) (kidOf := K.kidOf io) (b := b₀) (Sz := 4), htd,
    timed_plain, plain_intro, hsB, hsP, hs, K.zM_bytes, K.zC_bytes, K.zE_bytes, hk, hbody, hk₂, tailOf, loopInv,
    loopPost]

include hM hC hE in
set_option maxHeartbeats 1600000 in
/-- **`main`**, from the start memory `m₀` of a program with the globals `gs`, which hold the environment
`V` of the sync objects. The first phase: the two stack blocks, the seed, the helper's spawn and join
(`ForkJoin.first_step`, `first_spawn`, `first_join`); then `rest_wp` and the frees. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : b = gs.length + 1) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
    {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (d : Nat) :
    (K.P io b V).WP 0 (K.main io) QM (fun _ => .none) { m₀ with current := 0 } d := by
  obtain ⟨r, hr, hi, hb⟩ := ForkJoin.start_globals (γ₂ := Gh) (C := K.Seed) hfit hV hm₀
  replace hb : ({ m₀ with current := 0 } : Mem).blocks.size = gs.length := hb
  have hc : ({ m₀ with current := 0 } : Mem).current = 0 := rfl
  clear hm₀ hV
  generalize ({ m₀ with current := 0 } : Mem) = m at hi hb hc ⊢
  obtain ⟨σ, E, ret, br, rep, stop, again, body, k, k₂, fin, init, sOf, bOf, he, hk, hbody, hk₂,
    har, has, hfin, hbo⟩ := K.main_eq
  rw [he, mainOf]
  refine WP.bind (ForkJoin.first_step rfl (by fsym) (fun _ _ h => ?_) hi hc hr
    fun s₁ m₁ r₁ hr₁ hi₁ hq₁ hc₁ => ?_)
  · have h := allocStack_runFacts h; exact ⟨h.2.2.1, h.2.2.2.1⟩
  have hf₁ := allocStack_runFacts hr₁
  rw [hb] at hf₁
  obtain rfl := hf₁.1
  refine WP.bind (ForkJoin.first_step rfl (by fsym) (fun _ _ h => ?_) hi₁ hc₁ hq₁
    fun s₂ m₂ r₂ hr₂ hi₂ hq₂ hc₂ => ?_)
  · have h := allocStack_runFacts h; exact ⟨h.2.2.1, h.2.2.2.1⟩
  have hf₂ := allocStack_runFacts hr₂
  rw [hf₁.2.1, ← hgs] at hf₂
  replace hf₂ := hf₂.1
  clear hi hr hi₁ hq₁ hr₁ hr₂ hf₁
  obtain ⟨hs, hbs⟩ := hbo ⟨some gs.length, 0⟩ s₂
  generalize init _ _ = s₀ at hs hbs ⊢
  rw [StateT.run'_eq]
  refine WP.bind (WP.map ?_)
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, hs, liftM, monadLift,
    MonadLift.monadLift, StateT.run_lift]
  -- the seed's store, the helper's spawn and join
  refine WP.bind (ForkJoin.first_step rfl (Qa := fun _ => FAssn.ex fun A : Nat => FAssn.ex fun c : BlockId =>
      ⟪s₂.block = some c ∧ A % 4 = 0⟫ ⋆ (up (pts ⟨some gs.length, 0⟩ 4 (0 : BitVec 32)) ⋆
        (((up (bytesAt s₂ A 24 .stack (Array.replicate 24 .undef)) ⋆ bext c 24 .stack) ⋆
          bext gs.length 4 .stack) ⋆ (Backdrop V ⋆ plain)))) (by fsym) (fun _ _ h => ?_) hi₂ hc₂ hq₂
    fun _ m₃ r₃ _ hi₃ hq₃ hc₃ => ?_)
  · have h := store_runFacts h; exact ⟨h.1, h.2.1⟩
  obtain ⟨A, c, hq₃⟩ := hq₃
  obtain ⟨⟨hc, hA⟩, hq₃⟩ := sep_lift.mp hq₃
  subst hf₂
  obtain rfl : b = c := Option.some.inj hc
  refine WP.bind (ForkJoin.first_spawn (P₂ := K.P₂ io b V) rfl (fun _ _ _ => rfl) rfl (⟨_, K.hswH _, rfl, rfl⟩ :
    K.Seed _ _ _) hi₃ hq₃ (.of_imp fun _ h => h)
    fun d₁ G₁ m₄ r₄ c _ hi₄ hr₄ hc₄ h0 hkn => ?_)
  obtain rfl : c = 1 := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun h => ?_) h0
    rcases hkn 1 (by decide) h with h | ⟨_, h, _⟩ <;> cases h
  dsimp only
  simp only [StateT.run_bind]
  refine WP.bind (ForkJoin.first_join (P₂ := K.P₂ io b V) rfl (fun _ _ _ => rfl) rfl hi₄ hc₄ (.refl _) hr₄
    fun d₂ G₂ m₅ r₅ _ hi₅ hr₅ hc₅ => ?_)
  refine WP.mono (fun a G₃ m₆ d₃ h => ?_) (K.rest_wp io hM hC hE hk hbody hk₂ har has hbs hA d₂ hi₅ hc₅
    (by refine Eq.mp (congrFun ?_ _) hr₅; ac_rfl))
  obtain ⟨ha, hD⟩ := h
  rw [ha]
  refine WP.bind (WP.liftMem_free hD.freeable fun m₇ h₇ => ?_)
  have hD := hD.free h₇ (by simp [hgs])
  refine WP.bind (WP.liftMem_free hD.freeable fun m₈ h₈ => ?_)
  rw [hfin]
  exact WP.pure' ⟨rfl, (hD.free h₈ (by simp)).joined⟩

end Main

/-! ## The results, for every instance -/

section Results

variable {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs) {σ₀ : Placement}
  -- the environment of the sync objects
  {V : FAssn} (hM : ∀ m : Mem, m.Knows V → m.Knows (K.M.env io))
  (hC : ∀ m : Mem, m.Knows V → m.Knows (K.C.env io))
  (hE : ∀ m : Mem, m.Knows V → m.Knows (K.Ev.env io)) (hV : (Mem.ofGlobals σ₀ gs).Knows V)
  (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}

include hfit hM hC hE hV henv

/-- **`late` gives 7 under every schedule** (every oracle `o`, every `fuel`), from globals that hold the
sync objects' environment. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (K.P io (gs.length + 1) V).run_sound env (Proto.of_available henv)
    K.dispatch (fun _ => .none)
    (K.dispatch_wp io (fun _ _ hi => hM _ (gives hi)) (fun _ _ hi => hC _ (gives hi))
      fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp io (fun _ _ hi => hM _ (gives hi)) (fun _ _ hi => hC _ (gives hi))
      (fun _ _ hi => hE _ (gives hi)) hfit rfl hV rfl) h
  exact hv

/-- **No run of `late` gives an error**, from such globals: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem run_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P io (gs.length + 1) V).run_safe env (Proto.of_available henv) K.dispatch (fun _ => .none) rfl
    (K.dispatch_wp io (fun _ _ hi => hM _ (gives hi)) (fun _ _ hi => hC _ (gives hi))
      fun _ _ hi => hE _ (gives hi))
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp io (fun _ _ hi => hM _ (gives hi)) (fun _ _ hi => hC _ (gives hi))
      (fun _ _ hi => hE _ (gives hi)) hfit rfl hV rfl) he

end Results

end LateCode

end Zig.Late
