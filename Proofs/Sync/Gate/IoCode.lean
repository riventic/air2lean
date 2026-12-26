import Proofs.Sync.Gate.Start
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `Io` gate, once for every translation and every implementation

`gatePair` of `examples/sync` as a code structure (`IoGateCode`): the program's generated
functions with their unfolding equations over a normal form (`waiterOf`, `bodyOf`, `cntOf`,
`openOf`, `mainOf`, `tailOf`), and the sync objects the code calls as contracts (`MutexImpl`,
`CondImpl`). The walks (`waiter_wp`, `open_wp`, `main_wp`) and the results (`run_spec`,
`run_safe`) are stated once, for every instance: they use only the contracts' rules (through the
gate's operations, `Proofs/Sync/Gate/Ops.lean`) and never unfold an implementation. An instance
supplies a translation's names (its spawn target, locals, exits, the values its `main` stores into
the sync objects with their bytes) and the code equations; it proves nothing about the protocol.

`main` opens the gate with the condition's `broadcast` (`wake`, `hwake`): the protocol has two
waiters, and its broadcast wakes both (`wp_broadcast` from `CondImpl.broadcast_wp`). With
`signal` the program deadlocks (the mutant `gate-broadcast-is-signal`); the structure admits only
`broadcast`.

The `Gate`'s layout is `Io`'s (`ioLo`: `io` at 0, the mutex at 16, the condition's state and
epoch at 20 and 24, `n` at 28, `open` at 32).
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Zig Zig.FAssn

namespace IoGateCode

variable {Tgt σ E : Type}

/-- A waiter's `open` loop body in normal form: the loop-entry tick, the load of `open` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 20` with the mutex
`p + 16`; its `io` read from the `Gate`) and a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let po ← callMC (ptrProject p (·.add 32))
  let o ← (letI := eb.enc; Zig.load Bool 1 po)
  if !o then do
    let pc ← callMC (ptrProject p (·.add 20))
    let io ← Zig.load Io 8 p
    let pm ← callMC (ptrProject p (·.add 16))
    let _ ← callC (wait pc io pm)
    pure rep
  else pure stop

/-- A waiter after its loop's end, in normal form: `n += 1` (at `p + 28`), the mutex's
`unlock`. -/
def cntOf (unlock : Ptr → Io → ConcM Tgt Unit) (ret : E) (p : Ptr) : CM Tgt σ E := do
  let pn ← callMC (ptrProject p (·.add 28))
  let n ← Zig.load (BitVec 32) 4 pn
  let n' ← Zig.add false n (1 : BitVec 32)
  Zig.store (α := BitVec 32) 4 pn n'
  let pm ← callMC (ptrProject p (·.add 16))
  let io ← Zig.load Io 8 p
  let _ ← callC (unlock pm io)
  pure ret

/-- A waiter in normal form: the mutex's `lock` (at `p + 16`), the `open` loop, then `k`, the
generated match after the loop; `fin`, the match on the function's exit. -/
def waiterOf [Inhabited σ] (lock : Ptr → Io → ConcM Tgt Unit) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : Ptr → E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let y ← loop (body p) again
      k p y) : CM Tgt σ E) default
  fin e

/-- `gateOpen` in normal form: under the mutex (`lock`, `unlock` at `p + 16`) `open = true` (of
the encoding `eb`); then the condition's wake-up (`wake`, at `p + 20`). The `io` of each call is
read from the `Gate`. -/
def openOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake : Ptr → Io → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let po ← callMC (ptrProject p (·.add 32))
      (letI := eb.enc; Zig.store (α := Bool) 1 po true)
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (unlock pm io)
      let pc ← callMC (ptrProject p (·.add 20))
      let io ← Zig.load Io 8 p
      let _ ← callC (wake pc io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main` after its second spawn, in normal form: `gateOpen`, the joins of both waiters, the
load of `n`; the result is `n`. -/
def tailOf (gopen : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (t₁ t₂ : ThreadId) : CM Tgt σ E := do
  let _ ← callC (gopen p)
  let _ ← joinC t₁
  let _ ← joinC t₂
  let pn ← callMC (ptrProject p (·.add 28))
  let n ← Zig.load (BitVec 32) 4 pn
  pure (ret (.ok n))

/-- `main` in normal form: the `Gate` (a stack block; the locals `init` hold its pointer, `bOf`),
the stores of its fields (`zM`, `zC`: the sync objects' start values), the spawn of the first
waiter (its failure is the result), the second (`sw`; at its failure `gateOpen`, the join of the
first, the failure as the result; else `br`), then `k`, the generated match after it; the free
of the `Gate`, and `fin`, the match on the function's exit. `open` is a `bool` of the encoding
`eb`. -/
def mainOf [Enc μM] [Enc μC] (eb : BoolEnc) (sw : Ptr → Tgt) (zM : μM) (zC : μC)
    (gopen : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pm ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μM) 4 pm zM
      let pc ← callMC (ptrProject (bOf s) (·.add 20))
      Zig.store (α := μC) 4 pc zC
      let po ← callMC (ptrProject (bOf s) (·.add 32))
      (letI := eb.enc; Zig.store (α := Bool) 1 po false)
      let pn ← callMC (ptrProject (bOf s) (·.add 28))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok t₁ => do
        let y ← (do
          let t₂ ← spawnC (sw (bOf s))
          if isNonErr t₂ then do
            let t₂' ← callRC (unwrapPayload t₂)
            pure (br t₂')
          else do
            let _ ← callRC (unwrapErr t₂)
            let n ← callRC (unwrapErr t₂)
            let _ ← callC (gopen (bOf s))
            let _ ← joinC t₁
            pure (ret (.error n)) : CM Tgt σ E)
        k (bOf s) t₁ y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end IoGateCode

/-- The `Io` gate's code in a program's generated code (module doc). -/
structure IoGateCode (Tgt : Type) where
  /-- The sync objects the code calls; the mutex's contended value is the layout's (`ioLo`). -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  hM : 2 = M.c
  hC : 2 = C.c
  /-- The translation's `bool` encoding, of `open`. -/
  eb : BoolEnc
  /-- The sync objects' start values, which `main` stores: all their bytes are 0. -/
  μM : Type
  μC : Type
  [encM : Enc μM]
  [encC : Enc μC]
  zM : μM
  zC : μC
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  zC_bytes : Enc.encode zC = Enc.encode (0 : BitVec 64)
  /-- The waiters' spawn target and its reader. -/
  sw : Ptr → Tgt
  kidOf : Tgt → Option Ptr
  hsw : ∀ p, kidOf (sw p) = some p := by intros; rfl
  /-- A waiter: its locals and exits (the return, the loop's end, its repeat). -/
  σw : Type
  [inhw : Inhabited σw]
  Ew : Type
  wret : Ew
  wstop : Ew
  wrep : Ew
  wagain : Ew → Bool
  wagain_rep : wagain wrep = true := by rfl
  wagain_stop : wagain wstop = false := by rfl
  wfin : Ew → ConcM Tgt Unit
  wfin_ret : wfin wret = pure () := by rfl
  /-- The `open` loop's body and the generated match after it: at the loop's end, `n += 1`. -/
  body : Ptr → CM Tgt σw Ew
  body_eq : ∀ p, body p = IoGateCode.bodyOf eb C.wait wrep wstop p
  wk : Ptr → Ew → CM Tgt σw Ew
  wk_stop : ∀ p, wk p wstop = IoGateCode.cntOf M.unlock wret p := by intros; rfl
  waiter : Ptr → ConcM Tgt Unit
  waiter_eq : ∀ p, waiter p = IoGateCode.waiterOf M.lock body wagain wk wfin p
  /-- `gateOpen`: its locals and exit; the wake-up is the condition's `broadcast`. -/
  σo : Type
  [inho : Inhabited σo]
  Eo : Type
  oret : Eo
  ofin : Eo → ConcM Tgt Unit
  ofin_ret : ofin oret = pure () := by rfl
  gopen : Ptr → ConcM Tgt Unit
  gopen_eq : ∀ p, gopen p = IoGateCode.openOf (σ := σo) eb M.lock M.unlock C.broadcast oret ofin p
  /-- The spawn targets: the waiters' target runs a waiter. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, kidOf tgt = some p → dispatch tgt = (fun _ => ()) <$> waiter p
  /-- `main`: its locals (with the `Gate`'s pointer) and exits. -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  br : ThreadId → E
  /-- The generated match after the second spawn: after it, the tail. -/
  k : Ptr → ThreadId → E → CM Tgt σ E
  k_br : ∀ p t₁ t₂, k p t₁ (br t₂) = IoGateCode.tailOf gopen ret p t₁ t₂ := by intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = IoGateCode.mainOf eb sw zM zC gopen ret br k fin init bOf io

namespace IoGateCode

attribute [instance] IoGateCode.encM IoGateCode.encC IoGateCode.inhw IoGateCode.inho

variable {Tgt : Type} (K : IoGateCode Tgt) (b : BlockId)

/-- The `Gate`'s layout of the instance in the block `b`: the environments of its sync objects, its
`bool` encoding. -/
abbrev lo : Layout := ioLo b (K.M.env ⟨⟩ ⋆ K.C.env ⟨⟩) K.eb

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.kidOf

/-! The environment is each sync object's, and the protocol gives each (`gives`). -/

theorem knows {m : Mem} (hM : m.Knows (K.M.env ⟨⟩)) (hC : m.Knows (K.C.env ⟨⟩)) :
    m.Knows (K.lo b).env :=
  .sep (K.M.env_persistent _) hM hC

theorem givesM : (K.P b).Gives (K.M.env ⟨⟩) := (gives (Lo := K.lo b)).left
theorem givesC : (K.P b).Gives (K.C.env ⟨⟩) := (gives (Lo := K.lo b)).right

/-! ## A waiter -/

/-- The `open` loop's invariant: waiter `t` holds the mutex at `wl`. -/
def loopInv (rK : Res) (t : ThreadId) (_ : K.σw) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = t ∧ ∃ rL, (K.P b).inv (upd G t (gH rK rL { ph := .wl })) m

/-- The `open` loop ends: the waiter read `open = true`. -/
def loopPost (rK : Res) (t : ThreadId) (r : K.Ew × K.σw) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  r.1 = K.wstop ∧ m.current = t ∧
    ∃ rL, (K.P b).inv (upd G t (gH rK rL { ph := .wl })) m

theorem loop_body (rK : Res) (hpl : rK.Plain) {t : ThreadId} (ht : t = 1 ∨ t = 2) (s : K.σw)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (h : K.loopInv b rK t s G m d) :
    (K.P b).WP t ((K.body (K.lo b).st.ptr).run s) (fun r G' m' d' =>
      if K.wagain r.1 then K.loopInv b rK t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σw) => 0) s)
      else K.loopPost b rK t r G' m' d') G m d := by
  obtain ⟨hc, rL, hi⟩ := h
  rw [K.body_eq, bodyOf]
  -- `open`: the lock holder's step at the waiter's place (`FLock.Fits.wp_hold`); `false`: the
  -- condition wait
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_tick_plain,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht hj hcs => U_rec hu hcs rfl ht hj (by show Enc.size Io ≤ 16; decide)),
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rK r { ph := .wl }),
    U_holdStep (Lo := K.lo b),
    wp_cwait (Lo := K.lo b) (kidOf := K.kidOf) K.C K.hC rfl rfl ⟨⟩ (K.givesC b) ht hpl,
    upd0_ne _ _ (kid_ne ht), K.wagain_rep, K.wagain_stop, loopInv, loopPost]

/-- **A waiter**: from its start at `lk` to its end. -/
theorem waiter_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rK : Res} (hp : rK.Plain)
    {t : ThreadId} (ht : t = 1 ∨ t = 2)
    (hi : (K.P b).inv (upd G t (gO rK { ph := .lk })) m) (hc : m.current = t) :
    (K.P b).WP t (K.waiter (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      (K.P b).inv (upd G' t (⟨.gone, rK, rnil⟩, { ph := .fin })) m') G m d := by
  rw [K.waiter_eq, waiterOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht hj hcs => U_rec hu hcs rfl ht hj (by show Enc.size Io ≤ 16; decide)),
    wp_lockK (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) ht hp,
    WP.loop _ _ (K.loopInv b rK t) (fun _ => 0) (K.loopPost b rK t) (K.loop_body b rK hp ht),
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rK r { ph := .wl }),
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rK r { ph := .cnt }),
    U_cntStore (Lo := K.lo b), U_holdStep (Lo := K.lo b), nOf_cnt,
    wp_unlockK (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) ht hp,
    K.wk_stop, cntOf, K.wfin_ret, loopInv, loopPost]

/-- **The spawn targets**: a target the protocol admits is a waiter's on the `Gate`, so
`dispatch` runs a waiter, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b).inv G m) :
    (K.P b).WP u (K.dispatch tgt) ((K.P b).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.kid (u := u) (by show (G u).2.ph.isKid = true; rw [hgu]; rfl)
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.waiter_wp b G _ d (Res.plain_of hpP) hu12
    (by rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
        exact fitsL.inv_cur u hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hu12 (FAssn.Unshared.plain rp hpP) hi'

/-! ## `main` -/

/-- **`gateOpen`** by `main` at `run`: `lock`, `open = true` (the lock holder's step,
`U_openStore`), `unlock`, the `broadcast`; then `main` is at its joins (`jn`). -/
theorem open_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rM : Res} (hp : rM.Plain)
    (hi : (K.P b).inv (upd G 0 (gO rM { ph := .run })) m) (hc : m.current = 0) :
    (K.P b).WP 0 (K.gopen (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = 0 ∧
      (K.P b).inv (upd G' 0 (gO rM { ph := .jn })) m') G m d := by
  rw [K.gopen_eq, openOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht hj hcs => U_rec hu hcs rfl ht hj (by show Enc.size Io ≤ 16; decide)),
    wp_lockM (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rM r { ph := .opn }),
    U_openStore (Lo := K.lo b),
    wp_unlockM (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    wp_broadcast (Lo := K.lo b) (kidOf := K.kidOf) K.C rfl ⟨⟩ (K.givesC b) hp, K.ofin_ret]

/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
sync objects' environments: the `Gate` (the block after the globals, a stack block in the plain
mode, which `main` keeps) and its fields' stores; the protocol's start with `main`'s part
(`inv_of_box`) and the two spawns (`inv_spawn1`, `inv_spawn2`); `gateOpen`; the joins of both
waiters (`wp_join1`, `wp_join2`: then `main` owns `n`, 2); the load of `n`, the free of the
`Gate`. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = b) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.lo b).env)
    {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (K.P b).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  have hzC : (Enc.encode K.zC).size = 8 := by rw [K.zC_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo b) (kidOf := K.kidOf) hG,
    inv_spawn1 (Lo := K.lo b) (kidOf := K.kidOf),
    inv_spawn2 (Lo := K.lo b) (kidOf := K.kidOf),
    WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    K.open_wp b, wp_join1 (Lo := K.lo b) (kidOf := K.kidOf), wp_join2 (Lo := K.lo b) (kidOf := K.kidOf),
    StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks, allConsumed_of_threads, K.hsw, K.b_init,
    K.zM_bytes, K.zC_bytes, K.k_br, tailOf, K.fin_ret, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hM : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩)) (hC : (Mem.ofGlobals σ₀ gs).Knows (K.C.env ⟨⟩))

include henv hfit hM hC

/-- **The gate gives 2 under every schedule** (every oracle `o`, every `fuel`), from globals that
hold the sync objects' environments: both waiters counted themselves. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp _) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC) rfl io) h
  exact hv

/-- **No run of the gate gives an error**, from such globals: no data race, no deadlock at a
futex, no `unreachable`, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P gs.length).run_safe env (Proto.of_available henv) K.dispatch G0 rfl (K.dispatch_wp _)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC) rfl io)

end Results

end IoGateCode

end Gate
end Zig
