import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `std.Thread` hand-off, once for every translation and every implementation

`handoff`/`handoffAll` of `examples/threadsync` as a code structure (`ThreadHandoffCode`), as
`IoHandoffCode` (`Proofs/Shared/Handoff/IoCode.lean`) is for `examples/sync`: the program's generated
functions with their unfolding equations over a normal form (`producerOf`, `bodyOf`, `tailOf`,
`mainOf`), and the sync objects the code calls as contracts (`MutexImpl`, `CondImpl`,
`EventImpl`). The walks (`producer_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contracts' rules (through the hand-off's
operations, `Proofs/Shared/Handoff/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the `Box` value its `main` stores, whose
bytes are `box0`) and the code equations; it proves nothing about the protocol.

The `std.Thread` code differs from the `Io` code in its `Box`: no `io`, the mutex at 0, the
condition's state and epoch at 4 and 8, the event at 12, `v` at 16, `ready` at 20 (`threadLo`,
whose contended value is the mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1), stored by
`main` as one value; and in its calls, which pass no `Io` (the contracts' `Io` argument is `⟨⟩`).
The producer wakes `main` with the condition's `signal` or its `broadcast` (`wake`, `hwake`).
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Box`'s layout with no `io` (module doc), for the mutex's contended value `c`, the
translation's `bool` encoding `eb` and `main`'s `threadlocal` instances `tls`. Reducible, as
`Handoff.ioLo`. -/
abbrev threadLo (b : BlockId) (env : FAssn) (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) (eb : BoolEnc)
    (tls : Array (BlockId × BlockId) := #[]) : Layout where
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
  c := c
  c_ok := hc
  eb := eb
  ok := by decide
  fits := by decide
  tls := tls

namespace ThreadHandoffCode

/-- The `Box`'s bytes after `main`'s store: the mutex, the condition's two words and the event
are 0, `v` is 0 and `ready` is `false` of the encoding `eb` (the padding after `ready` is
undefined). -/
def box0 (eb : BoolEnc) : Array Byte :=
  Enc.fields 24 [(0, Enc.encode (0 : BitVec 32)), (4, Enc.encode (0 : BitVec 64)),
    (20, eb.enc.encode false), (12, Enc.encode (0 : BitVec 32)), (16, Enc.encode (0 : BitVec 32))]

/-- The `Box`'s block after `main`'s store. -/
abbrev bs0 (eb : BoolEnc) : Array Byte := writeBytes (Array.replicate 24 Byte.undef) 0 (box0 eb)

/-- `box0`'s parts fit the `Box` and do not overlap, for every one-byte encoding of `ready`. -/
theorem box0_layout (eb : BoolEnc) : LayoutOk 24 (partSizes [(0, Enc.encode (0 : BitVec 32)),
    (4, Enc.encode (0 : BitVec 64)), (20, eb.enc.encode false), (12, Enc.encode (0 : BitVec 32)),
    (16, Enc.encode (0 : BitVec 32))]) = true :=
  layoutOk_of_eq (L := [(0, 4), (4, 8), (20, 1), (12, 4), (16, 4)])
    (by simp only [partSizes, List.map_cons, List.map_nil, LawfulEnc.size_encode, eb.size_eq]; rfl)
    (by decide)

theorem box0_size (eb : BoolEnc) : (box0 eb).size = 24 := fields_size (box0_layout eb)

/-- `bs0` field by field, as `inv_of_box` reads it (`fields_extract`). -/
theorem bs0_facts (eb : BoolEnc) : (bs0 eb).size = 24 ∧
    (bs0 eb).extract 0 4 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 4 12 = Enc.encode (0 : BitVec 64) ∧
    (bs0 eb).extract 12 16 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 16 20 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 20 21 = eb.enc.encode false := by
  have hL := box0_layout eb
  rw [bs0, writeBytes_all (by rw [box0_size, Array.size_replicate])]
  exact ⟨box0_size eb, fields_extract_sz (pre := []) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_]) (n := 8) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _, _]) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _, _, _]) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _]) (n := 1) hL (eb.size_encode false)⟩

variable {Tgt σ E μB : Type}

/-- The producer in normal form: under the mutex (`lock`, `unlock` at `p`) `v = 7` and
`ready = true` (a `bool` of the encoding `eb`); then the condition's wake-up (`wake`, at `p + 4`)
and the event's `set` (at `p + 12`). `fin` is the generated match on the function's exit. -/
def producerOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let _ ← callC (lock p ⟨⟩)
      let pv ← callMC (ptrProject p (·.add 16))
      Zig.store (α := BitVec 32) 4 pv (7 : BitVec 32)
      let pr ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr true)
      let _ ← callC (unlock p ⟨⟩)
      let pc ← callMC (ptrProject p (·.add 4))
      let _ ← callC (wake pc ⟨⟩)
      let pe ← callMC (ptrProject p (·.add 12))
      let _ ← callC (set pe ⟨⟩)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main`'s `ready` loop body in normal form: the loop-entry tick, the load of `ready` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 4` with the mutex `p`) and
a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let pr ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 pr)
  if !r then do
    let pc ← callMC (ptrProject p (·.add 4))
    let _ ← callC (wait pc ⟨⟩ p)
    pure rep
  else pure stop

/-- `main` after its loop's end, in normal form: the load of `v`, the mutex's `unlock`, the
event's wait, the join of the producer; the result is `v`. -/
def tailOf (unlock ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let pv ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 pv
  let _ ← callC (unlock p ⟨⟩)
  let pe ← callMC (ptrProject p (·.add 12))
  let _ ← callC (ewait pe ⟨⟩)
  let _ ← joinC tid
  pure (ret (.ok v))

/-- `main` in normal form: the `Box` (a stack block; the locals `init` hold its pointer, `bOf`)
and the store of its start value `zB`, the spawn of the producer (`sw`; its failure is the
result), the mutex's `lock`, the `ready` loop, then `k`, the generated match after the loop; the
free of the `Box`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μB] (sw : Ptr → Tgt) (zB : μB) (lock : Ptr → Io → ConcM Tgt Unit)
    (body : Ptr → CM Tgt σ E) (again : E → Bool) (ret : Except ErrName (BitVec 32) → E)
    (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μB) 4 (bOf s) zB
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (lock (bOf s) ⟨⟩)
        let y ← loop (body (bOf s)) again
        k (bOf s) tid y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end ThreadHandoffCode

/-- The `std.Thread` hand-off's code in a program's generated code (module doc). -/
structure ThreadHandoffCode (Tgt : Type) where
  /-- The sync objects the code calls; the condition's contended value is the mutex's. -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  Ev : EventImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  hC : M.c = C.c
  /-- The translation's `bool` encoding, of `ready`. -/
  eb : BoolEnc
  /-- The `Box`'s start value, which `main` stores: its bytes are `box0`. -/
  μB : Type
  [encB : Enc μB]
  zB : μB
  zB_bytes : Enc.encode zB = ThreadHandoffCode.box0 eb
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
    ThreadHandoffCode.producerOf (σ := σp) eb M.lock M.unlock wake Ev.set pret pfin p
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
  body : Ptr → CM Tgt σ E
  body_eq : ∀ p, body p = ThreadHandoffCode.bodyOf eb C.wait rep stop p
  /-- The generated match after the loop: at the loop's end, the tail. -/
  k : Ptr → ThreadId → E → CM Tgt σ E
  k_stop : ∀ p tid, k p tid stop = ThreadHandoffCode.tailOf M.unlock Ev.wait ret p tid := by
    intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = ThreadHandoffCode.mainOf sw zB M.lock body again ret k fin init bOf

namespace ThreadHandoffCode

attribute [instance] ThreadHandoffCode.encB ThreadHandoffCode.inhp

variable {Tgt : Type} (K : ThreadHandoffCode Tgt) (b : BlockId)

/-- The `Box`'s layout of the instance in the block `b`: the environments of its sync objects, its
mutex's contended value, its `bool` encoding. -/
abbrev lo : Layout :=
  threadLo b (K.M.env ⟨⟩ ⋆ (K.C.env ⟨⟩ ⋆ K.Ev.env ⟨⟩)) K.M.c K.c_ok K.eb

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.prodOf

/-! The environment is each sync object's, and the protocol gives each (`gives`). -/

theorem knows {m : Mem} (hM : m.Knows (K.M.env ⟨⟩)) (hC : m.Knows (K.C.env ⟨⟩))
    (hE : m.Knows (K.Ev.env ⟨⟩)) : m.Knows (K.lo b).env :=
  .sep (K.M.env_persistent _) hM (.sep (K.C.env_persistent _) hC hE)

theorem givesM : (K.P b).Gives (K.M.env ⟨⟩) := (gives (Lo := K.lo b)).left
theorem givesC : (K.P b).Gives (K.C.env ⟨⟩) := (gives (Lo := K.lo b)).right.left
theorem givesE : (K.P b).Gives (K.Ev.env ⟨⟩) := (gives (Lo := K.lo b)).right.right

/-! ## The producer -/

/-- **The producer**: from its start at `lk` to its end. -/
theorem producer_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (K.P b).inv (upd G 1 (gO rp { ph := .lk })) m) (hc : m.current = 1) :
    (K.P b).WP 1 (K.producer (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = 1 ∧
      (K.P b).inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  rw [K.producer_eq, producerOf]
  -- the wake-up is the contract's `signal` or its `broadcast`
  have hw : ∀ (p : Ptr), p = (K.lo b).WS.ptr → ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat},
      (K.P b).inv (upd G 1 (gO rp { ph := .sg })) m →
      (K.P b).WP 1 (K.wake p ⟨⟩) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
        (K.P b).inv (upd G' 1 (gO rp { ph := .st })) m') G m d := by
    intro p hp' G m d hi
    obtain h | h := K.hwake <;> rw [h]
    · exact wp_signal K.C hp' ⟨⟩ (K.givesC b) hp hi
    · exact wp_broadcast K.C hp' ⟨⟩ (K.givesC b) hp hi
  -- `lock`, `v = 7` and `ready = true` (the lock holder's step, `FLock.Fits.wp_hold`, to the
  -- producer's next place), `unlock`, the wake-up, `set`
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (prodOf := K.prodOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_tick_plain,
    wp_lockP (Lo := K.lo b) (prodOf := K.prodOf) K.M rfl rfl ⟨⟩ (K.givesM b) hp,
    wp_unlockP (Lo := K.lo b) (prodOf := K.prodOf) K.M rfl rfl ⟨⟩ (K.givesM b) hp,
    hw _ rfl,
    wp_set (Lo := K.lo b) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ (K.givesE b) hp,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .v7 }),
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .rdy }),
    U_storeHeld (Lo := K.lo b), vOf, Ph.hasV, Ph.hasR, K.pfin_ret]

/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`, so
`dispatch` runs the producer, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b).inv G m) :
    (K.P b).WP u (K.dispatch tgt) ((K.P b).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.producer_wp b G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hi'

/-! ## `main` -/

/-- The `ready` loop's invariant: `main` holds the mutex at `run`. -/
def loopInv (rM : Res) (_ : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ ∃ rL, (K.P b).inv (upd G 0 (gH rM rL { ph := .run })) m

/-- The `ready` loop ends: `main` read `ready = true`. -/
def loopPost (rM : Res) (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop ∧ m.current = 0 ∧
    ∃ rL, (K.P b).inv (upd G 0 (gH rM rL { ph := .run })) m ∧
      (G 1).2.ph.hasR = true

theorem loop_body (rM : Res) (hpl : rM.Plain) (s : K.σ) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : K.loopInv b rM s G m d) :
    (K.P b).WP 0 ((K.body (K.lo b).st.ptr).run s) (fun r G' m' d' =>
      if K.again r.1 then K.loopInv b rM r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.loopPost b rM r G' m' d') G m d := by
  obtain ⟨hc, rL, hi⟩ := h
  rw [K.body_eq, bodyOf]
  -- `ready`: the lock holder's step at `main`'s place (`FLock.Fits.wp_hold`); `false`: the
  -- condition wait
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (prodOf := K.prodOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_tick_plain,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rM r { ph := .run }),
    U_holdStep (Lo := K.lo b),
    wp_cwait (Lo := K.lo b) (prodOf := K.prodOf) K.C K.hC rfl rfl ⟨⟩ (K.givesC b) hpl,
    K.again_rep, K.again_stop, loopInv, loopPost]

/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
sync objects' environments: the `Box` (the block after the globals, a stack block in the plain
mode, which `main` keeps) and its store; the protocol's start with `main`'s part (`inv_of_box`)
and the spawn; `lock`, the `ready` loop, `v` (the lock holder's step, `FLock.Fits.wp_hold`: the
producer stored 7, `vOf_ready`), `unlock`, the event wait, the join of the producer, the free of
the `Box`. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = b) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.lo b).env)
    {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (d : Nat) :
    (K.P b).WP 0 K.main QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzB : (Enc.encode K.zB).size = 24 := by rw [K.zB_bytes]; exact box0_size K.eb
  obtain ⟨hs, hW, hC, hV', hV, hR⟩ := bs0_facts K.eb
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo b) (prodOf := K.prodOf) hG (hs := hs) (hc := ⟨rfl, rfl, rfl, rfl⟩)
      (hW := hW) (hC := hC) (hV' := hV') (hV := hV) (hR := hR)
      (hIo := fun h => absurd h (by show ¬ (0 = 16); decide)),
    inv_spawn (Lo := K.lo b) (prodOf := K.prodOf),
    WP.liftMem_pure (projI (Lo := K.lo b) (prodOf := K.prodOf) _ _) rfl,
    wp_lockM (Lo := K.lo b) (prodOf := K.prodOf) K.M rfl rfl ⟨⟩ (K.givesM b) _,
    WP.loop _ _ (K.loopInv b _) (fun _ => 0) (K.loopPost b _) (K.loop_body b _ _),
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold
      (g' := (fun rM r => gH rM r { ph := .run }) _),
    U_holdStep (Lo := K.lo b), vOf_ready,
    wp_unlockM (Lo := K.lo b) (prodOf := K.prodOf) K.M rfl rfl ⟨⟩ (K.givesM b) _,
    wp_ewait (Lo := K.lo b) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ (K.givesE b) _,
    wp_join (Lo := K.lo b) (prodOf := K.prodOf), StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks,
    allConsumed_of_threads, K.hsw, K.b_init, K.zB_bytes, K.k_stop, tailOf, K.fin_ret, loopInv,
    loopPost, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hM : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩)) (hC : (Mem.ofGlobals σ₀ gs).Knows (K.C.env ⟨⟩))
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.Ev.env ⟨⟩))

include henv hfit hM hC hE

/-- **The hand-off gives 7 under every schedule** (every oracle `o`, every `fuel`), from globals
that hold the sync objects' environments. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp _) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC hE) rfl) h
  exact hv

/-- **No run of the hand-off gives an error**, from such globals: no data race, no deadlock at a
futex, no `unreachable`, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P gs.length).run_safe env (Proto.of_available henv) K.dispatch G0 rfl (K.dispatch_wp _)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC hE) rfl)

end Results

end ThreadHandoffCode

end Handoff
end Zig
