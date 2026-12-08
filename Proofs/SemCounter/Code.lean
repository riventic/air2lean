import Proofs.Counted.Loop
import Proofs.SemCounter.Start

/-!
# `semaphoreCounter`, once for every translation and every implementation

`semaphoreCounter` of `examples/sync` as a code structure (`SemCounterCode`): the program's
generated functions with their unfolding equations over a normal form (`semWork`: the counted
loop of `Proofs/Counted/Loop.lean`, between the semaphore's `wait` and `post`; `main`:
`mainOf`), and the semaphore the code calls as its contract (`SemImpl`). The walks (`loop_body`,
`work_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every
instance: they use only the contract's rules (through the protocol's operations,
`Proofs/SemCounter/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the value its `main` stores into the
semaphore with its bytes) and the code equations; it proves nothing about the protocol.

The `SemCounter`'s layout: `io` at 0, the semaphore at 16 (its count at 16, its mutex at 24, its
condition's state and epoch at 28 and 32), `n` at 40.
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Full Full.FAssn

namespace SemCounterCode

variable {Tgt σ E μ : Type}

/-- `main` in normal form: the `SemCounter` (a stack block; the locals `init` hold its pointer,
`cOf`), the stores of its fields (`zS`: the semaphore's start value, one permit), the spawn of
the kid (`sw`; its failure is the result), `semWork` on the `SemCounter`, the join of the kid and
the load of `n`; the free of the `SemCounter`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μ] (sw : Ptr → Tgt) (zS : μ) (work : Ptr → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (cOf : σ → Ptr)
    (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 48 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (cOf s) io
      let ps ← callMC (ptrProject (cOf s) (·.add 16))
      Zig.store (α := μ) 8 ps zS
      let pn ← callMC (ptrProject (cOf s) (·.add 40))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (cOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (work (cOf s))
        let _ ← joinC tid
        let pn ← callMC (ptrProject (cOf s) (·.add 40))
        let v ← Zig.load (BitVec 32) 4 pn
        pure (ret (.ok v))) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end SemCounterCode

/-- `semaphoreCounter`'s code in a program's generated code (module doc). -/
structure SemCounterCode (Tgt : Type) where
  /-- The semaphore the code calls; its mutex's contended value is the protocol's. -/
  S : SemImpl Tgt
  hS : L.c = S.c
  /-- The semaphore's start value, which `main` stores: one permit, a free mutex and a
  condition with no waiter. -/
  μ : Type
  [enc : Enc μ]
  zS : μ
  zS_bytes : Enc.encode zS = Enc.fields 24 [(0, Enc.encode (1 : BitVec 64)),
    (8, Enc.encode (0 : BitVec 32)), (12, Enc.encode (0 : BitVec 64))]
  /-- `semWork`: the counted loop between the semaphore's `wait` and `post`. -/
  W : Counted.Code Tgt S.wait S.post 16 40
  /-- The kid's spawn target and its reader; the kid's target runs `semWork`. -/
  sw : Ptr → Tgt
  semOf : Tgt → Option Ptr
  hsw : ∀ p, semOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, semOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p
  /-- `main`: its locals (with the `SemCounter`'s pointer) and its exit. -/
  σ : Type
  init : Ptr → σ
  cOf : σ → Ptr
  c_init : ∀ p, cOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = SemCounterCode.mainOf sw zS W.work ret fin init cOf io

namespace SemCounterCode

attribute [instance] SemCounterCode.enc

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/RwLock.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : SemCounterCode Tgt)

/-! ## `semWork` -/

/-- `semWork`'s loop invariant: thread `t` did `cnt` increments and has no permit. -/
def workInv (rp : Res) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  m.current = t ∧ ∃ k, (proto K.semOf).inv (upd G t (gW rp k false 0)) m ∧
    (K.W.cnt s).toNat = k ∧ k ≤ 2

/-- `semWork`'s loop ends after 2 increments. -/
def workPost (rp : Res) (t : ThreadId) (r : K.W.E × K.W.σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.W.stop ∧ m.current = t ∧
    ∃ k, (proto K.semOf).inv (upd G t (gW rp k false 0)) m ∧ k = 2

/-- One run of `semWork`'s loop: `io`, `wait`, the increment of `n`, `io`, `post`. Walked by
`fsym` in its `WP` mode, with the protocol's steps and the semaphore's contract as rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.workInv rp t s G m d) :
    (proto K.semOf).WP t ((K.W.body cPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.workInv rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.workPost rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hi, hk, hle⟩ := h
  rw [K.W.body_eq, Counted.bodyOf]
  fsym [(fits (semOf := K.semOf)).wp_tick_plain,
    WP.liftMem_pure (projI (semOf := K.semOf) _ _) rfl,
    (fits (semOf := K.semOf)).wp_readRest rfl (by decide) io_rest (fun _ _ _ hu => hu.um.io) io_cov
      (fun _ _ _ hu ht _ hcs => U_rec hu hcs rfl ht (Nat.le_refl _)),
    wp_wait (semOf := K.semOf) K.S K.hS rfl _ _ hp,
    wp_ownN (semOf := K.semOf), wp_own (semOf := K.semOf), hold_le (semOf := K.semOf),
    wp_postN (semOf := K.semOf) K.S K.hS rfl _ _ hp,
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_set, K.W.again_rep, K.W.again_stop,
    workInv, workPost]

/-- **`semWork`**: two runs of its loop. -/
theorem work_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (proto K.semOf).inv (upd G t (gW rp 0 false 0)) m) (hc : m.current = t) :
    (proto K.semOf).WP t (K.W.work cPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.semOf).inv (upd G' t (gW rp 2 false 0)) m') G m d := by
  rw [K.W.work_eq, Counted.workOf]
  fsym [WP.loop _ _ (K.workInv rp t) (fun _ => 0) (K.workPost rp t) (K.loop_body rp hp t),
    K.W.cnt_set, K.W.kW_stop, K.W.fin_ret, workInv, workPost]

/-- **The spawn targets**: a target the protocol admits is the kid's on the `SemCounter`, so
`dispatch` runs `semWork`, then the kid's end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (proto K.semOf).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (proto K.semOf).inv G m) :
    (proto K.semOf).WP u (K.dispatch tgt) ((proto K.semOf).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    have := (hU.um.shape.lt (u := u) (k := 0) (b := false) (s := 0)
      (by show (G u).2.ph = _; rw [hgu])).1
    unfold ThreadId at *; omega
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.work_wp rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gW rp 0 false 0 = G 1 from hgu.symm, upd_same]
        exact inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid (FAssn.Unshared.plain rp hplain) hi'

/-! ## `main` -/

/-- **`main`**, from the start memory `m₀` of a translation with no globals: the `SemCounter`
(block 0, a stack block) and its stores in the plain mode; the protocol's start at the spawn;
`semWork`; the join of the kid, the load of `n` (4) and the free. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    (proto K.semOf).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzS : (Enc.encode K.zS).size = 24 := by rw [K.zS_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (semOf := K.semOf), inv_spawn (semOf := K.semOf),
    K.work_wp, inv_end (semOf := K.semOf), wp_join (semOf := K.semOf),
    WP.liftMem_pure (proj _ _) rfl, wp_free (semOf := K.semOf), joinedAll_of_threads,
    K.hsw, K.c_init, K.zS_bytes, K.fin_ret, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io)

include henv

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 4 := by
  obtain ⟨_, _, hv, -⟩ := (proto K.semOf).run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io) h
  exact hv

/-- **No run of `semaphoreCounter` gives an error**: no data race on `n`, no deadlock, no panic,
under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (proto K.semOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io)

end Results

end SemCounterCode

end SemCounter
end Zig
