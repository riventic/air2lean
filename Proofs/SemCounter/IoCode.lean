import Proofs.Client.Code
import Proofs.SemCounter.Start
import ZigLean.Sep.Full.AutoWP

/-!
# `semaphoreCounter`, once for every translation and every semaphore implementation

`semaphoreCounter` of `examples/sync` as a code structure (`IoSemCounterCode`), as the hand-off's
`IoHandoffCode` (`Proofs/Handoff/IoCode.lean`): the program's generated functions with their
unfolding equations over a normal form (the worker `semWork` as a `CountWorker`, `main` as
`mainOf`), its locals and exits and the generated matches on them as fields, and the semaphore the
code calls as its contract (`SemImpl`). The walks (`loop_body`, `work_spec`, `dispatch_wp`,
`main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every instance: they use
only the contract's rules (through the protocol's steps, `Proofs/SemCounter/`) and never unfold an
implementation. An instance supplies a translation's names, the semaphore value `main` stores with
its bytes (`semBytes`), and the code equations; it proves nothing about the protocol.
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Full Full.FAssn Client

/-- The bytes of an `Io.Semaphore` with one permit: the permit count 1 (at 0), the mutex's word
`unlocked` (at 8), the condition's state and epoch 0 (at 12 and 16); the padding (20..24) is
undefined. -/
def semBytes : Array Byte :=
  Enc.fields 24 [(0, Enc.encode (1 : BitVec 64)), (8, Enc.encode (0 : BitVec 32)),
    (12, Enc.encode (0 : BitVec 32)), (16, Enc.encode (0 : BitVec 32))]

namespace IoSemCounterCode

variable {Tgt σ E μS : Type}

/-- `main` in normal form: the `SemCounter` (a stack block; the locals `init` hold its pointer,
`bOf`), the stores of `io`, the semaphore (`zS`) and `n = 0`, the spawn of the kid (`sw`; its
failure is the result), the worker on the `SemCounter` (`work`), the join of the kid and the load
of `n`; the free of the `SemCounter`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μS] (sw : Ptr → Tgt) (zS : μS) (work : Ptr → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 48 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pS ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μS) 8 pS zS
      let pn ← callMC (ptrProject (bOf s) (·.add 40))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (work (bOf s))
        let _ ← joinC tid
        let pn ← callMC (ptrProject (bOf s) (·.add 40))
        let v ← Zig.load (BitVec 32) 4 pn
        pure (ret (.ok v))) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end IoSemCounterCode

/-- `semaphoreCounter`'s code in a program's generated code (module doc). -/
structure IoSemCounterCode (Tgt : Type) where
  /-- The semaphore the code calls; its mutex's contended value is the protocol's. -/
  S : SemImpl Tgt
  hS : L.c = S.c
  /-- The semaphore's start value, which `main` stores: one permit (`semBytes`). -/
  μS : Type
  [encS : Enc μS]
  zS : μS
  zS_bytes : Enc.encode zS = semBytes
  /-- The worker `semWork`: two increments of `n` (at 40), each between the semaphore's `wait`
  and `post` (at 16). -/
  W : CountWorker Tgt S.wait S.post 16 40
  /-- The kid's spawn target and its reader; the spawn targets: the kid's runs the worker. -/
  sw : Ptr → Tgt
  semOf : Tgt → Option Ptr
  hsw : ∀ p, semOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, semOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p
  /-- `main`: its frame and its code. -/
  F : MainFrame Tgt
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = IoSemCounterCode.mainOf sw zS W.work F.ret F.fin F.init F.bOf io

namespace IoSemCounterCode

attribute [instance] IoSemCounterCode.encS

-- Unification must not unfold `WP` into the program (as in `Proofs/Handoff/IoCode.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : IoSemCounterCode Tgt)

/-! ## The worker -/

/-- The worker's loop invariant: thread `t` did `get1` increments and has no permit. -/
def workInv (rp : Res) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  m.current = t ∧ ∃ k, (proto K.semOf).inv (upd G t (gW rp k false 0)) m ∧
    (K.W.get1 s).toNat = k ∧ k ≤ 2

/-- The worker's loop ends after 2 increments. -/
def workPost (rp : Res) (t : ThreadId) (r : K.W.E × K.W.σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.W.stop ∧ m.current = t ∧ ∃ k, (proto K.semOf).inv (upd G t (gW rp k false 0)) m ∧ k = 2

/-- One run of the worker's loop: `io`, `wait`, the increment of `n`, `io`, `post`. Walked by
`fsym` in its `WP` mode, with the protocol's steps and the semaphore's contract as rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.workInv rp t s G m d) :
    (proto K.semOf).WP t ((K.W.body cPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.workInv rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.workPost rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hi, hk, hle⟩ := h
  rw [K.W.body_eq, CountWorker.bodyOf]
  fsym [(fits (semOf := K.semOf)).wp_tick_plain,
    WP.liftMem_pure (projI (semOf := K.semOf) _ _) rfl,
    (fits (semOf := K.semOf)).wp_readRest rfl (by decide) io_rest (fun _ _ _ hu => hu.um.io) io_cov
      (fun _ _ _ hu ht _ hcs => U_rec hu hcs rfl ht (Nat.le_refl _)),
    wp_wait (semOf := K.semOf) K.S K.hS rfl _ _ hp,
    wp_ownN (semOf := K.semOf), wp_own (semOf := K.semOf), hold_le (semOf := K.semOf),
    wp_postN (semOf := K.semOf) K.S K.hS rfl _ _ hp,
    K.W.get_set, K.W.again_rep, K.W.again_stop, workInv, workPost]

/-- The worker: two runs of its loop. -/
theorem work_spec (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (proto K.semOf).inv (upd G t (gW rp 0 false 0)) m) (hc : m.current = t) :
    (proto K.semOf).WP t (K.W.work cPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.semOf).inv (upd G' t (gW rp 2 false 0)) m') G m d := by
  rw [K.W.work_eq, CountWorker.workOf]
  fsym [WP.loop _ _ (K.workInv rp t) (fun _ => 0) (K.workPost rp t) (K.loop_body rp hp t),
    K.W.get_set, K.W.k_stop, K.W.fin_ret, workInv, workPost]

/-- **The spawn targets**: a target the protocol admits is the kid's on the `SemCounter`, so
`dispatch` runs the worker, then its end (`qkid`). -/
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
  refine WP.map (WP.mono ?_ (K.work_spec rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gW rp 0 false 0 = G 1 from hgu.symm, upd_same]
        exact inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid (FAssn.Unshared.plain rp hplain) hi'

/-! ## `main` -/

/-- **`main`**, from the start memory `m₀` of a translation with no globals: the `SemCounter`
(block 0, a stack block) and its stores in the plain mode; the protocol's start at the spawn; the
worker; the join of the kid, the load of `n` (4), the free. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    (proto K.semOf).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  subst hm₀
  cases io
  have := FOwned.start0_facts (σ := σ₀) (m := Mem.ofGlobals σ₀ []) rfl
  have hzS : (Enc.encode K.zS).size = 24 := by rw [K.zS_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (semOf := K.semOf), inv_spawn (semOf := K.semOf),
    K.work_spec, inv_end (semOf := K.semOf), wp_join (semOf := K.semOf),
    WP.liftMem_pure (proj _ _) rfl, wp_free (semOf := K.semOf), joinedAll_of_threads, K.hsw,
    K.F.b_init, K.F.fin_ret, K.zS_bytes, semBytes]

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

end IoSemCounterCode

end SemCounter
end Zig
