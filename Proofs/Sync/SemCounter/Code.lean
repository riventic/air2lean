import Proofs.Shared.Counted.Loop
import Proofs.Sync.SemCounter.Start

/-!
# `semaphoreCounter`, once for every translation and every implementation

`semaphoreCounter` of `examples/sync` as a code structure (`SemCounterCode`): the program's
generated functions with their unfolding equations over a normal form (`semWork`: the counted
loop of `Proofs/Shared/Counted/Loop.lean`, between the semaphore's `wait` and `post`; `main`: its
`mainOf` with the tail `tailOf`), and the semaphore the code calls as its contract (`SemImpl`).
The walks (`loop_body`, `work_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contract's rules (through the protocol's
operations, `Proofs/Sync/SemCounter/Ops.lean`) and never unfold an implementation. An instance
supplies a translation's names (its spawn target, locals, exits, the value its `main` stores
into the semaphore with its bytes) and the code equations; it proves nothing about the protocol.

The `SemCounter`'s layout (`Counted.Site`): `io` at 0 with the semaphore at `so = 16`, or no `io` and
the semaphore at 0; its count at `so`, its mutex at `so + 8`, its condition's state and epoch at
`so + 12` and `so + 16`, and `n` at `so + 24`.
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Zig Zig.FAssn Counted

namespace SemCounterCode

variable {Tgt σ E : Type}

/-- `main` after its spawn, in normal form: `semWork` on the `SemCounter`, the join of the kid
and the load of `n`. -/
def tailOf (so : Nat) (work : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (_ : Io)
    (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let _ ← callC (work p)
  let _ ← joinC tid
  let pn ← callMC (ptrProject p (·.add ((so + 24 : Nat) : Int)))
  let v ← Zig.load (BitVec 32) 4 pn
  pure (ret (.ok v))

/-- The semaphore's start value, in bytes. -/
def semBytes : Array Byte := Enc.fields 24 [(0, Enc.encode (1 : BitVec 64)),
  (8, Enc.encode (0 : BitVec 32)), (12, Enc.encode (0 : BitVec 64))]

end SemCounterCode

/-- `semaphoreCounter`'s code in a program's generated code (module doc). -/
structure SemCounterCode (Tgt : Type) where
  /-- The semaphore's offset in the `SemCounter` (`Counted.Site`). -/
  so : Nat := 16
  so_ok : so = 0 ∨ so = 16 := by decide
  /-- The semaphore the code calls, and its mutex's contended value. -/
  S : SemImpl Tgt
  c : Nat := 2
  c_ok : c = 1 ∨ c = 2 ∨ c = 3 := by decide
  hS : c = S.c
  /-- What `main` stores: the semaphore's start value (one permit, a free mutex and a condition
  with no waiter), or with no `io` the whole `SemCounter`, that value and `n = 0`. -/
  μ : Type
  [enc : Enc μ]
  zS : μ
  zS_bytes : Enc.encode zS =
    if so = 0 then
      Enc.fields 32 [(0, SemCounterCode.semBytes), (24, Enc.encode (0 : BitVec 32))]
    else SemCounterCode.semBytes
  /-- `semWork`: the counted loop between the semaphore's `wait` and `post`. -/
  W : Counted.Code Tgt S.wait S.post so ((so + 24 : Nat) : Int)
  /-- The kid's spawn target and its inverse (`semOf`: a target's `SemCounter`); the kid's
  target runs `semWork`. -/
  sw : Ptr → Tgt
  semOf : Tgt → Option Ptr
  hsw : ∀ p, semOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, semOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p := by
    intro tgt p h; cases tgt <;> cases h; rfl
  /-- `main`: the `SemCounter` with its start value, then `tailOf`. -/
  M : Counted.Main Tgt (so + 32) so ((so + 24 : Nat) : Int) 8 sw zS
    (SemCounterCode.tailOf so W.work)

namespace SemCounterCode

attribute [instance] SemCounterCode.enc

variable {Tgt : Type} (K : SemCounterCode Tgt)

/-- The `SemCounter`'s site after `n` globals, with the environment of the instance's semaphore. -/
abbrev site (n : Nat) : Site where
  b := n
  env := K.S.env ⟨⟩
  so := K.so
  so_ok := K.so_ok
  c := K.c
  c_ok := K.c_ok

section Walks

variable [Site]

/-- The site of the walks: any one with the instance's layout whose protocol gives the semaphore's
environment. -/
structure At : Prop where
  so_eq : Site.so = K.so
  c_eq : Site.c = K.S.c
  gives : (proto K.semOf).Gives (K.S.env ⟨⟩)

variable {K}

/-! ## `semWork` -/

/-- `semWork`'s fact after `k` runs of its loop: thread `t` did `k` increments and has no
permit. -/
def workAt (rp : Res) (t : ThreadId) (k : Nat) (G : ThreadId → Gh) (m : Mem) : Prop :=
  (proto K.semOf).inv (upd G t (gW rp k false 0)) m

/-- One run of `semWork`'s loop: `io`, `wait`, the increment of `n`, `io`, `post`. Walked by
`fsym` in its `WP` mode, with the protocol's steps and the semaphore's contract as rules. -/
theorem At.loop_body (hS : K.At) (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ)
    (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : Counted.Code.body.inv K.W t (workAt (K := K) rp t) s G m d) :
    (proto K.semOf).WP t ((K.W.body sPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then Counted.Code.body.inv K.W t (workAt (K := K) rp t) r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.W.Post t (workAt (K := K) rp t) r G' m' d') G m d := by
  obtain ⟨hc, k, hk, hle, (hi : (proto K.semOf).inv (upd G t (gW rp k false 0)) m)⟩ := h
  rw [K.W.body_eq_at (no' := ((Site.so + 24 : Nat) : Int)) hS.so_eq.symm (by rw [hS.so_eq]),
    Counted.bodyOf]
  fsym [(fits (semOf := K.semOf)).wp_tick_plain,
    WP.liftMem_pure (projI (semOf := K.semOf) _ _) rfl,
    WP.liftMem_pure (objI (semOf := K.semOf) _) rfl, wp_ioAt (semOf := K.semOf),
    wp_wait (semOf := K.semOf) K.S hS.c_eq rfl _ _ hp ⟨⟩ hS.gives,
    wp_ownN (semOf := K.semOf), wp_own (semOf := K.semOf), hold_le (semOf := K.semOf),
    wp_postN (semOf := K.semOf) K.S hS.c_eq rfl _ _ hp (io := ⟨⟩) (hgv := hS.gives),
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_setCnt, K.W.again_rep, K.W.again_stop,
    Counted.Code.body.inv, Counted.Code.Post, workAt]

/-- **`semWork`**: two runs of its loop (`Counted.Code.work_wp`). -/
theorem At.work_wp (hS : K.At) (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (proto K.semOf).inv (upd G t (gW rp 0 false 0)) m) (hc : m.current = t) :
    (proto K.semOf).WP t (K.W.work sPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.semOf).inv (upd G' t (gW rp 2 false 0)) m') G m d :=
  K.W.work_wp (proto K.semOf) t (workAt (K := K) rp t) sPtr (hS.loop_body rp hp t) G m d hi hc

/-- **The spawn targets**: a target the protocol admits is the kid's on the `SemCounter`, so
`dispatch` runs `semWork`, then the kid's end (`qkid`). -/
theorem At.dispatch_wp (hS : K.At) (tgt : Tgt) (g : Gh) (hg : (proto K.semOf).init tgt g)
    (u : ThreadId)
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
  refine WP.map (WP.mono ?_ (hS.work_wp rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gW rp 0 false 0 = G 1 from hgu.symm, upd_same]
        exact fits.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid (FAssn.Unshared.plain rp hplain) hi'

/-! ## `main` -/

omit [Site] in
variable (K) in
/-- The start value has the semaphore's 24 bytes, or the `SemCounter`'s 32. -/
theorem zS_size : (Enc.encode K.zS).size = if K.so = 0 then 32 else 24 := by
  rw [K.zS_bytes]; split <;> decide +kernel

-- Two walks: `main` with an `io` before the semaphore, and without.
set_option maxHeartbeats 400000 in
/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
site's environment: the `SemCounter` (the block after the globals, a stack block) and its stores
in the plain mode; the protocol's start at the spawn; `semWork`; the join of the kid, the load of
`n` (4) and the free. -/
theorem At.main_wp (hS : K.At) {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env)
    {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (proto K.semOf).WP 0 (K.M.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzL := K.zS_size
  have hzB := K.zS_bytes
  rw [← hS.so_eq] at hzL hzB
  rcases Site.so_ok with h | h <;> rw [h] at hzL hzB <;>
  rw [K.M.main_eq_at (by rw [← hS.so_eq, h]) (hS.so_eq.symm.trans h) (by rw [← hS.so_eq, h])
      (congrArg (tailOf · K.W.work K.M.ret) hS.so_eq.symm),
    Counted.mainOf] <;>
  fsym [FTriple.allocStack', inv_start (semOf := K.semOf) h hG, inv_spawn (semOf := K.semOf),
    hS.work_wp, inv_end (semOf := K.semOf), wp_join (semOf := K.semOf),
    WP.liftMem_pure (projB _ _) rfl, blk_start h,
    StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks, allConsumed_of_threads,
    K.hsw, K.M.c_init, hzB, K.M.fin_ret, tailOf, hb]

end Walks

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.S.env ⟨⟩))

include henv hfit hE

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), from
globals that hold the semaphore's environment. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.M.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 4 := by
  letI := K.site gs.length
  obtain ⟨_, _, hv, -⟩ := (proto K.semOf).run_sound env (Proto.of_available henv) K.dispatch G0
    (At.dispatch_wp ⟨rfl, K.hS, gives⟩) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (At.main_wp ⟨rfl, K.hS, gives⟩ hfit rfl hE rfl io) h
  exact hv

/-- **No run of `semaphoreCounter` gives an error**, from such globals: no data race on `n`, no
deadlock, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.M.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  (proto K.semOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (At.dispatch_wp ⟨rfl, K.hS, gives⟩)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (At.main_wp ⟨rfl, K.hS, gives⟩ hfit rfl hE rfl io)

end Results

end SemCounterCode

end SemCounter
end Zig
