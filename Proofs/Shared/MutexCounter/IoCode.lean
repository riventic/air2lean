import Proofs.Shared.Counted.Loop
import Proofs.Shared.MutexCounter.Protocol

/-!
# The `std.Io` `mutexCounter`, once for every translation and every implementation

`mutexCounter` of `examples/sync` as a code structure (`IoMutexCounterCode`), as
`ThreadMutexCounterCode` (`Proofs/Shared/MutexCounter/ThreadCode.lean`) is for the `std.Thread` program:
the program's generated functions with their unfolding equations over a normal form (`work`: the
counted loop of `Proofs/Shared/Counted/Loop.lean`, between the mutex's `lock` and `unlock`; `main`: its
`mainOf` with the tail `tailOf`), and the mutex the code calls as its contract (`MutexImpl`).
The walks (`loop_body`, `work_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contract's rules and the protocol's steps
(`Proofs/Shared/MutexCounter/Protocol.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the value its `main` stores into the mutex
with its bytes) and the code equations; it proves nothing about the protocol.

The `std.Io` `Counter`'s layout (`ioLo`): `io` at 0, the mutex at 16 (stored with alignment 4),
the counter at 20; the mutex's contended value is 2.
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

/-- The `std.Io` `Counter`'s layout (module doc). -/
def ioLo : Layout where
  size := 24
  align := 8
  io := 16
  mo := 16
  c := 2
  c_ok := by decide
  ok := by decide

namespace IoMutexCounterCode

variable {Tgt σ E : Type}

/-- `main` after its spawn, in normal form: `work` on the `Counter`, the join of the kid and the
load of the counter. -/
def tailOf (work : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (_ : Io)
    (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let _ ← callC (work p)
  let _ ← joinC tid
  let pn ← callMC (ptrProject p (·.add 20))
  let v ← Zig.load (BitVec 32) 4 pn
  pure (ret (.ok v))

end IoMutexCounterCode

/-- The `std.Io` `mutexCounter`'s code in a program's generated code (module doc). -/
structure IoMutexCounterCode (Tgt : Type) where
  /-- The mutex the code calls; its contended value is the layout's. -/
  M : MutexImpl Tgt
  hM : M.c = 2
  envM : EnvFree M.env := by exact .emp
  /-- The mutex's start value, which `main` stores: the free lock word. -/
  μ : Type
  [enc : Enc μ]
  zM : μ
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  /-- `work`: the counted loop between the mutex's `lock` and `unlock`. -/
  W : Counted.Code Tgt M.lock M.unlock 16 20
  /-- The kid's spawn target and its inverse (`workOf`: a target's `Counter`); the kid's target
  runs `work`. -/
  sw : Ptr → Tgt
  workOf : Tgt → Option Ptr
  hsw : ∀ p, workOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, workOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p := by
    intro tgt p h; cases tgt <;> cases h; rfl
  /-- `main`: the `Counter` (24 bytes) with the mutex's start value, then `tailOf`. -/
  Mn : Counted.Main Tgt 24 16 20 4 sw zM (IoMutexCounterCode.tailOf W.work)

namespace IoMutexCounterCode

attribute [instance] IoMutexCounterCode.enc IoMutexCounterCode.envM

variable {Tgt : Type} (K : IoMutexCounterCode Tgt)

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto ioLo K.workOf

/-! ## `work` -/

/-- `work`'s fact after `k` runs of its loop: thread `t` did `k` increments and is out of the
lock's code. -/
def workAt (rp : Res) (t : ThreadId) (k : Nat) (G : ThreadId → Gh) (m : Mem) : Prop :=
  K.P.inv (upd G t (gOut rp k)) m

/-- One run of `work`'s loop: `io`, `lock`, the increment of the counter, `io`, `unlock`. Walked
by `fsym` in its `WP` mode, with the protocol's steps and the mutex contract's rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.W.Inv t (K.workAt rp t) s G m d) :
    K.P.WP t ((K.W.body sPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.W.Inv t (K.workAt rp t) r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.W.Post t (K.workAt rp t) r G' m' d') G m d := by
  obtain ⟨hc, k, (hi : K.P.inv (upd G t (gOut rp k)) m), hk, hle⟩ := h
  rw [K.W.body_eq, Counted.bodyOf]
  fsym [(fits (Lo := ioLo) (workOf := K.workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := ioLo) (workOf := K.workOf) _ _) rfl,
    (fits (Lo := ioLo) (workOf := K.workOf)).wp_readIo ioLo.st (a := 8) rfl (by decide)
      (fun _ _ _ hu => ⟨_, hu.rest, fun _ _ => id⟩) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht _ => U_rec _ hu ht),
    K.M.lock_wp (fits (Lo := ioLo) (workOf := K.workOf)) rfl rfl K.hM.symm _ (gOut rp k) _ _
      trivial hp (hgv := EnvFree.gives _),
    K.M.unlock_wp (fits (Lo := ioLo) (workOf := K.workOf)) rfl rfl K.hM.symm _ _ _ _ _
      (EnvFree.gives _),
    (fits (Lo := ioLo) (workOf := K.workOf)).wp_hold (g' := gHold rp k),
    (fits (Lo := ioLo) (workOf := K.workOf)).wp_hold (g' := gHold rp (k + 1)),
    U_hold (Lo := ioLo), shape_next, sum_le4, sum_next, set_out, set_hold, ph_out, ph_hold,
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_setCnt, K.W.again_rep, K.W.again_stop,
    Counted.Code.Inv, Counted.Code.Post, workAt]

/-- **`work`**: two runs of its loop (`Counted.Code.work_wp`). -/
theorem work_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : K.P.inv (upd G t (gOut rp 0)) m) (hc : m.current = t) :
    K.P.WP t (K.W.work sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gOut rp 2)) m') G m d :=
  K.W.work_wp K.P t (K.workAt rp t) sPtr (K.loop_body rp hp t) G m d hi hc

/-- **The spawn targets**: a target the protocol admits is the kid's on the `Counter`, so
`dispatch` runs `work`, then the kid's end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : K.P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : K.P.inv G m) :
    K.P.WP u (K.dispatch tgt) (K.P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    have := (shape_work hU.shape (t := u) (k := 0) (by show (G u).2 = _; rw [hgu])).1
    unfold ThreadId at *; omega
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.work_wp rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gOut rp 0 = G 1 from hgu.symm, upd_same]
        exact fits.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid (FAssn.Unshared.plain rp hplain) hi'

/-! ## `main` -/

/-- **`main`**, from the start memory `m₀` of a translation with no globals: the `Counter` (block
0, a stack block) and its stores in the plain mode; the protocol's start at the spawn; `work`;
the join of the kid, the load of the counter (4) and the free. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    K.P.WP 0 (K.Mn.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  rw [K.Mn.main_eq, Counted.mainOf]
  fsym [FTriple.allocStack', inv_start (Lo := ioLo) (workOf := K.workOf),
    inv_spawn (Lo := ioLo) (workOf := K.workOf), K.work_wp, inv_end (Lo := ioLo) (workOf := K.workOf),
    wp_join (Lo := ioLo) (workOf := K.workOf), WP.liftMem_pure (StructLo.proj (S := ioLo.st) _ _) rfl,
    Mem.Freeable.of_clocksLe, joinedAll_of_threads, StructLo.BlkOk, Layout.st,
    K.hsw, K.Mn.c_init, K.zM_bytes, K.Mn.fin_ret, tailOf, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io)

include henv

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.Mn.main io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 4 := by
  obtain ⟨_, _, hv, -⟩ := K.P.run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io) h
  exact hv

/-- **No run of `mutexCounter` gives an error**: no data race on the counter, no deadlock at the
futex, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.Mn.main io) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  K.P.run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp rfl io)

end Results

end IoMutexCounterCode

end MutexCounter
end Zig
