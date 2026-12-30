import Proofs.Shared.MutexCounter.ThreadInv
import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Inv.Protocol

/-!
# The `std.Thread` `mutexCounter`: the walks, once for every translation and every implementation

The functions of a code structure `ThreadMutexCounterCode` (`ThreadForms.lean`) keep the protocol, and the results for every
instance. They use only the mutex contract's rules and the protocol's steps (`Protocol.lean`) and never unfold an
implementation. The invariant of `work`'s loop is generated (`ThreadInv.lean`).
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

namespace ThreadMutexCounterCode

variable {Tgt : Type} (K : ThreadMutexCounterCode Tgt) (b : BlockId)

/-! ## `work` -/

/-- **`work`**: two runs of its loop. -/
theorem work_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hw : AtWork (K.lo b) K.workOf #[] rp t 0 G m) (hc : m.current = t) :
    (K.P b).WP t (K.work (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      AtWork (K.lo b) K.workOf #[] rp t 2 G' m') G m d := by
  simp only [atWork_free (Lo := K.lo b) rfl] at hw ⊢
  rw [K.work_eq, workFn]
  fsym [(fits (Lo := K.lo b) (workOf := K.workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := K.lo b) (workOf := K.workOf) _ _) rfl,
    wp_lock (Lo := K.lo b) (workOf := K.workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    wp_unlock (Lo := K.lo b) (workOf := K.workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    WP.loop_count (g := gOut #[] rp) 2 _ _ (ThreadMutexCounterCode.body.inv K (K.lo b) K.workOf #[] t rp),
    (fits (Lo := K.lo b) (workOf := K.workOf)).wp_hold (g' := gHold #[] rp (K.get1 _).toNat),
    wp_incr (Lo := K.lo b) (workOf := K.workOf) rfl rfl,
    U_hold (Lo := K.lo b), shape_next, sum_le4, sum_next, set_out, set_hold, ph_out, ph_hold,
    K.body_eq, bodyOf, K.get_set, K.again_rep, K.again_stop, K.kw_stop, K.wfin_ret,
    ThreadMutexCounterCode.body.inv]

/-- **The spawn targets**: a target the protocol admits is the kid's on the `Counter`, so
`dispatch` runs `work`, then its end (`qend`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (K.P b).inv G m) :
    (K.P b).WP u (K.dispatch tgt) ((K.P b).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    have := (shape_work hU.shape (t := u) (k := 0) (by show (G u).2 = _; rw [hgu])).1
    unfold ThreadId at *; omega
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  have hg : gOut #[] (rp.addTurns ((K.lo b).left 0)) 0 = G 1 := hgu.symm
  refine WP.map (WP.mono ?_ (K.work_wp b rp (Res.plain_of hplain) 1 G _ d
    ⟨by rw [hg, upd_same]; exact fits.inv_cur 1 hi (by rw [hgu]; nofun), .inl rfl⟩ rfl))
  exact fun _ _ _ _ h => (qend (FAssn.Unshared.plain rp hplain) h.2 h.1).kid

/-! ## `main` -/

/-- **`main`'s load of the whole `Counter`** after its join: the counter is 4; no race, `main`
owns both words (`main_counter`). -/
theorem wp_counter {G : ThreadId → Gh} {m : Mem} {n : Nat}
    {own : ThreadId → Res} {rX r : Res} {w : Nat} (ho : FOwned (upd own 0 r) rX m)
    (hc : m.current = 0) (ht : 0 < m.threads.size)
    (hp : ((fun r => r = own 0) ⋆
      (up (pts ((K.lo b).st.ptr.add ((K.lo b).mo + 4)) 4 (BitVec.ofNat 32 4)) ⋆
      fun r => r = (L (K.lo b)).wordR m)) r) (hb : (K.lo b).st.BlkOk m) (hcl : m.ClocksLe)
    (hw : (L (K.lo b)).U32 m (BitVec.ofNat 32 w))
    {Q : K.μC → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ c m', K.nOf c = BitVec.ofNat 32 4 → (K.lo b).st.BlkOk m' → m'.ClocksLe →
      m'.threads = m.threads → Q c G m' n) :
    (K.P b).WP 0 (ConcM.liftMem (load K.μC 4 (K.lo b).st.ptr) : ConcM Tgt K.μC) Q G m n := by
  obtain ⟨blk, hblk, hl, hsz, hk, hA, hw4, hn4, hnr⟩ := main_counter ho hc ht hp hb hw
  have hacc : m.access (K.lo b).st.ptr (Enc.size K.μC) 4 = pure (b, blk, 0) :=
    access_of (p := (K.lo b).st.ptr) rfl hblk hl (Int.le_refl _)
      (by rw [hsz, K.size_eq]; exact of_decide_eq_true rfl)
      (by simpa using hA) (by rw [hk]; simp [BlockKind.mappedLo])
  have hn4' : Enc.decode (α := BitVec 32) (blk.bytes.extract 4 8) = pure (BitVec.ofNat 32 4) := hn4
  obtain ⟨v, hd, hv⟩ := K.decode (bs := blk.bytes) (by rw [hsz]; rfl) hw4 (by
    show (Enc.decode (α := BitVec 32) _).run = _; rw [hn4']; rfl)
  have hrun : (load K.μC 4 (K.lo b).st.ptr).run m =
      pure (v, m.recordAt b 0 (Enc.size K.μC) .read) :=
    load_run hacc hd (by rw [hk]; decide) (by rw [K.size_eq]; exact hnr .read)
  refine WP.liftMem (fun e he => (MemM.noErr_of_run hrun e he).elim) fun v' m' hr => ?_
  rw [hrun] at hr
  simp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run, Option.some.injEq, Except.ok.injEq,
    Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, h _ _ hv ⟨blk, hblk, hl, hsz, hk⟩ (hcl.recordAt _ _ _ _) rfl⟩

/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
mutex's environment: the `Counter` (the block after the globals, a stack block) and its store; the
protocol's start at the spawn; `work`; the join of the kid, the load of the `Counter`, the free. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩)) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (d : Nat) :
    (K.P gs.length).WP 0 K.main QM (GS (K.lo gs.length)) { m₀ with current := 0 } d := by
  obtain ⟨rB, hB, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  clear hm₀ hE
  replace ho := ho.addTurns (by show m₀.threads.size = 1; rw [hth]; rfl) (fun _ => rfl)
    (fun _ => by rw [hB.1]; rfl) ((K.lo gs.length).tn 28)
  rw [upd_self] at hpl
  replace hpl := Res.addTurns_of hpl ((K.lo gs.length).tn 28)
  have hzC : (Enc.encode K.zC).size = 8 := by rw [K.zC_bytes]; decide +kernel
  obtain ⟨hs, hW, hC⟩ := bs0_facts
  rw [K.main_eq, mainOf]
  fsym [FTriple.allocStack',
    wp_spawn (Lo := K.lo gs.length) (workOf := K.workOf) (hB := hB) (hs := hs) (hW := hW) (hC := hC)
      (hIo := fun h => absurd h (by show ¬ (bs0.extract 0 0).size = 16; simp)),
    K.work_wp gs.length, wp_join (Lo := K.lo gs.length) (workOf := K.workOf), K.wp_counter gs.length,
    StructLo.BlkOk.freeable, allConsumed_of_threads, K.hsw, K.b_init, K.zC_bytes, K.fin_ret, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩))

include henv hfit hE

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), from globals
that hold the mutex's environment. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 4 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length).run_sound env (Proto.of_available henv) K.dispatch _
    (K.dispatch_wp _) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp hfit hE rfl) h
  exact hv

/-- **No run of `mutexCounter` gives an error**, from such globals: no data race on the counter, no
deadlock at the futex, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P gs.length).run_safe env (Proto.of_available henv) K.dispatch _ rfl (K.dispatch_wp _)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl) (K.main_wp hfit hE rfl)

end Results

end ThreadMutexCounterCode

end MutexCounter
end Zig
