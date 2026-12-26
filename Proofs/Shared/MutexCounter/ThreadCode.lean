import Proofs.Shared.MutexCounter.Protocol
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `std.Thread` `mutexCounter`, once for every translation and every implementation

`mutexCounter` of `examples/threadsync` as a code structure (`ThreadMutexCounterCode`), as
`ThreadHandoffCode` (`Proofs/Shared/Handoff/ThreadCode.lean`) is for its hand-off: the program's
generated functions with their unfolding equations over a normal form (`bodyOf`, `workFn`,
`mainOf`), and the mutex the code calls as its contract (`MutexImpl`). The walks (`work_wp`,
`main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every instance: they use
only the contract's rules and the protocol's steps (`Proofs/Shared/MutexCounter/Protocol.lean`) and never
unfold an implementation. An instance supplies a translation's names (its spawn target, locals,
exits, the `Counter` value its `main` stores, whose bytes are `cnt0`, and the `Counter`'s decoding)
and the code equations; it proves nothing about the protocol.

The `std.Thread` `Counter` has no `io`: the mutex at 0, the counter at 4 (`threadLo`, whose
contended value is the mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1); its calls pass no
`Io` (the contract's `Io` argument is `⟨⟩`). `main` stores the whole `Counter` and reads it back
after its join. The program starts with its globals `gs`, whose memory holds the mutex's
environment (`MutexImpl.env`), as in `Proofs/Shared/MutexCounter/IoCode.lean`; a mutex that asks for
nothing runs from no globals.
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Counter`'s layout with no `io` (module doc), in the block `b`, for a mutex with the
contended value `c` and the environment `env`. -/
def threadLo (b : BlockId) (env : FAssn) (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) : Layout where
  size := 8
  align := 4
  io := 0
  mo := 0
  b := b
  env := env
  c := c
  c_ok := hc
  ok := by decide

namespace ThreadMutexCounterCode

/-- The `Counter`'s bytes after `main`'s store: the mutex and the counter are 0. -/
def cnt0 : Array Byte :=
  Enc.fields 8 [(0, Enc.encode (0 : BitVec 32)), (4, Enc.encode (0 : BitVec 32))]

/-- The `Counter`'s block after `main`'s store. -/
abbrev bs0 : Array Byte := writeBytes (Array.replicate 8 Byte.undef) 0 cnt0

/-- `bs0` field by field, as `inv_start` reads it (the kernel computes `Enc.fields`). -/
theorem bs0_facts : bs0.size = 8 ∧ (bs0.extract 0 bs0.size).extract 0 4 = Enc.encode (0 : BitVec 32) ∧
    (bs0.extract 0 bs0.size).extract 4 (bs0.extract 0 bs0.size).size =
      Enc.encode (0 : BitVec 32) := by
  decide +kernel

variable {Tgt σ E μC : Type}

/-- `work`'s loop body in normal form: the loop-entry tick, the read of the local count `i`; below
2 the mutex's `lock` (at `p`), the increment of the counter (at `p + 4`), `unlock` and the count's
increment (`set1`), then a repeat; else the loop's end (`stop`). -/
def bodyOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (get1 : σ → BitVec 64)
    (set1 : σ → BitVec 64 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let i ← pure (get1 (← get))
  if Zig.lt false i (2 : BitVec 64) then do
    let _ ← callC (lock p ⟨⟩)
    let pn ← callMC (ptrProject p (·.add 4))
    let n ← Zig.load (BitVec 32) 4 pn
    let n' ← Zig.add false n (1 : BitVec 32)
    Zig.store (α := BitVec 32) 4 pn n'
    let _ ← callC (unlock p ⟨⟩)
    let i' ← Zig.add false i (1 : BitVec 64) (safe := false)
    modify (fun s => set1 s i')
    pure rep
  else pure stop

/-- `work` in normal form: the count starts at 0, the loop, then `k`, the generated match after the
loop, and `fin`, the match on the function's exit. -/
def workFn [Inhabited σ] (set1 : σ → BitVec 64 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (fun s => set1 s 0)
      let y ← loop (body p) again
      k y) : CM Tgt σ E) default
  fin e

/-- `main` in normal form: the `Counter` (a stack block; the locals `init` hold its pointer, `bOf`)
and the store of its start value `zC`, the spawn of the kid (`sw`; its failure is the result),
`work`, the join of the kid and the load of the whole `Counter`, whose counter (`nOf`) is the
result; the free of the `Counter`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μC] (sw : Ptr → Tgt) (zC : μC) (work : Ptr → ConcM Tgt Unit)
    (nOf : μC → BitVec 32) (ret : Except ErrName (BitVec 32) → E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 8 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μC) 4 (bOf s) zC
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (work (bOf s))
        let _ ← joinC tid
        let c ← Zig.load μC 4 (bOf s)
        pure (ret (.ok (nOf c)))) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end ThreadMutexCounterCode

/-- The `std.Thread` `mutexCounter`'s code in a program's generated code (module doc). -/
structure ThreadMutexCounterCode (Tgt : Type) where
  /-- The mutex the code calls. -/
  M : MutexImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  /-- The `Counter`: its start value, which `main` stores (its bytes are `cnt0`), its counter, and
  its decoding from a mutex word and the counter 4. -/
  μC : Type
  [encC : Enc μC]
  zC : μC
  zC_bytes : Enc.encode zC = ThreadMutexCounterCode.cnt0
  nOf : μC → BitVec 32
  size_eq : Enc.size μC = 8
  decode : ∀ {bs : Array Byte} {w : BitVec 32}, bs.size = 8 →
    (intOfBytes 32 (bs.extract 0 4)).run = some (.ok w) →
    (intOfBytes 32 (bs.extract 4 8)).run = some (.ok (BitVec.ofNat 32 4)) →
    ∃ v, Enc.decode (α := μC) (bs.extract 0 (0 + Enc.size μC)) = pure v ∧
      nOf v = BitVec.ofNat 32 4
  /-- The kid's spawn target and its reader. -/
  sw : Ptr → Tgt
  workOf : Tgt → Option Ptr
  hsw : ∀ p, workOf (sw p) = some p := by intros; rfl
  /-- `work`: its locals (with the count) and exits (the loop's repeat and end, the return). -/
  σw : Type
  [inhw : Inhabited σw]
  get1 : σw → BitVec 64
  set1 : σw → BitVec 64 → σw
  get_set : ∀ s v, get1 (set1 s v) = v := by intros; rfl
  Ew : Type
  rep : Ew
  stop : Ew
  wret : Ew
  again : Ew → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The loop's body. -/
  body : Ptr → CM Tgt σw Ew
  body_eq : ∀ p, body p = ThreadMutexCounterCode.bodyOf M.lock M.unlock get1 set1 rep stop p
  /-- The generated match after the loop, and the one on `work`'s exit. -/
  kw : Ew → CM Tgt σw Ew
  kw_stop : kw stop = pure wret := by rfl
  wfin : Ew → ConcM Tgt Unit
  wfin_ret : wfin wret = pure () := by rfl
  work : Ptr → ConcM Tgt Unit
  work_eq : ∀ p, work p = ThreadMutexCounterCode.workFn set1 body again kw wfin p
  /-- The spawn targets: the kid's target runs `work`. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, workOf tgt = some p → dispatch tgt = (fun _ => ()) <$> work p
  /-- `main`: its locals (with the `Counter`'s pointer) and exits. -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = ThreadMutexCounterCode.mainOf sw zC work nOf ret fin init bOf

namespace ThreadMutexCounterCode

attribute [instance] ThreadMutexCounterCode.encC ThreadMutexCounterCode.inhw

variable {Tgt : Type} (K : ThreadMutexCounterCode Tgt) (b : BlockId)

/-- The `Counter`'s layout of the instance in the block `b`: its mutex's contended value and
environment. -/
abbrev lo : Layout := threadLo b (K.M.env ⟨⟩) K.M.c K.c_ok

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.workOf

/-! ## `work` -/

/-- `work`'s loop invariant: thread `t` did `get1` increments and is out of the lock's code. -/
def workInv (rp : Res) (t : ThreadId) (s : K.σw) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = t ∧ ∃ k, (K.get1 s).toNat = k ∧ k ≤ 2 ∧ (K.P b).inv (upd G t (gOut #[] rp k)) m

/-- `work`'s loop ends after 2 increments. -/
def workPost (rp : Res) (t : ThreadId) (r : K.Ew × K.σw) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  r.1 = K.stop ∧ m.current = t ∧ ∃ k, k = 2 ∧ (K.P b).inv (upd G t (gOut #[] rp k)) m

/-- One run of `work`'s loop: `lock`, the increment of the counter, `unlock`. Walked by `fsym` in
its `WP` mode, with the protocol's steps and the mutex contract's rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.σw)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (h : K.workInv b rp t s G m d) :
    (K.P b).WP t ((K.body (K.lo b).st.ptr).run s) (fun r G' m' d' =>
      if K.again r.1 then K.workInv b rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σw) => 0) s)
      else K.workPost b rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hk, hle, hi⟩ := h
  rw [K.body_eq, bodyOf]
  fsym [(fits (Lo := K.lo b) (workOf := K.workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := K.lo b) (workOf := K.workOf) _ _) rfl,
    K.M.lock_wp (fits (Lo := K.lo b) (workOf := K.workOf)) rfl rfl rfl _ (gOut #[] rp k) _ _ trivial
      hp ⟨⟩ (gives (Lo := K.lo b)),
    K.M.unlock_wp (fits (Lo := K.lo b) (workOf := K.workOf)) rfl rfl rfl _
      (gHold #[] rp (k + 1) _) _ _ (K.M.unlock_unmetered_pre _ _ hp.unmetered) ⟨⟩
      (gives (Lo := K.lo b)),
    (fits (Lo := K.lo b) (workOf := K.workOf)).wp_hold (g' := gHold #[] rp k),
    (fits (Lo := K.lo b) (workOf := K.workOf)).wp_hold (g' := gHold #[] rp (k + 1)),
    U_hold (Lo := K.lo b), shape_next, sum_le4, sum_next,
    set_out, set_hold, ph_out, ph_hold, K.get_set, K.again_rep, K.again_stop, workInv, workPost]

/-- **`work`**: two runs of its loop. -/
theorem work_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hw : AtWork (K.lo b) K.workOf #[] rp t 0 G m) (hc : m.current = t) :
    (K.P b).WP t (K.work (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      AtWork (K.lo b) K.workOf #[] rp t 2 G' m') G m d := by
  simp only [atWork_free (Lo := K.lo b) rfl] at hw ⊢
  rw [K.work_eq, workFn]
  fsym [WP.loop _ _ (K.workInv b rp t) (fun _ => 0) (K.workPost b rp t) (K.loop_body b rp hp t),
    K.get_set, K.kw_stop, K.wfin_ret, workInv, workPost]

/-- **The spawn targets**: a target the protocol admits is the kid's on the `Counter`, so
`dispatch` runs `work`, then its end (`qkid`). -/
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
  replace hpl := sep_mono_left (fun _ h => h ▸ hpl) (Res.addTurns_sep
    ⟨FHeap.empty, Know.none, Ghost.plain⟩ ((K.lo gs.length).tn 28))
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
