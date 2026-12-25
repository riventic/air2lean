import TwoLocks.Ops

/-!
# `twoLocks`, once for every translation and every mutex

The functions of two_locks.zig as a code structure (`TwoLockCode`): normal forms over the two
operations `lk`, `ul` of the mutex the code calls (`bothOf`, `innerOf`, `workOf`, `readOf`,
`mainOf`), a translation's names with their unfolding equations, and the mutex as its contract
(`MutexImpl`). The walks and the results are stated once, for every instance: they use the
contract's rules in the lock order (`TwoLock`) and the client's steps (`TwoLocks/Ops.lean`), and
never unfold an implementation.
-/

namespace Zig
namespace TwoLocksClient

open Conc Conc.Proto Zig Zig.FAssn Zig.TwoLock

/-- A generated function's frame: its locals, its exits and the generated match on them. -/
structure Frame (Tgt α : Type) where
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : α → E
  fin : E → ConcM Tgt α
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl

attribute [instance] Frame.inh

section Forms

variable {Tgt : Type}

/-- `both`: `b` nested in `a`, one increment of each counter. -/
def bothOf (lk ul : Ptr → Io → ConcM Tgt Unit) (F : Frame Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pa ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pa io)
      let px ← callMC (ptrProject p (·.add 20))
      let x ← Zig.load (BitVec 32) 4 px
      let x' ← Zig.add false x (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 px x'
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pb io)
      let py ← callMC (ptrProject p (·.add 28))
      let y ← Zig.load (BitVec 32) 4 py
      let y' ← Zig.add false y (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 py y'
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pb io)
      let pa ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pa io)
      pure (F.ret ())) : CM Tgt F.σ F.E) default
  F.fin e

/-- `inner`: `b` alone, one increment of `y`. -/
def innerOf (lk ul : Ptr → Io → ConcM Tgt Unit) (F : Frame Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pb io)
      let py ← callMC (ptrProject p (·.add 28))
      let y ← Zig.load (BitVec 32) 4 py
      let y' ← Zig.add false y (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 py y'
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pb io)
      pure (F.ret ())) : CM Tgt F.σ F.E) default
  F.fin e

/-- `work`: `both`, then `inner`. -/
def workOf (both inner : Ptr → ConcM Tgt Unit) (F : Frame Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let _ ← callC (both p)
      let _ ← callC (inner p)
      pure (F.ret ())) : CM Tgt F.σ F.E) default
  F.fin e

/-- `read`: both counters under both locks; the result is `10 * x + y`. -/
def readOf (lk ul : Ptr → Io → ConcM Tgt Unit) (F : Frame Tgt (BitVec 32)) (p : Ptr) :
    ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      let pa ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pa io)
      let px ← callMC (ptrProject p (·.add 20))
      let x ← Zig.load (BitVec 32) 4 px
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pb io)
      let py ← callMC (ptrProject p (·.add 28))
      let y ← Zig.load (BitVec 32) 4 py
      let pb ← callMC (ptrProject p (·.add 24))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pb io)
      let pa ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pa io)
      let z ← Zig.mul false (10 : BitVec 32) x
      let r ← Zig.add false z y
      pure (F.ret r)) : CM Tgt F.σ F.E) default
  F.fin e

/-- `twoLocks`: the `Pair` on the stack with both mutexes at their start value `z`, the spawn of
the child (`sw`), `work`, the join, `read`. -/
def mainOf {μ : Type} [Enc μ] (work : Ptr → ConcM Tgt Unit) (read : Ptr → ConcM Tgt (BitVec 32))
    (sw : Ptr → Tgt) (z : μ) (F : Frame Tgt (Except ErrName (BitVec 32))) (init : Ptr → F.σ)
    (pOf : F.σ → Ptr) (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 32 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (pOf s) io
      let pa ← callMC (ptrProject (pOf s) (·.add 16))
      Zig.store (α := μ) 4 pa z
      let px ← callMC (ptrProject (pOf s) (·.add 20))
      Zig.store (α := BitVec 32) 4 px (0 : BitVec 32)
      let pb ← callMC (ptrProject (pOf s) (·.add 24))
      Zig.store (α := μ) 4 pb z
      let py ← callMC (ptrProject (pOf s) (·.add 28))
      Zig.store (α := BitVec 32) 4 py (0 : BitVec 32)
      let t ← spawnC (sw (pOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (F.ret (.error n))
      | .ok tid => do
        let _ ← callC (work (pOf s))
        let _ ← joinC tid
        let v ← callC (read (pOf s))
        pure (F.ret (.ok v))) : CM Tgt F.σ F.E) (init s1)
  Zig.free s1
  F.fin e

end Forms

/-- **`twoLocks` in a program's generated code** (module doc). -/
structure TwoLockCode (Tgt : Type) where
  /-- The mutex the code calls: any implementation of the contract. -/
  M : MutexImpl Tgt
  hM : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  /-- The mutex's start value: the free lock word. -/
  μ : Type
  [enc : Enc μ]
  zM : μ
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  Fb : Frame Tgt Unit
  both : Ptr → ConcM Tgt Unit
  both_eq : ∀ p, both p = bothOf M.lock M.unlock Fb p
  Fi : Frame Tgt Unit
  inner : Ptr → ConcM Tgt Unit
  inner_eq : ∀ p, inner p = innerOf M.lock M.unlock Fi p
  Fw : Frame Tgt Unit
  work : Ptr → ConcM Tgt Unit
  work_eq : ∀ p, work p = workOf both inner Fw p
  Fr : Frame Tgt (BitVec 32)
  read : Ptr → ConcM Tgt (BitVec 32)
  read_eq : ∀ p, read p = readOf M.lock M.unlock Fr p
  /-- The child's spawn target and its inverse (`wOf`: a target's `Pair`). -/
  sw : Ptr → Tgt
  wOf : Tgt → Option Ptr
  hsw : ∀ p, wOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, wOf tgt = some p → dispatch tgt = (fun _ => ()) <$> work p := by
    intro tgt p h; cases tgt <;> cases h; rfl
  Fm : Frame Tgt (Except ErrName (BitVec 32))
  init : Ptr → Fm.σ
  pOf : Fm.σ → Ptr
  p_init : ∀ p, pOf (init p) = p := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = mainOf work read sw zM Fm init pOf io

namespace TwoLockCode

attribute [instance] TwoLockCode.enc

variable {Tgt : Type} (K : TwoLockCode Tgt)

/-- The `Pair`'s site after `n` globals, with the environment of the instance's mutex. -/
abbrev site (n : Nat) : StructSite := ⟨n, K.M.env ⟨⟩⟩

/-! The walks are at any site whose protocol gives the mutex's environment (`hgv`). -/

variable [StructSite]

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto K.M.c K.hM K.wOf

variable {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {d : Nat}

/-- **`both`**: `a`, `x += 1`, `b` nested in `a`, `y += 1`, the unlocks. -/
theorem both_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G t (gO rp (.work 0 0))) m) (hc : m.current = t) :
    K.P.WP t (K.both sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gO rp (.work 1 1))) m') G m d := by
  rw [K.both_eq, bothOf]
  fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
    wp_io (hc := K.hM) (wOf := K.wOf),
    (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv,
    wp_loadX (hc := K.hM) (wOf := K.wOf), wp_loadY (hc := K.hM) (wOf := K.wOf),
    wp_storeX (hc := K.hM) (wOf := K.wOf), wp_storeY (hc := K.hM) (wOf := K.wOf), K.Fb.fin_ret]

/-- **`inner`**: `b` alone, `y += 1`. -/
theorem inner_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
    K.P.WP t (K.inner sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gO rp (.work 1 2))) m') G m d := by
  rw [K.inner_eq, innerOf]
  fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
    wp_io (hc := K.hM) (wOf := K.wOf),
    (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
    wp_loadY (hc := K.hM) (wOf := K.wOf), wp_storeY (hc := K.hM) (wOf := K.wOf), K.Fi.fin_ret]

/-- **`work`**: one increment of `x`, two of `y`. -/
theorem work_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G t (gO rp (.work 0 0))) m) (hc : m.current = t) :
    K.P.WP t (K.work sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gO rp (.work 1 2))) m') G m d := by
  rw [K.work_eq, workOf]
  fsym [K.both_wp hgv hp, K.inner_wp hgv hp, K.Fw.fin_ret]

/-- **`read` after the join**: 24. -/
theorem read_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G 0 (gO rp .done)) m) (hc : m.current = 0) :
    K.P.WP 0 (K.read sPtr) (fun v G' m' _ => m'.current = 0 ∧ v = 24 ∧
      K.P.inv (upd G' 0 (gO rp .done)) m') G m d := by
  rw [K.read_eq, readOf]
  fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
    wp_io (hc := K.hM) (wOf := K.wOf),
    (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv,
    wp_loadX_done (hc := K.hM) (wOf := K.wOf), wp_loadY_done (hc := K.hM) (wOf := K.wOf),
    WP.liftMem_mul, K.Fr.fin_ret]

/-- **The spawn targets**: a target the protocol admits runs `work`, then the child's end. -/
theorem dispatch_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) (tgt : Tgt) (g : Gh) (hg : K.P.init tgt g)
    (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : K.P.inv G m) :
    K.P.WP u (K.dispatch tgt) (K.P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 := by
    rcases ((thr_of' hi).of_work (t := u) (i := 0) (j := 0) (by show (G u).2 = _; rw [hgu])).1
      with rfl | rfl
    · exact absurd hu (by decide)
    · rfl
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.work_wp hgv (G := G) (Res.plain_of hplain)
    (by rw [show gO rp (.work 0 0) = G 1 from hgu.symm, upd_same]
        exact isP.fits.1.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact kid_end (FAssn.Unshared.plain rp hplain) hi'

/-- `main`'s post: 24, with every thread joined. -/
def QM (v : Except ErrName (BitVec 32)) (_ : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  v = .ok 24 ∧ joinedAll 0 m

/-- **`twoLocks`**, from the start memory `m₀` of globals that fit and give the site's
environment; the `Pair` is the block after them. -/
theorem main_wp (hgv : K.P.Gives (K.M.env ⟨⟩)) {σ₀ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    K.P.WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (hc := K.hM) (wOf := K.wOf) (hrG := hrG),
    inv_spawn (hc := K.hM) (wOf := K.wOf), K.work_wp hgv, inv_joins (hc := K.hM) (wOf := K.wOf),
    wp_join (hc := K.hM) (wOf := K.wOf), K.read_wp hgv, freeable_done (hc := K.hM) (wOf := K.wOf),
    joined_free (hc := K.hM) (wOf := K.wOf), K.hsw, K.p_init, K.zM_bytes, K.Fm.fin_ret, QM, hb]

/-! ## The results, for every mutex

From the start memory of any globals `gs` that fit and give the mutex's environment (`hE`): the
protocol is at the block after them (`site`). -/

section Results

omit [StructSite]

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩))

include henv hfit hE

/-- **`twoLocks` gives 24 under every schedule** (every oracle `o`, every `fuel`), for every
mutex. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 24 := by
  letI := K.site gs.length
  obtain ⟨_, _, hv, -⟩ := K.P.run_sound env (Proto.of_available henv) K.dispatch G0
    (K.dispatch_wp gives) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp gives hfit rfl hE rfl io) h
  exact hv

/-- **No run of `twoLocks` gives an error**: no data race on `x` or `y`, no deadlock between the
two locks, no panic, under every schedule, for every mutex. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  K.P.run_safe env (Proto.of_available henv) K.dispatch G0 rfl (K.dispatch_wp gives)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp gives hfit rfl hE rfl io)

end Results

end TwoLockCode

end TwoLocksClient
end Zig
