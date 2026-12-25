import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Sync.StructRest
import ZigLean.Sep.Thread.ThreadTls

/-!
# The start and the end of a thread with `threadlocal` globals, next to a lock

The generated dispatcher of a program with `threadlocal` globals runs a spawned thread's body
between `tlsEnter` and `tlsExit` (`ConcM.tlsThread`). Both are steps of the thread on its own part,
except that the start also registers the new instances in the thread's record:

* `FLock.Inv.setTls`: the lock's invariant does not read the records' instances.
* `FLock.Fits.wp_tlsEnter`: after the start the thread's part has its instances (`tlsOwn`). The
  client gives the protocol's invariant after the registration, since its `U` may read the record.
* `FLock.Fits.wp_tlsExit`: the end takes the instances that the record lists from the part.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-- A thread's instances after its start are instances that its end can take. -/
theorem tlsOwn.dying : ∀ {inits : List (BlockId × Array Byte × Nat)}
    {ids : List (BlockId × BlockId)} {r : Res}, (∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size) →
    tlsOwn inits ids r → tlsDying (ids.map (·.2)) r
  | [], [], _, _, h => h
  | (_, bs, _) :: _, (_, _) :: _, _, hi, h => by
    obtain ⟨-, h⟩ := sep_lift.mp h
    refine sep_mono_left (fun _ h => ?_) (sep_mono_right (fun _ h =>
      tlsOwn.dying (fun x hx => hi x (List.mem_cons_of_mem _ hx)) h) h)
    obtain ⟨A, h⟩ := h
    exact ⟨A, bs, sep_lift.mpr ⟨(hi _ List.mem_cons_self).2, (sep_lift.mp h).2⟩⟩
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

/-- A region that threads read stays read-shared when a thread's record gets its instances. -/
theorem Conc.ReadShared.setTls {S : FootprintEntry → Prop} {m : Mem} (h : ReadShared S m)
    (t : ThreadId) (ids : Array (BlockId × BlockId)) : ReadShared S (m.setTls t ids) := fun e he hr => by
  simp only [SomeLe, AllLe, Mem.setTls_threads_size]; exact h e he hr

namespace FLock

variable {γ : Type} {L : FLock γ}

/-- **The registration of a thread start keeps the lock's invariant**: it changes only which
instances the thread's record lists. -/
theorem Inv.setTls {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) (t : ThreadId)
    (ids : Array (BlockId × BlockId)) : L.Inv G rX (m.setTls t ids) := by
  have hs : (m.setTls t ids).threads.size = m.threads.size := Mem.setTls_threads_size m t ids
  have hj := joinedB_setTls m t ids
  have hown : L.own G (m.setTls t ids) = L.own G m := by funext u; simp only [FLock.own, hj]
  obtain ⟨rL, ho, h1, h2, h3, h4⟩ := hi.rest
  have hw := hi.w
  refine ⟨⟨by rw [hs]; exact hw.csize, fun u hu => by rw [hs, hj]; exact hw.live u hu, hw.blk,
    hw.word, hw.noCode, hw.one, ⟨hw.loc.only, hw.loc.ok, hw.loc.plain⟩, fun e he ht => ?_, fun i l hl => ?_,
    hw.fq, fun h => ?_, hw.owner⟩, ⟨rL, by rw [hown]; exact ho.setTls t ids, h1, h2,
    fun hF => ⟨(h3 hF).1, ?_⟩, h4⟩, hi.xoff, hi.pdisj, hi.idle, hi.res⟩
  · simp only [SomeLe, LockWord.LiveLe, AllLeOn, hs]; exact hw.wfp e he ht
  · simp only [SomeLe, hs]; exact hw.rel i l hl
  · simp only [hs]; exact hw.wit h
  · constructor <;> intro e he hk ht <;> simp only [LockWord.LiveLe, AllLeOn, hs]
    · exact (h3 hF).2.1 e he hk ht
    · exact (h3 hF).2.2 e he hk ht

variable {Tgt : Type} {K : FPrim γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
  {ok : γ → Prop} {t : ThreadId} {G : ThreadId → γ} {g : γ} {m : Mem} {n : Nat} {R : FAssn}

/-- **A thread start** (`tlsEnter inits`) of a thread at `g`, not `gone`, whose part has `R`:
afterwards the part also has the new instances `ids`, and the thread's record lists them. -/
theorem Fits.wp_tlsEnter (hP : L.Fits K P U ok) (hcost : P.cost = none)
    {inits : List (BlockId × Array Byte × Nat)} (hin : ∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size)
    (hg : L.ph g ≠ .gone) (hp : R (L.part g)) (hc : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ (ids : Array (BlockId × BlockId)) m' r, (R ⋆ tlsOwn inits ids.toList) r →
      m'.current = t → P.inv (upd G t (L.setPart g r)) m' → Q () G (m'.setTls t ids) n) :
    P.WP t (ConcM.liftMem (tlsEnter inits) : ConcM Tgt Unit) Q G m n := by
  unfold tlsEnter
  rw [liftMem_bind]
  refine WP.bind (hP.wp_partStep (r := L.part g) hcost hg
    (((FTTriple.tlsAllocs inits hin).frameL (R := R)).pre fun _ h => sep_emp.mpr h).frame hc hp
    (by rwa [L.setPart_self]) fun ids m' r _ hq hc' hi' => WP.liftMem_setTls ?_)
  rw [hc']
  exact h ids m' r hq hc' hi'

/-- **A thread end** (`tlsExit`) of a thread at `g`, not `gone`, whose part has the instances that
its record lists next to `R`: afterwards the part has `R`. -/
theorem Fits.wp_tlsExit (hP : L.Fits K P U ok) (hcost : P.cost = none) (hg : L.ph g ≠ .gone)
    (hp : (tlsDying ((m.tlsOf t).toList.map (·.2)) ⋆ R) (L.part g)) (hc : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m' r, R r → m'.current = t → P.inv (upd G t (L.setPart g r)) m' → Q () G m' n) :
    P.WP t (ConcM.liftMem tlsExit : ConcM Tgt Unit) Q G m n :=
  WP.liftMem_congr (y := Zig.freeBlocks ((m.tlsOf t).toList.map (·.2)))
    (by simp only [tlsExit, StateT.run_bind, StateT.run_get, pure_bind, hc])
    (hP.wp_partStep (r := L.part g) hcost hg (FTTriple.freeBlocks _).frame hc hp
      (by rwa [L.setPart_self]) fun _ m' r _ hq hc' hi' => h m' r hq hc' hi')

end FLock

/-! ## A program with any list of `threadlocal` globals

The generated code of a program without `threadlocal` globals has no `tlsThread` and no `mainTls`. A
proof over the code of several programs (a code structure) states both cases with these two. -/

/-- A spawned thread's body in the dispatcher of a program with the `threadlocal` globals `inits`. -/
def Conc.ConcM.withTls {Tgt : Type} :
    List (BlockId × Array Byte × Nat) → ConcM Tgt Unit → ConcM Tgt Unit
  | [], body => body
  | x :: inits, body => ConcM.tlsThread (x :: inits) body

/-- The memory at the start of a program with the globals `gs`, of which `inits` are
`threadlocal`. -/
def Mem.ofGlobalsTls (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    List (BlockId × Array Byte × Nat) → Mem
  | [] => Mem.ofGlobals σ gs
  | x :: inits => (Mem.ofGlobals σ gs).mainTls ((x :: inits).map (·.1)).toArray

/-- `main`'s instances of the `threadlocal` globals `inits`: each global's own block. -/
def Mem.mainIds (inits : List (BlockId × Array Byte × Nat)) : Array (BlockId × BlockId) :=
  (inits.map (·.1)).toArray.map fun k => (k, k)

theorem Mem.ofGlobalsTls_eq (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    ∀ inits, Mem.ofGlobalsTls σ gs inits = (Mem.ofGlobals σ gs).setTls 0 (Mem.mainIds inits)
  | [] => by
    have h := Mem.ofGlobals_threads σ gs
    rw [show Mem.mainIds [] = #[] by simp [Mem.mainIds]]
    show Mem.ofGlobals σ gs = _
    unfold Mem.setTls
    generalize Mem.ofGlobals σ gs = m at h ⊢
    cases m; subst h; rfl
  | _ :: _ => rfl

/-- Only `main` is there at the start. -/
theorem Mem.ofGlobalsTls_size (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (inits : List (BlockId × Array Byte × Nat)) :
    (Mem.ofGlobalsTls σ gs inits).threads.size = 1 := by
  rw [Mem.ofGlobalsTls_eq, Mem.setTls_threads_size, Mem.ofGlobals_threads]; rfl

/-- **The start of `main` with a part of the globals** of a program with `threadlocal` globals: as
`FOwned.start_globals_own`, and `main`'s record lists its instances. -/
theorem FOwned.start_globals_ownTls {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E K : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E)
    (hK : (Mem.ofGlobals σ gs).Has K) {inits : List (BlockId × Array Byte × Nat)} {m : Mem}
    (hm : m = Mem.ofGlobalsTls σ gs inits) :
    ∃ rK rX, K rK ∧ Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩) rX
        { m with current := 0 } ∧
      m.threads = #[{ spawner := 0, joined := true, tls := Mem.mainIds inits }] ∧ m.atomics = #[] ∧
      m.waiters = #[] ∧ m.blocks.size = gs.length := by
  obtain ⟨rK, rX, hK, hX, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_own hfit hE hK rfl
  subst hm
  rw [Mem.ofGlobalsTls_eq]
  exact ⟨rK, rX, hK, hX, ho.setTls 0 _, by simp only [Mem.setTls, hth]; rfl, hat, hq, hb⟩

/-- **The start of `main`** of a program with `threadlocal` globals: as `FOwned.start_globals`, and
`main`'s record lists its instances. -/
theorem FOwned.start_globalsTls {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E)
    {inits : List (BlockId × Array Byte × Nat)} {m : Mem} (hm : m = Mem.ofGlobalsTls σ gs inits) :
    ∃ rX ids, Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩) rX
        { m with current := 0 } ∧
      plain (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩ 0) ∧
      m.threads = #[{ spawner := 0, joined := true, tls := ids }] ∧ m.atomics = #[] ∧
      m.waiters = #[] ∧ m.blocks.size = gs.length := by
  obtain ⟨rX, hX, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE rfl
  subst hm
  rw [Mem.ofGlobalsTls_eq]
  exact ⟨rX, _, hX, ho.setTls 0 _, hpl, by simp only [Mem.setTls, hth]; rfl, hat, hq, hb⟩

/-- A `StructSite` with `main`'s instances of the program's `threadlocal` globals (`Mem.mainIds`), for a
protocol that knows which ones `main`'s record lists. A client that runs on an implementation with
state in a `threadlocal` variable of `main` needs it (`IoFutexImpl.Ready`). -/
class TlsSite extends StructSite where
  tls : Array (BlockId × BlockId)

end Zig
