import ZigLean.Conc.Detach
import ZigLean.Conc.Progress
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Fsym.AutoWP

/-!
# A detached worker that owns its heap buffer, over all schedules (C07)

`main` allocates a 4-byte heap buffer, spawns a worker with the buffer as its argument, detaches
the worker and returns without joining it. The worker writes the buffer and frees it itself. The
buffer is a C01 `owned` transfer (`FTransfer.owned`, `ZigLean/Sep/Thread/ThreadSpawn.lean`):
`main` hands its whole part (the buffer's bytes and its block's extent) to the worker at the spawn
(`FOwned.fork`), so the worker's accesses do not race with anyone, and the worker alone can free
it. The proof is in the full-state logic (`docs/sep-threads.md`): thread triples (`FTTriple`) on
the threads' parts (`FOwned`). `main` and the worker are each one `fsym` walk, with the spawn,
the detach and the spin hint as its stops (`WP.spawnC_after`, `WP.detachC`,
`WP.spinLoopHintC`); what the protocol does at a step is a lemma about its invariant
(`inv_start`, `inv_spawn`, `inv_post`, `kid_done`). For every schedule and every fuel:

- no run gives an error (`worker_safe`): no data race, no use after free, no invalid handle, no
  missing join (the leak check at `main`'s end passes with the worker detached and possibly running);
- a run that ends returns `7`, and the worker's handle is consumed by the detach
  (`worker_result`).

`main` stops once after the detach (a `yield`), so the worker may run before or after `main`
ends (`Sched.tail`), until the process exits. The negative side (a detached worker
that captured a pointer into a frame that has exited) is `.illegal`: `frame_exit_kills` in
`ZigLean/Conc/Detach.lean`, run-level witnesses in `tests/roadmap/detached-threads/Runtime.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Conc.Detach Zig.FAssn

namespace Detach.Worker

/-- The spawn target: the worker with its buffer. -/
inductive Tgt where
  | worker (p : Ptr)

/-- The worker writes its buffer and frees it (the allocator's raw free). -/
def work (p : Ptr) : MemM Unit := do
  store 4 p (42 : BitVec 32)
  free p

def dispatch : Tgt → ConcM Tgt Unit
  | .worker p => ConcM.liftMem (work p)

/-- `main`: allocate and initialize the buffer, spawn the worker with it, detach the worker. -/
def main : CM Tgt Unit (BitVec 32) := do
  let p ← _root_.liftM (alloc .heap 4 4)
  _root_.liftM (store 4 p (0 : BitVec 32))
  match ← spawnC (Tgt.worker p) with
  | .error _ => pure 0
  | .ok w =>
    detachC w
    spinLoopHintC
    pure 7

def mainRun : ConcM Tgt (BitVec 32) := Prod.fst <$> main.run ()

/-! ## The worker's buffer -/

/-- The worker's part: the 4-byte heap buffer at `p`, with its block's full extent. -/
def Buf (p : Ptr) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun bs : Array Byte => FAssn.ex fun b : BlockId =>
    ⟪p.block = some b ∧ p.off = 0 ∧ A % 4 = 0 ∧ bs.size = 4⟫ ⋆
      (up (bytesAt p A 4 .heap bs) ⋆ bext b 4 .heap)

theorem enc_u32 (v : BitVec 32) : (Enc.encode v).size = 4 := LawfulEnc.size_encode v

theorem work_spec {p : Ptr} {A : Nat} {bs : Array Byte} {b : BlockId} (hpb : p.block = some b)
    (h0 : p.off = 0) (hA : A % 4 = 0) (hs : bs.size = 4) :
    FTTriple (up (bytesAt p A 4 .heap bs) ⋆ bext b 4 .heap) (work p) (fun _ => FAssn.emp) := by
  unfold work
  fsym

/-! ## Protocol -/

/-- Ghost values: `main` before the spawn (it owns `r`) and after it (it owns nothing); the
worker with its part `r`, its buffer `p` and whether it is done. -/
inductive Gh where
  | none
  | pre (r : Res)
  | post
  | wk (r : Res) (p : Ptr) (done : Bool)

/-- The part of a thread. -/
def Gh.res : Gh → Res
  | .pre r | .wk r _ _ => r
  | .none | .post => rnil

abbrev R (s : ThreadId) (j : Bool) : ThreadRec := { spawner := s, joined := j }

/-- The detached worker's record: consumed and released (no join edge). -/
abbrev Rd : ThreadRec := { spawner := 0, joined := true, released := true }

/-- The thread table: before the spawn, `main` alone; after it, the worker, detached. Reducible:
a walk's stop splits it into its facts. -/
abbrev Shape (G : ThreadId → Gh) (ts : Array ThreadRec) : Prop :=
  ts[0]? = some (R 0 true) ∧
  ((∃ h, G 0 = .pre h ∧ ts.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none) ∨
   (G 0 = .post ∧ ts.size = 2 ∧ ts[1]? = some Rd ∧
     (∃ h p d, G 1 = .wk h p d) ∧
     ∀ u, 2 ≤ u → G u = .none))

/-- The invariant: the parts (`FOwned`, no rest) and the threads. A conjunction: a walk's stop
splits it into its facts. -/
abbrev Inv (G : ThreadId → Gh) (m : Mem) : Prop :=
  FOwned (fun u => (G u).res) rnil m ∧ Shape G m.threads

theorem Inv.own {G : ThreadId → Gh} {m : Mem} (h : Inv G m) : FOwned (fun u => (G u).res) rnil m :=
  h.1

theorem Inv.shape {G : ThreadId → Gh} {m : Mem} (h : Inv G m) : Shape G m.threads := h.2

/-- The protocol: the worker starts with its buffer (`init`) and ends owning nothing (`fin`); `main`
ends after its spawn. -/
def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .worker p => ∃ r, Buf p r ∧ g = .wk r p false
  fin g := g = .post ∨ ∃ p r, FAssn.emp r ∧ g = .wk r p true
  strict := true

instance : proto.ErrnoStable :=
  .of_fowned fun _ _ _ _ _ hi ho => ⟨ho _ _ hi.own, hi.shape⟩

/-- No handle is left: each thread is joined or detached. -/
def NoHandle (m : Mem) : Prop := ∀ r ∈ m.threads, r.joined = true

/-- `main`'s post: the result, and the worker's handle consumed by the detach; the worker may run
on. -/
def QM (v : BitVec 32) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  v = 7 ∧ proto.MainEnd G m ∧ NoHandle m ∧ m.threads[1]? = some Rd

/-! ## Facts of the invariant -/

/-- Every thread record is consumed: `main`'s own, and the detached worker's. -/
theorem noHandle_of {G : ThreadId → Gh} {m : Mem} (hs : Shape G m.threads) : NoHandle m := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hr
  have hget := Array.getElem?_eq_getElem hi
  obtain ⟨h0, ⟨_, -, hsz, -⟩ | ⟨-, hsz, h1, -⟩⟩ := hs
  · have : i = 0 := by omega
    subst this; rw [rec_eq h0 hget]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rec_eq h0 hget]
    · rw [rec_eq h1 hget]

/-! ## The protocol's steps

What changes the protocol at a step of `main` or of the worker is a lemma about the invariant;
the walks are `fsym`'s (`dispatch_spec`, `main_spec`). -/

/-- The start: `main` alone, owning nothing. -/
def G0 : ThreadId → Gh := fun u => if u = 0 then .pre rnil else .none

/-- Every thread record is consumed, also after a stop (only `current` changes). -/
theorem noHandle_cur {G : ThreadId → Gh} {m : Mem} (hi : proto.inv G m) {c : ThreadId} :
    NoHandle { m with current := c } :=
  noHandle_of (hi : Inv G m).shape

/-- `main` ends after its last stop: the worker keeps the protocol with its buffer. -/
theorem end_cur {G : ThreadId → Gh} {m : Mem} (hi : proto.inv G m) (hg : G 0 = .post)
    {c : ThreadId} : proto.MainEnd G { m with current := c } :=
  .inr ⟨⟨.post, by
    rw [← hg, upd_same]; exact ⟨(hi : Inv G m).own.current c, (hi : Inv G m).shape⟩, .inl rfl⟩,
    fun _ => .inl (noHandle_cur hi)⟩

/-- The worker is thread 1 and owns its buffer. -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {p : Ptr}
    (hi : proto.inv G m) (hu : 0 < u) (hgu : G u = .wk r p false) (hbuf : Buf p r) :
    u = 1 ∧ FOwned (upd (fun u => (G u).res) 1 r) rnil { m with current := 1 } ∧
      1 < m.threads.size ∧ ∃ A bs b, p.block = some b ∧ p.off = 0 ∧ A % 4 = 0 ∧ bs.size = 4 ∧
        (up (bytesAt p A 4 .heap bs) ⋆ bext b 4 .heap) r := by
  have hi : Inv G m := hi
  obtain ⟨-, ⟨h', g0, -, hn⟩ | ⟨-, hsz, -, -, hn⟩⟩ := hi.shape
  · rw [hn u (by unfold ThreadId at *; omega)] at hgu; cases hgu
  have hu1 : u = 1 := by
    by_cases h2 : 2 ≤ u
    · rw [hn u h2] at hgu; cases hgu
    · unfold ThreadId at *; omega
  subst hu1
  obtain ⟨A, bs, b, hbuf⟩ := hbuf
  obtain ⟨⟨hpb, hp0, hA, hbs⟩, hb⟩ := sep_lift.mp hbuf
  have hown : upd (fun u => (G u).res) 1 r = fun u => (G u).res := by
    rw [show r = (G 1).res by rw [hgu]; rfl, upd_same]
  exact ⟨rfl, by rw [hown]; exact hi.own.current 1, by rw [hsz]; decide, A, bs, b, hpb, hp0, hA,
    hbs, hb⟩

/-- The worker's end: its part is empty (it freed its buffer). -/
theorem kid_done {G : ThreadId → Gh} {m m' : Mem} {r r' : Res} {p : Ptr}
    (hi : proto.inv G m) (hgu : G 1 = .wk r p false)
    (ho : FOwned (upd (fun u => (G u).res) 1 r') rnil m') (hth : m'.threads = m.threads) :
    proto.inv (upd G 1 (.wk r' p true)) m' := by
  have hi : Inv G m := hi
  obtain ⟨h0, ⟨h', g0, -, hn⟩ | ⟨g0, hsz, h1, -, hn⟩⟩ := hi.shape
  · rw [hn 1 (by decide)] at hgu; cases hgu
  have hown : (fun w => (upd G 1 (.wk r' p true) w).res) = upd (fun u => (G u).res) 1 r' := by
    funext w; by_cases hw : w = 1
    · subst hw; simp [Gh.res]
    · simp [upd, hw]
  refine ⟨by rw [hown]; exact ho, ?_⟩
  show Shape _ m'.threads
  rw [hth]
  exact ⟨h0, .inr ⟨by rw [upd_ne _ _ (by decide)]; exact g0, hsz, h1, ⟨_, _, _, upd_self _ _ _⟩,
    fun w hw => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn w hw⟩⟩

/-- The protocol's start at the spawn: `main` alone, with its part (the buffer). -/
theorem inv_start {m : Mem} {r : Res} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) :
    proto.inv (upd G0 0 (.pre r)) m := by
  have hown : (fun u => (upd G0 0 (.pre r) u).res) = upd (fun _ => rnil) 0 r := by
    funext u; by_cases hu : u = 0
    · subst hu; simp [Gh.res]
    · simp [upd, G0, hu, Gh.res]
  refine ⟨by rw [hown]; exact ho, ?_⟩
  show Shape _ m.threads
  rw [hth]
  refine ⟨rfl, .inl ⟨r, upd_self _ _ _, rfl, fun u hu => ?_⟩⟩
  simp [upd, G0, show u ≠ 0 by unfold ThreadId at *; omega]

/-- The spawn: the worker is thread 1, its record `main`'s and not consumed; `main` gives it its
whole part. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {r : Res} {c : ThreadId}
    (hi : proto.inv G m) (hg : G 0 = .pre r)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ m'.threads = m.threads.push (R 0 false) ∧
      m'.threads[1]? = some (R 0 false) ∧
      FOwned (upd (upd (fun u => (G u).res) 0 rnil) 1 r) rnil m' := by
  have hi : Inv G m := hi
  obtain ⟨-, ⟨h', -, hs, -⟩ | ⟨g0, -⟩⟩ := hi.shape
  · obtain ⟨hc, hth⟩ := fork_threads hf
    have hsplit : (fun u => (G u).res) 0 =
        ⟨rnil.heap ∪ r.heap, rnil.know.union r.know, rnil.gh.add r.gh⟩ := by
      simp [hg, Gh.res, Know.none_union]
    have hc1 : c = 1 := by rw [hc, hs]
    have ho := FOwned.fork (r₁ := rnil) (hi.own.current 0) (by rw [hs]; decide) hsplit
      (FHeap.disjoint_empty _).symm hf
    rw [hc1] at ho
    exact ⟨hc1, congrArg Mem.current (fork_eq hf).2, hth,
      by rw [hth, Array.getElem?_push, ite_eq_left hs.symm], ho⟩
  · rw [hg] at g0; cases g0

/-- The stop after the detach: `main` gave its part to the worker, whose record is consumed. -/
theorem inv_post {G : ThreadId → Gh} {m m' : Mem} {r : Res} {p : Ptr}
    (hi : proto.inv G m) (hg : G 0 = .pre r)
    (ho : FOwned (upd (upd (fun u => (G u).res) 0 rnil) 1 r) rnil m')
    (hth : m'.threads = m.threads.push (R 0 false)) :
    proto.inv (upd (upd G 1 (.wk r p false)) 0 .post) { m' with threads := m'.threads.set! 1 Rd } := by
  have hi : Inv G m := hi
  obtain ⟨h0, ⟨h', g0, hs, hn⟩ | ⟨g0, -⟩⟩ := hi.shape
  rotate_left
  · rw [hg] at g0; cases g0
  rw [hg] at g0; cases g0
  have hown : (fun u => (upd (upd G 1 (.wk r p false)) 0 .post u).res) =
      upd (upd (fun u => (G u).res) 0 rnil) 1 r := by
    funext u
    by_cases hu0 : u = 0
    · subst hu0; simp [upd, Gh.res]
    · by_cases hu1 : u = 1
      · subst hu1; simp [upd, Gh.res]
      · simp [upd, hu0, hu1]
  refine ⟨by rw [hown]; exact FOwned.setThread ho _ _ (by simp [Mem.tlsOf, hth, hs, Array.getElem_push]), ?_⟩
  show Shape _ (m'.threads.set! 1 _)
  have hlt : 1 < m'.threads.size := by simp [hth, hs]
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨?_, .inr ⟨upd_self _ _ _, by simp [hth, hs], ?_, ⟨r, p, false, ?_⟩, fun u hu => ?_⟩⟩
  · rw [Array.getElem?_setIfInBounds_ne (by decide), hth, Array.getElem?_push,
      ite_eq_right (by omega)]
    exact h0
  · simp [Array.getElem?_setIfInBounds_self_of_lt hlt]
  · rw [upd_ne _ _ (by decide), upd_self]
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
    exact hn u (by unfold ThreadId at *; omega)

/-! ## The worker and `main` -/

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (n : Nat) (hu : 0 < u) (hgu : G u = g) (hi : proto.inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } n := by
  cases tgt with
  | worker p =>
    obtain ⟨r, hbuf, rfl⟩ := hg
    obtain ⟨rfl, ho, hlt, A, bs, b, hpb, hp0, hA, hbs, hF⟩ := kid_facts hi hu hgu hbuf
    unfold dispatch
    fsym [work_spec, kid_done hi hgu, Proto.QKid, Gh.res]

theorem main_spec (n : Nat) : proto.WP 0 mainRun QM G0 ({} : Mem) n := by
  have ho : FOwned (fun _ => rnil) rnil ({} : Mem) := FOwned.start0 ({} : Mem).place
  have hth : ({} : Mem).threads = #[{ spawner := 0, joined := true }] := rfl
  have he : FAssn.emp rnil := ⟨rfl, rfl, rfl⟩
  unfold mainRun main
  fsym [inv_start, inv_spawn, inv_post, noHandle_cur, end_cur, QM, Buf]

/-! ## Over all schedules -/

theorem worker_run (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}
    {r : Except Error (BitVec 32 × Mem)}
    (h : (Sched.run env dispatch fuel o mainRun {}).run = some r) : proto.Good QM r :=
  run_spec_end env (Proto.of_available henv) dispatch G0
    (fun tgt g hg u G m n hu hgu hi => dispatch_spec tgt g hg u G m n hu hgu hi)
    (fun _ _ _ _ _ h => h.2.1) rfl (fun n => main_spec n) h

/-- **No error.** Under every schedule and fuel, no run gives an error: the detached worker's
accesses and its free do not race, `main` may end without joining it, and the worker may run on
after that. -/
theorem worker_safe (env : Env) (henv : env.spawn = .available) (fuel : Nat) (o : Nat → Nat) (e : Error) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mainRun {}).run ≠ some (.error e) :=
  fun he h => (worker_run env henv h).2 rfl e he rfl

/-- A run that ends returns `7`; the worker's handle was consumed by the detach (`released`: no
join edge). -/
theorem worker_result (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : BitVec 32} {m : Mem}
    (h : (Sched.run env dispatch fuel o mainRun {}).run = some (.ok (v, m))) :
    v = 7 ∧ NoHandle m ∧ m.threads[1]? = some Rd :=
  let ⟨_, _, hv, _, hj, h1⟩ := (worker_run env henv h).1 v m rfl
  ⟨hv, hj, h1⟩

/-! ## Strength (`docs/sep-threads.md`): the legacy proof's statements, verbatim -/

example (env : Env) (henv : env.spawn = .available) (fuel : Nat) (o : Nat → Nat) (e : Error) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mainRun {}).run ≠ some (.error e) :=
  worker_safe env henv fuel o e

example (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : BitVec 32} {m : Mem}
    (h : (Sched.run env dispatch fuel o mainRun {}).run = some (.ok (v, m))) :
    v = 7 ∧ (∀ r ∈ m.threads, r.spawner = 0 → r.joined = true) ∧ m.threads[1]? = some Rd :=
  have ⟨hv, hj, h1⟩ := worker_result env henv h
  ⟨hv, fun r hr _ => hj r hr, h1⟩

end Detach.Worker
