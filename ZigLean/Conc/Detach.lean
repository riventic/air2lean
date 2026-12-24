import ZigLean.Conc.Share
import ZigLean.Os.Thread
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Fsym.AutoAttr

/-!
# Join handles and detached threads (C07)

The model rules of `Thread.claim` (the join call), `Thread.join` (its end) and `Thread.detach`
(`ZigLean/Mem/Thread.lean`), and what they guarantee.

- **The right belongs to the handle.** Any thread that the spawn happened before may consume the
  handle of a thread, by a join or a detach (`claim_run`, `detach_run`); without that edge both are
  `.illegal` (`claim_unordered`). A spawn gives the new thread a clock above every spawn that its
  parent knows, so a captured handle is open for it (`fork_covers`).
- **Consumed once.** After a join call or a detach, every later join call or detach of the handle, by
  any thread, is `.illegal`, also while the first join still waits (`claim_consumes`,
  `detach_consumes`); no thread operation gives the right back (`ThreadStep.consumed`). A self-join
  is `.illegal` (`claim_self`).
- **No circle.** Joins that go up in a rank never wait for themselves (`Conc.joinCycle_of_rank`); a circle of
  waiting joins is `.illegal` (`Thread.joinValid`).
- **The reachable records** (`Reach`, `HandlesOk`): from a program's start, over every thread operation
  (a spawn, one that fails, a join call, the end of a join, a detach, an exit) and every other step, a
  handle is in one of the four states of `ThreadRec` (`Reach.states`), and the spawner's clock covers
  the spawn. So `Thread.handleOpen` asks exactly that the clock of the consumer covers the spawn
  (`handleOpen_iff`); its disjunct for the spawner changes no answer.
- **Detach.** A detached thread runs independently of its creator: the scheduler keeps running it, and
  `main` may end first (`Sched.State.leaks`, `allConsumed` counts it consumed). There is no
  happens-before edge from the detached thread to anyone (`detach_clocks`). `main`'s end ends the run,
  as the process exit does (premise THR-10): a detached thread takes no turn after `main`'s end, so an
  access it would make only after that point is not explored by the scheduler.
- **Stack data.** A detached thread can outlive the frame of the function that spawned it. The
  frame's stack blocks die at the frame's exit (`free`), and every access to a dead block, by any
  thread, throws `.illegal` (`access_dead_any`, `load_dead`, `store_dead`, `frame_exit_kills`): no
  access that a detached thread makes after the exit reads or writes stack data that is gone. The
  `free` is a write of the whole block for the race check (`Mem.freeRaces`) and a detach gives no
  join edge (`ThreadRec.released`), so an earlier access that the exit does not happen after is
  `.illegal` too (`stack_read_before_exit`). The logic adds the static side: a region granted `owned` to another
  thread (C01, `FCapture.grant`, `ZigLean/Sep/Thread/ThreadSpawn.lean`) is not in the parent's part
  (`FOwned`), so the parent cannot establish the precondition of its frame's `free` for it
  (`not_bytesAt_granted`), and a detached thread is never joined, so no join returns the region.
  A detached worker may only capture values, or heap/global regions that it owns and frees itself
  (`Proofs/Models/Detach/Worker.lean`).
-/

namespace Zig
namespace Conc
namespace Detach

open Proto

variable {m m' : Mem} {tid t u : ThreadId}

private theorem get_set_self {rec : ThreadRec} (hr : m.threads[tid]? = some rec) (r : ThreadRec) :
    (m.threads.set! tid r)[tid]? = some r := by
  have hlt : tid < m.threads.size := (Array.getElem?_eq_some_iff.mp hr).1
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt]

/-! ## The ops -/

/-- The run of a detach of an open handle. -/
theorem detach_run {rec : ThreadRec} (hr : m.threads[tid]? = some rec)
    (h : Thread.handleOpen m tid = true) : ((Thread.detach tid).run m).run =
      some (.ok ((), { m with threads := m.threads.set! tid { rec with joined := true, released := true } })) := by
  unfold Thread.detach
  rw [run_get_bind']
  simp only [hr, h]; rfl

/-- An open handle has a record. -/
theorem rec_of_open (h : Thread.handleOpen m tid = true) : ∃ rec, m.threads[tid]? = some rec ∧
    rec.joined = false ∧ rec.joiner = none ∧ m.isGated tid = false := by
  unfold Thread.handleOpen at h
  split at h
  · rename_i rec hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨rec, hr, h.1.1.1, h.1.1.2, h.1.2⟩
  · cases h

theorem claim_illegal (h : Thread.handleOpen m tid = false) :
    ((Thread.claim tid).run m).run = some (.error .illegal) := by
  rw [claim_run_eq]; split <;> simp [h]

theorem detach_illegal (h : Thread.handleOpen m tid = false) :
    ((Thread.detach tid).run m).run = some (.error .illegal) := by
  unfold Thread.detach
  rw [run_get_bind']
  cases hr : m.threads[tid]? with
  | none => rfl
  | some rec => simp only [h]; rfl

/-- A thread that joins itself (`EDEADLK`). -/
theorem claim_self : ((Thread.claim m.current).run m).run = some (.error .illegal) := by
  rw [claim_run_eq]; split <;> simp

/-- What a join call did. -/
theorem claim_run_ok (h : ((Thread.claim tid).run m).run = some (.ok ((), m'))) :
    ∃ rec, m.threads[tid]? = some rec ∧ rec.joined = false ∧ rec.joiner = none ∧
      Thread.handleOpen m tid = true ∧ tid ≠ m.current ∧ m' = m.claimed tid rec := by
  obtain ⟨rec, hr, ho, hc, hm⟩ := claim_eq h
  obtain ⟨rec', hr', hj, hn, -⟩ := rec_of_open ho
  obtain rfl : rec' = rec := Option.some.inj (hr'.symm.trans hr)
  exact ⟨_, hr, hj, hn, ho, hc, hm⟩

/-- What a detach did. -/
theorem detach_run_ok (h : ((Thread.detach tid).run m).run = some (.ok ((), m'))) :
    ∃ rec, m.threads[tid]? = some rec ∧ rec.joined = false ∧ rec.joiner = none ∧
      Thread.handleOpen m tid = true ∧
      m' = { m with threads := m.threads.set! tid { rec with joined := true, released := true } } := by
  cases ho : Thread.handleOpen m tid
  · rw [detach_illegal ho] at h; cases h
  · obtain ⟨rec, hr, hj, hn, -⟩ := rec_of_open ho
    rw [detach_run hr ho] at h; cases h
    exact ⟨rec, hr, hj, hn, rfl, rfl⟩

/-- What the end of a join did. -/
theorem join_run_ok (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) :
    ∃ rec, m.threads[tid]? = some rec ∧ rec.joiner = some m.current ∧ rec.joined = false ∧
      m' = { m with
        clocks := m.clocks.set! m.current
          (VClock.merge (VClock.bump (m.clocks[m.current]!) m.current) (m.clocks[tid]!))
        threads := m.threads.set! tid { rec with joined := true }
        scOff := m.scOffIf (!m.onSc tid) } := by
  obtain ⟨rec, hr, hj, rfl⟩ := join_eq h
  have hv := join_valid h
  simp only [Thread.joinValid, hr, Bool.and_eq_true, beq_iff_eq] at hv
  exact ⟨rec, hr, hv.1.1.1, hj, rfl⟩

theorem join_invalid (hv : Thread.joinValid m m.current tid = false) :
    ((Thread.join tid).run m).run = some (.error .illegal) := by
  rw [join_run_eq]
  cases m.threads[tid]? with
  | none => rfl
  | some rec => simp [hv]

/-! ## Consumed once -/

/-- The handle of `tid` is consumed: a join call named a joiner, or the thread was joined, detached or
exited. -/
def Consumed (m : Mem) (tid : ThreadId) : Prop :=
  ∃ rec, m.threads[tid]? = some rec ∧ (rec.joined = true ∨ rec.joiner ≠ none)

/-- **A consumed handle has no second consumer**: a join call and a detach, by any thread, are
`.illegal`. -/
theorem Consumed.illegal (h : Consumed m tid) (u : ThreadId) :
    ((Thread.claim tid).run { m with current := u }).run = some (.error .illegal) ∧
      ((Thread.detach tid).run { m with current := u }).run = some (.error .illegal) := by
  obtain ⟨rec, hr, hc⟩ := h
  have ho : Thread.handleOpen { m with current := u } tid = false := by
    cases ho : Thread.handleOpen { m with current := u } tid
    · rfl
    · obtain ⟨rec', hr', hj, hn, -⟩ := rec_of_open ho
      obtain rfl : rec' = rec := Option.some.inj (hr'.symm.trans hr)
      rcases hc with hc | hc
      · rw [hj] at hc; cases hc
      · exact absurd hn hc
  exact ⟨claim_illegal ho, detach_illegal ho⟩

/-- **Two consumers, any order**: after a join call, a join call or detach by any thread `u` is
`.illegal`, before the join is done too. -/
theorem claim_consumes (h : ((Thread.claim tid).run m).run = some (.ok ((), m'))) (u : ThreadId) :
    ((Thread.claim tid).run { m' with current := u }).run = some (.error .illegal) ∧
      ((Thread.detach tid).run { m' with current := u }).run = some (.error .illegal) := by
  obtain ⟨rec, hr, -, -, -, -, rfl⟩ := claim_run_ok h
  exact Consumed.illegal ⟨_, get_set_self hr _, .inr (Option.some_ne_none _)⟩ u

/-- After the end of a join, a join call or a detach, by any thread, is `.illegal`. -/
theorem join_consumes (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) (u : ThreadId) :
    ((Thread.claim tid).run { m' with current := u }).run = some (.error .illegal) ∧
      ((Thread.detach tid).run { m' with current := u }).run = some (.error .illegal) := by
  obtain ⟨rec, hr, -, -, rfl⟩ := join_run_ok h
  exact Consumed.illegal ⟨_, get_set_self hr _, .inl rfl⟩ u

/-- After a detach, a join call or a second detach, by any thread, is `.illegal`. -/
theorem detach_consumes (h : ((Thread.detach tid).run m).run = some (.ok ((), m'))) (u : ThreadId) :
    ((Thread.claim tid).run { m' with current := u }).run = some (.error .illegal) ∧
      ((Thread.detach tid).run { m' with current := u }).run = some (.error .illegal) := by
  obtain ⟨rec, hr, -, -, -, rfl⟩ := detach_run_ok h
  exact Consumed.illegal ⟨_, get_set_self hr _, .inl rfl⟩ u

/-- **One waiter**: from one memory at most one thread can finish a join of `tid`. -/
theorem join_owner_unique {m₁ m₂ : Mem}
    (h₁ : ((Thread.join tid).run { m with current := t }).run = some (.ok ((), m₁)))
    (h₂ : ((Thread.join tid).run { m with current := u }).run = some (.ok ((), m₂))) : t = u := by
  obtain ⟨r₁, hr₁, hs₁, -⟩ := join_run_ok h₁
  obtain ⟨r₂, hr₂, hs₂, -⟩ := join_run_ok h₂
  obtain rfl : r₁ = r₂ := Option.some.inj (hr₁.symm.trans hr₂)
  exact Option.some.inj (hs₁.symm.trans hs₂)

/-! ## The consumer happens after the spawn -/

/-- Without the edge from the spawn, a thread other than the spawner can neither join nor detach. -/
theorem claim_unordered {rec : ThreadRec} (hr : m.threads[tid]? = some rec)
    (hs : rec.spawner ≠ m.current) {b : VClock} (hb : m.born[tid]? = some b)
    (hc : VClock.le b (m.clocks[m.current]!) = false) :
    ((Thread.claim tid).run m).run = some (.error .illegal) ∧
      ((Thread.detach tid).run m).run = some (.error .illegal) := by
  have ho : Thread.handleOpen m tid = false := by
    have hs' : (rec.spawner == m.current) = false := by simpa using hs
    simp [Thread.handleOpen, hr, hb, hc, hs']
  exact ⟨claim_illegal ho, detach_illegal ho⟩

/-- **Only the spawner of all its tasks awaits or cancels a group** (`Thread.groupTake`): with one task
that another thread spawned the take is `.illegal`. -/
theorem groupTake_foreign {g : Ptr} {u : ThreadId} {rec : ThreadRec} (hg : (g, u) ∈ m.groups)
    (hr : m.threads[u]? = some rec) (hs : rec.spawner ≠ m.current) :
    ((Thread.groupTake g).run m).run = some (.error .illegal) := by
  have h : ((m.groups.filter (·.1 == g)).map (·.2)).all
      (fun u => m.threads[u]?.any (·.spawner == m.current)) = false := by
    refine Bool.eq_false_iff.mpr fun ha => hs ?_
    have := Array.all_eq_true_iff_forall_mem.mp ha u
      (Array.mem_map.mpr ⟨(g, u), Array.mem_filter.mpr ⟨hg, by simp⟩, rfl⟩)
    simpa [hr] using this
  unfold Thread.groupTake
  simp only [StateT.run_bind, StateT.run_get, pure_bind, h]
  rfl

/-- So no thread awaits or cancels a group whose tasks two threads spawned. -/
theorem groupTake_mixed {g : Ptr} {u v : ThreadId} {r₁ r₂ : ThreadRec} (hu : (g, u) ∈ m.groups)
    (hv : (g, v) ∈ m.groups) (hr₁ : m.threads[u]? = some r₁) (hr₂ : m.threads[v]? = some r₂)
    (hs : r₁.spawner ≠ r₂.spawner) (t : ThreadId) :
    ((Thread.groupTake g).run { m with current := t }).run = some (.error .illegal) := by
  by_cases h : r₁.spawner = t
  · exact groupTake_foreign hv hr₂ fun e => hs (h.trans e.symm)
  · exact groupTake_foreign hu hr₁ h

/-- **A captured handle**: a clock below the parent's is below the new thread's, so a handle whose
spawn the parent happens after is one whose spawn the child happens after. -/
theorem fork_covers {gt : Bool} {c : ThreadId} {b : VClock} (hcs : m.clocks.size = m.threads.size)
    (hb : VClock.le b (m.clocks[t]!) = true)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    VClock.le b (m'.clocks[c]!) = true := by
  rw [forkWith_run] at hf; cases hf
  refine VClock.le_trans hb ?_
  rw [getElem!_push, ite_eq_right (by simp [hcs]), ite_eq_left (by simp [hcs])]
  exact VClock.le_bump _ _

/-- The clock of a new handle, which its spawner's clock covers. -/
theorem fork_born {gt : Bool} {c : ThreadId} (hbs : m.born.size = m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (ht : t < m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    ∃ b, m'.born[c]? = some b ∧ VClock.le b (m'.clocks[t]!) = true := by
  rw [forkWith_run] at hf; cases hf
  have ht' : t < m.clocks.size := by rw [hcs]; exact ht
  refine ⟨_, by simp [← hbs]; rfl, ?_⟩
  rw [getElem!_push, ite_eq_left (by simpa using ht'), getElem!_set!_ite, ite_eq_left ⟨rfl, ht'⟩]
  exact VClock.le_refl _

/-! ## The reachable records -/

/-- One step of a run, as far as the join handles go: each thread operation, and any other step. -/
inductive ThreadStep : Mem → Mem → Prop
  /-- A spawn (`gt`: of a deferred task). -/
  | spawn {m m' : Mem} {gt : Bool} {c : ThreadId}
      (h : ((Thread.forkWith gt).run m).run = some (.ok (c, m'))) : ThreadStep m m'
  /-- A spawn that the environment fails: no thread, no change. -/
  | spawnFails {m : Mem} : ThreadStep m m
  /-- A join call. -/
  | claim {m m' : Mem} {tid : ThreadId}
      (h : ((Thread.claim tid).run m).run = some (.ok ((), m'))) : ThreadStep m m'
  /-- The end of a join. -/
  | join {m m' : Mem} {tid : ThreadId}
      (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) : ThreadStep m m'
  | detach {m m' : Mem} {tid : ThreadId}
      (h : ((Thread.detach tid).run m).run = some (.ok ((), m'))) : ThreadStep m m'
  /-- The exit of a Linux `clone` thread. -/
  | exit {m m' : Mem} (h : (Os.markExited.run m).run = some (.ok ((), m'))) : ThreadStep m m'
  /-- Any other step, also the start of another thread's turn: it keeps the handles' records and lowers
  no clock. -/
  | other {m m' : Mem} (hcur : m'.current < m'.threads.size)
      (hsz : m'.threads.size = m.threads.size) (hcs : m'.clocks.size = m.clocks.size)
      (hb : m'.born = m.born)
      (hr : ∀ (u : ThreadId) r', m'.threads[u]? = some r' → ∃ r, m.threads[u]? = some r ∧
        r'.spawner = r.spawner ∧ r'.joined = r.joined ∧ r'.released = r.released ∧ r'.joiner = r.joiner)
      (hc : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) : ThreadStep m m'

/-- The memories of a run that starts with `main` alone. -/
inductive Reach : Mem → Prop
  | start {m : Mem} (hth : m.threads = #[{ spawner := 0, joined := true }]) (hb : m.born = #[#[]])
      (hc : m.clocks.size = 1) (h0 : m.current = 0) : Reach m
  | step {m m' : Mem} (h : Reach m) (hs : ThreadStep m m') : Reach m'

/-- What every reachable memory satisfies. -/
structure HandlesOk (m : Mem) : Prop where
  bsize : m.born.size = m.threads.size
  csize : m.clocks.size = m.threads.size
  cur : m.current < m.threads.size
  /-- `main` has no handle. -/
  root : ∃ r, m.threads[0]? = some r ∧ r.joined = true ∧ r.joiner = none
  /-- A released record has no joiner; a consumed one that is not released has one. -/
  recs : ∀ (u : ThreadId) r, m.threads[u]? = some r → u ≠ 0 →
    (r.released = true → r.joined = true ∧ r.joiner = none) ∧
      (r.joined = true → r.released = false → r.joiner ≠ none)
  /-- The spawner's clock covers the spawn. -/
  covers : ∀ (u : ThreadId) r b, m.threads[u]? = some r → m.born[u]? = some b →
    VClock.le b (m.clocks[r.spawner]!) = true

private theorem set_get {ts : Array ThreadRec} {i j : Nat} {r r' : ThreadRec}
    (h : (ts.set! i r')[j]? = some r) :
    (j = i ∧ i < ts.size ∧ r = r') ∨ (j ≠ i ∧ ts[j]? = some r) := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  split at h
  · rename_i e; subst e
    split at h
    · rename_i hlt; exact .inl ⟨rfl, hlt, (Option.some.inj h).symm⟩
    · cases h
  · rename_i e; exact .inr ⟨Ne.symm e, h⟩

/-- A change of one record that keeps its spawner and its table row keeps `HandlesOk`. -/
private theorem HandlesOk.set (h : HandlesOk m) {rec rec' : ThreadRec} {cs : Array VClock}
    (hr : m.threads[tid]? = some rec) (hsp : rec'.spawner = rec.spawner)
    (hsz : cs.size = m.clocks.size) (hc : ∀ u : Nat, VClock.le (m.clocks[u]!) (cs[u]!) = true)
    (h0 : tid = 0 → rec'.joined = true ∧ rec'.joiner = none)
    (hrow : (rec'.released = true → rec'.joined = true ∧ rec'.joiner = none) ∧
      (rec'.joined = true → rec'.released = false → rec'.joiner ≠ none) ∨ tid = 0)
    (hth : m'.threads = m.threads.set! tid rec') (hcl : m'.clocks = cs) (hb : m'.born = m.born)
    (hcu : m'.current = m.current) : HandlesOk m' := by
  have hs : m'.threads.size = m.threads.size := by rw [hth]; simp
  refine ⟨by rw [hb, hs]; exact h.bsize, by rw [hcl, hs, hsz]; exact h.csize,
    by rw [hcu, hs]; exact h.cur, ?_, fun u r hu hne => ?_, fun u r b hu hbu => ?_⟩
  · obtain ⟨r, hr0, h1, h2⟩ := h.root
    by_cases e : tid = 0
    · subst e
      exact ⟨rec', by rw [hth]; exact get_set_self hr0 _, h0 rfl⟩
    · exact ⟨r, by rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne e]; exact hr0,
        h1, h2⟩
  · rw [hth] at hu
    rcases set_get hu with ⟨rfl, -, rfl⟩ | ⟨-, hu⟩
    · exact hrow.resolve_right hne
    · exact h.recs u r hu hne
  · rw [hb] at hbu; rw [hth] at hu; rw [hcl]
    rcases set_get hu with ⟨rfl, -, rfl⟩ | ⟨-, hu⟩
    · rw [hsp]; exact VClock.le_trans (h.covers _ _ _ hr hbu) (hc _)
    · exact VClock.le_trans (h.covers _ _ _ hu hbu) (hc _)

/-- Every step keeps it. -/
theorem HandlesOk.step (h : HandlesOk m) (hs : ThreadStep m m') : HandlesOk m' := by
  have root_ne : ∀ {tid : ThreadId} {rec : ThreadRec}, m.threads[tid]? = some rec →
      rec.joined = false → tid ≠ 0 := fun hr hj e => by
    obtain ⟨r, h0, h1, -⟩ := h.root
    subst e; rw [hr] at h0; cases h0; rw [hj] at h1; cases h1
  cases hs with
  | spawnFails => exact h
  | claim hc =>
    obtain ⟨rec, hr, hj, -, -, -, rfl⟩ := claim_run_ok hc
    have hne := root_ne hr hj
    refine h.set (rec' := { rec with joiner := some m.current }) (cs := m.clocks) hr rfl rfl
      (fun _ => VClock.le_refl _) (fun e => absurd e hne)
      (.inl ⟨fun hrel => ?_, fun _ _ => Option.some_ne_none _⟩) rfl rfl rfl rfl
    rw [((h.recs _ _ hr hne).1 hrel).1] at hj; cases hj
  | detach hd =>
    obtain ⟨rec, hr, hj, hn, -, rfl⟩ := detach_run_ok hd
    exact h.set (rec' := { rec with joined := true, released := true }) (cs := m.clocks) hr rfl rfl
      (fun _ => VClock.le_refl _) (fun e => absurd e (root_ne hr hj))
      (.inl ⟨fun _ => ⟨rfl, hn⟩, fun _ e => absurd e (by simp)⟩) rfl rfl rfl rfl
  | join hj =>
    obtain ⟨rec, hr, hjn, hjd, rfl⟩ := join_run_ok hj
    have hne := root_ne hr hjd
    refine h.set (rec' := { rec with joined := true }) (cs := m.clocks.set! m.current _) hr rfl
      (by simp) (fun u => ?_) (fun e => absurd e hne)
      (.inl ⟨fun hrel => ?_, fun _ _ => hjn ▸ Option.some_ne_none _⟩) rfl rfl rfl rfl
    · rw [getElem!_set!_ite]
      split
      · rename_i e; rw [e.1]
        exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
      · exact VClock.le_refl _
    · rw [((h.recs _ _ hr hne).1 hrel).1] at hjd; cases hjd
  | exit he =>
    obtain rfl : { m with threads := m.threads.modify m.current fun r =>
        { r with joined := true, released := true, joiner := none } } = m' := by
      simpa [Os.markExited] using he
    have hr := Array.getElem?_eq_getElem h.cur
    refine h.set (cs := m.clocks) (rec' := { m.threads[m.current]'h.cur with
      joined := true, released := true, joiner := none }) hr rfl rfl (fun _ => VClock.le_refl _)
      (fun _ => ⟨rfl, rfl⟩) (.inl ⟨fun _ => ⟨rfl, rfl⟩, fun _ e => absurd e (by simp)⟩) ?_ rfl rfl rfl
    refine Array.ext_getElem? fun i => ?_
    rw [Array.getElem?_modify, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · rename_i e; subst e; simp [hr, h.cur]
    · rfl
  | spawn hf =>
    rw [forkWith_run] at hf; cases hf
    have hcur : m.current < m.clocks.size := h.csize ▸ h.cur
    have hgrow : ∀ u : Nat, u < m.clocks.size → VClock.le (m.clocks[u]!)
        (((m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
          (VClock.bump (m.clocks[m.current]!) m.current))[u]!) = true := fun u hu => by
      rw [getElem!_push, ite_eq_left (by simpa using hu), getElem!_set!_ite]
      split
      · rename_i e; rw [e.1]; exact VClock.le_bump _ _
      · exact VClock.le_refl _
    have hgr : ∀ u : Nat, VClock.le (m.clocks[u]!)
        (((m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
          (VClock.bump (m.clocks[m.current]!) m.current))[u]!) = true := fun u => by
      by_cases hu : u < m.clocks.size
      · exact hgrow u hu
      · rw [getElem!_neg m.clocks u hu]; exact VClock.le_default _
    refine ⟨by simp [h.bsize], by simp [h.csize], by simp; exact Nat.lt_succ_of_lt h.cur, ?_,
      fun u r hu hne => ?_, fun u r b hu hb => ?_⟩
    · obtain ⟨r, hr0, h1, h2⟩ := h.root
      have := (Array.getElem?_eq_some_iff.mp hr0).1
      exact ⟨r, by simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact hr0, h1, h2⟩
    · simp only [Array.getElem?_push] at hu
      split at hu
      · cases hu; exact ⟨nofun, nofun⟩
      · exact h.recs u r hu hne
    · simp only [Array.getElem?_push] at hu hb
      split at hu
      · rename_i e; cases hu
        rw [ite_eq_left (by rw [h.bsize]; exact e)] at hb; cases hb
        show VClock.le _ (((m.clocks.set! m.current _).push _)[m.current]!) = true
        rw [getElem!_push, ite_eq_left (by simpa using hcur), getElem!_set!_ite,
          ite_eq_left ⟨rfl, hcur⟩]
        exact VClock.le_refl _
      · rename_i e
        rw [ite_eq_right (by rw [h.bsize]; exact e)] at hb
        exact VClock.le_trans (h.covers u r b hu hb) (hgr _)
  | other hcur hsz hcs hb hr hc =>
    refine ⟨by rw [hb, hsz]; exact h.bsize, by rw [hcs, hsz]; exact h.csize, hcur, ?_,
      fun u r hu hne => ?_, fun u r b hu hbu => ?_⟩
    · obtain ⟨r, hr0, h1, h2⟩ := h.root
      have hlt : 0 < m'.threads.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hr0).1
      obtain ⟨r₀, h0', -, e2, -, e4⟩ := hr 0 _ (Array.getElem?_eq_getElem hlt)
      rw [hr0] at h0'; cases h0'
      exact ⟨_, Array.getElem?_eq_getElem hlt, e2.trans h1, e4.trans h2⟩
    · obtain ⟨r₀, h0, -, e2, e3, e4⟩ := hr u r hu
      rw [e2, e3, e4]; exact h.recs u r₀ h0 hne
    · obtain ⟨r₀, h0, e1, -⟩ := hr u r hu
      rw [e1]; exact VClock.le_trans (h.covers u r₀ b h0 (hb ▸ hbu)) (hc _)

theorem Reach.ok (h : Reach m) : HandlesOk m := by
  induction h with
  | @start m hth hb hc h0 =>
    refine ⟨by rw [hb, hth]; rfl, by rw [hc, hth]; rfl, by rw [h0, hth]; decide,
      ⟨_, by rw [hth]; rfl, rfl, rfl⟩, fun u r hu hne => ?_, fun u r b _ hbu => ?_⟩
    · have := (Array.getElem?_eq_some_iff.mp hu).1
      rw [hth] at this; exact absurd (Nat.lt_one_iff.mp this) hne
    · rw [hb] at hbu
      have := (Array.getElem?_eq_some_iff.mp hbu).1
      obtain rfl : u = 0 := Nat.lt_one_iff.mp this
      cases hbu; exact VClock.le_default _
  | step _ hs ih => exact ih.step hs

/-- **The four states of a handle** (the table of `ThreadRec`): open, a join waits, joined, or
detached or exited. No other combination of the fields is reachable. -/
theorem Reach.states (h : Reach m) (hu : u ≠ 0) {r : ThreadRec} (hr : m.threads[u]? = some r) :
    (r.joined = false ∧ r.joiner = none ∧ r.released = false) ∨
    (r.joined = false ∧ (∃ j, r.joiner = some j) ∧ r.released = false) ∨
    (r.joined = true ∧ (∃ j, r.joiner = some j) ∧ r.released = false) ∨
    (r.joined = true ∧ r.joiner = none ∧ r.released = true) := by
  obtain ⟨h1, h2⟩ := h.ok.recs u r hr hu
  obtain ⟨_, j, _, _, rel, jn⟩ := r
  cases j <;> cases rel <;> cases jn <;> simp_all

/-- **`Thread.handleOpen` is the rule "the consumer happens after the spawn"**: in every reachable
memory its disjunct for the spawner implies the clock's, so it changes no answer. -/
theorem handleOpen_iff (h : Reach m) : Thread.handleOpen m tid = true ↔
    ∃ rec b, m.threads[tid]? = some rec ∧ m.born[tid]? = some b ∧ rec.joined = false ∧
      rec.joiner = none ∧ m.isGated tid = false ∧ VClock.le b (m.clocks[m.current]!) = true := by
  constructor
  · intro ho
    obtain ⟨rec, hr, hj, hn, hg⟩ := rec_of_open ho
    have hlt : tid < m.born.size := h.ok.bsize ▸ (Array.getElem?_eq_some_iff.mp hr).1
    refine ⟨rec, _, hr, Array.getElem?_eq_getElem hlt, hj, hn, hg, ?_⟩
    simp only [Thread.handleOpen, hr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Array.getElem?_eq_getElem hlt, Option.any_some] at ho
    rcases ho.2 with hs | hs
    · rw [← hs]; exact h.ok.covers _ _ _ hr (Array.getElem?_eq_getElem hlt)
    · exact hs
  · rintro ⟨rec, b, hr, hb, hj, hn, hg, hc⟩
    simp [Thread.handleOpen, hr, hb, hj, hn, hg, hc]

/-- **A consumed handle stays consumed**: no step gives the right back. -/
theorem ThreadStep.consumed (h : ThreadStep m m') (hok : HandlesOk m) (hc : Consumed m tid) :
    Consumed m' tid := by
  obtain ⟨r, hr, hcr⟩ := hc
  have hlt := (Array.getElem?_eq_some_iff.mp hr).1
  have key : ∀ {i : ThreadId} {rec rec' : ThreadRec}, m.threads[i]? = some rec →
      (rec.joined = true ∨ rec.joiner ≠ none → rec'.joined = true ∨ rec'.joiner ≠ none) →
      ∃ x, (m.threads.set! i rec')[tid]? = some x ∧ (x.joined = true ∨ x.joiner ≠ none) :=
    fun {i rec rec'} hi himp => by
      by_cases e : i = tid
      · subst e; rw [hr] at hi; cases hi
        exact ⟨rec', get_set_self hr _, himp hcr⟩
      · exact ⟨r, by rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne e]; exact hr, hcr⟩
  cases h with
  | spawnFails => exact ⟨r, hr, hcr⟩
  | claim h => obtain ⟨rec, hi, -, -, -, -, rfl⟩ := claim_run_ok h; exact key hi fun _ => .inr (Option.some_ne_none _)
  | join h => obtain ⟨rec, hi, -, -, rfl⟩ := join_run_ok h; exact key hi fun _ => .inl rfl
  | detach h => obtain ⟨rec, hi, -, -, -, rfl⟩ := detach_run_ok h; exact key hi fun _ => .inl rfl
  | exit h =>
    obtain rfl : { m with threads := m.threads.modify m.current fun r =>
        { r with joined := true, released := true, joiner := none } } = m' := by
      simpa [Os.markExited] using h
    by_cases e : m.current = tid
    · exact ⟨_, by simp only [Array.getElem?_modify, e, ↓reduceIte, hr]; rfl, .inl rfl⟩
    · exact ⟨r, by simp only [Array.getElem?_modify, e, ↓reduceIte, hr], hcr⟩
  | spawn h =>
    rw [forkWith_run] at h; cases h
    exact ⟨r, by simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact hr, hcr⟩
  | other _ hsz _ _ hrs _ =>
    have hl : tid < m'.threads.size := by rw [hsz]; exact hlt
    obtain ⟨r₀, h0, -, e2, -, e4⟩ := hrs tid _ (Array.getElem?_eq_getElem hl)
    rw [hr] at h0; cases h0
    exact ⟨_, Array.getElem?_eq_getElem hl, by rw [e2, e4]; exact hcr⟩

/-! ## Detach: independent lifetime, no happens-before edge -/

/-- A detach changes only the thread table: no clock, block or footprint entry. -/
theorem detach_clocks (h : ((Thread.detach tid).run m).run = some (.ok ((), m'))) :
    m'.clocks = m.clocks ∧ m'.blocks = m.blocks ∧ m'.footprint = m.footprint ∧
      m'.current = m.current ∧ m'.threads.size = m.threads.size := by
  obtain ⟨rec, -, -, -, -, rfl⟩ := detach_run_ok h
  simp [Array.set!_eq_setIfInBounds]

/-- After a detach, nobody owes a join of the detached thread: if every other handle is consumed,
`main` may end while the detached thread still runs. -/
theorem allConsumed_detach (h : ((Thread.detach tid).run m).run = some (.ok ((), m')))
    (hall : ∀ (u : ThreadId) (r : ThreadRec), u ≠ tid → m.threads[u]? = some r → r.joined = true) :
    allConsumed m' := by
  obtain ⟨rec, hr, -, -, -, rfl⟩ := detach_run_ok h
  intro r hm
  obtain ⟨u, hu, rfl⟩ := Array.getElem_of_mem hm
  rcases set_get (Array.getElem?_eq_getElem hu) with ⟨-, -, e⟩ | ⟨hne, hu'⟩
  · rw [e]
  · exact hall u _ hne hu'

/-! ## Stack data dies with the frame -/

/-- An access to a dead block throws `.illegal`, whichever thread runs it. -/
theorem access_dead_any {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = false) (u : ThreadId) (off : Int) (n a : Nat) :
    ({ m with current := u } : Mem).access ⟨some b, off⟩ n a = throw .illegal :=
  access_dead (m := { m with current := u }) hb hl off n a

/-- A load from a dead block throws `.illegal`, whichever thread runs it. -/
theorem load_dead {T : Type} [Enc T] {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = false) (u : ThreadId) (off : Int) (a : Nat) :
    ((load T a ⟨some b, off⟩).run { m with current := u }).run = some (.error .illegal) := by
  have hacc := access_dead_any hb hl u off (Enc.size T) a
  simp [load, loadBytes, zig_unfold, hacc, ExceptT.bindCont, StateT.lift, ExceptT.run]

/-- A store to a dead block throws `.illegal`, whichever thread runs it. -/
theorem store_dead {T : Type} [Enc T] {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = false) (u : ThreadId) (off : Int) (a : Nat) (v : T) :
    ((store a ⟨some b, off⟩ v).run { m with current := u }).run = some (.error .illegal) := by
  have hacc := access_dead_any hb hl u off (Enc.encode v).size a
  simp [store, storeBytes, Mem.accessW, zig_unfold, hacc, ExceptT.bindCont, StateT.lift,
    ExceptT.run]

/-- **A detached thread cannot retain freed stack data.** The exit of a frame frees its stack
block `b` (`free`). From then on, every load or store at `b`, by any thread — in particular a
detached thread that captured a pointer into the frame — throws `.illegal`. -/
theorem frame_exit_kills {b : BlockId} (h : ((free ⟨some b, 0⟩).run m).run = some (.ok ((), m')))
    (u : ThreadId) (off : Int) (a : Nat) :
    (∀ (T : Type) [Enc T], ((load T a ⟨some b, off⟩).run { m' with current := u }).run =
      some (.error .illegal)) ∧
    (∀ (T : Type) [Enc T] (v : T), ((store a ⟨some b, off⟩ v).run { m' with current := u }).run =
      some (.error .illegal)) := by
  obtain ⟨b', blk, hb', hblk, rfl⟩ := free_ok h
  cases hb'
  have hdead : (m.afterFree b blk).blocks[b]? =
      some { blk with live := false } := by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (Array.getElem?_eq_some_iff.mp hblk).1]
  exact ⟨fun T _ => load_dead hdead rfl u off a, fun T _ v => store_dead hdead rfl u off a v⟩

/-- **The static side.** In a proof's parts (`FOwned`), a cell granted to thread `c` is not in
another thread's part: so a parent `t` that granted cells of a block to a (detached) thread
cannot hold `bytesAt` of that block, the precondition of its frame's `free` at the exit. -/
theorem not_bytesAt_granted {own : ThreadId → Zig.Res} {rO : Zig.Res} {t c : ThreadId}
    (ho : Zig.FOwned own rO m) (hct : c ≠ t) {b : BlockId} {x : Nat}
    (hc : (own c).heap (b, x) ≠ none) {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    (hp : p.block = some b) (h0 : p.off = 0) (hx : x < bs.size) :
    ¬ Zig.FAssn.up (bytesAt p A S K bs) (own t) := by
  rintro ⟨⟨b', hb', -, hcell⟩, -, -⟩
  rw [hp] at hb'; cases hb'
  have hcell := hcell (b, x)
  simp [Zig.FHeap.erase, ((ho.disj_any hct) (b, x)).resolve_left hc, h0, hx] at hcell

/-! ## Rules for a proof over all schedules -/

variable {Tgt γ σ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {n : Nat}

/-- A `MemM` call with a known successful run that keeps the number of threads. -/
theorem WP.callMC_ok {α : Type} {x : MemM α} {v : α} {m' : Mem} {s : σ}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop} (hx : (x.run m).run = some (.ok (v, m')))
    (hsz : m'.threads.size = m.threads.size) (h : Q (v, s) G m' n) :
    P.WP t ((callMC x : CM Tgt σ α).run s) Q G m n := by
  refine WP.callMC (fun e he => ?_) (fun a m'' hr => ?_) fun hn => by rw [hx] at hn; cases hn
  · rw [hx] at he; cases he
  · rw [hx] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hsz, h⟩

/-- `detachC` of an open handle: no stop, no error; the record is consumed. -/
theorem WP.detachC_open {rec : ThreadRec} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hr : m.threads[tid]? = some rec) (h0 : Thread.handleOpen m tid = true)
    (h : Q ((), s) G { m with threads := m.threads.set! tid { rec with joined := true, released := true } } n) :
    P.WP t ((detachC tid : CM Tgt σ Unit).run s) Q G m n :=
  WP.callMC_ok (detach_run hr h0) (by simp [Array.set!_eq_setIfInBounds]) h

/-- `WP.detachC_open` by the thread that spawned `tid`. A stop of `fsym`'s `WP` walk: the record from
the context's facts. -/
@[fsym] theorem WP.detachC {rec : ThreadRec} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hr : m.threads[tid]? = some rec) (hs : rec.spawner = m.current) (hj : rec.joined = false)
    (h : Q ((), s) G { m with threads := m.threads.set! tid { rec with joined := true, released := true } } n)
    (hn : rec.joiner = none := by exact rfl)
    (hg : rec.gated = false ∨ m.groups.any (·.2 == tid) = false := by exact .inl rfl) :
    P.WP t ((detachC tid : CM Tgt σ Unit).run s) Q G m n :=
  WP.detachC_open hr (handleOpen_own hr hs hj hn hg) h

/-! ## Helpers for client proofs -/

/-- Two lookups of one array index agree. -/
theorem rec_eq {ts : Array ThreadRec} {i : Nat} {r r' : ThreadRec} (h : ts[i]? = some r)
    (h' : ts[i]? = some r') : r' = r := Option.some.inj (h'.symm.trans h)

end Detach
end Conc
end Zig
