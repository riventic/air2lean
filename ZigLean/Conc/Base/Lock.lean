import ZigLean.Conc.Clock

/-!
# Lock phases and clock/thread facts

Pure vocabulary shared by the retiring lock rules and the full-state logic: a thread's place
in lock code (`LPh`), clocks that happened before every or some thread (`AllLe`, `SomeLe`),
array lookup facts, and thread fork/join bookkeeping. The legacy atomic-location transport
relation remains in `ZigLean.Conc.LockBase` until its `FStepIn`/`RestStep` retirement.
-/

namespace Zig
namespace Conc

/-- Where a thread is in the code of a lock (`Io.Mutex`). -/
inductive LPh where
  /-- The thread has not started, or it has ended. -/
  | gone
  /-- Not in the lock's code, or at `lock`'s first try (`cmpxchg`). -/
  | out
  /-- In `lock`'s loop, before its `xchg`. -/
  | spin
  /-- At a futex wait of `lock`. -/
  | wait
  /-- It holds the lock. -/
  | holds
  /-- At the futex wake of `unlock`. -/
  | wake
  /-- Out of the lock's code, at the futex wait of another sync object: it can sleep there. -/
  | away
  /-- It holds the lock and is at the futex wait of another sync object (an inner lock of a lock
  order, a semaphore): it can sleep there (`LockWord.nest`). -/
  | holdsAway
  deriving DecidableEq

/-- In the lock's code, after `lock`'s first try: the thread will take the lock or wake a
waiter. -/
def LPh.busy : LPh → Bool
  | .spin | .wait | .holds | .wake | .holdsAway => true
  | _ => false

/-- The thread holds the lock: awake (`holds`) or at another object's futex wait
(`holdsAway`). -/
def LPh.held : LPh → Bool
  | .holds | .holdsAway => true
  | _ => false

/-- **The places a step of the lock's code goes to** from a place (`FLock.Fits.stable`): `lock`'s
first try from `out` to `spin`, `wait` or `holds`; `lock`'s loop from `spin` to `wait` or `holds`
and its futex wait from `wait` to `spin`; `unlock`'s release from `holds` to `out` or `wake`, and
its futex wake from `wake` to `out`; and every step that keeps the place (a load, a spurious wake,
an interrupt's delivery). No step of the lock's code starts at `gone`, `away` or `holdsAway`. The
set is the rules' (`ZigLean/Sep/Sync/LockRules.lean`, its table). -/
def LPh.next : LPh → LPh → Bool
  | .out, .out | .out, .spin | .out, .wait | .out, .holds => true
  | .spin, .spin | .spin, .wait | .spin, .holds => true
  | .wait, .wait | .wait, .spin => true
  | .holds, .holds | .holds, .wake | .holds, .out => true
  | .wake, .wake | .wake, .out => true
  | _, _ => false

theorem LPh.ne_gone_of_next {p q : LPh} (h : p.next q = true) : p ≠ .gone := by
  rintro rfl; cases q <;> cases h

theorem LPh.ne_away_of_next {p q : LPh} (h : p.next q = true) : p ≠ .away := by
  rintro rfl; cases q <;> cases h

theorem LPh.ne_holdsAway_of_next {p q : LPh} (h : p.next q = true) : p ≠ .holdsAway := by
  rintro rfl; cases q <;> cases h

/-- A transition from a place given by an equation (`h`), for the rules at a fixed place. -/
theorem LPh.next_of_eq {a b p : LPh} (h : a = b) (hn : b.next p = true) : a.next p = true :=
  h ▸ hn

/-- A step of the lock's code that keeps the place. -/
theorem LPh.next_self {p : LPh} (hg : p ≠ .gone) (ha : p ≠ .away) (hz : p ≠ .holdsAway) :
    p.next p = true := by
  cases p <;> first | rfl | exact absurd rfl hg | exact absurd rfl ha | exact absurd rfl hz

theorem LPh.held_of_holds {p : LPh} (h : p = .holds) : p.held = true := by
  rw [h]; rfl

theorem LPh.ne_gone_of_held {p : LPh} (h : p.held = true) : p ≠ .gone := by
  rintro rfl; cases h

/-- A holder that is not at `holdsAway` is awake. -/
theorem LPh.holds_of_held {p : LPh} (h : p.held = true) (hz : p ≠ .holdsAway) : p = .holds := by
  cases p <;> first | rfl | exact absurd rfl hz | cases h

theorem LPh.busy_of_held {p : LPh} (h : p.held = true) : p.busy = true := by
  cases p <;> first | rfl | cases h

/-- The clock `c` happened before every thread. -/
def AllLe (m : Mem) (c : VClock) : Prop :=
  ∀ u < m.threads.size, VClock.le c (m.clocks[u]!) = true

/-- The clock `c` happened before a thread. -/
def SomeLe (m : Mem) (c : VClock) : Prop :=
  ∃ u < m.threads.size, VClock.le c (m.clocks[u]!) = true

/-- The clock `c` happened before every thread of the set `A` (a protocol's threads that may still
access a word: `Word.Ok`). With every thread in `A` it is `AllLe`. -/
def AllLeOn (A : ThreadId → Prop) (m : Mem) (c : VClock) : Prop :=
  ∀ u < m.threads.size, A u → VClock.le c (m.clocks[u]!) = true

theorem AllLe.on {m : Mem} {c : VClock} (h : AllLe m c) (A : ThreadId → Prop) : AllLeOn A m c :=
  fun u hu _ => h u hu

/-- A smaller set. -/
theorem AllLeOn.anti {A B : ThreadId → Prop} {m : Mem} {c : VClock} (h : AllLeOn A m c)
    (hB : ∀ u, B u → A u) : AllLeOn B m c :=
  fun u hu hb => h u hu (hB u hb)

theorem allLeOn_mono {A : ThreadId → Prop} {m m' : Mem} {c : VClock} (ht : m'.threads = m.threads)
    (hcl : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (h : AllLeOn A m c) : AllLeOn A m' c := fun u hu ha =>
  VClock.le_trans (h u (ht ▸ hu) ha) (hcl u (ht ▸ hu))

theorem allLe_mono {m m' : Mem} {c : VClock} (ht : m'.threads = m.threads)
    (hcl : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (h : AllLe m c) : AllLe m' c := fun u hu =>
  allLeOn_mono ht hcl (h.on fun _ => True) u hu trivial

theorem someLe_mono {m m' : Mem} {c : VClock} (ht : m'.threads = m.threads)
    (hcl : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (h : SomeLe m c) : SomeLe m' c := by
  obtain ⟨u, hu, hle⟩ := h
  exact ⟨u, ht ▸ hu, VClock.le_trans hle (hcl u hu)⟩

/-- Recording an access does not lower a clock. -/
theorem recordAt_le (m : Mem) (b o n : Nat) (k : AccessKind) (u : Nat) :
    VClock.le (m.clocks[u]!) ((m.recordAt b o n k).clocks[u]!) = true := by
  simp only [Mem.recordAt]; rw [Proto.getElem!_set!_ite]
  split
  · rename_i h; rw [h.1]; exact VClock.le_bump _ _
  · exact VClock.le_refl _

/-- `findIdx?` with a predicate that has the same value at each index. -/
theorem findIdx?_congr {α : Type} {xs ys : Array α} {p : α → Bool} (hs : ys.size = xs.size)
    (h : ∀ k (h1 : k < ys.size) (h2 : k < xs.size), p ys[k] = p xs[k]) :
    ys.findIdx? p = xs.findIdx? p := by
  cases hf : xs.findIdx? p with
  | some i =>
    obtain ⟨hi, hp, hj⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    exact Array.findIdx?_eq_some_iff_getElem.mpr ⟨by omega, by rw [h i (by omega) hi]; exact hp,
      fun j hji => by rw [h j (by omega) (by omega)]; exact hj j hji⟩
  | none =>
    have hn := Array.findIdx?_eq_none_iff.mp hf
    refine Array.findIdx?_eq_none_iff.mpr fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
    rw [h k hk (by omega)]; exact hn _ (Array.getElem_mem _)

/-- Replacing an atomic record while retaining its address preserves every
address-search result. This does not assert that its message record is unchanged. -/
theorem findIdx?_set_address {xs : Array ALoc} {j : Nat} {old new : ALoc}
    (hj : xs[j]? = some old) (hb : new.block = old.block) (ho : new.off = old.off)
    (b o : Nat) :
    (xs.set! j new).findIdx? (fun l => l.block == b && l.off == o) =
      xs.findIdx? (fun l => l.block == b && l.off == o) := by
  have hjs : j < xs.size := (Array.getElem?_eq_some_iff.mp hj).1
  refine findIdx?_congr (by simp) fun k h1 h2 => ?_
  by_cases he : j = k
  · subst k
    rw [Array.getElem?_eq_getElem hjs] at hj
    cases hj
    simp [Array.set!_eq_setIfInBounds, hb, ho]
  · simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds, if_neg he]

/-- Appending preserves an existing first match and the complete record at its
original index, regardless of the appended record's address. -/
theorem first_push {α : Type} {xs : Array α} {p : α → Bool} {i : Nat} {old : α}
    (hf : xs.findIdx? p = some i) (hi : xs[i]? = some old) (new : α) :
    (xs.push new).findIdx? p = some i ∧ (xs.push new)[i]? = some old := by
  have hlt : i < xs.size := (Array.getElem?_eq_some_iff.mp hi).1
  refine ⟨?_, ?_⟩
  · rw [Array.findIdx?_push, hf]
    rfl
  · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    exact hi

/-- An address-preserving set at another address preserves the complete first
record at the same index. No location length or global layout premise is needed. -/
theorem first_set_address_ne {xs : Array ALoc} {j i : Nat} {old new saved : ALoc}
    {b o : Nat} (hj : xs[j]? = some old)
    (hb : new.block = old.block) (ho : new.off = old.off)
    (hne : old.block ≠ b ∨ old.off ≠ o)
    (hf : xs.findIdx? (fun l => l.block == b && l.off == o) = some i)
    (hi : xs[i]? = some saved) :
    (xs.set! j new).findIdx? (fun l => l.block == b && l.off == o) = some i ∧
      (xs.set! j new)[i]? = some saved := by
  have hji : j ≠ i := by
    intro he
    subst j
    have heq : old = saved := Option.some.inj (hj.symm.trans hi)
    obtain ⟨hit, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    rw [(Array.getElem?_eq_some_iff.mp hi).2] at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [heq] at hne
    rcases hne with hn | hn
    · exact hn hp.1
    · exact hn hp.2
  refine ⟨(findIdx?_set_address hj hb ho b o).trans hf, ?_⟩
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hji]
  exact hi

/-! ## Threads: joined, forked -/

/-- **Thread `u` was joined**, so its joiner has its part (`main` never is). A detached thread is not
(`ThreadRec.released`): nobody has its join edge, and it keeps its part, also after its end. -/
def joinedB (m : Mem) (u : ThreadId) : Bool :=
  u != 0 && ((m.threads[u]?).map fun r => r.joined && !r.released).getD false

/-! ## Joins that wait: records and circles (C07) -/

/-- A change of a record that keeps `joined` without `released` joins no thread. -/
theorem joinedB_set {m : Mem} {u : ThreadId} {rec rec' : ThreadRec} (hr : m.threads[u]? = some rec)
    (h : (rec'.joined && !rec'.released) = (rec.joined && !rec.released)) :
    joinedB { m with threads := m.threads.set! u rec' } = joinedB m := by
  funext v
  unfold joinedB
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · rename_i e; subst e
    rw [hr, ite_eq_left (Array.getElem?_eq_some_iff.mp hr).1]
    simp only [Option.map_some, Option.getD_some, h]
  · rfl

/-- A join call changes no `joined` flag. -/
theorem joinedB_claimed {m : Mem} {tid : ThreadId} {rec : ThreadRec} (hr : m.threads[tid]? = some rec) :
    joinedB (m.claimed tid rec) = joinedB m := joinedB_set hr rfl

/-- A join call adds and removes no thread. -/
theorem claimed_size {m : Mem} {tid : ThreadId} {rec : ThreadRec} :
    (m.claimed tid rec).threads.size = m.threads.size := by simp

/-- A join call moves no clock. -/
theorem AllLeOn_claimed {A : ThreadId → Prop} {m : Mem} {tid : ThreadId} {rec : ThreadRec} :
    AllLeOn A (m.claimed tid rec) = AllLeOn A m := by
  funext c; unfold AllLeOn; rw [claimed_size]

/-- The record of the claimed handle. -/
theorem claimed_rec {m : Mem} {tid : ThreadId} {rec : ThreadRec} (hr : m.threads[tid]? = some rec) :
    (m.claimed tid rec).threads[tid]? = some { rec with joiner := some m.current } := by
  simp [Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hr).1]

/-- The other records stay. -/
theorem claimed_ne {m : Mem} {tid u : ThreadId} {rec : ThreadRec} (h : u ≠ tid) :
    (m.claimed tid rec).threads[u]? = m.threads[u]? := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm h)]

/-- A join call changes nobody's TLS instances. -/
theorem tlsOf_claimed {m : Mem} {tid : ThreadId} {rec : ThreadRec} (hr : m.threads[tid]? = some rec)
    (u : ThreadId) : (m.claimed tid rec).tlsOf u = m.tlsOf u := by
  unfold Mem.tlsOf
  by_cases h : u = tid
  · subst h; rw [claimed_rec hr, hr]; rfl
  · rw [claimed_ne h]

/-- A thread that waits at a join has its target's record: unjoined, with the thread as its joiner. -/
theorem joinTarget_some {ts : Array ThreadRec} {t x : ThreadId} (h : Thread.joinTarget ts t = some x) :
    ∃ r, ts[x]? = some r ∧ r.joiner = some t ∧ r.joined = false := by
  obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
  exact ⟨_, Array.getElem?_eq_getElem hlt, hp.1, hp.2⟩

/-- **Nobody joins `t`, so `t` waits for itself in no circle** (`main`, whose record is joined; a
thread whose handle nobody consumed). -/
theorem joinCycle_of_free {m : Mem} {t : ThreadId}
    (h : ∀ r, m.threads[t]? = some r → r.joined = true ∨ r.joiner = none) :
    Thread.joinCycle m t = false := by
  have reach : ∀ n s, Thread.joinReaches m.threads t n (Thread.joinTarget m.threads s) = false := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      cases hs : Thread.joinTarget m.threads s with
      | none => rfl
      | some x =>
        simp only [Thread.joinReaches, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨fun e => ?_, ih x⟩
        obtain ⟨r, hr, h1, h2⟩ := joinTarget_some hs
        rcases h r (e ▸ hr) with h | h
        · rw [h] at h2; cases h2
        · rw [h] at h1; cases h1
  exact reach _ _

/-- **Joins that go up in a rank make no circle**: with a rank under which every waiting joiner is
below its target, nobody waits for itself. The rank may follow the handles (`Proto.rank`). -/
theorem joinCycle_of_rank {m : Mem} (rk : ThreadId → Nat)
    (h : ∀ (x j : ThreadId) rec, m.threads[x]? = some rec → rec.joined = false → rec.joiner = some j →
      rk j < rk x) (t : ThreadId) : Thread.joinCycle m t = false := by
  have step : ∀ s x, Thread.joinTarget m.threads s = some x → rk s < rk x := fun s x hx =>
    let ⟨r, hr, h1, h2⟩ := joinTarget_some hx
    h x s r hr h2 h1
  have reach : ∀ n o, (∀ x, o = some x → rk t < rk x) →
      Thread.joinReaches m.threads t n o = false := by
    intro n
    induction n with
    | zero => intro o _; rfl
    | succ n ih =>
      intro o ho
      cases o with
      | none => rfl
      | some x =>
        have hx := ho x rfl
        simp only [Thread.joinReaches, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx,
          ih _ fun y hy => Nat.lt_trans hx (step x y hy)⟩
  exact reach _ _ (step t)

/-- A thread that consumed a handle may wait for its thread (`Thread.joinValid`). -/
theorem joinValid_of {m : Mem} {t u : ThreadId} {rec : ThreadRec} (hr : m.threads[u]? = some rec)
    (hn : rec.joiner = some t) (hj : rec.joined = false) (hg : rec.gated = false)
    (hc : Thread.joinCycle m t = false) (hrl : rec.released = false := by rfl) :
    Thread.joinValid m t u = true := by
  simp [Thread.joinValid, Mem.isGated, hr, hn, hj, hg, hc, hrl]

theorem joinedB_fork {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    joinedB m' = joinedB m := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  funext u
  unfold joinedB
  simp only [Array.getElem?_push]
  split
  · rename_i h; subst h; simp
  · rfl

theorem fork_threads {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    c = m.threads.size ∧ m'.threads = m.threads.push { spawner := t, joined := false, gated := gt } := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨rfl, rfl⟩

theorem fork_current {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.current = t := by
  rw [Proto.forkWith_run] at hf; cases hf; rfl

theorem fork_eq {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    c = m.threads.size ∧ m' = { m with
      current := t,
      clocks := (m.clocks.set! t (VClock.bump (m.clocks[t]!) t)).push (VClock.bump (m.clocks[t]!) t),
      threads := m.threads.push { spawner := t, joined := false, gated := gt },
      born := m.born.push (VClock.bump (m.clocks[t]!) t),
      scOff := if !gt && m.onSc t then m.scOff else m.scOff.push m.threads.size } := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨rfl, rfl⟩

/-- The clocks after a fork by `t`: the old ones are not smaller, the new thread's is above
`t`'s, and the others stay. -/
theorem fork_clocks {cs : Array VClock} {t : ThreadId} (ht : t < cs.size) :
    (∀ u < cs.size, VClock.le (cs[u]!) (((cs.set! t (VClock.bump (cs[t]!) t)).push
      (VClock.bump (cs[t]!) t))[u]!) = true) ∧
    VClock.le (cs[t]!) (((cs.set! t (VClock.bump (cs[t]!) t)).push
      (VClock.bump (cs[t]!) t))[cs.size]!) = true ∧
    (∀ u < cs.size, u ≠ t → ((cs.set! t (VClock.bump (cs[t]!) t)).push
      (VClock.bump (cs[t]!) t))[u]! = cs[u]!) := by
  refine ⟨fun u hu => ?_, ?_, fun u hu hut => ?_⟩
  · rw [Proto.getElem!_push, if_pos (by simp; omega), Proto.getElem!_set!_ite]
    split
    · rename_i h; rw [h.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rw [Proto.getElem!_push, if_neg (by simp), if_pos (by simp)]
    exact VClock.le_bump _ _
  · rw [Proto.getElem!_push, if_pos (by simp; omega), Proto.getElem!_set!_ite, if_neg (by omega)]

/-- **The clocks over a spawn** by `t`: no thread's clock moves back, and the new thread's clock
is above `t`'s (`fork_clocks`, at every thread id). -/
theorem fork_mem_clocks {m m' : Mem} {t c : ThreadId} {gt : Bool} (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) ∧
      VClock.le (m.clocks[t]!) (m'.clocks[m.threads.size]!) = true := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  obtain ⟨hcl, hcn, -⟩ := fork_clocks (cs := m.clocks) (t := t) (by rw [hcs]; exact ht)
  refine ⟨fun u => ?_, by rw [← hcs]; exact hcn⟩
  by_cases hu : u < m.clocks.size
  · exact hcl u hu
  · rw [getElem!_neg m.clocks u hu]; exact VClock.le_default _

theorem join_threads {m m' : Mem} {t u : ThreadId} {rec : ThreadRec}
    (hr : m.threads[u]? = some rec)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.current = t ∧ m'.threads = m.threads.setIfInBounds u { rec with joined := true } := by
  obtain ⟨rec', hr', -, rfl⟩ := Proto.join_eq hj
  simp only at hr'
  rw [hr] at hr'; cases hr'
  exact ⟨rfl, Array.set!_eq_setIfInBounds⟩

/-- **The joined threads after a join of `u`**: `u`, and those before it. -/
theorem joinedB_join {m m' : Mem} {t u : ThreadId} (hu0 : u ≠ 0)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (w : ThreadId) : joinedB m' w = if w = u then true else joinedB m w := by
  obtain ⟨rec, hr, -, rfl⟩ := Proto.join_eq hj
  have hrl := Proto.join_released hj hr
  have hul : u < m.threads.size := (Array.getElem?_eq_some_iff.mp hr).1
  unfold joinedB
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hw : w = u
  · subst hw; simp [hu0, hul, hrl]
  · simp [hw, Ne.symm hw]

/-- **The memory after a join by `t`**: the current thread is `t`, the clocks grew, and there are
as many threads; the blocks, the atomic locations, the record of accesses and the futex queue
stay. Only `t` may leave the SC order. -/
theorem join_mem {m m' : Mem} {t u : ThreadId}
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    ∃ cs ts so, m' = { m with current := t, clocks := cs, threads := ts, scOff := so } ∧
      ts.size = m.threads.size ∧ (∀ w : Nat, VClock.le (m.clocks[w]!) (cs[w]!) = true) ∧
      ∀ w, w ≠ t → m'.onSc w = m.onSc w := by
  obtain ⟨rec, -, -, rfl⟩ := Proto.join_eq hj
  refine ⟨_, _, _, rfl, by simp, fun w => ?_, Mem.onSc_scOffIf (m := { m with current := t }) rfl⟩
  show VClock.le (m.clocks[w]!) ((m.clocks.set! t _)[w]!) = true
  rw [Proto.getElem!_set!_ite]
  split
  · rename_i h; rw [h.1]
    exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
  · exact VClock.le_refl _

theorem upd_comm {β : Type} (f : ThreadId → β) {t u : ThreadId} (x y : β) (h : t ≠ u) :
    upd (upd f t x) u y = upd (upd f u y) t x := by
  funext w; unfold upd; by_cases h1 : w = t <;> by_cases h2 : w = u <;> simp_all

end Conc
end Zig
